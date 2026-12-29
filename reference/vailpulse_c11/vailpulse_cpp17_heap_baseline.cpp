// vailpulse_cpp17_heap_baseline.cpp — Unpooled C++17 STL/OOP Heap Container Baseline (Note 0006)
// ===============================================================================================
// Companion baseline for `vailpulse_arena.c` executing the identical 3-layer 1,044,480-parameter
// (`4080 -> 240 -> 204 -> 80`, batch B = 24, 32 timed steps) balanced-ternary STE QAT workload
// using idiomatic nested `std::vector<std::vector<...>>` row containers, virtual layer dispatch,
// and per-sample `std::vector<float>` heap returns (not a pre-allocated BLAS/PyTorch tensor pool).
//
// Build & Run (Linux / macOS / Windows MinGW or Clang++):
//   c++ -std=c++17 -O3 -Wall -Wextra -Werror reference/vailpulse_c11/vailpulse_cpp17_heap_baseline.cpp -o vailpulse_cpp17_heap && ./vailpulse_cpp17_heap
// Build & Run (Windows MSVC):
//   cl /EHsc /O2 /std:c++17 reference\vailpulse_c11\vailpulse_cpp17_heap_baseline.cpp && vailpulse_cpp17_heap_baseline.exe

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <memory>
#include <vector>

static constexpr int D_IN = 4080;
static constexpr int D_H1 = 240;
static constexpr int D_H2 = 204;
static constexpr int D_OUT = 80;
static constexpr int SHARD_SAMPLES = 96;
static constexpr int BATCH_SIZE = 24;

static uint64_t splitmix64_cpp(uint64_t &state) {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

class AbstractTernaryLayer {
public:
    virtual ~AbstractTernaryLayer() = default;
    virtual void quantize_ste() = 0;
    virtual std::vector<float> forward(const std::vector<float> &x) const = 0;
};

class DenseTernaryLayer final : public AbstractTernaryLayer {
public:
    int rows_;
    int cols_;
    std::vector<std::vector<float>> w_lat_;
    std::vector<std::vector<int8_t>> w_trit_;
    std::vector<std::vector<float>> grad_;

    DenseTernaryLayer(int r, int c, float scale, uint64_t &rng)
        : rows_(r),
          cols_(c),
          w_lat_(static_cast<size_t>(r), std::vector<float>(static_cast<size_t>(c), 0.0f)),
          w_trit_(static_cast<size_t>(r), std::vector<int8_t>(static_cast<size_t>(c), 0)),
          grad_(static_cast<size_t>(r), std::vector<float>(static_cast<size_t>(c), 0.0f)) {
        for (int i = 0; i < r; ++i) {
            for (int j = 0; j < c; ++j) {
                float u = static_cast<float>((splitmix64_cpp(rng) >> 40) & 0xFFFFFFu) / 16777216.0f;
                w_lat_[static_cast<size_t>(i)][static_cast<size_t>(j)] = (u * 2.0f - 1.0f) * scale;
            }
        }
    }

    void quantize_ste() override {
        double s = 0.0;
        for (const auto &row : w_lat_) {
            for (float v : row) s += std::fabs(static_cast<double>(v));
        }
        float thr = static_cast<float>(0.42 * (s / static_cast<double>(rows_ * cols_)));
        for (int i = 0; i < rows_; ++i) {
            for (int j = 0; j < cols_; ++j) {
                float v = w_lat_[static_cast<size_t>(i)][static_cast<size_t>(j)];
                w_trit_[static_cast<size_t>(i)][static_cast<size_t>(j)] = (v > thr) ? 1 : ((v < -thr) ? -1 : 0);
            }
        }
    }

    std::vector<float> forward(const std::vector<float> &x) const override {
        std::vector<float> out(static_cast<size_t>(rows_), 0.0f);
        for (int i = 0; i < rows_; ++i) {
            float acc = 0.0f;
            const auto &row = w_trit_[static_cast<size_t>(i)];
            for (int j = 0; j < cols_; ++j) {
                acc += static_cast<float>(row[static_cast<size_t>(j)]) * x[static_cast<size_t>(j)];
            }
            out[static_cast<size_t>(i)] = acc;
        }
        return out;
    }

    void zero_grad() {
        for (auto &row : grad_) std::fill(row.begin(), row.end(), 0.0f);
    }
};

int main() {
    uint64_t wrng = 0x54524954433131ULL;
    auto l1 = std::make_unique<DenseTernaryLayer>(D_H1, D_IN, 0.06f, wrng);
    auto l2 = std::make_unique<DenseTernaryLayer>(D_H2, D_H1, 0.11f, wrng);
    auto l3 = std::make_unique<DenseTernaryLayer>(D_OUT, D_H2, 0.11f, wrng);

    std::vector<std::vector<float>> shard_x(SHARD_SAMPLES, std::vector<float>(D_IN, 0.05f));
    std::vector<int> shard_y(SHARD_SAMPLES, 0);
    for (int s = 0; s < SHARD_SAMPLES; ++s) shard_y[static_cast<size_t>(s)] = s % D_OUT;

    auto run_step = [&](int step_idx) {
        l1->quantize_ste();
        l2->quantize_ste();
        l3->quantize_ste();
        l1->zero_grad();
        l2->zero_grad();
        l3->zero_grad();
        int start_s = (step_idx * BATCH_SIZE) % SHARD_SAMPLES;
        const float inv_b = 1.0f / static_cast<float>(BATCH_SIZE);
        const float scale1 = 1.0f / 64.0f;
        const float scale2 = 1.0f / 16.0f;

        for (int b = 0; b < BATCH_SIZE; ++b) {
            size_t s = static_cast<size_t>((start_s + b) % SHARD_SAMPLES);
            std::vector<float> h1 = l1->forward(shard_x[s]);
            for (float &v : h1) v = (v > 0.0f) ? (v * scale1) : 0.0f;
            std::vector<float> h2 = l2->forward(h1);
            for (float &v : h2) v = (v > 0.0f) ? (v * scale2) : 0.0f;
            std::vector<float> logits = l3->forward(h2);
            float max_l = *std::max_element(logits.begin(), logits.end());
            float sum_e = 0.0f;
            std::vector<float> probs(D_OUT, 0.0f);
            for (size_t c = 0; c < D_OUT; ++c) {
                probs[c] = std::exp(logits[c] - max_l);
                sum_e += probs[c];
            }
            std::vector<float> dh2(D_H2, 0.0f);
            int gold = shard_y[s];
            for (size_t c = 0; c < D_OUT; ++c) {
                float dz = ((probs[c] / sum_e) - ((static_cast<int>(c) == gold) ? 1.0f : 0.0f)) * inv_b;
                for (size_t i = 0; i < D_H2; ++i) {
                    l3->grad_[c][i] += dz * h2[i];
                    dh2[i] += dz * static_cast<float>(l3->w_trit_[c][i]);
                }
            }
            std::vector<float> dh1(D_H1, 0.0f);
            for (size_t i = 0; i < D_H2; ++i) {
                if (h2[i] <= 0.0f) continue;
                float dpre2 = dh2[i] * scale2;
                for (size_t j = 0; j < D_H1; ++j) {
                    l2->grad_[i][j] += dpre2 * h1[j];
                    dh1[j] += dpre2 * static_cast<float>(l2->w_trit_[i][j]);
                }
            }
            for (size_t i = 0; i < D_H1; ++i) {
                if (h1[i] <= 0.0f) continue;
                float dpre1 = dh1[i] * scale1;
                for (size_t j = 0; j < D_IN; ++j) {
                    l1->grad_[i][j] += dpre1 * shard_x[s][j];
                }
            }
        }
    };

    run_step(0); // warmup
    auto t0 = std::chrono::steady_clock::now();
    for (int step = 0; step < 32; ++step) run_step(step);
    auto elapsed_us = std::chrono::duration_cast<std::chrono::microseconds>(std::chrono::steady_clock::now() - t0).count();
    volatile float sink = l1->grad_[0][0];
    (void)sink;

    std::cout << std::fixed << std::setprecision(2)
              << "{\"baseline\":\"Unpooled_CPP17_STL_OOP\",\"params\":"
              << (D_H1 * D_IN + D_H2 * D_H1 + D_OUT * D_H2)
              << ",\"steps\":32,\"total_us\":" << elapsed_us
              << ",\"us_per_step\":" << (static_cast<double>(elapsed_us) / 32.0) << "}\n";
    return 0;
}
