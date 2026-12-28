# Benchmark Hardware Profiles & Measurement Methodology (`BENCHMARK_ENVIRONMENT.md`)

All empirical latency (`µs` / `ms`), streaming bandwidth (`GB/s` / `MiB/token`), token throughput (`tokens/s`), and storage footprint (`B` / `KiB` / `GiB`) numbers reported across Notes `0001`–`0006` were collected offline on a three-architecture local workstation testbed with zero external cloud or network calls.

---

## 1. Testbed Hardware & OS Profiles

| Node Role | Architecture & OS | CPU / Unified Memory / DRAM | Storage & Direct-I/O Interface | Primary Notes Evaluated |
| :--- | :--- | :--- | :--- | :--- |
| **Node A (`Linux x86_64`)** | 64-bit Linux (kernel 6.x, `x86_64`) | Multi-core desktop/workstation `x86_64` CPU, DDR5 system DRAM (+ workstation discrete GPU used *only* during offline QAT curriculum generation in `0005`; disabled on all CPU/wire benchmarks) | Dual PCIe 5.0 x4 NVMe SSDs (`O_DIRECT`, `4,096 B` physical page alignment, zero OS page-cache buffering) | `0001`, `0002`, `0004`, `0005` (`17.256 GB/s` dual-NVMe stripe, `24.46B` `3,072`-expert MoE at `40.02 tok/s`), `0006` (`4.86x` C11 arena speedup) |
| **Node B (`Windows x86_64`)** | Windows 11 64-bit (`x86_64`) | Desktop `x86_64` CPU, DDR5 DRAM (`CUDA_VISIBLE_DEVICES=""`, strict `0%` GPU execution across all host benchmarks) | Local PCIe NVMe SSD (`FILE_FLAG_NO_BUFFERING` for unbuffered streaming tests) | `0001` (`1,099.75 µs` runtime selector), `0002` (`PQ3` & `Module-LWE` latency), `0003` (`CONCORD` dual-sync WAL & `K`-of-`N` notary), `0004` (`722 µs` 1-bit HQC, SECDED), `0006` (`5.97x` C11 arena speedup, `0.9983 b/w` Vail codec) |
| **Node C (`macOS arm64`)** | macOS (`arm64` / Apple Silicon) | Unified-memory Apple Silicon `arm64` nodes (`24 GB` Pro-class and `128 GB` Ultra-class high-bandwidth unified memory) | Internal Apple fabric NVMe (`fcntl(F_NOCACHE)` / `fcntl(F_FULLFSYNC)` noted for durable WAL flush semantics) | `0001` (`663.23 µs` runtime selector), `0002` (`cross-ISA SHA-256` parity), `0005` (`39.665 GB/s` unified-memory streaming, `99.84%` isochronous timing-leak reduction), `0006` (`1.24x` C11 arena, wireless loss & straggler tests) |

---

## 2. Compiler Flags & Safety Invariants

- **Safe-Rust Harnesses (`0001`–`0006`):** `rustc 1.80+` (`--edition=2021 -C opt-level=3`), compiled with `#![forbid(unsafe_code)]`, `overflow-checks = true` enabled in **both** debug and release profiles, and `0` external `Cargo.toml` dependencies. Secret zeroization on `Drop` uses `#[inline(never)]` barriers paired with `std::hint::black_box` to prevent dead-store elimination without `unsafe` blocks.
- **Freestanding-Style ISO C11 Kernel (`0006 · VAILPULSE`):** Compiled with `-std=c11 -O3` over a single statically allocated `64 B` cache-line-aligned arena (`0` runtime `malloc`/`free` calls; `18.6 KB` stripped binary).
- **Cross-ISA Determinism Check:** Integer inference logits (`i32` / `i64`) and lossless wire codecs (`VailPulse` / `Pack5`) are verified by comparing full `SHA-256` digests across `Linux x86_64`, `Windows x86_64`, and `macOS arm64` (`0` ULP or endianness divergence).

---

## 3. Memory, Units, and Timing Accounting Rules

1. **Binary vs. Decimal Byte Units:** `1 KiB = 1,024 B`, `1 MiB = 1,048,576 B`, and `1 GiB = 1,073,741,824 B` ($2^{30}$ bytes), whereas `GB/s` throughput figures follow standard SI `10^9 B/s` unless explicitly marked `MiB/s` or `GiB`.
2. **Serialized Weight Footprint vs. Runtime RSS / KV-Cache:** Model sizes such as `208,960 B` (`1`-trit cortex + `64 B` header) or `5.344 GiB` (`24.46B` MoE packed `Group64` shards) measure **exact serialized weight-file bytes**. In `0005 · TRITSTREAM`, runtime working-set buffers (such as the fixed double-buffered `Ring-Slot`, hot-expert LFU/LRU slots, and recurrent/attention KV state) are accounted separately from on-disk shard size.
3. **Wall-Clock Monotonic Timing:** Microbenchmark latencies (`µs` / `ms`) are measured via OS monotonic clocks (`std::time::Instant` / `CLOCK_MONOTONIC`) after warmup iterations to exclude one-time binary loading. Disk-backed WAL durability latencies (`0003 · CONCORD`, `~5.1 ms` median on NVMe) include two sequential `File::sync_all()` flushes per authorization spend.
