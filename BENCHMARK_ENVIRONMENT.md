# Benchmark Hardware Profiles & Measurement Methodology (`BENCHMARK_ENVIRONMENT.md`)

All empirical latency (`µs` / `ms`), streaming bandwidth (`GB/s` / `MiB/token`), token throughput (`tokens/s`), and storage footprint (`B` / `KiB` / `GiB`) numbers reported across Notes `0001`–`0006` were collected offline on a three-architecture local workstation testbed with zero external cloud or network calls, paired with the standalone reproducible reference harnesses in [`reference/`](reference/README.md).

---

## 1. Concrete Testbed Hardware & OS Profiles

| Node Role | Architecture & OS | Concrete CPU / SoC & Memory Configuration | Concrete Storage & Direct-I/O Semantics | Primary Notes Evaluated |
| :--- | :--- | :--- | :--- | :--- |
| **Node A (`Linux x86_64`)** | 64-bit Linux (kernel 6.x, `x86_64`) | `AMD Ryzen Threadripper PRO 9975WX` (`32-Core / 64-Thread`), `256 GB` DDR5 DRAM (`NVIDIA RTX PRO 6000 Blackwell Workstation Edition 96 GB` + `RTX 4070 Ti SUPER 16 GB` used *only* for offline QAT teacher distillation in `0005`; `CUDA_VISIBLE_DEVICES=""` on all CPU/wire/I/O benchmarks) | Dual PCIe 5.0 x4 NVMe SSDs (`Samsung SSD 9100 PRO 4 TB` + `Crucial T700 4 TB [CT4000T700SSD3]`) opened with Linux `O_DIRECT` + `4,096 B` physical page alignment (true cold NAND bypass, zero OS page-cache buffering) | `0001`, `0002`, `0004`, `0005` (`17.256 GB/s` dual-NVMe stripe, `24.46B` `D=1` MoE I/O streaming at `40.02 tok/s`), `0006` (`4.86x` C11 arena speedup) |
| **Node B (`Windows x86_64`)** | Windows 11 64-bit (`x86_64`) | `AMD Ryzen 9 7950X` (`16-Core / 32-Thread`), DDR5 system DRAM (`CUDA_VISIBLE_DEVICES=""`, strict `0%` GPU execution across all host benchmarks) | `ASUS TUF Gaming AS2000 Plus 2 TB` NVMe SSD (`FILE_FLAG_NO_BUFFERING` for unbuffered streaming tests; standard NTFS journaled `FlushFileBuffers` on WAL tests) | `0001` (`1,099.75 µs` runtime selector), `0002` (`PQ3` & `Module-LWE` latency), `0003` (`CONCORD` dual-sync WAL & `K`-of-`N` notary), `0004` (`722 µs` 1-bit QC-KEM, SECDED), `0006` (`5.97x` C11 arena speedup, `0.8730 / 0.9983 b/w` VailPulse codec) |
| **Node C (`macOS arm64`)** | macOS (`arm64` / Apple Silicon) | `Apple M5 Pro` (`24 GB` unified memory) and `Apple M2 Ultra` (`128 GB` unified memory, `800 GB/s` memory bandwidth) | Internal Apple fabric NVMe. **Important `F_NOCACHE` disclosure (`0005` Table 1):** on macOS, `fcntl(fd, F_NOCACHE, 1)` over a repeated `512 MiB` shard bypasses future page-cache growth but still services warm fabric/SLC/Unified-Memory resident blocks (`30.863–39.665 GB/s`), whereas Linux `O_DIRECT` on Node A (`10.024–17.256 GB/s`) measures true physical PCIe 5.0 NAND throughput. Durable WAL flushes (`0003`) require `fcntl(F_FULLFSYNC)`. | `0001` (`663.23 µs` runtime selector), `0002` (cross-ISA `SHA-256` parity), `0005` (Unified-Memory / SLC fabric streaming, `99.84%` isochronous timing-leak reduction), `0006` (`1.24x` C11 arena, wireless loss & straggler tests) |

---

## 2. Compiler Flags & Safety Invariants

- **Safe-Rust Harnesses ([`reference/tritguard_ref/`](reference/tritguard_ref/src/lib.rs), Notes `0001`–`0006`):** `rustc 1.80+` (`--edition=2021 -C opt-level=3`), compiled with `#![forbid(unsafe_code)]`, `overflow-checks = true` enabled in **both** debug and release profiles, and `0` external `Cargo.toml` dependencies. Under `#![forbid(unsafe_code)]`, `Drop` zeroization (`#[inline(never)]` + `std::hint::black_box`) is explicitly documented as **best-effort** because `std::hint::black_box` does not forbid LLVM register/stack spills (production builds allowing vetted `unsafe` leaves should use `zeroize::Zeroize` / `core::ptr::write_volatile`).
- **Freestanding-Style ISO C11 Kernel ([`reference/vailpulse_c11/vailpulse_arena.c`](reference/vailpulse_c11/vailpulse_arena.c), `0006 · VAILPULSE`):** Compiled with `-std=c11 -O3 -Wall -Wextra -Werror` over a single statically allocated `64 B` cache-line-aligned arena (`0` runtime `malloc`/`free` calls).
- **Cross-ISA Determinism Check:** Integer inference logits (`i32` / `i64`) and lossless wire codecs (`VailPulse` `(1,5,9)`-bit `0.8730 b/w` & `(1,6,10)`-bit `0.9983 b/w`, plus `Pack5` `1.6000 b/w`) are verified by comparing full `SHA-256` digests across `Linux x86_64`, `Windows x86_64`, and `macOS arm64` (`0` ULP or endianness divergence).

---

## 3. Memory, Units, and Timing Accounting Rules

1. **Binary vs. Decimal Byte Units:** `1 KiB = 1,024 B`, `1 MiB = 1,048,576 B`, and `1 GiB = 1,073,741,824 B` ($2^{30}$ bytes), whereas `GB/s` throughput figures follow standard SI `10^9 B/s` unless explicitly marked `MiB/s` or `GiB`.
2. **Serialized Weight Footprint vs. Runtime RSS / KV-Cache:** Model sizes such as `208,960 B` (`1`-trit cortex + `64 B` header) or `5.344 GiB` (`24.46B` `D=1` Mono-Trit MoE packed `Group64` shards, `0.234 B/weight` = `8.53x` vs `45.56 GiB` BF16) measure **exact serialized weight-file bytes**. Runtime working-set buffers (fixed double-buffered `Ring-Slot`, hot-expert LFU/LRU slots, and recurrent/attention KV state) are accounted separately from on-disk shard size.
3. **Wall-Clock Monotonic Timing:** Microbenchmark latencies (`µs` / `ms`) are measured via OS monotonic clocks (`std::time::Instant` / `CLOCK_MONOTONIC`) after warmup iterations to exclude one-time binary loading. Disk-backed WAL durability latencies (`0003 · CONCORD`, `~5.1 ms` median on NVMe) include two sequential `File::sync_all()` flushes per authorization spend.
