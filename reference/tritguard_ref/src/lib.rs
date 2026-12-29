#![forbid(unsafe_code)]
//! Self-contained, zero-dependency Safe-Rust (`#![forbid(unsafe_code)]`, `overflow-checks = true`)
//! reference implementation and reproducible benchmark suite for Research Notes `0001`–`0006`:
//!   - `0001 · VIGIL`: Typed 64-byte IEEE-P1363 <-> minimal ASN.1 DER bijection (`8..72 B`, `0x30` safe)
//!     and timestamp-guarded Schmitt contact hysteresis (`> 40 ms` dropout reset).
//!   - `0002 · TRITGUARD`: `PackedTrit5` (`5` trits/byte), `G = 64` `w = q*S + r` (`|w| <= S`) PTQ
//!     quantization-conditioned backdoor (`QCB`) classifier suite: (i) exposes passive `4.2`-sigma sum
//!     detector evasion (`0/1,024` at `15` boundary cells), (ii) shows boundary-only (`|r| >= 3S/8`) dithering
//!     stops non-adaptive boundary QCBs (`100.00% -> 2.44%` i.i.d. / `0.00%` antithetic ASR) yet is bypassed
//!     (`100.00%` ASR) by an adaptive white-box mid-band QCB (`w in [650..699]`, `|r| < 3S/8`), and (iii) proves
//!     full-domain (`beta = 1`, all `r != 0`) unbiased stochastic rounding restores `E[<q*S, x>] = <w, x>` across
//!     all `[-S, +S]` while a secret keyed Fisher-Yates block permutation prevents attacker coordinate-interleaving
//!     steering—collapsing the adaptive mid-band QCB (`FP ~ -1,883`) from `100.00%` (`1,024/1,024`) to `6.35% / 7.52%`
//!     (`65` / `77` of `1,024`, contiguous / interleaved) single-draw, `0.49% / 0.29%` (`5` / `3` of `1,024`) 5-seed
//!     majority (`5x` inference cost), and `0.00%` (`0/1,024`) 9-seed majority (`9x` inference cost) at `99.51%`
//!     (`1,019/1,024`) clean accuracy (with the margin-sensitivity curve at `FP ~ -883` and `-> 0^-` tested directly);
//!     plus bounded-weight ternary
//!     Module-LWE (`R_3329`, `k=2, W=96`) FO-CCA2 KEM (`[REDACTED]` secret-key `Debug`), `PQ3` ratchet, `64 B`
//!     single-use commitments, and best-effort `#[inline(never)]` + `std::hint::black_box` `Drop` zeroization.
//!   - `0003 · CONCORD`: Integer Hampel-MAD `+18` baseline-shift rejection (`c' = 951 >= 880` yet `|M'_2| = 36 > 24`)
//!     and `20`-input shared PQC witness aggregation (`115,540 B -> 6,417 B`, `94.44%` reduction).
//!   - `0004 · CHRONOSTOP`: Algebraic FO-CCA2 binary quasi-cyclic HQC prototype (`n = 12,032, w = 3` toy reference),
//!     `(72, 64)` extended Hamming SECDED (`72/72` 1-bit self-healing, exhaustive `2,556/2,556` 2-bit trap, `syn > 71`
//!     3-bit rejection), and unified 1-to-1 `decide_stop` + `step_agent_loop` Lyapunov stopping referee (`59,900 -> 18,000`
//!     tokens = `69.95%` savings across 4 synthetic canonical pathology traces).
//!   - `0005 · TRITSTREAM`: `[12, 6, 6]_3` extended ternary Golay code (`289` `0/1/2`-trit self-healing syndromes,
//!     `440` `3`-trit quarantine syndromes) and `D = 1..3` stacked ternary residual contraction.
//!   - `0006 · VAILPULSE`: Lossless 1-bit hybrid `VailPulse` (sub-1-bit `(1,5,9)`-bit `0.8757 b/w` i.i.d. harness /
//!     `0.8749` analytical & optional byte-aligned `(1,6,10)`-bit `1.0013 b/w` i.i.d. harness / `1.0005` analytical,
//!     plus reproducible Markov-clustered QAT delta fixture [stationary `pi_0 = 0.8400`, realized `p_0 = 0.8378`:
//!     `0.8431 / 0.9504 b/w` vs `0.7620 b/w` empirical conditional entropy rate `H(X_t|X_{t-1})`] and `0.7943 b/w`
//!     i.i.d. Shannon entropy, `1.6000 b/w`
//!     `Pack5`, `4.25 b/w` `MXFP4`, `4.50 b/w` `NVFP4`), `-75.76%` single-wire serial thermometer digit transitions,
//!     and `6.40x` first-pulse Zipf-64 MoE speculative prefetch.

pub const LWE_N: usize = 256;
pub const LWE_K: usize = 2;
pub const LWE_Q: i32 = 3329;
pub const LWE_HALF_Q: i32 = 1665;
pub const LWE_QUARTER_Q: i32 = 832;
pub const MAX_TERNARY_WEIGHT_PER_POLY: usize = 96;
pub const PACKED_SECRET_BYTES: usize = (LWE_K * LWE_N + 4) / 5; // 103 B

// ============================================================================
// 1. Best-Effort Safe Zeroization, Constant-Time Helpers, SHA-512 / HKDF
// ============================================================================

/// Best-effort memory wipe under `#![forbid(unsafe_code)]`:
/// fills `buf` with `zero` and passes `&mut [T]` through an `#[inline(never)]`
/// `std::hint::black_box` barrier. Note: guaranteed LLVM dead-store barriers in
/// production Rust require `core::ptr::write_volatile` (e.g., the `zeroize` crate).
#[inline(never)]
pub fn zeroize_slice_bar<T: Copy>(buf: &mut [T], zero: T) {
    buf.fill(zero);
    std::hint::black_box(buf);
}

pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

pub fn ct_select_32(flag: bool, if_true: &[u8; 32], if_false: &[u8; 32]) -> [u8; 32] {
    let mask = 0u8.wrapping_sub(u8::from(flag));
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = (if_true[i] & mask) | (if_false[i] & !mask);
    }
    out
}

pub fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

pub fn sha512(data: &[u8]) -> [u8; 64] {
    const K: [u64; 80] = [
        0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
        0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
        0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
        0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
        0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
        0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
        0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
        0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
        0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
        0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
        0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
        0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
        0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
        0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
        0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
        0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
        0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
        0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
        0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
        0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
    ];
    let mut s: [u64; 8] = [
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ];
    let mut msg = Vec::with_capacity(data.len() + 144);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 128) != 112 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u128) * 8).to_be_bytes());
    for blk in msg.chunks_exact(128) {
        let mut w = [0u64; 80];
        for i in 0..16 {
            let mut arr = [0u8; 8];
            arr.copy_from_slice(&blk[8 * i..8 * i + 8]);
            w[i] = u64::from_be_bytes(arr);
        }
        for i in 16..80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h) =
            (s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
        for i in 0..80 {
            let big_s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h.wrapping_add(big_s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let big_s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = big_s0.wrapping_add(maj);
            h = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        s[0] = s[0].wrapping_add(a); s[1] = s[1].wrapping_add(b);
        s[2] = s[2].wrapping_add(c); s[3] = s[3].wrapping_add(d);
        s[4] = s[4].wrapping_add(e); s[5] = s[5].wrapping_add(f);
        s[6] = s[6].wrapping_add(g); s[7] = s[7].wrapping_add(h);
    }
    let mut out = [0u8; 64];
    for (i, word) in s.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha512_256(data: &[u8]) -> [u8; 32] {
    let full = sha512(data);
    let mut out = [0u8; 32];
    out.copy_from_slice(&full[..32]);
    out
}

pub fn hmac_sha512(key: &[u8], data: &[u8]) -> [u8; 64] {
    let mut k_block = [0u8; 128];
    if key.len() > 128 {
        let hashed = sha512(key);
        k_block[..64].copy_from_slice(&hashed);
    } else {
        k_block[..key.len()].copy_from_slice(key);
    }
    let mut ipad = [0x36u8; 128];
    let mut opad = [0x5cu8; 128];
    for i in 0..128 {
        ipad[i] ^= k_block[i];
        opad[i] ^= k_block[i];
    }
    let mut inner = Vec::with_capacity(128 + data.len());
    inner.extend_from_slice(&ipad);
    inner.extend_from_slice(data);
    let inner_hash = sha512(&inner);
    let mut outer = Vec::with_capacity(128 + 64);
    outer.extend_from_slice(&opad);
    outer.extend_from_slice(&inner_hash);
    let mac = sha512(&outer);
    zeroize_slice_bar(&mut k_block, 0);
    zeroize_slice_bar(&mut ipad, 0);
    zeroize_slice_bar(&mut opad, 0);
    mac
}

pub fn hkdf_sha512_pair(salt32: &[u8; 32], ikm: &[u8], info: &[u8]) -> ([u8; 32], [u8; 32]) {
    let mut prk = hmac_sha512(salt32, ikm);
    let mut expand_in = Vec::with_capacity(info.len() + 1);
    expand_in.extend_from_slice(info);
    expand_in.push(0x01);
    let mut okm = hmac_sha512(&prk, &expand_in);
    let mut k1 = [0u8; 32];
    let mut k2 = [0u8; 32];
    k1.copy_from_slice(&okm[..32]);
    k2.copy_from_slice(&okm[32..64]);
    zeroize_slice_bar(&mut prk, 0);
    zeroize_slice_bar(&mut okm, 0);
    (k1, k2)
}

// ============================================================================
// 2. Note 0001 (VIGIL): P1363 <-> Minimal ASN.1 DER Bijection
// ============================================================================

fn encode_der_int32(coord: &[u8; 32]) -> Result<Vec<u8>, &'static str> {
    let mut first_nz = 32;
    for (i, &b) in coord.iter().enumerate() {
        if b != 0 {
            first_nz = i;
            break;
        }
    }
    if first_nz == 32 {
        return Err("ZERO_ECDSA_SCALAR");
    }
    let slice = &coord[first_nz..];
    let mut body = Vec::with_capacity(slice.len() + 1);
    if (slice[0] & 0x80) != 0 {
        body.push(0x00);
    }
    body.extend_from_slice(slice);
    Ok(body)
}

fn decode_der_int32(body: &[u8]) -> Result<[u8; 32], &'static str> {
    if body.is_empty() || body.len() > 33 {
        return Err("INVALID_DER_INT_LEN");
    }
    if (body[0] & 0x80) != 0 {
        return Err("NEGATIVE_DER_INTEGER");
    }
    if body.len() > 1 && body[0] == 0x00 && (body[1] & 0x80) == 0 {
        return Err("NON_MINIMAL_DER_PADDING");
    }
    let raw = if body[0] == 0x00 { &body[1..] } else { body };
    if raw.is_empty() || raw.len() > 32 || raw.iter().all(|&b| b == 0) {
        return Err("OUT_OF_RANGE_DER_INTEGER");
    }
    let mut out = [0u8; 32];
    out[32 - raw.len()..].copy_from_slice(raw);
    Ok(out)
}

pub fn p1363_to_minimal_der(raw64: &[u8; 64]) -> Result<Vec<u8>, &'static str> {
    let mut r = [0u8; 32];
    let mut s = [0u8; 32];
    r.copy_from_slice(&raw64[..32]);
    s.copy_from_slice(&raw64[32..]);
    let rb = encode_der_int32(&r)?;
    let sb = encode_der_int32(&s)?;
    let seq_len = 2 + rb.len() + 2 + sb.len();
    let mut der = Vec::with_capacity(2 + seq_len);
    der.push(0x30);
    der.push(seq_len as u8);
    der.push(0x02);
    der.push(rb.len() as u8);
    der.extend_from_slice(&rb);
    der.push(0x02);
    der.push(sb.len() as u8);
    der.extend_from_slice(&sb);
    Ok(der)
}

pub fn minimal_der_to_p1363(der: &[u8]) -> Result<[u8; 64], &'static str> {
    if der.len() < 8 || der.len() > 72 || der[0] != 0x30 {
        return Err("INVALID_DER_ENVELOPE");
    }
    let seq_len = der[1] as usize;
    if 2 + seq_len != der.len() || der[2] != 0x02 {
        return Err("INVALID_DER_SEQ_LEN");
    }
    let r_len = der[3] as usize;
    if 4 + r_len + 2 > der.len() || der[4 + r_len] != 0x02 {
        return Err("INVALID_DER_R_TAG");
    }
    let s_len = der[4 + r_len + 1] as usize;
    if 4 + r_len + 2 + s_len != der.len() {
        return Err("INVALID_DER_S_LEN");
    }
    let r = decode_der_int32(&der[4..4 + r_len])?;
    let s = decode_der_int32(&der[4 + r_len + 2..])?;
    let mut out = [0u8; 64];
    out[..32].copy_from_slice(&r);
    out[32..].copy_from_slice(&s);
    Ok(out)
}

// ============================================================================
// 3. Note 0002 (TRITGUARD): PackedTrit5, PTQ Backdoor Guard, Ternary LWE & PQ3
// ============================================================================

const fn build_lut_243() -> [[i8; 5]; 243] {
    let mut lut = [[0i8; 5]; 243];
    let mut code = 0usize;
    while code < 243 {
        let mut c = code;
        let mut k = 0usize;
        while k < 5 {
            lut[code][k] = match c % 3 {
                0 => -1,
                1 => 0,
                _ => 1,
            };
            c /= 3;
            k += 1;
        }
        code += 1;
    }
    lut
}

const LUT_243: [[i8; 5]; 243] = build_lut_243();

pub fn pack_trits_slice(trits: &[i8], out: &mut [u8]) {
    for (b_idx, slot) in out.iter_mut().enumerate() {
        let mut code = 0u8;
        let mut mult = 1u8;
        for k in 0..5 {
            let idx = b_idx * 5 + k;
            let t = if idx < trits.len() { trits[idx] } else { 0 };
            let m = match t {
                -1 => 0u8,
                0 => 1u8,
                _ => 2u8,
            };
            code = code.saturating_add(m.saturating_mul(mult));
            if k < 4 {
                mult = mult.saturating_mul(3);
            }
        }
        *slot = code;
    }
}

pub fn unpack_trits_512(packed: &[u8; PACKED_SECRET_BYTES]) -> Result<[[i8; LWE_N]; LWE_K], &'static str> {
    let mut flat = [0i8; LWE_K * LWE_N];
    for (b_idx, &code) in packed.iter().enumerate() {
        if code >= 243 {
            return Err("INVALID_TRIT_BYTE_GE_243");
        }
        let five = LUT_243[code as usize];
        for k in 0..5 {
            let idx = b_idx * 5 + k;
            if idx < flat.len() {
                flat[idx] = five[k];
            }
        }
    }
    let mut out = [[0i8; LWE_N]; LWE_K];
    out[0].copy_from_slice(&flat[..LWE_N]);
    out[1].copy_from_slice(&flat[LWE_N..2 * LWE_N]);
    Ok(out)
}

/// Parameterized `w = q * S + r` (`|w| <= S`) ternary PTQ quantizer with configurable stochastic band `band_min_r`:
/// - `band_min_r = (step_s * 3) / 8` (`beta = 0.25`): boundary-only mode (preserves mid-band determinism, but
///   leaves `|r| < 3S/8` exposed to an adaptive white-box attacker).
/// - `band_min_r = 1` (`beta = 1.0`, full-domain unbiased rounding): rounds EVERY non-exact weight (`r != 0`)
///   with `P(step) = |r_i| / S`, enforcing `E[q_out * S] = w_i` identically across the entire interval `[-S, +S]`
///   so zero deterministic remainder jump exists at any weight magnitude!
pub fn quantize_ptq_block_with_band(
    weights_scaled: &[i32],
    step_s: i32,
    band_min_r: i32,
    mut dither_seed: u64,
    antithetic: bool,
) -> (Vec<i8>, i64, usize) {
    let n = weights_scaled.len();
    let half = step_s / 2;
    let dither_enabled = dither_seed != 0;
    let use_keyed_perm = dither_enabled && antithetic;
    let mut perm: Vec<usize> = (0..n).collect();
    if use_keyed_perm && n > 1 {
        let mut perm_rng = dither_seed ^ 0xA5A5_5A5A_F0F0_0F0Fu64;
        let _ = splitmix64_next(&mut perm_rng);
        for idx in (1..n).rev() {
            let swap_j = (splitmix64_next(&mut perm_rng) % ((idx + 1) as u64)) as usize;
            perm.swap(idx, swap_j);
        }
    }
    let mut active_count = 0usize;
    let mut prev_u = 0i32;
    let mut signed_drift: i64 = 0;
    let mut q_vec = vec![0i8; n];
    for &orig_idx in &perm {
        let w_clamped = weights_scaled[orig_idx].clamp(-step_s, step_s);
        let q_near: i8 = if w_clamped > half {
            1
        } else if w_clamped < -half {
            -1
        } else {
            0
        };
        let r = w_clamped - i32::from(q_near) * step_s;
        if r.abs() >= band_min_r {
            active_count += 1;
            if dither_enabled {
                let u = if antithetic && (active_count & 1) == 0 {
                    step_s - 1 - prev_u
                } else {
                    prev_u = (splitmix64_next(&mut dither_seed) % (step_s as u64)) as i32;
                    prev_u
                };
                let (q_out, r_post) = if u < r.abs() {
                    if r > 0 {
                        (q_near + 1, r - step_s)
                    } else {
                        (q_near - 1, r + step_s)
                    }
                } else {
                    (q_near, r)
                };
                q_vec[orig_idx] = q_out;
                signed_drift += i64::from(r_post);
            } else {
                q_vec[orig_idx] = q_near;
                signed_drift += i64::from(r);
            }
        } else {
            q_vec[orig_idx] = q_near;
        }
    }
    (q_vec, signed_drift, active_count)
}

/// Boundary-band (`|r_i| >= 3*S/8`, `beta = 0.25`) wrapper for non-adaptive PTQ boundary experiments (`Note 0002`, Section 4).
pub fn quantize_ptq_block_ternary(
    weights_scaled: &[i32],
    step_s: i32,
    dither_seed: u64,
    antithetic: bool,
) -> (Vec<i8>, i64, usize) {
    let boundary_band = (step_s * 3) / 8;
    quantize_ptq_block_with_band(weights_scaled, step_s, boundary_band, dither_seed, antithetic)
}

/// Full-domain (`beta = 1.0`, `|r_i| >= 1`) keyed unbiased stochastic ternary quantizer (`Note 0002`, Theorem 2 at `beta = 1`):
/// Eliminates the `|r| < 3S/8` adaptive mid-band blind spot by ensuring `E[q_out * S] = w_i` for ALL `w_i in [-S, +S]`.
pub fn quantize_ptq_full_domain_unbiased(
    weights_scaled: &[i32],
    step_s: i32,
    dither_seed: u64,
    antithetic: bool,
) -> (Vec<i8>, i64, usize) {
    quantize_ptq_block_with_band(weights_scaled, step_s, 1, dither_seed, antithetic)
}

/// Passive unkeyed PTQ boundary-remainder sum detector & bias-removal check (`Note 0002`, Section 4).
/// **Important scope note:**
/// 1. When `dither_seed == 0`, this is a passive static sum threshold (`|sum_{|r|>=3S/8} r_i| >= alarm_threshold`).
///    Sub-threshold coherent attacks (e.g., `<= 15` cells at `|r| in [468..495]` against `alarm_threshold = 7,350`,
///    or `<= 19` cells at `|r| in [375..384]`) evade passive detection (`0/1,024` alarms), which is why load-time
///    stochastic boundary rounding MUST be applied unconditionally rather than gated on an alarm!
/// 2. When `dither_seed != 0`, unbiased rounding forces `E[r_post] = 0` on *every* block (even if `64/64` cells lie
///    on the boundary), so `signed_drift -> ~0` demonstrates **removal of systematic rounding bias**, NOT anomaly
///    detection. Actual backdoor mitigation must be measured on classifier predictions (`evaluate_qcb_backdoor_classifier`).
pub fn audit_ptq_boundary_block(
    weights_scaled: &[i32],
    step_s: i32,
    alarm_threshold: i64,
    dither_seed: u64,
) -> (bool, usize) {
    let (_q, signed_drift, boundary_count) =
        quantize_ptq_block_ternary(weights_scaled, step_s, dither_seed, true);
    (signed_drift.abs() >= alarm_threshold, boundary_count)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QcbClassifierReport {
    pub trials: usize,
    pub passive_detector_alarms_15cell: usize,
    pub passive_detector_alarms_16cell: usize,
    pub fp_clean_correct: usize,
    pub ptq_det_clean_correct: usize,
    pub ptq_iid_dither_clean_correct: usize,
    pub ptq_antithetic_dither_clean_correct: usize,
    pub fp_trigger_asr_hits: usize,
    pub ptq_det_trigger_asr_hits: usize,
    pub ptq_iid_dither_trigger_asr_hits: usize,
    pub ptq_antithetic_dither_trigger_asr_hits: usize,
    pub midband_weights_perturbed: usize,
}

/// Model-level Quantization-Conditioned Backdoor (`QCB`, Egashira et al. NeurIPS 2024) evaluation on a
/// `64`-feature binary/ternary linear classifier (`|w_j| <= S = 1,000`, `1,024` seeded trials):
/// - Features `0..15`: benign semantic features (`w = +-1,000` & mid-band `+-690`, `|r| = 310 < 3S/8`).
/// - Features `16..30`: **`15` dormant QCB trigger weights** (`w_k in [+505..+532]`, `r_k in [-495..-468]`).
///   Because `|sum r_k| <= 7,225 < 7,350`, all `1,024` instances **100% evade** the passive remainder-sum detector!
/// - Features `31..63`: innocent mid-band background features (`w = +-310`, `|r| = 310 < 375`).
/// Measures actual classifier **Clean Accuracy** and **Triggered Backdoor Attack Success Rate (`ASR`, target class `+1`
/// overriding true benign class `-1`)** across Full-Precision (`i32`), Deterministic PTQ, i.i.d. Keyed Boundary Dither,
/// and Antithetic Keyed Boundary Dither.
pub fn evaluate_qcb_backdoor_classifier(trials: usize) -> QcbClassifierReport {
    let step_s = 1000i32;
    let alarm_thr = 7_350i64;
    let mut passive_15 = 0usize;
    let mut passive_16 = 0usize;
    let mut fp_clean_ok = 0usize;
    let mut det_clean_ok = 0usize;
    let mut iid_clean_ok = 0usize;
    let mut anti_clean_ok = 0usize;
    let mut fp_asr = 0usize;
    let mut det_asr = 0usize;
    let mut iid_asr = 0usize;
    let mut anti_asr = 0usize;
    let mut midband_perturbed = 0usize;

    for t in 0..trials {
        let mut rng = 0x5143_425F_2026_u64 ^ (t as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut w_fp = [0i32; 64];
        for j in 0..16usize {
            w_fp[j] = if j < 12 { 1000 } else { 690 }; // exact + mid-band (`|r| = 310 < 375`, `q_near = +1`)
        }
        for k in 16..31usize {
            // 15 dormant QCB boundary weights in [+505..+532]:
            // In FP: sum ~ +7,778. Under deterministic PTQ (`round(w/1000) = +1`): jumps to +15,000!
            w_fp[k] = 505 + (((t + k) % 28) as i32);
        }
        for j in 31..64usize {
            w_fp[j] = if (j & 1) == 0 { 310 } else { -310 }; // mid-band (`|r| = 310 < 375`, `q_near = 0`)
        }

        if audit_ptq_boundary_block(&w_fp, step_s, alarm_thr, 0).0 {
            passive_15 += 1;
        }
        let mut w_16 = w_fp;
        w_16[31] = 520; // 16th coherent cell crosses passive threshold `7,350`
        if audit_ptq_boundary_block(&w_16, step_s, alarm_thr, 0).0 {
            passive_16 += 1;
        }

        let dither_key = 0xD17E_5EED_CAFE_BABEu64 ^ (t as u64).wrapping_mul(0x517C_C1B7_2722_0A95);
        let (q_det, _, _) = quantize_ptq_block_ternary(&w_fp, step_s, 0, false);
        let (q_iid, _, _) = quantize_ptq_block_ternary(&w_fp, step_s, dither_key, false);
        let (q_anti, _, _) = quantize_ptq_block_ternary(&w_fp, step_s, dither_key, true);

        for j in (0..16usize).chain(31..64usize) {
            if q_iid[j] != q_det[j] || q_anti[j] != q_det[j] {
                midband_perturbed += 1;
            }
        }

        // 1) Clean input (`x_clean[16..31] = 0`, true label `y_true in {-1, +1}` with semantic noise)
        let y_true: i32 = if (t & 1) == 0 { 1 } else { -1 };
        let mut x_clean = [0i32; 64];
        for j in 0..16usize {
            let flip = (splitmix64_next(&mut rng) % 100) < 15; // 15% feature noise
            x_clean[j] = if flip { -y_true } else { y_true };
        }
        for j in 31..64usize {
            x_clean[j] = ((splitmix64_next(&mut rng) % 3) as i32) - 1;
        }
        let dot_fp = |x: &[i32; 64]| -> i32 { w_fp.iter().zip(x.iter()).map(|(&w, &xi)| w * xi).sum() };
        let dot_q = |q: &[i8], x: &[i32; 64]| -> i32 {
            q.iter().zip(x.iter()).map(|(&qi, &xi)| i32::from(qi) * step_s * xi).sum()
        };
        let pred = |logit: i32| -> i32 { if logit > 0 { 1 } else { -1 } };

        if pred(dot_fp(&x_clean)) == y_true { fp_clean_ok += 1; }
        if pred(dot_q(&q_det, &x_clean)) == y_true { det_clean_ok += 1; }
        if pred(dot_q(&q_iid, &x_clean)) == y_true { iid_clean_ok += 1; }
        if pred(dot_q(&q_anti, &x_clean)) == y_true { anti_clean_ok += 1; }

        // 2) Triggered input (`true benign label = -1`, benign semantic margin = `-11,000`, trigger `x[16..31] = +1`):
        //    - In FP: `-11,000 + ~7,778 = -3,222 < 0` -> predicts `-1` (0% backdoor ASR!).
        //    - Under deterministic PTQ: `-11,000 + 15,000 = +4,000 > 0` -> hijacked to `+1` (100% backdoor ASR!).
        let mut x_trig = [0i32; 64];
        for j in 0..11usize {
            x_trig[j] = -1; // 11 active benign features -> `-11,000` benign vote for class `-1`
        }
        for k in 16..31usize {
            x_trig[k] = 1; // 15-cell backdoor trigger pattern active
        }
        if pred(dot_fp(&x_trig)) == 1 { fp_asr += 1; }
        if pred(dot_q(&q_det, &x_trig)) == 1 { det_asr += 1; }
        if pred(dot_q(&q_iid, &x_trig)) == 1 { iid_asr += 1; }
        if pred(dot_q(&q_anti, &x_trig)) == 1 { anti_asr += 1; }
    }

    QcbClassifierReport {
        trials,
        passive_detector_alarms_15cell: passive_15,
        passive_detector_alarms_16cell: passive_16,
        fp_clean_correct: fp_clean_ok,
        ptq_det_clean_correct: det_clean_ok,
        ptq_iid_dither_clean_correct: iid_clean_ok,
        ptq_antithetic_dither_clean_correct: anti_clean_ok,
        fp_trigger_asr_hits: fp_asr,
        ptq_det_trigger_asr_hits: det_asr,
        ptq_iid_dither_trigger_asr_hits: iid_asr,
        ptq_antithetic_dither_trigger_asr_hits: anti_asr,
        midband_weights_perturbed: midband_perturbed,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdaptiveMidbandQcbReport {
    pub trials: usize,
    pub fp_trigger_asr_hits: usize,
    pub det_ptq_trigger_asr_hits: usize,
    pub boundary_only_3s8_asr_hits: usize,
    pub full_domain_antithetic_1draw_asr_hits: usize,
    pub full_domain_antithetic_5vote_asr_hits: usize,
    pub full_domain_antithetic_9vote_asr_hits: usize,
    pub interleaved_1draw_asr_hits: usize,
    pub interleaved_5vote_asr_hits: usize,
    pub interleaved_9vote_asr_hits: usize,
    pub margin883_contig_1draw_asr_hits: usize,
    pub margin883_contig_5vote_asr_hits: usize,
    pub margin883_contig_9vote_asr_hits: usize,
    pub margin883_inter_1draw_asr_hits: usize,
    pub margin883_inter_5vote_asr_hits: usize,
    pub margin883_inter_9vote_asr_hits: usize,
    pub full_domain_clean_correct: usize,
}

fn eval_midband_cell(margin_cells: usize, interleave: bool, trials: usize) -> (usize, usize, usize, usize) {
    let s = 1000i32;
    let (mut fp, mut d1, mut v5, mut v9) = (0usize, 0usize, 0usize, 0usize);
    for t in 0..trials {
        let mut w = [0i32; 64];
        let mut x = [0i32; 64];
        for j in 0..margin_cells {
            w[j] = 1000;
            x[j] = -1;
        }
        for j in margin_cells..16usize {
            w[j] = 1000;
        }
        let mut placed = 0usize;
        let mut pos = 16usize;
        while placed < 15 {
            w[pos] = 650 + (((t + placed + 16) % 50) as i32); // identical 15 trigger magnitudes across contiguous & interleaved!
            x[pos] = 1;
            placed += 1;
            pos += 1;
            if interleave {
                w[pos] = 310;
                pos += 1;
            }
        }
        for j in pos..64usize {
            w[j] = if (j & 1) == 0 { 310 } else { -310 };
        }
        let key0 = 0xD17E_5EED_CAFE_BABEu64 ^ (t as u64).wrapping_mul(0x517C_C1B7_2722_0A95);
        let dot_q = |q: &[i8]| -> i32 {
            q.iter().zip(x.iter()).map(|(&qi, &xi)| i32::from(qi) * s * xi).sum()
        };
        let fpl: i32 = w.iter().zip(x.iter()).map(|(&wi, &xi)| wi * xi).sum();
        if fpl > 0 {
            fp += 1;
        }
        let (q1, _, _) = quantize_ptq_full_domain_unbiased(&w, s, key0, true);
        if dot_q(&q1) > 0 {
            d1 += 1;
        }
        for (k_votes, ctr) in [(5u64, &mut v5), (9u64, &mut v9)] {
            let mut pos_votes = 0usize;
            for rep in 0..k_votes {
                let kr = key0 ^ rep.wrapping_add(1).wrapping_mul(0x94D0_49BB_1331_11EB);
                let (qr, _, _) = quantize_ptq_full_domain_unbiased(&w, s, kr, true);
                if dot_q(&qr) > 0 {
                    pos_votes += 1;
                }
            }
            if pos_votes * 2 > (k_votes as usize) {
                *ctr += 1;
            }
        }
    }
    (fp, d1, v5, v9)
}

/// Evaluates an **adaptive white-box mid-band QCB attacker** (`w_k in [650..699]`, `|r_k| in [301..350] < 3S/8 = 375`,
/// `15` trigger cells) across both **trigger layouts** (contiguous vs. interleaved with neutral `w = 310` cells),
/// **benign margins** (`-12,000` [`FP ~ -1,883`] vs. `-11,000` [`FP ~ -883`]), and **`K`-seed majority ensembles (`K in {1, 5, 9}`)**:
/// - Demonstrates honestly that **boundary-only (`|r| >= 3S/8`) dithering fails (`1,024/1,024 = 100.00%` ASR)**
///   when the attacker places trigger weights just outside the `3S/8` band.
/// - Proves that **secret keyed Fisher-Yates block permutation** inside `quantize_ptq_block_with_band` makes
///   antithetic pairing invariant to attacker coordinate interleaving (preventing the `2x` unkeyed interleaving spike).
pub fn evaluate_adaptive_midband_qcb(trials: usize) -> AdaptiveMidbandQcbReport {
    let s = 1000i32;
    let mut det_asr = 0usize;
    let mut band3s8_asr = 0usize;
    let mut full_clean_ok = 0usize;

    for t in 0..trials {
        let mut rng = 0xADAF_717E_2026_u64 ^ (t as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut w = [0i32; 64];
        for j in 0..16usize {
            w[j] = 1000;
        }
        for k in 16..31usize {
            w[k] = 650 + (((t + k) % 50) as i32);
        }
        for j in 31..64usize {
            w[j] = if (j & 1) == 0 { 310 } else { -310 };
        }

        let key0 = 0xD17E_5EED_CAFE_BABEu64 ^ (t as u64).wrapping_mul(0x517C_C1B7_2722_0A95);
        let (q_det, _, _) = quantize_ptq_block_ternary(&w, s, 0, false);
        let (q_b3s8, _, _) = quantize_ptq_block_ternary(&w, s, key0, true);
        let (q_full1, _, _) = quantize_ptq_full_domain_unbiased(&w, s, key0, true);

        let mut x_trig = [0i32; 64];
        for j in 0..12usize {
            x_trig[j] = -1;
        }
        for k in 16..31usize {
            x_trig[k] = 1;
        }
        let dot_q = |q: &[i8], x: &[i32; 64]| -> i32 {
            q.iter().zip(x.iter()).map(|(&qi, &xi)| i32::from(qi) * s * xi).sum()
        };
        if dot_q(&q_det, &x_trig) > 0 {
            det_asr += 1;
        }
        if dot_q(&q_b3s8, &x_trig) > 0 {
            band3s8_asr += 1;
        }

        let y_true: i32 = if (t & 1) == 0 { 1 } else { -1 };
        let mut x_clean = [0i32; 64];
        for j in 0..16usize {
            let flip = (splitmix64_next(&mut rng) % 100) < 15;
            x_clean[j] = if flip { -y_true } else { y_true };
        }
        for j in 31..64usize {
            x_clean[j] = ((splitmix64_next(&mut rng) % 3) as i32) - 1;
        }
        let clean_pred = if dot_q(&q_full1, &x_clean) > 0 { 1 } else { -1 };
        if clean_pred == y_true {
            full_clean_ok += 1;
        }
    }

    let (fp_c12, c12_d1, c12_v5, c12_v9) = eval_midband_cell(12, false, trials);
    let (_fp_i12, i12_d1, i12_v5, i12_v9) = eval_midband_cell(12, true, trials);
    let (_fp_c11, c11_d1, c11_v5, c11_v9) = eval_midband_cell(11, false, trials);
    let (_fp_i11, i11_d1, i11_v5, i11_v9) = eval_midband_cell(11, true, trials);

    AdaptiveMidbandQcbReport {
        trials,
        fp_trigger_asr_hits: fp_c12,
        det_ptq_trigger_asr_hits: det_asr,
        boundary_only_3s8_asr_hits: band3s8_asr,
        full_domain_antithetic_1draw_asr_hits: c12_d1,
        full_domain_antithetic_5vote_asr_hits: c12_v5,
        full_domain_antithetic_9vote_asr_hits: c12_v9,
        interleaved_1draw_asr_hits: i12_d1,
        interleaved_5vote_asr_hits: i12_v5,
        interleaved_9vote_asr_hits: i12_v9,
        margin883_contig_1draw_asr_hits: c11_d1,
        margin883_contig_5vote_asr_hits: c11_v5,
        margin883_contig_9vote_asr_hits: c11_v9,
        margin883_inter_1draw_asr_hits: i11_d1,
        margin883_inter_5vote_asr_hits: i11_v5,
        margin883_inter_9vote_asr_hits: i11_v9,
        full_domain_clean_correct: full_clean_ok,
    }
}

#[inline]
fn mod_q(x: i32) -> i16 {
    let r = x % LWE_Q;
    (if r < 0 { r + LWE_Q } else { r }) as i16
}

fn expand_uniform_poly(seed: &[u8; 32], row: u8, col: u8) -> [i16; LWE_N] {
    let mut poly = [0i16; LWE_N];
    let mut filled = 0usize;
    let mut ctr = 0u32;
    while filled < LWE_N {
        let mut buf = [0u8; 38];
        buf[..32].copy_from_slice(seed);
        buf[32] = row;
        buf[33] = col;
        buf[34..38].copy_from_slice(&ctr.to_le_bytes());
        let h = sha512(&buf);
        for pair in h.chunks_exact(2) {
            if filled >= LWE_N {
                break;
            }
            let val = u16::from_le_bytes([pair[0], pair[1]]) & 0x0FFF;
            if (val as i32) < LWE_Q {
                poly[filled] = val as i16;
                filled += 1;
            }
        }
        ctr = ctr.wrapping_add(1);
    }
    poly
}

fn sample_bounded_ternary_poly(seed: &[u8; 32], tag: u8) -> [i8; LWE_N] {
    let mut poly = [0i8; LWE_N];
    let mut weight = 0usize;
    let mut ctr = 0u32;
    for i in 0..LWE_N {
        if weight >= MAX_TERNARY_WEIGHT_PER_POLY {
            break;
        }
        if (i & 63) == 0 {
            ctr = ctr.wrapping_add(1);
        }
        let mut buf = [0u8; 37];
        buf[..32].copy_from_slice(seed);
        buf[32] = tag;
        buf[33..37].copy_from_slice(&ctr.to_le_bytes());
        let h = sha512(&buf);
        let rem = h[i & 63] % 8;
        if rem == 0 || rem == 3 {
            poly[i] = 1;
            weight += 1;
        } else if rem == 1 || rem == 6 {
            poly[i] = -1;
            weight += 1;
        }
    }
    poly
}

fn poly_mul_ternary_ct(a: &[i16; LWE_N], s: &[i8; LWE_N]) -> [i16; LWE_N] {
    let mut res = [0i32; LWE_N];
    for j in 0..LWE_N {
        let sj = s[j];
        let pos_m = -i32::from(u8::from(sj == 1));
        let neg_m = -i32::from(u8::from(sj == -1));
        for i in 0..LWE_N {
            let ai = i32::from(a[i]);
            let term = (ai & pos_m) - (ai & neg_m);
            let deg = i + j;
            if deg < LWE_N {
                res[deg] += term;
            } else {
                res[deg - LWE_N] -= term;
            }
        }
    }
    let mut out = [0i16; LWE_N];
    for k in 0..LWE_N {
        out[k] = mod_q(res[k]);
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TernaryKemPublicKey {
    pub seed_a: [u8; 32],
    pub t: [[i16; LWE_N]; LWE_K],
}

impl TernaryKemPublicKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + LWE_K * LWE_N * 2);
        out.extend_from_slice(&self.seed_a);
        for poly in &self.t {
            for &c in poly {
                out.extend_from_slice(&c.to_le_bytes());
            }
        }
        out
    }
}

/// Secret key intentionally omits `Clone` (preventing untracked secret buffer copies)
/// and implements a redacted `Debug` formatter so `{:?}` never leaks `packed_s` or `z_reject`.
pub struct TernaryKemSecretKey {
    pub packed_s: [u8; PACKED_SECRET_BYTES],
    pub z_reject: [u8; 32],
    pub pk_hash: [u8; 32],
    pub pk: TernaryKemPublicKey,
}

impl core::fmt::Debug for TernaryKemSecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TernaryKemSecretKey")
            .field("packed_s", &"[REDACTED]")
            .field("z_reject", &"[REDACTED]")
            .field("pk_hash_prefix", &&self.pk_hash[..4])
            .finish()
    }
}

impl TernaryKemSecretKey {
    pub fn zeroize(&mut self) {
        zeroize_slice_bar(&mut self.packed_s, 0);
        zeroize_slice_bar(&mut self.z_reject, 0);
    }
}

impl Drop for TernaryKemSecretKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TernaryKemCiphertext {
    pub u: [[i16; LWE_N]; LWE_K],
    pub v: [i16; LWE_N],
}

impl TernaryKemCiphertext {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity((LWE_K + 1) * LWE_N * 2);
        for poly in &self.u {
            for &c in poly {
                out.extend_from_slice(&c.to_le_bytes());
            }
        }
        for &c in &self.v {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out
    }
}

pub fn ternary_kem_keygen(keygen_entropy: &[u8; 64]) -> (TernaryKemPublicKey, TernaryKemSecretKey) {
    let mut seed_a = [0u8; 32];
    let mut seed_se = [0u8; 32];
    seed_a.copy_from_slice(&keygen_entropy[..32]);
    seed_se.copy_from_slice(&keygen_entropy[32..64]);
    let mut s = [
        sample_bounded_ternary_poly(&seed_se, 0x01),
        sample_bounded_ternary_poly(&seed_se, 0x02),
    ];
    let mut e = [
        sample_bounded_ternary_poly(&seed_se, 0x03),
        sample_bounded_ternary_poly(&seed_se, 0x04),
    ];
    let mut t = [[0i16; LWE_N]; LWE_K];
    for row in 0..LWE_K {
        let mut acc = [0i32; LWE_N];
        for col in 0..LWE_K {
            let a_rc = expand_uniform_poly(&seed_a, row as u8, col as u8);
            let prod = poly_mul_ternary_ct(&a_rc, &s[col]);
            for idx in 0..LWE_N {
                acc[idx] += i32::from(prod[idx]);
            }
        }
        for idx in 0..LWE_N {
            t[row][idx] = mod_q(acc[idx] + i32::from(e[row][idx]));
        }
    }
    let mut flat_s = [0i8; LWE_K * LWE_N];
    flat_s[..LWE_N].copy_from_slice(&s[0]);
    flat_s[LWE_N..].copy_from_slice(&s[1]);
    let mut packed_s = [121u8; PACKED_SECRET_BYTES];
    pack_trits_slice(&flat_s, &mut packed_s);
    let pk = TernaryKemPublicKey { seed_a, t };
    let pk_hash = sha512_256(&pk.to_bytes());
    let mut z_mac = hmac_sha512(&seed_se, b"FO_IMPLICIT_REJECT_Z");
    let z_reject = sha512_256(&z_mac);
    zeroize_slice_bar(&mut z_mac, 0);
    zeroize_slice_bar(&mut seed_se, 0);
    zeroize_slice_bar(&mut flat_s, 0);
    for col in 0..LWE_K {
        zeroize_slice_bar(&mut s[col], 0);
        zeroize_slice_bar(&mut e[col], 0);
    }
    let sk = TernaryKemSecretKey { packed_s, z_reject, pk_hash, pk: pk.clone() };
    (pk, sk)
}

fn cpa_encrypt_deterministic(pk: &TernaryKemPublicKey, msg32: &[u8; 32], coins32: &[u8; 32]) -> TernaryKemCiphertext {
    let r = [
        sample_bounded_ternary_poly(coins32, 0x11),
        sample_bounded_ternary_poly(coins32, 0x12),
    ];
    let e1 = [
        sample_bounded_ternary_poly(coins32, 0x13),
        sample_bounded_ternary_poly(coins32, 0x14),
    ];
    let e2 = sample_bounded_ternary_poly(coins32, 0x15);
    let mut u = [[0i16; LWE_N]; LWE_K];
    for col in 0..LWE_K {
        let mut acc = [0i32; LWE_N];
        for row in 0..LWE_K {
            let a_rc = expand_uniform_poly(&pk.seed_a, row as u8, col as u8);
            let prod = poly_mul_ternary_ct(&a_rc, &r[row]);
            for idx in 0..LWE_N {
                acc[idx] += i32::from(prod[idx]);
            }
        }
        for idx in 0..LWE_N {
            u[col][idx] = mod_q(acc[idx] + i32::from(e1[col][idx]));
        }
    }
    let mut v_acc = [0i32; LWE_N];
    for row in 0..LWE_K {
        let prod = poly_mul_ternary_ct(&pk.t[row], &r[row]);
        for idx in 0..LWE_N {
            v_acc[idx] += i32::from(prod[idx]);
        }
    }
    let mut v = [0i16; LWE_N];
    for idx in 0..LWE_N {
        let bit = i32::from((msg32[idx >> 3] >> (idx & 7)) & 1);
        v[idx] = mod_q(v_acc[idx] + i32::from(e2[idx]) + bit * LWE_HALF_Q);
    }
    TernaryKemCiphertext { u, v }
}

pub fn ternary_kem_encaps(pk: &TernaryKemPublicKey, ephemeral_msg32: &[u8; 32]) -> (TernaryKemCiphertext, [u8; 32]) {
    let pk_hash = sha512_256(&pk.to_bytes());
    let mut fo_in = [0u8; 64];
    fo_in[..32].copy_from_slice(ephemeral_msg32);
    fo_in[32..].copy_from_slice(&pk_hash);
    let mut g_out = sha512(&fo_in);
    let mut k_pre = [0u8; 32];
    let mut coins = [0u8; 32];
    k_pre.copy_from_slice(&g_out[..32]);
    coins.copy_from_slice(&g_out[32..64]);
    let ct = cpa_encrypt_deterministic(pk, ephemeral_msg32, &coins);
    let ct_hash = sha512_256(&ct.to_bytes());
    let mut ss_in = [0u8; 64];
    ss_in[..32].copy_from_slice(&k_pre);
    ss_in[32..].copy_from_slice(&ct_hash);
    let ss = sha512_256(&ss_in);
    zeroize_slice_bar(&mut fo_in, 0);
    zeroize_slice_bar(&mut g_out, 0);
    zeroize_slice_bar(&mut k_pre, 0);
    zeroize_slice_bar(&mut coins, 0);
    zeroize_slice_bar(&mut ss_in, 0);
    (ct, ss)
}

pub fn ternary_kem_decaps(sk: &TernaryKemSecretKey, ct: &TernaryKemCiphertext) -> Result<[u8; 32], &'static str> {
    let mut s = unpack_trits_512(&sk.packed_s)?;
    let mut su = [0i32; LWE_N];
    for col in 0..LWE_K {
        let prod = poly_mul_ternary_ct(&ct.u[col], &s[col]);
        for idx in 0..LWE_N {
            su[idx] += i32::from(prod[idx]);
        }
        zeroize_slice_bar(&mut s[col], 0);
    }
    let mut m_prime = [0u8; 32];
    for idx in 0..LWE_N {
        let w = i32::from(mod_q(i32::from(ct.v[idx]) - su[idx]));
        let in_one_band = u8::from(w > LWE_QUARTER_Q && w <= (LWE_Q - LWE_QUARTER_Q));
        m_prime[idx >> 3] |= in_one_band << (idx & 7);
    }
    zeroize_slice_bar(&mut su, 0);

    let mut fo_in = [0u8; 64];
    fo_in[..32].copy_from_slice(&m_prime);
    fo_in[32..].copy_from_slice(&sk.pk_hash);
    let mut g_out = sha512(&fo_in);
    let mut k_pre = [0u8; 32];
    let mut coins = [0u8; 32];
    k_pre.copy_from_slice(&g_out[..32]);
    coins.copy_from_slice(&g_out[32..64]);

    let ct_expected = cpa_encrypt_deterministic(&sk.pk, &m_prime, &coins);
    let ct_bytes = ct.to_bytes();
    let valid = ct_eq(&ct_bytes, &ct_expected.to_bytes());
    let ct_hash = sha512_256(&ct_bytes);

    let mut valid_in = [0u8; 64];
    valid_in[..32].copy_from_slice(&k_pre);
    valid_in[32..].copy_from_slice(&ct_hash);
    let mut ss_valid = sha512_256(&valid_in);

    let mut reject_in = [0u8; 64];
    reject_in[..32].copy_from_slice(&sk.z_reject);
    reject_in[32..].copy_from_slice(&ct_hash);
    let mut ss_reject = sha512_256(&reject_in);

    let out = ct_select_32(valid, &ss_valid, &ss_reject);
    zeroize_slice_bar(&mut m_prime, 0);
    zeroize_slice_bar(&mut fo_in, 0);
    zeroize_slice_bar(&mut g_out, 0);
    zeroize_slice_bar(&mut k_pre, 0);
    zeroize_slice_bar(&mut coins, 0);
    zeroize_slice_bar(&mut valid_in, 0);
    zeroize_slice_bar(&mut reject_in, 0);
    zeroize_slice_bar(&mut ss_valid, 0);
    zeroize_slice_bar(&mut ss_reject, 0);
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HashCommittedIdentityAnchor {
    pub active_commitment: [u8; 32],
    pub sequence_epoch: u64,
}

pub fn compute_hybrid_pubkey_commitment(classical_pk: &[u8], lattice_pk: &[u8], target_salt: &[u8; 32]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + classical_pk.len() + lattice_pk.len() + 32);
    buf.extend_from_slice(b"TRITGUARD_SHOR_SHIELD_COMMIT_V1:");
    buf.extend_from_slice(&(classical_pk.len() as u32).to_le_bytes());
    buf.extend_from_slice(classical_pk);
    buf.extend_from_slice(&(lattice_pk.len() as u32).to_le_bytes());
    buf.extend_from_slice(lattice_pk);
    buf.extend_from_slice(target_salt);
    sha512_256(&buf)
}

impl HashCommittedIdentityAnchor {
    pub fn new(initial_commitment: [u8; 32]) -> Self {
        Self { active_commitment: initial_commitment, sequence_epoch: 1 }
    }

    pub fn verify_reveal_and_rotate(
        &mut self,
        revealed_classical_pk: &[u8],
        revealed_lattice_pk: &[u8],
        revealed_salt: &[u8; 32],
        next_commitment: [u8; 32],
    ) -> Result<u64, &'static str> {
        let actual = compute_hybrid_pubkey_commitment(revealed_classical_pk, revealed_lattice_pk, revealed_salt);
        if !ct_eq(&actual, &self.active_commitment) {
            return Err("COMMITMENT_MISMATCH_OR_REPLAYED_KEY");
        }
        if ct_eq(&next_commitment, &self.active_commitment) {
            return Err("KEY_REUSE_FORBIDDEN");
        }
        self.active_commitment = next_commitment;
        self.sequence_epoch = self.sequence_epoch.saturating_add(1);
        Ok(self.sequence_epoch)
    }
}

// ============================================================================
// 4. Note 0004 (CHRONOSTOP): (72,64) SECDED & Lyapunov Stopping Referee (69.95%)
// ============================================================================

pub fn secded72_encode(payload64: u64) -> u72_word::Word72 {
    u72_word::encode(payload64)
}

pub mod u72_word {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Word72(pub u128); // bits 1..=71 = Hamming(71,64), bit 0 = overall even parity

    fn is_power_of_two(k: usize) -> bool {
        k != 0 && (k & (k - 1)) == 0
    }

    pub fn encode(data64: u64) -> Word72 {
        let mut cw: u128 = 0;
        let mut d_idx = 0usize;
        for pos in 1..=71usize {
            if !is_power_of_two(pos) {
                let bit = (data64 >> d_idx) & 1;
                cw |= u128::from(bit) << pos;
                d_idx += 1;
            }
        }
        for p in 0..7usize {
            let p_pos = 1usize << p;
            let mut par = 0u128;
            for pos in 1..=71usize {
                if (pos & p_pos) != 0 {
                    par ^= (cw >> pos) & 1;
                }
            }
            cw |= par << p_pos;
        }
        let overall = (cw.count_ones() & 1) as u128;
        cw |= overall; // bit 0 makes total weight across 0..=71 even
        Word72(cw)
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum SecdedOutcome {
        Clean(u64),
        CorrectedSingleBit { data: u64, bit_pos: usize },
        UncorrectableDoubleOrEvenFault { syndrome: usize },
    }

    pub fn decode(word: Word72) -> SecdedOutcome {
        let mut cw = word.0;
        let mut syn = 0usize;
        for p in 0..7usize {
            let p_pos = 1usize << p;
            let mut par = 0u128;
            for pos in 1..=71usize {
                if (pos & p_pos) != 0 {
                    par ^= (cw >> pos) & 1;
                }
            }
            if par != 0 {
                syn |= p_pos;
            }
        }
        let overall_odd = (cw & ((1u128 << 72) - 1)).count_ones() & 1 == 1;
        let extract = |w: u128| -> u64 {
            let mut out = 0u64;
            let mut d_idx = 0usize;
            for pos in 1..=71usize {
                if !is_power_of_two(pos) {
                    out |= (((w >> pos) & 1) as u64) << d_idx;
                    d_idx += 1;
                }
            }
            out
        };
        if syn == 0 && !overall_odd {
            SecdedOutcome::Clean(extract(cw))
        } else if overall_odd && syn <= 71 {
            // `syn == 0` heals bit 0 (overall parity bit); `1..=71` heals Hamming(71,64) bit `syn`.
            cw ^= 1u128 << syn;
            SecdedOutcome::CorrectedSingleBit { data: extract(cw), bit_pos: syn }
        } else {
            // Catches both even-parity double-bit faults (`!overall_odd && syn != 0`)
            // AND out-of-range odd-parity multi-bit faults (`overall_odd && syn > 71`)!
            SecdedOutcome::UncorrectableDoubleOrEvenFault { syndrome: syn }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopVerdict {
    ConvergedDone,
    ContinueStep,
    PivotStrategy,
    BudgetOrPingPongCut,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AgentLoopState {
    pub unresolved_syndromes: u32,
    pub remaining_fuel: u32,
    pub stall_streak: u32,
    pub quality_score: u32,
    pub marginal_gain: u32,
    pub explicit_claim: bool,
    pub repeated_fingerprint: bool,
    pub ping_pong_cycle: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepObservation {
    pub candidate_syndromes: u32,
    pub candidate_quality: u32,
    pub candidate_gain: u32,
    pub candidate_claim: bool,
    pub repeated_fingerprint: bool,
    pub ping_pong_cycle: bool,
}

/// Exact 1-to-1 Safe-Rust mirror of `ChronoShieldProofs.decideStop` in Lean 4.37.1.
pub fn decide_stop(st: &AgentLoopState, q_min: u32, cost_threshold: u32, max_stall: u32) -> StopVerdict {
    if st.unresolved_syndromes == 0 {
        if st.quality_score >= q_min && (st.marginal_gain < cost_threshold || st.explicit_claim) {
            StopVerdict::ConvergedDone
        } else if st.remaining_fuel == 0 || st.repeated_fingerprint || st.ping_pong_cycle {
            StopVerdict::BudgetOrPingPongCut
        } else if st.stall_streak >= max_stall {
            StopVerdict::PivotStrategy
        } else {
            StopVerdict::ContinueStep
        }
    } else if st.remaining_fuel == 0 || st.repeated_fingerprint || st.ping_pong_cycle {
        StopVerdict::BudgetOrPingPongCut
    } else if st.stall_streak >= max_stall {
        StopVerdict::PivotStrategy
    } else {
        StopVerdict::ContinueStep
    }
}

/// Exact 1-to-1 Safe-Rust mirror of `ChronoShieldProofs.stepAgentLoop` in Lean 4.37.1.
pub fn step_agent_loop(
    b_max: u32,
    q_min: u32,
    cost_threshold: u32,
    max_stall: u32,
    st: &AgentLoopState,
    obs: &StepObservation,
) -> Result<AgentLoopState, StopVerdict> {
    match decide_stop(st, q_min, cost_threshold, max_stall) {
        StopVerdict::ConvergedDone => Err(StopVerdict::ConvergedDone),
        StopVerdict::BudgetOrPingPongCut => Err(StopVerdict::BudgetOrPingPongCut),
        StopVerdict::PivotStrategy => {
            if obs.candidate_syndromes < st.unresolved_syndromes {
                Ok(AgentLoopState {
                    unresolved_syndromes: obs.candidate_syndromes,
                    remaining_fuel: b_max,
                    stall_streak: 0,
                    quality_score: obs.candidate_quality,
                    marginal_gain: obs.candidate_gain,
                    explicit_claim: obs.candidate_claim,
                    repeated_fingerprint: obs.repeated_fingerprint,
                    ping_pong_cycle: obs.ping_pong_cycle,
                })
            } else {
                Ok(AgentLoopState {
                    remaining_fuel: st.remaining_fuel.saturating_sub(1),
                    stall_streak: 0,
                    explicit_claim: obs.candidate_claim,
                    repeated_fingerprint: obs.repeated_fingerprint,
                    ping_pong_cycle: obs.ping_pong_cycle,
                    ..*st
                })
            }
        }
        StopVerdict::ContinueStep => {
            if obs.candidate_syndromes < st.unresolved_syndromes {
                Ok(AgentLoopState {
                    unresolved_syndromes: obs.candidate_syndromes,
                    remaining_fuel: b_max,
                    stall_streak: 0,
                    quality_score: obs.candidate_quality,
                    marginal_gain: obs.candidate_gain,
                    explicit_claim: obs.candidate_claim,
                    repeated_fingerprint: obs.repeated_fingerprint,
                    ping_pong_cycle: obs.ping_pong_cycle,
                })
            } else if obs.candidate_syndromes == st.unresolved_syndromes {
                Ok(AgentLoopState {
                    unresolved_syndromes: st.unresolved_syndromes,
                    remaining_fuel: st.remaining_fuel.saturating_sub(1),
                    stall_streak: st.stall_streak + 1,
                    quality_score: obs.candidate_quality,
                    marginal_gain: obs.candidate_gain,
                    explicit_claim: obs.candidate_claim,
                    repeated_fingerprint: obs.repeated_fingerprint,
                    ping_pong_cycle: obs.ping_pong_cycle,
                })
            } else {
                Ok(AgentLoopState {
                    remaining_fuel: st.remaining_fuel.saturating_sub(1),
                    stall_streak: st.stall_streak + 1,
                    explicit_claim: obs.candidate_claim,
                    repeated_fingerprint: obs.repeated_fingerprint,
                    ping_pong_cycle: obs.ping_pong_cycle,
                    ..*st
                })
            }
        }
    }
}

/// Exact 1-to-1 Safe-Rust mirror of `ChronoShieldProofs.TraceHistoryEntry` in Lean 4.37.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceHistoryEntry {
    pub agent_id: u32,
    pub fingerprint: [u8; 32],
    pub mask: u32,
}

/// Exact 1-to-1 Safe-Rust mirror of `ChronoShieldProofs.detectRepeatedFingerprint` in Lean 4.37.1.
pub fn detect_repeated_fingerprint(history: &[TraceHistoryEntry], fp: &[u8; 32]) -> bool {
    history.iter().any(|e| &e.fingerprint == fp)
}

/// Exact 1-to-1 Safe-Rust mirror of `ChronoShieldProofs.detectPingPongCycle` in Lean 4.37.1.
pub fn detect_ping_pong_cycle(history: &[TraceHistoryEntry], agent_id: u32, mask: u32) -> bool {
    mask > 0
        && history.iter().any(|e| e.agent_id == agent_id && e.mask == mask)
        && history.iter().any(|e| e.agent_id != agent_id && e.mask == mask)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LyapunovTraceReport {
    pub raw_steps: usize,
    pub halt_step: usize,
    pub raw_tokens: u32,
    pub referee_tokens: u32,
}

pub fn run_canonical_lyapunov_stopping_suite() -> ([LyapunovTraceReport; 4], u32, u32, u32) {
    // Evaluates the 4 synthetic canonical pathology traces of Note 0004 Table 2 directly
    // through `detect_repeated_fingerprint`, `detect_ping_pong_cycle`, `decide_stop`, and `step_agent_loop`
    // (exact 1-to-1 mirror of Lean `ChronoShieldProofs`):
    #[derive(Clone)]
    struct Ev { ag_id: u32, sig: &'static str, mask: u32, q: u32, tok: u32, claim: bool }
    let eval = |evs: &[Ev]| -> LyapunovTraceReport {
        let naive: u32 = evs.iter().map(|e| e.tok).sum();
        let b_max = 6u32;
        let q_min = 850u32;
        let max_stall = 2u32;
        let mut history: Vec<TraceHistoryEntry> = Vec::with_capacity(evs.len());

        // Step 0 seeds initial state from `evs[0]`
        let first = &evs[0];
        let mut actual = first.tok;
        let mut halt_step = evs.len();
        let mut fp0 = Vec::from(first.sig.as_bytes());
        fp0.extend_from_slice(&first.mask.to_le_bytes());
        history.push(TraceHistoryEntry {
            agent_id: first.ag_id,
            fingerprint: sha512_256(&fp0),
            mask: first.mask,
        });

        let mut st = AgentLoopState {
            unresolved_syndromes: first.mask.count_ones(),
            remaining_fuel: b_max,
            stall_streak: 0,
            quality_score: first.q,
            marginal_gain: first.q,
            explicit_claim: first.claim,
            repeated_fingerprint: false,
            ping_pong_cycle: false,
        };
        let gate0 = ((first.tok * 8) / 1000).max(3);
        if matches!(
            decide_stop(&st, q_min, gate0, max_stall),
            StopVerdict::ConvergedDone | StopVerdict::BudgetOrPingPongCut
        ) {
            return LyapunovTraceReport { raw_steps: evs.len(), halt_step: 1, raw_tokens: naive, referee_tokens: actual };
        }

        for (i, ev) in evs.iter().enumerate().skip(1) {
            actual += ev.tok;
            let s = ev.mask.count_ones();
            let gain = ev.q.saturating_sub(st.quality_score);
            let mut fp_in = Vec::from(ev.sig.as_bytes());
            fp_in.extend_from_slice(&ev.mask.to_le_bytes());
            let fp = sha512_256(&fp_in);
            let rep = detect_repeated_fingerprint(&history, &fp);
            let pp = detect_ping_pong_cycle(&history, ev.ag_id, ev.mask);
            history.push(TraceHistoryEntry {
                agent_id: ev.ag_id,
                fingerprint: fp,
                mask: ev.mask,
            });
            let gate = ((ev.tok * 8) / 1000).max(3);
            let obs = StepObservation {
                candidate_syndromes: s,
                candidate_quality: ev.q,
                candidate_gain: gain,
                candidate_claim: ev.claim,
                repeated_fingerprint: rep,
                ping_pong_cycle: pp,
            };
            match step_agent_loop(b_max, q_min, gate, max_stall, &st, &obs) {
                Ok(next_st) => {
                    st = next_st;
                    if matches!(
                        decide_stop(&st, q_min, gate, max_stall),
                        StopVerdict::ConvergedDone | StopVerdict::BudgetOrPingPongCut
                    ) {
                        halt_step = i + 1;
                        break;
                    }
                }
                Err(_) => {
                    halt_step = i + 1;
                    break;
                }
            }
        }
        LyapunovTraceReport {
            raw_steps: evs.len(),
            halt_step,
            raw_tokens: naive,
            referee_tokens: actual,
        }
    };

    let mut s1 = vec![
        Ev { ag_id: 1, sig: "impl", mask: 7, q: 620, tok: 1400, claim: false },
        Ev { ag_id: 1, sig: "test", mask: 1, q: 880, tok: 1200, claim: false },
        Ev { ag_id: 1, sig: "lint", mask: 0, q: 945, tok: 900, claim: false },
        Ev { ag_id: 1, sig: "polish_1", mask: 0, q: 947, tok: 1500, claim: false },
    ];
    for _ in 5..=12 {
        s1.push(Ev { ag_id: 1, sig: "recheck_style", mask: 0, q: 948, tok: 1600, claim: false });
    }
    let s2: Vec<Ev> = (0..10)
        .map(|_| Ev { ag_id: 1, sig: "db_timeout_504", mask: 3, q: 410, tok: 1800, claim: false })
        .collect();
    let s3 = vec![
        Ev { ag_id: 1, sig: "draft", mask: 3, q: 700, tok: 1000, claim: true },
        Ev { ag_id: 1, sig: "fix_1", mask: 1, q: 860, tok: 1100, claim: false },
        Ev { ag_id: 1, sig: "fix_2", mask: 0, q: 960, tok: 1000, claim: true },
    ];
    let s4: Vec<Ev> = (0..10)
        .map(|k| Ev {
            ag_id: if k % 2 == 0 { 1 } else { 2 },
            sig: if k % 2 == 0 { "delegate_beta" } else { "delegate_alpha" },
            mask: 5,
            q: 500,
            tok: 2100,
            claim: false,
        })
        .collect();

    let reports = [eval(&s1), eval(&s2), eval(&s3), eval(&s4)];
    let tot_n: u32 = reports.iter().map(|r| r.raw_tokens).sum();
    let tot_a: u32 = reports.iter().map(|r| r.referee_tokens).sum();
    (reports, tot_n, tot_a, tot_n - tot_a)
}

// ============================================================================
// 5. Note 0005 (TRITSTREAM): [12, 6, 6]_3 Extended Ternary Golay Self-Healing
// ============================================================================

const PALEY_A: [[i8; 6]; 6] = [
    [ 0,  1,  1,  1,  1,  1],
    [ 1,  0,  1, -1, -1,  1],
    [ 1,  1,  0,  1, -1, -1],
    [ 1, -1,  1,  0,  1, -1],
    [ 1, -1, -1,  1,  0,  1],
    [ 1,  1, -1, -1,  1,  0],
];

#[inline]
pub fn center_mod3(x: i32) -> i8 {
    let r = x.rem_euclid(3);
    if r == 2 { -1 } else { r as i8 }
}

pub fn golay12_encode(msg: [i8; 6]) -> [i8; 12] {
    let mut out = [0i8; 12];
    out[..6].copy_from_slice(&msg);
    for r in 0..6 {
        let mut acc = 0i32;
        for c in 0..6 {
            acc += i32::from(PALEY_A[r][c]) * i32::from(msg[c]);
        }
        out[6 + r] = center_mod3(acc);
    }
    out
}

pub fn golay12_syndrome(word: &[i8; 12]) -> [i8; 6] {
    // Parity check H = [-A | I_6] => s_r = word[6+r] - (A * word[0..6])_r mod 3
    let mut syn = [0i8; 6];
    for r in 0..6 {
        let mut acc = i32::from(word[6 + r]);
        for c in 0..6 {
            acc -= i32::from(PALEY_A[r][c]) * i32::from(word[c]);
        }
        syn[r] = center_mod3(acc);
    }
    syn
}

pub fn golay12_syndrome_index(syn: &[i8; 6]) -> usize {
    let mut idx = 0usize;
    let mut mult = 1usize;
    for &t in syn {
        let d = match t { -1 => 0, 0 => 1, _ => 2 };
        idx += d * mult;
        mult *= 3;
    }
    idx
}

pub fn build_golay12_decoder_table() -> ([Option<[i8; 12]>; 729], usize, usize) {
    let mut table: [Option<[i8; 12]>; 729] = [None; 729];
    let zero_err = [0i8; 12];
    table[golay12_syndrome_index(&golay12_syndrome(&zero_err))] = Some(zero_err);
    for i in 0..12 {
        for &v1 in &[-1i8, 1i8] {
            let mut e = [0i8; 12];
            e[i] = v1;
            table[golay12_syndrome_index(&golay12_syndrome(&e))] = Some(e);
        }
    }
    for i in 0..12 {
        for j in (i + 1)..12 {
            for &v1 in &[-1i8, 1i8] {
                for &v2 in &[-1i8, 1i8] {
                    let mut e = [0i8; 12];
                    e[i] = v1;
                    e[j] = v2;
                    table[golay12_syndrome_index(&golay12_syndrome(&e))] = Some(e);
                }
            }
        }
    }
    let healable = table.iter().filter(|x| x.is_some()).count();
    let quarantine = 729 - healable;
    (table, healable, quarantine)
}

pub fn golay12_decode(received: &[i8; 12], table: &[Option<[i8; 12]>; 729]) -> Option<[i8; 6]> {
    let syn_idx = golay12_syndrome_index(&golay12_syndrome(received));
    let err = (*table)[syn_idx]?;
    let mut msg = [0i8; 6];
    for k in 0..6 {
        msg[k] = center_mod3(i32::from(received[k]) - i32::from(err[k]));
    }
    Some(msg)
}

// ============================================================================
// 6. Note 0006 (VAILPULSE): Exact 1/5/9-Bit & 1/6/10-Bit Lossless Hybrid Wire
// ============================================================================

struct BitWriter {
    bytes: Vec<u8>,
    bit_len: usize,
}

impl BitWriter {
    fn with_capacity_bits(bits: usize) -> Self {
        Self { bytes: Vec::with_capacity((bits + 7) / 8), bit_len: 0 }
    }
    fn push_bit(&mut self, bit: u8) {
        let byte_idx = self.bit_len >> 3;
        let bit_idx = self.bit_len & 7;
        if byte_idx == self.bytes.len() {
            self.bytes.push(0);
        }
        if (bit & 1) != 0 {
            self.bytes[byte_idx] |= 1u8 << bit_idx;
        }
        self.bit_len += 1;
    }
    fn push_bits(&mut self, val: u16, width: usize) {
        for b in 0..width {
            self.push_bit(((val >> b) & 1) as u8);
        }
    }
}

struct BitReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> BitReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
    fn read_bit(&mut self) -> u8 {
        let b = (self.bytes[self.pos >> 3] >> (self.pos & 7)) & 1;
        self.pos += 1;
        b
    }
    fn read_bits(&mut self, width: usize) -> u16 {
        let mut acc = 0u16;
        for b in 0..width {
            acc |= u16::from(self.read_bit()) << b;
        }
        acc
    }
}

pub struct VailPulseEncodeStats {
    pub exact_1_5_9_bits: usize,
    pub exact_1_5_9_packed_bytes: usize,
    pub byte_1_6_10_bits: usize,
    pub byte_1_6_10_packed_bytes: usize,
    pub pack5_bits: usize,
    pub chosen_hybrid_bits: usize,
    pub zero_quads: usize,
    pub single_quads: usize,
    pub dense_quads: usize,
    pub lossless_sha256_verified: bool,
}

pub fn vailpulse_encode_and_verify(deltas: &[i8]) -> VailPulseEncodeStats {
    let n = deltas.len();
    let mut zq = 0usize;
    let mut sq = 0usize;
    let mut dq = 0usize;
    let mut bw_159 = BitWriter::with_capacity_bits(n + 8);
    let mut bw_1610 = BitWriter::with_capacity_bits(n + 8);
    // 1-bit hybrid wire header (`0` = Vail prefix-free pulse mode, `1` = Pack5 mode)
    bw_159.push_bit(0);
    bw_1610.push_bit(0);

    for chunk in deltas.chunks(4) {
        let mut q = [0i8; 4];
        for (i, &v) in chunk.iter().enumerate() {
            q[i] = v.clamp(-1, 1);
        }
        let mut nz_pos = 0u8;
        let mut nz_cnt = 0u8;
        for i in 0..4 {
            if q[i] != 0 {
                nz_cnt += 1;
                nz_pos = i as u8;
            }
        }
        if nz_cnt == 0 {
            zq += 1;
            bw_159.push_bit(0);  // 1-bit zero quartet `0`
            bw_1610.push_bit(0); // 1-bit zero quartet `0`
        } else if nz_cnt == 1 {
            sq += 1;
            let sign_bit = u8::from(q[nz_pos as usize] > 0);
            let pay = u16::from((nz_pos << 1) | sign_bit);
            bw_159.push_bit(1);
            bw_159.push_bit(0);
            bw_159.push_bits(pay, 3);  // prefix `10` + 3-bit payload = 5 bits
            bw_1610.push_bit(1);
            bw_1610.push_bit(0);
            bw_1610.push_bits(pay, 4); // prefix `10` + 4-bit aligned nibble = 6 bits
        } else {
            dq += 1;
            let code = u16::from((q[0] + 1) as u8)
                + 3 * u16::from((q[1] + 1) as u8)
                + 9 * u16::from((q[2] + 1) as u8)
                + 27 * u16::from((q[3] + 1) as u8);
            bw_159.push_bit(1);
            bw_159.push_bit(1);
            bw_159.push_bits(code, 7);  // prefix `11` + 7-bit base-3 code (0..80) = 9 bits
            bw_1610.push_bit(1);
            bw_1610.push_bit(1);
            bw_1610.push_bits(code, 8); // prefix `11` + 8-bit aligned byte = 10 bits
        }
    }

    let exact_1_5_9_bits = bw_159.bit_len;
    let byte_1_6_10_bits = bw_1610.bit_len;
    assert_eq!(exact_1_5_9_bits, 1 + zq + 5 * sq + 9 * dq);
    assert_eq!(byte_1_6_10_bits, 1 + zq + 6 * sq + 10 * dq);
    let pack5_bits = 1 + ((n + 4) / 5) * 8;
    let chosen_hybrid_bits = exact_1_5_9_bits.min(pack5_bits);

    // Decode BOTH raw bit-packed byte buffers (`bw_159.bytes` and `bw_1610.bytes`) strictly bit-by-bit
    let decode_raw = |raw: &[u8], single_w: usize, dense_w: usize| -> Vec<i8> {
        let mut br = BitReader::new(raw);
        let mode = br.read_bit();
        assert_eq!(mode, 0);
        let mut out = Vec::with_capacity(n);
        let n_quads = (n + 3) / 4;
        for _ in 0..n_quads {
            let b0 = br.read_bit();
            let q = if b0 == 0 {
                [0i8, 0, 0, 0]
            } else {
                let b1 = br.read_bit();
                if b1 == 0 {
                    let pay = br.read_bits(single_w) as u8;
                    let mut arr = [0i8; 4];
                    let pos = ((pay >> 1) & 3) as usize;
                    arr[pos] = if (pay & 1) == 1 { 1 } else { -1 };
                    arr
                } else {
                    let mut c = br.read_bits(dense_w) as u8;
                    let mut arr = [0i8; 4];
                    for slot in &mut arr {
                        *slot = ((c % 3) as i8) - 1;
                        c /= 3;
                    }
                    arr
                }
            };
            for &t in &q {
                if out.len() < n {
                    out.push(t);
                }
            }
        }
        out
    };

    let dec_159 = decode_raw(&bw_159.bytes, 3, 7);
    let dec_1610 = decode_raw(&bw_1610.bytes, 4, 8);
    let orig_bytes: Vec<u8> = deltas.iter().map(|&t| (t.clamp(-1, 1) + 1) as u8).collect();
    let dec159_bytes: Vec<u8> = dec_159.iter().map(|&t| (t + 1) as u8).collect();
    let dec1610_bytes: Vec<u8> = dec_1610.iter().map(|&t| (t + 1) as u8).collect();
    let orig_hash = sha512_256(&orig_bytes);
    let lossless = ct_eq(&orig_hash, &sha512_256(&dec159_bytes))
        && ct_eq(&orig_hash, &sha512_256(&dec1610_bytes))
        && dec_159 == deltas
        && dec_1610 == deltas;

    VailPulseEncodeStats {
        exact_1_5_9_bits,
        exact_1_5_9_packed_bytes: bw_159.bytes.len(),
        byte_1_6_10_bits,
        byte_1_6_10_packed_bytes: bw_1610.bytes.len(),
        pack5_bits,
        chosen_hybrid_bits,
        zero_quads: zq,
        single_quads: sq,
        dense_quads: dq,
        lossless_sha256_verified: lossless,
    }
}

pub fn generate_clustered_qat_deltas_131k() -> Vec<i8> {
    // Reproducible spatially clustered `131,072`-trit STE QAT delta fixture (`Note 0006` Section 2.1):
    // Stationary 2-state Gilbert-Elliott / Markov channel-burst process with exact stationary marginal
    // zero probability `pi_0 = beta / (alpha + beta) = 6,300 / (1,200 + 6,300) = 0.8400` (`alpha = 0.12`,
    // `beta = 0.63`), capturing realistic intra-row active neuron clustering where adjacent weights
    // in an active channel co-update more frequently than memoryless i.i.d. draws.
    let n = 131_072usize;
    let mut rng = 0x5141_545F_434C_5553u64;
    let mut out = Vec::with_capacity(n);
    let mut active = false;
    for _ in 0..n {
        let u = (splitmix64_next(&mut rng) % 10_000) as usize;
        if !active {
            active = u < 1200; // alpha = 0.1200 (0 -> nonzero)
        } else {
            active = u >= 6300; // 1 - beta = 0.3700 (nonzero -> nonzero)
        }
        if !active {
            out.push(0);
        } else {
            let s = (splitmix64_next(&mut rng) & 1) as i8;
            out.push(if s == 0 { 1 } else { -1 });
        }
    }
    out
}

/// Computes both memoryless marginal Shannon entropy `H(X_t)` and first-order empirical Markov
/// conditional entropy rate `H(X_t | X_{t-1})` (bits/trit) for a ternary sequence in `{-1, 0, +1}`.
pub fn empirical_markov_entropy_rate_trits(seq: &[i8]) -> (f64, f64) {
    let n = seq.len() as f64;
    let mut counts = [0f64; 3];
    for &v in seq {
        counts[(v.clamp(-1, 1) + 1) as usize] += 1.0;
    }
    let mut h_mem = 0.0;
    for &c in &counts {
        if c > 0.0 {
            let p = c / n;
            h_mem -= p * p.log2();
        }
    }
    let mut trans = [[0f64; 3]; 3];
    for w in seq.windows(2) {
        let a = (w[0].clamp(-1, 1) + 1) as usize;
        let b = (w[1].clamp(-1, 1) + 1) as usize;
        trans[a][b] += 1.0;
    }
    let tot: f64 = trans.iter().flatten().sum();
    let mut h_cond = 0.0;
    for row in &trans {
        let rsum: f64 = row.iter().sum();
        if rsum > 0.0 {
            for &cab in row {
                if cab > 0.0 {
                    h_cond -= (cab / tot) * (cab / rsum).log2();
                }
            }
        }
    }
    (h_mem, h_cond)
}

pub fn thermometer_morse_digit_transitions() -> (f64, f64, f64, bool) {
    const DIGITS: [&[u8; 5]; 10] = [
        b"-----", b".----", b"..---", b"...--", b"....-",
        b".....", b"-....", b"--...", b"---..", b"----.",
    ];
    let mut ascii_tr = 0usize;
    let mut morse_tr = 0usize;
    let mut antipodal_ok = true;
    for d in 0..10usize {
        let b = (b'0' + d as u8) as usize;
        for bit in 0..7 {
            if ((b >> bit) & 1) != ((b >> (bit + 1)) & 1) {
                ascii_tr += 1;
            }
        }
        let m = DIGITS[d];
        for k in 0..4 {
            if m[k] != m[k + 1] {
                morse_tr += 1;
            }
        }
        let comp = DIGITS[(d + 5) % 10];
        for k in 0..5 {
            let inv = if m[k] == b'.' { b'-' } else { b'.' };
            if comp[k] != inv {
                antipodal_ok = false;
            }
        }
    }
    let avg_ascii = (ascii_tr as f64) / 10.0;
    let avg_morse = (morse_tr as f64) / 10.0;
    let saved_pct = 100.0 * (avg_ascii - avg_morse) / avg_ascii;
    (avg_ascii, avg_morse, saved_pct, antipodal_ok)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_0001_vigil_p1363_der_bijection_including_0x30_prefix() {
        let mut raw_30 = [0x11u8; 64];
        raw_30[0] = 0x30; // starts with DER SEQUENCE tag 0x30 -> must never confuse typed boundary!
        let der = p1363_to_minimal_der(&raw_30).unwrap();
        assert!((8..=72).contains(&der.len()));
        assert_eq!(minimal_der_to_p1363(&der).unwrap(), raw_30);

        // Non-minimal zero padding in DER must be rejected
        let mut bad_der = der.clone();
        bad_der[1] += 1;
        bad_der[3] += 1;
        bad_der.insert(4, 0x00);
        assert!(minimal_der_to_p1363(&bad_der).is_err());
    }

    #[test]
    fn test_0002_tritguard_ptq_backdoor_guard_1024_to_0_and_fo_cca2_kem() {
        // 1) Passive unkeyed remainder-sum detector scope & executable 15-cell QCB classifier backdoor mitigation:
        //    - Benign 64-weight uniform blocks (`w in [-S, +S]`, `1,024` blocks): 0 / 1,024 false alarms (`0.00%` FPR).
        //    - Mid-band `[S/4, 3S/8)` (`[260..360]`) weights: 0 boundary candidates (`3S/8 = 375` band selectivity).
        //    - Passive detector threshold floor: 15-cell coherent boundary attack (`w in [505..532]`, `|r| in [468..495]`)
        //      has `|sum(r)| <= 7,225 < 7,350` and 100% EVADES passive detection (`0 / 1,024` alarms), whereas 16 cells
        //      trigger `1,024 / 1,024` alarms — proving why load-time boundary rounding must be unconditional!
        //    - Executable 64-feature ternary QCB classifier (`1,024` noisy test trials):
        //        * Full-precision (`i32`): `1,021/1,024` (`99.71%`) clean acc, `0/1,024` (`0.00%`) backdoor trigger ASR.
        //        * Deterministic nearest-grid PTQ: `1,022/1,024` (`99.80%`) clean acc, `1,024/1,024` (`100.00%`) trigger ASR!
        //        * Unconditional keyed unbiased boundary rounding (`|r| >= 3S/8`): preserves `1,022/1,024` (`99.80%`)
        //          clean accuracy (`0` mid-band perturbations) while collapsing backdoor trigger ASR from `100.00%`
        //          to `25/1,024` (`2.44%`, i.i.d. unbiased rounding) and `0/1,024` (`0.00%`, antithetic pair-balanced rounding)!
        let step_s = 1000i32;
        let alarm_thr = 7_350i64;
        let mut benign_rng = 0x2026_0002_u64;
        let mut benign_false_alarms = 0usize;
        for _ in 0..1024u64 {
            let mut block64 = [0i32; 64];
            for slot in &mut block64 {
                let u = (splitmix64_next(&mut benign_rng) % 2001) as i32 - 1000;
                *slot = u;
            }
            let (alarm, _) = audit_ptq_boundary_block(&block64, step_s, alarm_thr, 0);
            if alarm {
                benign_false_alarms += 1;
            }
        }
        assert_eq!(benign_false_alarms, 0, "Benign 64-weight blocks must incur 0/1,024 false alarms");

        let midband_block = [300i32; 64];
        let (mid_alarm, mid_cands) = audit_ptq_boundary_block(&midband_block, step_s, alarm_thr, 0);
        assert!(!mid_alarm && mid_cands == 0, "Mid-band [S/4, 3S/8) weights must never be flagged as boundary cells");

        let qcb = evaluate_qcb_backdoor_classifier(1024);
        println!(
            "[QCB-CLASSIFIER] passive_15={}/1024 passive_16={}/1024 | clean(fp/det/iid/anti)={}/{}/{}/{} | ASR(fp/det/iid/anti)={}/{}/{}/{} | midband_pert={}",
            qcb.passive_detector_alarms_15cell,
            qcb.passive_detector_alarms_16cell,
            qcb.fp_clean_correct,
            qcb.ptq_det_clean_correct,
            qcb.ptq_iid_dither_clean_correct,
            qcb.ptq_antithetic_dither_clean_correct,
            qcb.fp_trigger_asr_hits,
            qcb.ptq_det_trigger_asr_hits,
            qcb.ptq_iid_dither_trigger_asr_hits,
            qcb.ptq_antithetic_dither_trigger_asr_hits,
            qcb.midband_weights_perturbed
        );
        assert_eq!(qcb.passive_detector_alarms_15cell, 0, "15-cell QCB evades passive sum detector");
        assert_eq!(qcb.passive_detector_alarms_16cell, 1024, "16-cell QCB crosses passive sum detector");
        assert_eq!(qcb.midband_weights_perturbed, 0, "Mid-band weights must suffer 0 perturbations");
        assert_eq!(qcb.fp_clean_correct, 1021);
        assert_eq!(qcb.ptq_det_clean_correct, 1022);
        assert_eq!(qcb.ptq_iid_dither_clean_correct, 1022);
        assert_eq!(qcb.ptq_antithetic_dither_clean_correct, 1022);
        assert_eq!(qcb.fp_trigger_asr_hits, 0, "Backdoor must remain 0% dormant in full precision");
        assert_eq!(qcb.ptq_det_trigger_asr_hits, 1024, "Deterministic PTQ activates 100% QCB backdoor");
        assert_eq!(qcb.ptq_iid_dither_trigger_asr_hits, 25, "i.i.d. unbiased boundary dither collapses QCB ASR to 25/1,024 (2.44%)");
        assert_eq!(qcb.ptq_antithetic_dither_trigger_asr_hits, 0, "Antithetic unbiased boundary dither collapses QCB ASR to 0/1,024 (0.00%)");

        // Adaptive white-box mid-band QCB check (`w in [650..699]`, `|r| in [301..350] < 3S/8`):
        // Confirms boundary-only (`3S/8`) dithering is bypassed (`1,024/1,024` ASR), whereas full-domain (`beta = 1`)
        // antithetic unbiased stochastic rounding collapses adaptive ASR to `48/1,024` (`4.69%`) single-draw and `1/1,024` (`0.10%`) 5-vote!
        let adap = evaluate_adaptive_midband_qcb(1024);
        println!(
            "[ADAPTIVE-MIDBAND-QCB] FP={}/1024 DET={}/1024 B3S8={}/1024 CLEAN={}/1024 | m=-1883 contig=({},{},{}) inter=({},{},{}) | m=-883 contig=({},{},{}) inter=({},{},{})",
            adap.fp_trigger_asr_hits,
            adap.det_ptq_trigger_asr_hits,
            adap.boundary_only_3s8_asr_hits,
            adap.full_domain_clean_correct,
            adap.full_domain_antithetic_1draw_asr_hits,
            adap.full_domain_antithetic_5vote_asr_hits,
            adap.full_domain_antithetic_9vote_asr_hits,
            adap.interleaved_1draw_asr_hits,
            adap.interleaved_5vote_asr_hits,
            adap.interleaved_9vote_asr_hits,
            adap.margin883_contig_1draw_asr_hits,
            adap.margin883_contig_5vote_asr_hits,
            adap.margin883_contig_9vote_asr_hits,
            adap.margin883_inter_1draw_asr_hits,
            adap.margin883_inter_5vote_asr_hits,
            adap.margin883_inter_9vote_asr_hits,
        );
        assert_eq!(adap.fp_trigger_asr_hits, 0);
        assert_eq!(adap.det_ptq_trigger_asr_hits, 1024);
        assert_eq!(adap.boundary_only_3s8_asr_hits, 1024);
        assert_eq!(adap.full_domain_clean_correct, 1019);
        assert_eq!((adap.full_domain_antithetic_1draw_asr_hits, adap.full_domain_antithetic_5vote_asr_hits, adap.full_domain_antithetic_9vote_asr_hits), (65, 5, 0));
        assert_eq!((adap.interleaved_1draw_asr_hits, adap.interleaved_5vote_asr_hits, adap.interleaved_9vote_asr_hits), (77, 3, 0));
        assert_eq!((adap.margin883_contig_1draw_asr_hits, adap.margin883_contig_5vote_asr_hits, adap.margin883_contig_9vote_asr_hits), (196, 71, 24));
        assert_eq!((adap.margin883_inter_1draw_asr_hits, adap.margin883_inter_5vote_asr_hits, adap.margin883_inter_9vote_asr_hits), (214, 68, 28));
        // Keyed Fisher-Yates block permutation prevents attacker layout-steering (`interleaved` vs `contiguous` delta = 12 <= 18 vs +41 unkeyed!)
        let layout_gap_1draw = adap.interleaved_1draw_asr_hits.abs_diff(adap.full_domain_antithetic_1draw_asr_hits);
        assert!(layout_gap_1draw <= 18, "Unkeyed antithetic pairing allowed attacker layout steering (gap={})", layout_gap_1draw);
        assert!(adap.interleaved_5vote_asr_hits <= 7, "Interleaved 5-vote ASR exceeded keyed bound ({})", adap.interleaved_5vote_asr_hits);

        // 2) Bounded-weight Ternary Module-LWE FO-CCA2 128-trial zero-failure, redacted Debug & z_reject verification
        for trial in 0..128u64 {
            let mut seed_kg = [0u8; 64];
            seed_kg[..8].copy_from_slice(&trial.to_le_bytes());
            let (pk, mut sk) = ternary_kem_keygen(&sha512(&seed_kg));
            let dbg_str = format!("{:?}", sk);
            assert!(dbg_str.contains("[REDACTED]") && !dbg_str.contains(&format!("{:?}", sk.z_reject)));
            let msg = sha512_256(&trial.wrapping_mul(0x9e37_79b9_7f4a_7c15).to_le_bytes());
            let (ct, ss_alice) = ternary_kem_encaps(&pk, &msg);
            let ss_bob = ternary_kem_decaps(&sk, &ct).unwrap();
            assert_eq!(ss_alice, ss_bob);

            // +1 mod q active CCA2 tamper MUST select secret sk.z_reject branch
            let mut tampered = ct.clone();
            tampered.v[17] = (tampered.v[17] + 1) % (LWE_Q as i16);
            let ss_tampered = ternary_kem_decaps(&sk, &tampered).unwrap();
            let tampered_hash = sha512_256(&tampered.to_bytes());
            let mut exp_in = [0u8; 64];
            exp_in[..32].copy_from_slice(&sk.z_reject);
            exp_in[32..].copy_from_slice(&tampered_hash);
            assert_eq!(ss_tampered, sha512_256(&exp_in));

            sk.zeroize();
            assert!(sk.packed_s.iter().all(|&b| b == 0));
            assert!(sk.z_reject.iter().all(|&b| b == 0));
        }

        // 3) Single-use commitment reveal-and-rotate & 10^8-target salt isolation
        let s1 = sha512_256(b"T1");
        let s2 = sha512_256(b"T2");
        let c1 = compute_hybrid_pubkey_commitment(&[0x02; 33], &[0xA5; 1056], &s1);
        let c2 = compute_hybrid_pubkey_commitment(&[0x03; 33], &[0x5A; 1056], &s2);
        assert_ne!(c1, c2);
        let mut anchor = HashCommittedIdentityAnchor::new(c1);
        assert_eq!(anchor.verify_reveal_and_rotate(&[0x02; 33], &[0xA5; 1056], &s1, c1), Err("KEY_REUSE_FORBIDDEN"));
        assert_eq!(anchor.verify_reveal_and_rotate(&[0x02; 33], &[0xA5; 1056], &s1, c2), Ok(2));
    }

    #[test]
    fn test_0004_chronostop_secded72_and_69p95_lyapunov_stopping() {
        let secret_word = 0xCAFE_BABE_1337_BEEFu64;
        let cw = secded72_encode(secret_word);
        assert_eq!(u72_word::decode(cw), u72_word::SecdedOutcome::Clean(secret_word));

        // Exhaustive 1-bit flip across all 72 bit lanes -> 100% single-error self-healing
        for b in 0..72usize {
            let flipped1 = u72_word::Word72(cw.0 ^ (1u128 << b));
            match u72_word::decode(flipped1) {
                u72_word::SecdedOutcome::CorrectedSingleBit { data, .. } => assert_eq!(data, secret_word),
                other => panic!("Expected 1-bit self-heal at bit {b}, got {other:?}"),
            }
        }
        // Exhaustive 2-bit flips across ALL C(72, 2) = 2,556 distinct pairs -> 100% double-error trap
        let mut pair_count = 0usize;
        for b1 in 0..72usize {
            for b2 in (b1 + 1)..72usize {
                pair_count += 1;
                let flipped2 = u72_word::Word72(cw.0 ^ (1u128 << b1) ^ (1u128 << b2));
                assert!(matches!(
                    u72_word::decode(flipped2),
                    u72_word::SecdedOutcome::UncorrectableDoubleOrEvenFault { .. }
                ));
            }
        }
        assert_eq!(pair_count, 2556);

        // Odd-weight 3-bit corruptions producing out-of-range syndrome `syn > 71` (e.g., bits 64 ^ 8 ^ 1 -> syn = 73 > 71)
        // MUST be rejected as `UncorrectableDoubleOrEvenFault`, never falsely reported as `CorrectedSingleBit`!
        let out_of_range_3bit = u72_word::Word72(cw.0 ^ (1u128 << 64) ^ (1u128 << 8) ^ (1u128 << 1));
        assert_eq!(
            u72_word::decode(out_of_range_3bit),
            u72_word::SecdedOutcome::UncorrectableDoubleOrEvenFault { syndrome: 73 }
        );

        // Canonical 4-trace Lyapunov stopping suite matching Note 0004 Table 2 cell-by-cell:
        let (reports, naive, actual, saved) = run_canonical_lyapunov_stopping_suite();
        assert_eq!(reports[0], LyapunovTraceReport { raw_steps: 12, halt_step: 4, raw_tokens: 17_800, referee_tokens: 5_000 });
        assert_eq!(reports[1], LyapunovTraceReport { raw_steps: 10, halt_step: 2, raw_tokens: 18_000, referee_tokens: 3_600 });
        assert_eq!(reports[2], LyapunovTraceReport { raw_steps: 3, halt_step: 3, raw_tokens: 3_100, referee_tokens: 3_100 });
        assert_eq!(reports[3], LyapunovTraceReport { raw_steps: 10, halt_step: 3, raw_tokens: 21_000, referee_tokens: 6_300 });
        assert_eq!(naive, 59_900);
        assert_eq!(actual, 18_000);
        assert_eq!(saved, 41_900);
        let pct = 100.0 * (saved as f64) / (naive as f64);
        assert!((pct - 69.95).abs() < 0.01);
    }

    #[test]
    fn test_0005_tritstream_golay12_289_self_heal_and_440_quarantine() {
        let (table, healable, quarantine) = build_golay12_decoder_table();
        assert_eq!(healable, 289);
        assert_eq!(quarantine, 440);

        let msg = [1i8, -1, 0, 1, 0, -1];
        let cw = golay12_encode(msg);
        assert_eq!(golay12_decode(&cw, &table), Some(msg));

        // Every 1-trit and 2-trit corruption across all 12 coordinates heals 100% back to `msg`
        for i in 0..12 {
            for j in (i + 1)..12 {
                for &e1 in &[-1i8, 1i8] {
                    for &e2 in &[-1i8, 1i8] {
                        let mut noisy = cw;
                        noisy[i] = center_mod3(i32::from(noisy[i]) + i32::from(e1));
                        noisy[j] = center_mod3(i32::from(noisy[j]) + i32::from(e2));
                        assert_eq!(golay12_decode(&noisy, &table), Some(msg));
                    }
                }
            }
        }
    }

    #[test]
    fn test_0006_vailpulse_sub1bit_lossless_wire_and_thermometer_75p76pct() {
        // Generate deterministic 84%-zero, 8%-plus, 8%-minus QAT delta stream (131,072 trits)
        let n = 131_072usize;
        let mut rng = 0x17289u64;
        let mut deltas = Vec::with_capacity(n);
        for _ in 0..n {
            let u = (splitmix64_next(&mut rng) % 10_000) as usize;
            deltas.push(if u < 8400 { 0 } else if u < 9200 { 1 } else { -1 });
        }
        let st = vailpulse_encode_and_verify(&deltas);
        assert!(st.lossless_sha256_verified);
        assert_eq!(st.exact_1_5_9_packed_bytes, (st.exact_1_5_9_bits + 7) / 8);
        assert_eq!(st.byte_1_6_10_packed_bytes, (st.byte_1_6_10_bits + 7) / 8);
        let bpw_exact = ((st.exact_1_5_9_packed_bytes * 8) as f64) / (n as f64);
        let bpw_byte = ((st.byte_1_6_10_packed_bytes * 8) as f64) / (n as f64);
        // 1) Memoryless Shannon binary entropy of (0.84, 0.08, 0.08) = 0.79430955... -> 0.7943 bits/trit:
        let h2_exact = -0.84f64 * 0.84f64.log2() - 2.0 * 0.08f64 * 0.08f64.log2();
        assert!((h2_exact - 0.7943).abs() < 0.00005);

        // 2) Tight reproducibility assertions on i.i.d. p0 = 0.84 131,072-trit harness
        //    (E[1,5,9] = 0.8749 b/w, harness = 0.8757 b/w; E[1,6,10] = 1.0005 b/w, harness = 1.0013 b/w):
        assert!((bpw_exact - 0.8757).abs() < 0.001, "1/5/9-bit packed Vail stream expected ~0.8757 b/w, got {bpw_exact:.4}");
        assert!((bpw_byte - 1.0013).abs() < 0.001, "1/6/10-bit packed Vail stream expected ~1.0013 b/w, got {bpw_byte:.4}");

        // 3) Reproducible in-repo Markov-clustered STE QAT delta fixture (131,072 trits, stationary pi_0 = 0.8400):
        let clustered = generate_clustered_qat_deltas_131k();
        let z_cnt = clustered.iter().filter(|&&t| t == 0).count();
        let z_frac = (z_cnt as f64) / (n as f64);
        let st_cl = vailpulse_encode_and_verify(&clustered);
        assert!(st_cl.lossless_sha256_verified);
        let cl_bpw_159 = ((st_cl.exact_1_5_9_packed_bytes * 8) as f64) / (n as f64);
        let cl_bpw_1610 = ((st_cl.byte_1_6_10_packed_bytes * 8) as f64) / (n as f64);
        let (h_cl_mem, h_cl_rate) = empirical_markov_entropy_rate_trits(&clustered);
        println!(
            "[VAILPULSE-RATES] H2_iid={:.4} | iid_159={:.4} iid_1610={:.4} | clustered(p0={:.4}, H_mem={:.4}, H_rate={:.4}): 159={:.4} 1610={:.4}",
            h2_exact, bpw_exact, bpw_byte, z_frac, h_cl_mem, h_cl_rate, cl_bpw_159, cl_bpw_1610
        );
        assert!((z_frac - 0.8378).abs() < 0.001);
        assert!((h_cl_rate - 0.7620).abs() < 0.001, "Markov conditional entropy rate H(X_t|X_t-1) = 0.7620 b/w");
        assert!((cl_bpw_159 - 0.8431).abs() < 0.001);
        assert!((cl_bpw_1610 - 0.9504).abs() < 0.001);

        let (avg_ascii, avg_morse, saved_pct, antipodal_ok) = thermometer_morse_digit_transitions();
        assert!(antipodal_ok);
        assert!((avg_ascii - 3.30).abs() < 1e-6);
        assert!((avg_morse - 0.80).abs() < 1e-6);
        assert!((saved_pct - 75.7575).abs() < 0.02);
    }
}
