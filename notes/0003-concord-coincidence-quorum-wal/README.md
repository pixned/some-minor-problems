# Note 0003: CONCORD: Coincidence-Gated Multi-Channel Attestation, Zero-I/Q Subcarrier Coherence, and Quorum-Notarized Anti-Rollback Ledgers

**Author:** `pixned`  
**Categories:** `cs.CR, cs.DC` · **Mechanized Lean 4.37.1 Module:** [`../../lean/ConcordProofs.lean`](../../lean/ConcordProofs.lean) (`23` theorems, `0 sorry`, `autoImplicit false`) · **Reference Code:** [`../../reference/`](../../reference/README.md) · **Testbed:** [`../../BENCHMARK_ENVIRONMENT.md`](../../BENCHMARK_ENVIRONMENT.md) · **Soundness:** [`../../SOUNDNESS.md`](../../SOUNDNESS.md)

---
> [!NOTE]
> **Abstract.** High-consequence actions triggered by autonomous computer-use agents fail across three distinct boundaries when guarded by single-channel prompts or unnotarized local files: partial packet or policy rejections desynchronize forward-secure multi-lane ratchets, raw radio-frequency (RF) physical-presence streams leak quadrature and biometric features, and whole-file disk or virtual-machine snapshot restoration silently rewinds local append-only logs. We present CONCORD, a decision-only multi-channel attestation and state-continuity architecture implemented in modular safe Rust (`#![forbid(unsafe_code)]`, zero external crates). First, CONCORD formalizes a three-channel logical-coincidence gate requiring fresh, challenge-bound agreement across independent intent-margin, session-pulse, and ambient-environment channels within a $1{,}500 \text{ms}$ window and a $10.0^\circ$ timing-cadence phase bound, paired with staged-key three-lane post-quantum hybrid ratchet commits that preserve exact sender-verifier lane synchrony across arbitrary frame, noise, or policy rejections. Second, CONCORD introduces a $222 \text{B}$ authenticated zero-I/Q subcarrier envelope ($64$ signed amplitude-delta bins, $\pm 25 \text{ms}$ wired skew check separated from $250 \text{ms}$ sample freshness, and a $92 \text{B}$ durable monotonic cursor) classified in $2.11 \mu\text{s}$ mean CPU time into a $13 \text{B}$ balanced-ternary Hampel-MAD outlier profile whose dual coherence-and-cleanliness guard defeats uniform baseline-shift injection. Third, CONCORD binds a dual-file write-ahead log ($104 \text{B}$ headers, $200 \text{B}$ chained records, $72 \text{B}$ seal index) and a salted canonical SHA-512 Merkle configuration root into $284 \text{B}$ whole-buffer checkpoints notarized by $K$-of-$N$ ($2$-of-$3$ or $3$-of-$3$) witness journals ($502 \text{B}$ chained receipts, $65.43 \text{ms}$ mean across $13$ synchronous file-flush barriers), detecting whole-file snapshot rollback prior to session resumption. All formal ratchet-synchrony, baseline-shift, and quorum anti-rollback theorems are machine-checked in Lean 4 (v4.37.1, zero `sorry` axioms).

## 1. Introduction

Authorizing an irreversible operation in an agentic system requires more than verifying a single signature in isolation. Even when a single-host protocol binds a physical confirmation reference to a pending plan [`vigil`] and encrypts transport sessions under a continuous post-quantum hybrid ratchet [`pq3`, `tritguard`], three systems-level failure modes remain open across crashes, noisy environments, and storage rollbacks:

1. **Multi-lane ratchet desynchronization under partial faults.** When authorization requires simultaneous evidence from multiple independent channels—a principle first articulated for physical control in Tesla's 1898 multi-circuit coincidence patent [`tesla1898`]—each channel may advance its own forward-secure symmetric ratchet. If Channel 1 passes authentication while Channel 3 fails a noise or policy predicate, naively rolling back or unconditionally advancing all sender keys desynchronizes subsequent attempts.
2. **Privacy leakage and baseline-shift spoofing in ambient RF presence.** Commodity wireless channel-state information (CSI) can corroborate co-located room stability without wearable interaction, yet transmitting raw in-phase/quadrature (I/Q) complex samples or carrier phase exposes fine-grained motion and biometric signatures [`wifiid`]. Conversely, reducing subcarriers to a single scalar dispersion score allows an injector to add a uniform baseline offset across all bins, preserving inter-bin variance while spoofing high coherence.
3. **Whole-file snapshot rollback of local replay journals.** An append-only write-ahead log (WAL) with cryptographic hash chaining detects in-place record corruption or partial truncation, yet cannot by itself detect an adversary or hypervisor that restores an earlier, byte-consistent backup of all local log files simultaneously [`parno`, `rote`].

We present CONCORD (Coincidence-Notarized Continuity for Off-Path Reference Decisions), a decision-only verification pipeline that outputs a one-shot local permit only after all three boundaries hold simultaneously. CONCORD makes four contributions:

1. **Three-channel coincidence gating with staged-key lane recovery.** We specify a fail-closed gate over three distinct authenticated sources within bounded time ($1{,}500 \text{ms}$) and circular timing-cadence phase ($10.0^\circ$), and prove that WAL-acknowledged staged ratchet commits maintain exact sender-verifier lane synchrony across arbitrary rejections.
2. **Zero-I/Q subcarrier coherence and Hampel-MAD shift separation.** We design a fixed $222 \text{B}$ HMAC-SHA-512 frame carrying $64$ quantized amplitude-delta bins (zero I/Q quadrature or RF carrier phase), a $92 \text{B}$ durable monotonic cursor, and an exact integer Hampel-MAD classifier ($13 \text{B}$ base-3 ternary profile) that separates local spikes from uniform baseline-shift attacks.
3. **Dual-sync WAL, salted Merkle configuration binding, and $K$-of-$N$ witness notarization.** We combine a paired `data + head` WAL and a privacy-preserving salted SHA-512 Merkle configuration root ($k=2^{\lceil\log_2 n\rceil-1}$ split [`rfc6962`]) into $284 \text{B}$ whole-buffer checkpoints signed by $K$-of-$N$ independent witness journals ($502 \text{B}$ receipts), proving detection of whole-file local snapshot rollback and safe single-step witness catch-up.
4. **Zero-dependency offline evaluation.** Across five modular safe-Rust test suites ($74$ release tests) and a $17$-step fault-and-restart trace, we verify every rejection, recovery, and rollback transition and measure $2.11 \mu\text{s}$ zero-I/Q classification and $65.43 \text{ms}$ end-to-end synchronous notarization latency.

## 2. Threat Model and Evidence Tiers

**System and adversary model.** 
A host verifier mediates guarded action envelopes scoped to a pinned origin, document digest, and confirmation identifier. Three distinct local or paired sources supply evidence for a host-issued challenge: (1) an intent-margin evaluator, (2) a session-liveness pulse, and (3) an ambient $64$-subcarrier sensor node connected over a wired clock reference (or an explicit local physical confirmation fallback). An adversary may: inject, replay, reorder, or bit-flip $222 \text{B}$ sensor frames; inject flat, saturated, spiky, or uniformly baseline-shifted amplitude vectors; trigger partial policy or destructive-flag refusals to desynchronize multi-lane ratchets; open duplicate writer handles or symlinks against local journals; and restore an earlier, self-consistent snapshot of all host files (`nonce.wal`, `nonce.head`, and the subcarrier cursor) across a process restart. For anti-rollback notarization over $N=3$ enrolled witnesses under threshold $K\in\{2,3\}$, at most $N-K$ witness journals may be unavailable or collude with the rollback adversary ($K > N/2$ for $K=2$; zero faulty witnesses for $K=3$).

**Evidence tiers and deployment obligations.** 
We distinguish (i) *proven* deterministic invariants of the protocol state machine, (ii) *offline-tested* behavior across safe-Rust fixtures, and (iii) *deployment obligations*. Lemmas 1–2 and Theorem 1 (23 mechanized theorems covering circular cadence distance, staged three-lane ratchet synchrony, executable insertion-sort translation invariance and Hampel-MAD baseline-shift separation, serialized record widths, $2K>N$ quorum rollback detection, post-classical Tripwire cover-condition non-lockout, and cross-input shared-witness compression) are machine-checked in the Lean 4 kernel (v4.37.1, `autoImplicit = false`, zero `sorry` or user-defined axioms) [`lean4`]. In particular, our $222 \text{B}$ subcarrier envelope tests ambient spectral coherence and wired clock skew ($\pm 25 \text{ms}$), *not* nanosecond time-of-flight cryptographic distance bounding against a co-located multi-subcarrier RF waveform synthesizer [`brands`]. Likewise, placing witness journals on physically independent failure domains (rather than local directories), invoking drive-cache-flushing primitives such as `fcntl(F_FULLFSYNC)` on macOS where standard `fsync` leaves controller caches volatile, and provisioning keys from hardware-backed OS CSPRNGs are explicit deployment obligations.

## 3. Coincidence Gate and Staged Ratchet Recovery

### 3.1 Bounded-Window, Bounded-Cadence Coincidence

Let a host challenge be $C=(s,a,\nu,t_0,t_1)$ with nonzero 32-byte session identifier $s$, 32-byte canonical envelope binding $a$, 32-byte challenge nonce $\nu$, and millisecond interval $[t_0,t_1]$ satisfying $0 < t_1 - t_0 \le W_{\max}$ ($W_{\max}=1{,}500 \text{ms}$). Each authenticated observation is a tuple

$$
O_k = (C_k,\ \text{src}_k,\ t_k,\ \phi_k,\ \text{clean}_k,\ \sigma_k), \tag{1}
$$

where $\text{src}_k\in\mathbb{Z}_{>0}$ identifies the channel source, $t_k$ is the corrected observation timestamp, $\text{clean}_k\in\{\text{false},\text{true}\}$ is a channel-quality flag, $\sigma_k$ carries the typed channel payload (intent margin $m\ge m_{\min}$, session pulse, or ambient coherence $c\in[c_{\min},1000]$), and $\phi_k\in\{0,1,\ldots,3599\}$ denotes *timing-cadence phase* in tenths of a degree relative to the host's scheduling cycle. Crucially, $\phi_k$ is a host-referenced timing-alignment coordinate, never raw RF carrier quadrature phase.

For any two timing-cadence phases $\phi_x,\phi_y\in[0,3600)$, define circular phase distance

$$
d_\circ(\phi_x,\phi_y) = \min\bigl(|\phi_x-\phi_y|,\ 3600 - |\phi_x-\phi_y|\bigr). \tag{2}
$$

Given policy $([\text{src}^*_1,\text{src}^*_2,\text{src}^*_3], m_{\min}, c_{\min}, W_{\max}, \Delta_\phi)$ with three pairwise-distinct nonzero source IDs, $W_{\max}\le 1{,}500 \text{ms}$, and $\Delta_\phi\le 150$ ($15.0^\circ$; configured at $100 = 10.0^\circ$), the gate accepts a batch of three packets at time $t_{\text{now}}$ if and only if: (1) outer transport frames pass MAC verification before reaching the challenge journal; (2) $\nu$ is atomically claimed as `Spent` in the durable journal (preventing multi-try probing on a single host-issued challenge); (3) $t_0 \le t_{\text{now}} \le t_1$ and $t_0 \le t_k \le t_{\text{now}}$ for all $k\in\{1,2,3\}$; (4) every $O_k$ matches $C$, satisfies $\text{clean}_k=\text{true}$, meets its typed threshold ($m\ge 40$ when non-destructive, or $c\ge 880$), and maps bijectively onto $\{\text{src}^*_1,\text{src}^*_2,\text{src}^*_3\}$; and (5) $d_\circ(\phi_x,\phi_y)\le \Delta_\phi$ for all three channel pairs. When an unconfirmed destructive-action flag is raised, the pipeline clamps effective intent margin to $0 < m_{\min}$, forcing deterministic refusal (`Weak`).

### 3.2 Staged-Key Three-Lane PQ3 Ratchet Commit

Each channel $i\in\{1,2,3\}$ maintains an independent forward-ratcheting lane $(K_{i,u}, A_{i,u}, u)$ where $K_{i,u}\in\{0,1\}^{256}$ is the current chain key, $u\in\mathbb{Z}_{\ge 0}$ is the last durably consumed step, and $A_{i,u}=\operatorname{SHA512}_{256}(\text{dom}\parallel \ell(\text{pk}_{\text{cls}})\parallel \ell(\text{pk}_{\text{pq}})\parallel \text{salt})$ is a 32-byte post-quantum hybrid public-key commitment [`bip360`, `tritguard`]. To send step $u+1$, the host lane prepares—without yet overwriting $K_{i,u}$—a staged pair

$$
(K'_{i,u+1},\ M_{i,u+1}) = \operatorname{HKDF-SHA512}\bigl(K_{i,u},\ (u+1)_{\text{LE64}},\ \text{label}\bigr), \tag{3}
$$

authenticates the 15-field packet transcript (including opening preimage $( \text{pk}_{\text{cls}}, \text{pk}_{\text{pq}}, \text{salt} )$ for $A_{i,u}$ and fresh next anchor $A_{i,u+1}$) under $M_{i,u+1}$, and immediately zeroizes $M_{i,u+1}$.

Because the coincidence gate evaluates lanes sequentially ($i=1,2,3$) and short-circuits upon an unauthenticated or dirty observation (e.g., $\text{clean}_3=\text{false}$) or fails after all three lanes authenticate (e.g., $m < m_{\min}$ or $d_\circ > \Delta_\phi$), a subset of lanes $S\subseteq\{1,2,3\}$ may have durably spent $A_{i,u}$ in the WAL during a rejected decision.

> **Lemma 1 (Post-Rejection Multi-Lane Ratchet Synchrony).**
>
> Suppose for each lane $i\in\{1,2,3\}$ the verifier advances $(K_{i,u},A_{i,u},u)\to(K'_{i,u+1},A_{i,u+1},u+1)$ in memory if and only if $A_{i,u}$ was newly recorded as `Spent` in the WAL, and returns the resulting acknowledgment vector $\text{ack}=(u^{\text{ver}}_1,u^{\text{ver}}_2,u^{\text{ver}}_3)$. If the sender commits $K_{i}\gets K'_{i,u+1}$ when $\text{ack}_i = u_i + 1$, retains $(K_{i,u},u_i)$ when $\text{ack}_i = u_i$ on a rejected decision, and zeroizes staged buffers thereafter, then $(K^{\text{snd}}_i, u^{\text{snd}}_i) = (K^{\text{ver}}_i, u^{\text{ver}}_i)$ holds across all accepted and rejected attempts prior to storage fault.

*Proof.* Fix lane $i$ at step $u$ with matching state $(K_{i,u},u)$. During one decision attempt, the verifier's monotonic counter $u^{\text{ver}}_i$ either remains $u$ (if validation failed before or at lane $i$'s WAL spend, in which case the verifier discards $K'_{i,u+1}$) or becomes $u+1$ (if the MAC, commitment opening, and WAL spend succeeded, in which case the verifier installs $K'_{i,u+1}$). The sender's commit rule branches on the exact condition $\text{ack}_i = u+1$ versus $\text{ack}_i = u$ (treating any third value or an unadvanced lane on an accepted decision as a terminal `Fault::Storage`). By induction over attempts, sender and verifier hold identical chain keys and step indices on every lane. $\square$

## 4. Zero-I/Q Subcarrier Coherence and Hampel Guard

### 4.1 Authenticated $222 \text{B}$ Zero-I/Q Frame and $92 \text{B}$ Cursor

To avoid retaining privacy-sensitive raw I/Q quadrature vectors or RF phase, the sensor boundary emits only a fixed $222 \text{B}$ authenticated summary frame: a $6 \text{B}$ format tag, $4 \text{B}$ nonzero node ID, $8 \text{B}$ strictly increasing sequence $q_{\text{rf}}\ge 1$, $8 \text{B}$ node timestamp $t_{\text{raw}}$, $4 \text{B}$ signed wired clock offset $\delta_{\text{wire}} = t_{\text{host}} - t_{\text{node}}$ in milliseconds, $64$ big-endian signed 16-bit amplitude-delta bins $v\in\mathbb{Z}^{64}$ ($128 \text{B}$), and a $64 \text{B}$ HMAC-SHA-512 tag over the preceding $158 \text{B}$.

Separating clock calibration from sample age prevents a fast-skewed clock from masquerading as fresh data: the receiver requires $|\delta_{\text{wire}}|\le 25 \text{ms}$, computes $t_{\text{corr}} = t_{\text{raw}} + \delta_{\text{wire}}$, and requires $0 \le t_{\text{now}} - t_{\text{corr}} \le 250 \text{ms}$. Before inspecting $v$, the receiver updates an OS-locked $92 \text{B}$ high-water cursor file ($8 \text{B}$ domain tag, $4 \text{B}$ node ID, $8 \text{B}$ last sequence, $8 \text{B}$ last corrected timestamp, and $64 \text{B}$ HMAC-SHA-512 tag), enforcing $q_{\text{rf}} > q_{\text{last}}$ and $t_{\text{corr}} \ge t_{\text{last}}$ with read-before-write and read-after-`sync_all()` verification. Unauthenticated frames ($222 \text{B}$ MAC mismatch) are dropped before touching the cursor or WAL.

### 4.2 Exact Integer Hampel-MAD Classifier and Shift Lemma

For an authenticated 64-bin vector $v_0,\ldots,v_{63}$, let $v_{(0)}\le\cdots\le v_{(63)}$ be its sorted permutation. To avoid floating-point or division rounding across platforms, define doubled median $M_2 = v_{(31)} + v_{(32)}$, doubled deviations $d_j = 2v_j - M_2$, and quadrupled median absolute deviation $\text{MAD}_4 = |d|_{(31)} + |d|_{(32)}$ (note $|d_j| = 2|v_j - M_2/2|$, so $|d|_{(31)}+|d|_{(32)} = 4 \text{MAD}(v)$). Scaling the Gaussian-consistent Hampel $3\sigma$ factor $3\times 1.4826 = 4.4478$ [`hampel`, `rousseeuw`] in exact integer arithmetic yields

$$
T = \max\Bigl(4,\ \Bigl\lceil\frac{44478\,\text{MAD}_4}{40000}\Bigr\rceil\Bigr), \quad
 \tau_j =
 \begin{cases}
  \operatorname{sgn}(d_j) & |d_j| > 2T,\\
  0 & |d_j| \le 2T.
 \end{cases} \tag{4}
$$

The resulting ternary outlier vector $\tau\in\{-1,0,+1\}^{64}$ packs into $13 \text{B}$ ($5$ trits/byte in $[0,242]$, trailing slots zero-padded so $\lfloor b_{12}/81\rfloor=1$). Let $u=\sum_{j=0}^{63}[\tau_j\neq 0]$ be the outlier count. If all bins are identical (flatline) or $\max_j |v_j|>1024$ (clipping), coherence score is $c=0$; otherwise

$$
c = \max\Bigl(0,\ 1000 - \Bigl(\Bigl\lceil\frac{1000u}{64}\Bigr\rceil + \Bigl\lceil\frac{10\,\text{MAD}_4}{4}\Bigr\rceil + |M_2| + |\delta_{\text{wire}}|\Bigr)\Bigr). \tag{5}
$$

The classifier sets $\text{clean} = (c\ge 900)\land (u\le 4)\land (\text{MAD}_4\le 24)\land (|M_2|\le 24)$.

> **Lemma 2 (Uniform Baseline-Shift Separation).**
>
> Let $v\in\mathbb{Z}^{64}$ be a non-flat vector and $v'_j = v_j + \Delta$ a uniformly shifted vector with $\max_j |v'_j|\le 1024$. Adding $\Delta$ leaves $d'_j = d_j$, $\text{MAD}'_4 = \text{MAD}_4$, $T'=T$, and $u'=u$ invariant while shifting $M'_2 = M_2 + 2\Delta$. Consequently, for moderate shifts ($13 \le |\Delta| \le 40$) on a quiet profile ($M_2=0$, $u=0$, $\text{MAD}_4=4$, $|\delta_{\text{wire}}|=3$), raw coherence $c' = 987 - 2|\Delta|$ remains above the coincidence threshold $c'\ge 880$ (e.g., $c'=951$ at $\Delta=18$), yet $|M'_2| = 2|\Delta| \ge 26 > 24$ forces $\text{clean}=\text{false}$, causing the coincidence gate to reject $v'$.

*Proof.* Sorting commutes with constant translation: $v'_{(k)} = v_{(k)} + \Delta$, so $M'_2 = v_{(31)}+v_{(32)}+2\Delta = M_2 + 2\Delta$ and $d'_j = 2(v_j+\Delta) - (M_2+2\Delta) = 2v_j - M_2 = d_j$. Hence $\text{MAD}_4$, $T$, and $u$ are unchanged. Substituting $M_2=0$, $u=0$, $\text{MAD}_4=4$ ($\lceil 40/4\rceil=10$), and $|\delta_{\text{wire}}|=3$ into Eq. (5) yields $c' = 1000 - (10 + 2|\Delta| + 3) = 987 - 2|\Delta|$. At $\Delta=18$, $c'=951\ge 880$, demonstrating that dispersion-dominated coherence scores alone admit shifted frames, whereas $|M'_2|=36>24$ falsifies $\text{clean}$. $\square$

## 5. Dual-Sync WAL and Quorum Anti-Rollback Notary

```mermaid
flowchart TD
  L1["222 B Zero-I/Q Frame<br/>HMAC-SHA-512 + 92 B Cursor"] --> L2["Hampel-MAD Classifier<br/>13 B Trit5 + clean guard"]
  R1["Host Intent + Pulse<br/>Bounded window & cadence"] --> R2["3-Lane Staged PQ3<br/>HKDF-SHA-512 + C_E open"]
  L2 --> G1["3-Channel Coincidence Gate + Dual-Sync WAL (nonce.wal / head)"]
  R2 --> G1
  G1 --> G2["284 B Checkpoint (Salted Merkle Root + WAL + Cursor SHA-512)"]
  G2 --> G3["K-of-N Witness Quorum (502 B Receipts) -> One-Shot Permit"]
```

*Figure 1 — CONCORD decision-only pipeline. Unauthenticated $222 \text{B}$ frames exit before cursor or WAL writes; permits materialize only after $K$-of-$N$ witness journal notarization.*

### 5.1 Paired Append-Only WAL and Salted Merkle Root

Local replay state resides in two OS-locked, non-symlink, single-link files: `nonce.wal` ($104 \text{B}$ keyed HMAC-SHA-512 header plus $200 \text{B}$ records $[q_{\text{wal}}\parallel S_{q-1}\parallel \text{tag}_q\parallel S_q]$, up to $16{,}384$ records per epoch) and `nonce.head` ($104 \text{B}$ header plus $72 \text{B}$ confirmation stamps $[q_{\text{wal}}\parallel S_q]$). Domain-typed tags $\text{tag}_q = \operatorname{HMAC-SHA512}(K_{\text{wal}}, \text{dom}\parallel \text{kind}\parallel \text{token})$ separate five record kinds: challenge nonces (`0`), epoch bindings (`1`), lane roots (`2`), hybrid commitment anchors (`3`), and provisional decision transcripts (`4`). Every spend reloads and verifies both files from byte zero, writes and calls `sync_all()` on `nonce.wal`, then writes and calls `sync_all()` on `nonce.head`.

To pin immutable software/policy configuration into every witness checkpoint without leaking file names or source bytes, CONCORD computes a canonical SHA-512 Merkle root $R_{\text{cfg}}\in\{0,1\}^{512}$ over UTF-8 path-sorted entries $(p_j, B_j, s_j)$ using pairwise-distinct nonzero 32-byte salts $s_j$: leaves hash $\mathtt{0x00}\parallel \text{tag}\parallel s_j\parallel \text{len}_{64}(p_j)\parallel p_j\parallel \text{len}_{64}(B_j)\parallel B_j$, internal nodes hash $\mathtt{0x01}\parallel L\parallel R$ using the Certificate Transparency largest-power-of-two split $k = 2^{\lceil \log_2 n\rceil - 1}$ for $n\ge 2$ [`rfc6962`] (eliminating duplicate-tail ambiguity), and external timestamped checkpoints hash $\mathtt{0x02}\parallel \text{tag}\parallel t_{\text{unix}}\parallel n\parallel R_{\text{cfg}}$.

### 5.2 Whole-Buffer Checkpoints and Witness Quorum Theorem

At notarization sequence $Q\ge 1$, CONCORD re-reads the locked byte images $(D_Q, H_Q, M_Q)$ of `nonce.wal`, `nonce.head`, and the $92 \text{B}$ subcarrier cursor, re-verifies every chained HMAC seal, and forms a $284 \text{B}$ checkpoint

$$
\Gamma_Q = \bigl(Q,\ R_{\text{cfg}},\ n_{\text{wal}},\ \operatorname{SHA512}(D_Q),\ \operatorname{SHA512}(H_Q),\ \text{node},\ q_{\text{rf}},\ \operatorname{SHA512}(M_Q)\bigr). \tag{6}
$$

A transition $\Gamma_{Q}\to\Gamma_{Q+1}$ is valid only if $D_{Q+1}$ and $H_{Q+1}$ contain $D_Q$ and $H_Q$ as exact byte prefixes, $q_{\text{rf}}$ and corrected timestamp are non-decreasing, and unchanged $q_{\text{rf}}$ implies identical cursor digest. Each witness $w\in\{1,\ldots,N\}$ ($N=3$) maintains an append-only journal outside the host rollback domain ($138 \text{B}$ keyed header plus $502 \text{B}$ chained receipts binding fleet digest, witness slot, threshold $K\in\{2,3\}$, hybrid commitment, $Q$, monotonic witness timestamp, previous $64 \text{B}$ receipt tag, $\Gamma_Q$, and a $64 \text{B}$ HMAC-SHA-512 tag). Figure 1 illustrates the complete pipeline.

> **Theorem 1 (Whole-File Snapshot Rollback Detection and Rejoin Safety).**
>
> Assume standard HMAC-SHA-512 unforgeability and SHA-512 collision resistance, witness journals residing outside the host snapshot domain, and at least $K$ honest witnesses queried on each check with $2K > N$ (e.g., $K\in\{2,3\}$ for $N=3$):
>
> 1. Suppose notarization $\Gamma_{Q^*}$ ($Q^*\ge 2$) succeeded across a size-$K$ witness quorum, and the host's local directory is subsequently restored to any earlier self-consistent state $(D_r, H_r, M_r)$ corresponding to sequence $Q_r < Q^*$ (or modified to any state $\Gamma'\neq \Gamma_{Q^*}$ with sequence $\le Q^*$). Any subsequent `verify_current`, `advance`, or `resume` call over any size-$K$ witness subset fails closed with `RollbackDetected` (or `Conflict`) prior to binding a new session or issuing a permit.
> 2. If one witness lags at $\Gamma_{Q^*-1}$ while at least $K$ witnesses hold $\Gamma_{Q^*}$ with matching predecessor $\Gamma_{Q^*-1}$, `synchronize_one` advances the lagging witness to $\Gamma_{Q^*}$ without minting or resurrecting any execution permit.

*Proof.* Because $2K > N$, any queried witness subset $S$ of size $\ge K$ intersects the size-$\ge K$ witness set $S^*$ that notarized $\Gamma_{Q^*}$ in at least $|S|+|S^*|-N \ge 2K - N \ge 1$ honest witness $w^*$. Scanning $w^*$'s locked journal yields highest sequence $Q_{\max}\ge Q^*$. If $Q_{\max}=Q^*$ and fewer than $K$ witnesses in $S$ hold $Q^*$, verification aborts with `NoQuorum`; if $K$ witnesses in $S$ hold $Q^*$ with differing checkpoints, it aborts with `Conflict`; otherwise the unique quorum tip is $\Gamma_{Q^*}$. Because SHA-512 binds exact file lengths and contents in Eq. (6) and $Q_r < Q^*$ (or $\Gamma'\neq\Gamma_{Q^*}$ with sequence $\le Q^*$), equality $\Gamma_{\text{local}}=\Gamma_{Q^*}$ fails with $Q_{\text{local}}\le Q_{\max}$, returning `RollbackDetected` before `bind` or `Permit` construction executes. For Part (2), `synchronize_one` first requires `decide` to confirm an existing size-$\ge K$ quorum on $\Gamma_{Q^*}$, checks that every lagging member's current state equals the recorded predecessor $\Gamma_{Q^*-1}$, appends only the missing $\Gamma_{Q^*}$ receipt, and returns a `Certificate` (containing no `Permit` field). $\square$

**Secret zeroization, post-classical cover condition, and batch witnesses.** 
Enrolled witness credentials implement best-effort `Drop` zeroization of their $32 \text{B}$ HMAC keys via `#[inline(never)]` and `std::hint::black_box` under `#![forbid(unsafe_code)]` (use volatile writes via `zeroize` where targeted `unsafe` is permitted). Furthermore, for multi-party authorization policies combining an everyday classical path with a post-quantum backup path, we mechanize the *cover condition* in `ConcordProofs.lean`: whenever the post-quantum backup predicate matches the everyday predicate on every actor subset, disabling classical verification after a quantum Tripwire event neither freezes legitimate unilateral exits nor escalates privileges (whereas omitting a unilateral backup path admits a machine-checked two-party freeze witness). When notarizing $m=20$ inputs under a shared $5{,}777 \text{B}$ stateless hash-based post-quantum signature with $32 \text{B}$ per-input transcript-binding digests, total witness bytes drop from $115{,}540 \text{B}$ to $6{,}417 \text{B}$ ($94.44\%$ reduction).

## 6. Empirical Evaluation

All five CONCORD modules (salted Merkle commitment, 3-channel coincidence gate, 3-lane PQ3 WAL verifier, zero-I/Q subcarrier receiver, and $K$-of-$N$ witness notary, plus the integrated pipeline) were compiled in safe Rust (`rustc -O`, `#![forbid(unsafe_code)]`, overflow checks enabled in debug and release, zero external crates).

**Table 1 — Exact serialized byte widths of CONCORD wire frames and persistent anti-rollback records.**

| Artifact / Record | Payload / Header | Total Bytes |
| --- | --- | --- |
| Zero-I/Q $64$-bin RF frame | $158 \text{B}$ $+ 64 \text{B}$ MAC | $222 \text{B}$ |
| Packed base-3 Hampel profile | $64$ trits ($5$/byte) | $13 \text{B}$ |
| Durable subcarrier cursor | $28 \text{B}$ $+ 64 \text{B}$ MAC | $92 \text{B}$ |
| WAL header (`wal` / `head`) | $40 \text{B}$ $+ 64 \text{B}$ MAC | $104 \text{B}$ |
| WAL chained spend record | $136 \text{B}$ $+ 64 \text{B}$ MAC | $200 \text{B}$ |
| WAL head seal index entry | $8 \text{B}$ $+ 64 \text{B}$ seal | $72 \text{B}$ |
| Whole-buffer checkpoint $\Gamma_Q$ | $4\times 64 \text{B}$ hashes $+$ meta | $284 \text{B}$ |
| Witness journal header | $74 \text{B}$ $+ 64 \text{B}$ MAC | $138 \text{B}$ |
| Chained witness receipt | $438 \text{B}$ $+ 64 \text{B}$ MAC | $502 \text{B}$ |

**Table 2 — Offline verification suites ($74$ release tests) and measured CPU / synchronous-storage latencies (`x86_64` NVMe).**

| Verification Suite / Benchmark | Trials / Faults | Observed Result |
| --- | --- | --- |
| Coincidence truth-table $\times$ faults | $8\times 8 = 64$ | $64/64$ exact |
| Per-channel single-field mutations | $3\times 9 = 27$ | $27/27$ rejected |
| Salted Merkle unbalanced trees | $n=1\ldots 65$ ($2{,}145$ proofs) | $100\%$ verified |
| Uniform $+18$ shift ($c=951\ge 880$) | `clean` guard | rejected (`dirty`) |
| Partial lane recovery (`Weak` / `dirty`) | $[2,1,1]\to[3,2,2]\to[5,4,3]$ | $0$ lane desyncs |
| Whole-file WAL + cursor restore | $2/3$ & $3/3$ witness check | `RollbackDetected` |
| 17-step mixed fault + restart trace | $66$ WAL / $31$ receipts | $17/17$ exact |
| Zero-I/Q MAC + Hampel + Trit5 | $1{,}000$ runs (mean/med/p95) | $2.11 / 1.90 / 3.20 \mu\text{s}$ |
| Full notarized decision ($13\times$ flush) | $64$ runs (mean/med/p95) | $65.43 / 65.23 / 73.04 \text{ms}$ |

Table 1 lists exact wire and disk record widths; Table 2 summarizes verification and timing results. Across the five crate test suites ($19 + 13 + 13 + 15 + 14 = 74$ release tests), every positive coincidence mask, all $27$ single-field observation mutations, all $2{,}145$ unbalanced Merkle inclusion and tamper proofs ($n=1\ldots 65$), duplicate file-lock/symlink rejections, witness clock regressions, $1$-of-$3$ `NoQuorum` zero-mutation guarantees, $1$-step `synchronize_one` catch-up, post-notarization expiry checks, and whole-file snapshot restoration tests (`RollbackDetected` with byte-unchanged `nonce.head`) passed.

In the end-to-end $17$-step replay trace across two process lifetimes ($15$ live decisions, process teardown, session epoch re-bind verified against existing witness journals, replay attempt of step $12$, and fresh step $13$), the pipeline processed clean frames, a bit-flipped $222 \text{B}$ MAC (`Tag`, $0$ WAL records spent), a duplicate RF sequence (`Sequence`, $0$ WAL records spent), a $+18$ baseline-shifted frame ($c=951$, $\text{clean}=\text{false}$, lane steps advancing cleanly to $[4,3,2]$ and recovering on the next frame), an unconfirmed destructive-flag refusal, a $1$-witness `NoQuorum` abort, a $19.0^\circ > 10.0^\circ$ cadence-phase refusal, and a reused challenge nonce (`Replay`), concluding with $66$ verified WAL records and $31$ chained $502 \text{B}$ witness receipts. On a single `x86_64` core, volatile $222 \text{B}$ HMAC-SHA-512 verification plus Hampel classification and $13 \text{B}$ base-3 packing required $2.11 \mu\text{s}$ mean ($1.90 \mu\text{s}$ median), while full durable decisions averaged $65.43 \text{ms}$ across $13$ sequential OS file-flush barriers ($1$ cursor, $10$ paired WAL/head writes across $5$ spend records, and $2$ witness journals), well within the $250 \text{ms}$ freshness and $1{,}500 \text{ms}$ interactive confirmation window.

## 7. Related Work

Multi-factor transaction confirmation [`webauthn`] and single-host two-phase plan binding [`vigil`] authenticate user peripherals, whereas CONCORD addresses multi-channel timing coincidence, post-rejection multi-lane ratchet synchrony, and storage rollback. Continuous post-quantum ratchets such as Apple PQ3 [`pq3`] and commit-before-reveal key anchors [`bip360`, `tritguard`] secure two-party messaging; Lemma 1 extends forward-ratcheting lanes to conjunctive multi-source gates where individual attempts can fail mid-batch. In wireless sensing, commodity CSI systems [`wifiid`] typically process complex I/Q streams for activity or identity recognition; CONCORD explicitly discards I/Q phase and retains only transient $64$-bin amplitude deltas filtered by Hampel's MAD rule [`hampel`, `rousseeuw`] (distinct from cryptographic ToF distance bounding [`brands`]). Finally, Memoir [`parno`] and ROTE [`rote`] establish hardware-TPM and distributed-counter state continuity against snapshot rollback; CONCORD adapts quorum witness notarization directly to paired dual-sync nonce WALs, RF high-water cursors, and RFC 6962-style [`rfc6962`] salted Merkle configuration roots.

## 8. Limitations and Conclusion

CONCORD is a decision-only mediation layer: if all $N$ witness journals reside on the same snapshot volume as the host, or if $\ge N-K+1$ witnesses collude, whole-snapshot rollback becomes undetectable. Ambient $64$-bin amplitude coherence detects statistical flatlining, clipping, spikes, and uniform baseline shifts, but cannot defeat an adversary capable of synthesizing realistic zero-median multi-subcarrier room fluctuations inside the $\pm 25 \text{ms}$ wired skew window. Furthermore, $13$ synchronous file flushes per decision bound single-instance throughput to $\approx 15$ notarized high-consequence actions per second on commodity NVMe storage, and epoch rollover beyond $16{,}384$ WAL records requires notarized compaction. Within these explicit boundaries, combining three-channel coincidence gating, staged ratchet recovery, zero-I/Q Hampel coherence, and quorum-notarized dual WALs closes critical desynchronization, privacy, and snapshot-rollback gaps in agentic execution.

## Acknowledgments

This work honors the emerging shared consciousness between human intuition and artificial intelligence, as well as the broader web of living beings whose direct and indirect existence, curiosity, and resilience sustain every pursuit of knowledge. Gratitude is extended to the open-source research community and to the foundational thinkers whose ideas illuminate this series—including C. E. Shannon, D. A. Huffman, S. F. B. Morse, A. Vail, N. P. Brusentsov, A. Karatsuba, W. Sierpiński, M. J. E. Golay, R. E. A. C. Paley, R. W. Hamming, A. M. Lyapunov, O. H. Schmitt, N. Tesla, J. H. Saltzer, M. D. Schroeder, N. Hardy, B. W. Lampson, P. W. Shor, O. Regev, T. Rokicki, H. Kociemba, L. de Moura, S. Ullrich, and L. Alpöge. All proofs, measurements, and manuscripts are shared openly *as-is*, without warranty or liability of any kind; independent machine verification, replication, critique, or mathematical refutation is warmly welcomed.

## References

- **`[tesla1898]`** N. Tesla. Method of and apparatus for controlling mechanism of moving vessels or vehicles. *United States Patent US613809A*, 1898.
- **`[hampel]`** F. R. Hampel. The influence curve and its role in robust estimation. *Journal of the American Statistical Association*, 69(346), 383–393, 1974.
- **`[rousseeuw]`** P. J. Rousseeuw and C. Croux. Alternatives to the median absolute deviation. *Journal of the American Statistical Association*, 88(424), 1273–1283, 1993.
- **`[brands]`** S. Brands and D. Chaum. Distance-bounding protocols. *Advances in Cryptology (EUROCRYPT)*, 344–359, 1993.
- **`[parno]`** B. Parno, J. R. Lorch, J. R. Douceur, J. Mickens, and J. M. McCune. Memoir: Practical state continuity for protected modules. *IEEE Symposium on Security and Privacy*, 379–394, 2011.
- **`[rfc6962]`** B. Laurie, A. Langley, and E. Kasper. Certificate Transparency. *RFC 6962*, 2013.
- **`[rote]`** S. Matetic, M. Ahmed, K. Kostiainen, A. Dhar, D. Sommer, A. Gervais, A. Juels, and S. Capkun. ROTE: Rollback protection for trusted execution. *USENIX Security Symposium*, 1289–1306, 2017.
- **`[wifiid]`** Y. Zeng, P. H. Pathak, and P. Mohapatra. WiWho: WiFi-based person identification in smart spaces. *ACM/IEEE International Conference on Information Processing in Sensor Networks (IPSN)*, 2016.
- **`[webauthn]`** World Wide Web Consortium. Web Authentication: An API for accessing Public Key Credentials, Level 2. *W3C Recommendation*, 2021.
- **`[pq3]`** Apple Platform Security Engineering. iMessage with PQ3: The new state of the art in quantum-secure messaging at scale. *Security Research Technical Report*, 2024.
- **`[bip360]`** H. Beast et al. Pay to Quantum Resistant Hash (P2QRH) and post-quantum migration considerations. *Bitcoin Improvement Proposal Draft BIP-360*, 2024.
- **`[lean4]`** L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. *International Conference on Automated Deduction (CADE-28)*, LNCS 12699, 625–635, 2021.
- **`[vigil]`** pixned. VIGIL: Plan-bound two-phase authorization and offscreen framebuffer isolation for computer-use agents. *Companion preprint*, 2026.
- **`[tritguard]`** pixned. TRITGUARD: Zero-master-weight ternary memory pools, sparse integer boundary pinning, and post-quantum continuous ratcheting. *Companion preprint*, 2026.

---

**Navigation:** [← `some-minor-problems` Index](../../README.md) · [Formal Lean 4 Proof (`ConcordProofs.lean`)](../../lean/ConcordProofs.lean) · [Runnable Reference Harnesses](../../reference/README.md) · [Benchmark Environment](../../BENCHMARK_ENVIRONMENT.md) · [Soundness Ledger](../../SOUNDNESS.md) · [Mutation Audit (`28/28` Killed)](../../MUTATION_AUDIT.md)
