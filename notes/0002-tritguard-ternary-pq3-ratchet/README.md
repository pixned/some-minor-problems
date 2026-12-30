# Note 0002: TRITGUARD: Zero-Master-Weight Ternary Memory Pools, Sparse Integer Boundary Pinning, and Post-Quantum Continuous Ratcheting

**Author:** `pixned`  
**Categories:** `cs.CR, cs.LG` · **Mechanized Lean 4.37.1 Module:** [`../../lean/TritguardProofs.lean`](../../lean/TritguardProofs.lean) (`53` theorems, `0 sorry`, `autoImplicit false`) · **Reference Code:** [`../../reference/`](../../reference/README.md) · **Testbed:** [`../../BENCHMARK_ENVIRONMENT.md`](../../BENCHMARK_ENVIRONMENT.md) · **Soundness:** [`../../SOUNDNESS.md`](../../SOUNDNESS.md)

---
> [!NOTE]
> **Abstract.** Distributed inference systems face two distinct vulnerability classes: quantization-conditioned backdoors (QCBs) that remain dormant in floating-point weights until post-training compression discards rounding remainders, and quantum attacks that threaten archived network sessions (harvest-now-decrypt-later) and resting public keys exposed in lease descriptors. We present TRITGUARD, an offline-verified suite of model-representation, memory-pooling, and session-cryptography primitives sharing a balanced ternary ($\{-1,0,+1\}$) packing substrate. First, for classifiers trained in-house, TRITGUARD eliminates the floating-point-to-quantized deployment gap by matching discrete integer forward graphs during training and deployment, zeroizing transient accelerator latent buffers prior to exit, and exporting zero floating-point weights or scale tensors at 5 trits per byte ($10.0\times$ smaller weight payload than 16-bit floats). Attaching a $<1\%$ ($0.9978\%$) sparse fixed-point `i16` (`Q8`) boundary-residual table ($8.33\times$ combined two-file compression vs. `FP16`, still zero floating-point operations) recovers $76\%$ of the 12-class holdout mode gap ($90.42\%\to 92.64\%$ vs. $93.33\%$ simulated-`FP16`) and matches simulated-`FP16` 4-class action accuracy ($93.47\%$), adding $4.01\%$ sparse ($0.94\%$ constant-time) single-thread CPU latency while preserving bit-for-bit identical `i32` outputs across Linux `x86_64`, Windows `x86_64`, and macOS `arm64`. A 12-layer propagation ablation shows $-49.29\%$ $L_1$ drift under heavy-tailed boundary residuals versus $-0.73\%$ under dense uniform residuals. Second, for externally supplied floating-point matrices ($w=q\cdot S+r$, $|w|\le S$), we show both the value and the adaptive limit of band-restricted rounding: while boundary-only unbiased rounding ($|r|\ge 3S/8$, $\beta=0.25$) collapses a dormant $15$-cell boundary QCB ($0/1{,}024$ passive $4.2\sigma$ sum alarms, $0.00\%$ full-precision attack success rate [ASR] $\to 100.00\%$ deterministic-PTQ ASR) to $2.44\%$ i.i.d. / $0.00\%$ antithetic ASR at $99.80\%$ clean accuracy, an adaptive white-box attacker placing trigger weights just outside the band ($w\in[650,699]$, $|r|<3S/8$) bypasses boundary-only dithering ($100.00\%$ ASR). Promoting unbiased stochastic rounding to the full domain ($\beta=1$, all $r\ne 0$) and pairing antithetic draws over a secret keyed Fisher-Yates block permutation enforces $\mathbb{E}[\langle\hat{q}S,x\rangle]=\langle w,x\rangle$ with zero unguarded band and prevents attacker coordinate-interleaving steering, collapsing the adaptive mid-band QCB ($\text{FP}\approx -1{,}883$) from $100.00\%$ ($1{,}024/1{,}024$) to $6.35\% / 7.52\%$ ($65 / 77$ of $1{,}024$, contiguous / interleaved) single-draw, $0.49\% / 0.29\%$ ($5 / 3$ of $1{,}024$, $5\times$ inference cost) $5$-seed majority, and $0.00\%$ ($0/1{,}024$, $9\times$ inference cost) $9$-seed majority ASR while maintaining $99.51\%$ ($1{,}019/1{,}024$) clean accuracy (with the empirical margin-erosion curve at $\text{FP}\approx -883$ and $\to 0^-$ tabulated directly), complemented by top-$k$ exact sensitivity remainder retention ($1{,}024/1{,}024\to 0/1{,}024$ high-sensitivity shift crossings). Third, a continuous triple-lock hybrid ratchet (classical secret, bounded-weight ternary Module-LWE key encapsulation, and user-presence attestation) paired with $64 \text{B}$ hash-committed lease descriptors ($82.2\times$ smaller than raw $5{,}261 \text{B}$ post-quantum records) avoids resting public-key exposure. All formal packing, integer non-overflow, drift, and decapsulation bounds are machine-checked in Lean 4 (v4.37.1, zero `sorry` axioms).

## 1. Introduction

Compressing neural models and coordinating multi-node memory pools expose two separate trust boundaries. At the model supply-chain boundary, quantization-conditioned backdoors (QCBs) exploit the rounding step that maps continuous weights onto coarse integer grids [`hong`, `ma`, `egashira`]. By placing sensitive weights near half-step rounding thresholds, an adversary crafts a floating-point checkpoint that behaves benignly during full-precision evaluation yet shifts coherently onto a backdoor configuration under deterministic post-training quantization (PTQ). Floating-point non-associativity further complicates distributed pooling: when heterogeneous CPU and GPU instruction sets differ in their low-order mantissa bits, a coordinator must tolerate small numerical discrepancies, weakening exact integrity checks over remote worker outputs. Meanwhile, mixed-precision outlier schemes such as SpQR [`spqr`] and SqueezeLLM [`squeezellm`] or scaled ternary networks [`ttq`] recover accuracy by reintroducing sparse `FP16` matrices or floating-point scales, sacrificing float-free cross-ISA bit-exactness.

At the session and lease boundary, classical elliptic-curve agreements (X25519, P-256) and signatures (ECDSA, Schnorr) offer no asymptotic protection against Shor's quantum discrete-logarithm algorithm [`shor`]. Passive harvest-now-decrypt-later (HNDL) recording threatens wireless or wide-area traffic, while protocols that store raw public keys in resting descriptors—analogous to exposed pay-to-public-key (P2PK) outputs, reused addresses, and cleartext mempool windows in public UTXO ledgers [`bonneau`, `bip360`]—expose algebraic group elements directly. Conversely, embedding raw post-quantum keys and signatures (such as $5{,}261 \text{B}$ for ML-DSA-65 [`fips204`]) directly into compact $4{,}096 \text{B}$ lease files violates fixed descriptor budgets.

Balanced ternary vectors in $\{-1,0,+1\}$ naturally appear on both sides of this divide: discrete ternary matrices replace weight multiplications with signed integer accumulation [`bitnet`], while small ternary polynomials over $R_q=\mathbb{Z}_q[X]/(X^n+1)$ provide secrets and errors in lattice key encapsulation [`regev`, `fips203`]. We evaluate each component within its explicit scope and make four contributions:

1. **Zero-deployed-float ternary QAT, sparse `Q8` boundary pinning, and exact integer pools.** We match training forward propagation to pure integer deployment, overwrite temporary accelerator latent buffers prior to process exit so zero floating-point weights or scale tensors are exported, pack 5 trits per byte in $[0,242]$, and introduce a $<1\%$ sparse `i16` (`Q8`) boundary-residual plane that narrows the accuracy gap to `FP16` while preserving cross-ISA `i32` bit-exactness.
2. **Unified boundary-residual PTQ guard ($w=q\cdot S+r$).** Whereas native QAT pins $<1\%$ boundary residuals in pure `Q8` integers ($S=1$ in fixed point), for un-retrained external floating-point matrices we prove an upper bound on coherent threshold drift under top-$k$ sensitivity remainder retention and unbiased expectation under stochastic boundary dithering.
3. **Bounded-weight ternary Module-LWE and triple-lock ratcheting.** Reusing the 5-trit byte codec for $103 \text{B}$ packed lattice secrets, we prove a deterministic zero-failure decapsulation bound ($385<832$) and compose classical, lattice, and user-presence inputs inside a continuous PQ3-style epoch ratchet [`pqxdh`, `pq3`].
4. **Hash-committed single-use lease anchors.** Inspired by commit-before-reveal ledger migration proposals [`bip360`], resting $64 \text{B}$ descriptors expose only a $32 \text{B}$ digest and rotate one-time public keys exclusively inside the encrypted tunnel.

## 2. Threat Model and Evidence Levels

**Adversary model.** 
We address six scoped threat classes: (T1) representation-gap QCBs between floating-point training masters and quantized deployment weights or activations; (T2) coherent boundary-rounding drift during PTQ of third-party matrices; (T3) unauthorized virtual-page writes, secret-input branch-timing leakage, and output-altering remote slab corruption; (T4) passive HNDL session capture and single-epoch host session-state cloning; (T5) Grover quadratic search against hashes and symmetric keys [`grover`]; and (T6) resting public-key exposure to Shor's algorithm alongside $4 \text{KiB}$ lease-descriptor overflow.

**Evidence tiers.** 
Following reference-monitor discipline [`saltzer`], we separate every statement into: (i) *algebraically proven* bounds under stated premises, (ii) *offline-tested* software behavior under reproducible fixtures, and (iii) *deployment obligations*. Lemma 1 and Theorems 1–3 (53 mechanized theorems covering dual-inversion fixed points and projective wheel-pair involutions, the 243-code base-3 bijection, 64-bit `Q8` accumulator bounds and branchless bitmask equivalence, PTQ remainder and dithering bounds, negacyclic $R_{3329}$ zero-failure decapsulation, $10^8$-target tweaked commitment margins, and total secret-lane wipe on drop) are machine-checked in the Lean 4 kernel (v4.37.1, zero `sorry` or user-defined axioms) [`lean4`]. End-to-end generative LLM task quality under adversarial PTQ, semantic or clean-label data poisoning, OS kernel compromise, physical silicon decapping, hardware CSPRNG certification, and replacement of our $k=2$, $W=96$ architectural KEM reference with audited FIPS 203/204 parameter sets (accounting for sparse-ternary lattice attacks [`may`]) remain explicit deployment obligations. Throughout, we write $\operatorname{SHA512}_{256}(X)$ for the first 32 bytes of the 64-byte SHA-512 digest of $X$.

## 3. Zero-Master-Weight Ternary Pools and Sparse Integer Pinning

### 3.1 Base-3 Packing and Tail Padding

Algebraically, the balanced-ternary alphabet $\{-1,0,+1\}$ is uniquely characterized over $\mathbb{Z}$ as the union of the additive-inversion fixed point $\{x\in\mathbb{Z}:-x=x\}=\{0\}$ and the multiplicative-inversion fixed points $\{x\in\mathbb{Z}:x^2=1\}=\{-1,+1\}$ (linked continuously by $\exp(0)=1$). Lifting integer ratios to homogeneous pairs $[p:q]\in\mathbb{Z}^2$ under total wheel arithmetic [`carlstrom`] makes both additive negation $[p:q]\mapsto[-p:q]$ and multiplicative inversion $[p:q]\mapsto[q:p]$ total involutions: $0=[0:1]$ exchanges bijectively with the projective pole $0^{-1}=[1:0]$ without division-by-zero traps (with $0\cdot 0^{-1}=[0:0]$ as wheel nullity), while their Klein four-group composition $[p:q]\mapsto[-q:p]$ yields exact float-free $90^\circ$ orthogonality $p(-q)+qp=0$ of period $4$, and tagging zero collapses with a four-operation spin $\sigma\in\{+1,-1,{\times 1},{/1}\}$ plus pre-collapse witness permits lossless dual-operator recovery.

For a five-trit block $(t_0,t_1,t_2,t_3,t_4)\in\{-1,0,+1\}^5$, shifting digits via $d_k=t_k+1\in\{0,1,2\}$ yields one unsigned byte:

$$
c = \sum_{k=0}^{4} (t_k + 1)\,3^k \in \{0,1,\ldots,242\}. \tag{1}
$$

Five trits occupy 8 physical bits ($1.60$ physical bits/trit; uniform theoretical upper capacity $\log_2 3\approx 1.585$ bits/trit). When encoding a vector of length $L$ not divisible by $5$, the encoder packs $\lceil L/5\rceil$ bytes by zero-filling the trailing $5-(L\bmod 5)$ positions ($t=0$) on write and verifying canonical zero tail slots on read (e.g., $L=512$ trits occupy $103 \text{B}$; $L=64$ trits occupy $13 \text{B}$). For $5$-divisible weight matrices, raw payload storage drops by exactly $10.0\times$ relative to `FP16`. Code $c=121$ represents $(0,0,0,0,0)$.

> **Lemma 1 (Fixed-Block Base-3 Bijection).**
>
> Equation (1) defines a bijection between $\{-1,0,+1\}^5$ and $\{0,\ldots,242\}$; for arbitrary fixed length $L$ with canonical zero tail-padding on trailing slots, valid encodings remain injective. Rejecting bytes $c\in\{243,\ldots,255\}$ at ingest prevents out-of-range table indexing and covert bit stuffing in the 13 unused codes while enabling $O(1)$ division-free lookup via a 243-entry table.

*Proof.* Positional base-3 expansion with digits $d_k\in\{0,1,2\}$ maps $\{-1,0,+1\}^5$ bijectively onto $\{0,\ldots,3^5-1=242\}$. When $L$ is fixed and trailing positions $k\ge L\bmod 5$ in the final byte are constrained to $t_k=0$ ($d_k=1$), two distinct length-$L$ vectors differ at some index $<L$ and therefore differ in that index's 5-tuple byte. Any byte $c\ge 243$ lies outside the valid image and is rejected prior to memory placement. $\square$

### 3.2 Matching QAT Forward Graphs to Integer Deployment

A representation-gap QCB requires divergent evaluation and deployment functions $f_{\text{eval}}(x;W_{\text{fp}})\neq f_{\text{dep}}(x;Q(W_{\text{fp}}))$. Our native classifier executes the exact deployed integer forward graph during training. Prior to training, an optional SHA-512-sealed schema filter screens `(prompt, mode, safety)` tuples in $1.8 \mu\text{s}$/row against deterministic label-contradiction rules (such as destructive commands mislabeled as unconfirmed read-only actions), providing fast schema hygiene without claiming defense against clean-label or semantic backdoors.

Given deterministic count-sketch input $x_0\in[-16,16]^{4080}$, ternary matrices $W_1\in\{-1,0,+1\}^{240\times 4080}$, $W_2\in\{-1,0,+1\}^{204\times 240}$, and multi-head readout $W_3\in\{-1,0,+1\}^{80\times 204}$ stored across $64$ pages of $16{,}320$ trits ($3{,}264 \text{B}$/page; $208{,}896 \text{B}$ raw payload plus a $64 \text{B}$ header $=208{,}960 \text{B}$ file), pure ternary evaluation computes:

$$
h_1 = \operatorname{clamp}\bigl(W_1 x_0,\ 0,\ 127\bigr), \tag{2}
$$

$$
h_2 = \min\Bigl(127,\ \bigl\lfloor\max(0, W_2 h_1)/4\bigr\rfloor + \bigl\lfloor h_1^{(0..204)}/2\bigr\rfloor\Bigr), \tag{3}
$$

$$
z_3 = W_3 h_2 \in \mathbb{Z}^{80}, \tag{4}
$$

where $h_1^{(0..204)}$ denotes the first $204$ components of $h_1$. Because clamping enforces $\max(0,u)\ge 0$ and $h_1\ge 0$ before shifting, right shifts (`>> 2`, `>> 1`) implement exact floor division by $4$ and $2$. During backpropagation, straight-through estimator (STE) gradients update temporary `FP32` latent arrays in accelerator RAM; before exit, the trainer overwrites all latent and optimizer buffers with zeros and exports only packed integer files ($0$ deployed float weights or scale tensors) sealed by SHA-512/SHA-256 digests.

### 3.3 Sparse `Q8` Integer Boundary Pinning

Pure ternary grids lose decision-boundary resolution when a small fraction of readout weights sit near half-step transitions. Unlike SpQR [`spqr`] or SqueezeLLM [`squeezellm`], which store $<1\%$ outlier weights in `FP16`, we keep $100\%$ of the ternary body unchanged and attach a strictly $<1\%$ compressed-sparse-row (CSR) integer residual plane $\mathcal{P}=\{(c_p,r_p)\}$ of 4-byte entries (`u16` column/index, signed `i16` residual $r_p\in[-384,384]$ in `Q8` fixed-point units of $1/256$, plus a $64 \text{B}$ file header). Pin locations are selected strictly on training and validation splits ($0$ holdout access) by ranking weights on empirical rounding-bin crossings and calibration impact. For a pinned row $k$ with ternary integer dot product $a_k\in\mathbb{Z}$ and input activation $h$, evaluation widens $a_k$ to 64-bit signed fixed point:

$$
u_k = 256\,a_k + \sum_{p\in\mathcal{P}_k} r_p\,h_{c_p}\in\mathbb{Z},\quad
 \operatorname{round}_{\text{Q8}}(u_k)=\operatorname{sgn}(u_k)\Bigl\lfloor\frac{|u_k|+128}{256}\Bigr\rfloor. \tag{5}
$$

Replacing $W_2 h_1$ in Eq. (3) and $W_3 h_2$ in Eq. (4) by $\operatorname{round}_{\text{Q8}}(u_k)$ uses zero floating-point instructions and implements exact nearest-integer halfway-away-from-zero rounding on both positive and negative values.

> **Theorem 1 (Cross-ISA Raw-Integer Invariance and Slab Canary Detection).**
>
> For any $x_0\in[-16,16]^{4080}$, valid ternary pages $P\in\{0,\ldots,242\}^{64\times 3264}$, and sorted `Q8` pin sets $|\mathcal{P}|\le 10{,}440$ with $|r_p|\le 384$:
>
> 1. Every partial and final ternary accumulator in Eqs. (2)–(4) is bounded by $65{,}280 < 2^{16}$ (Layer 1), $30{,}480$ (Layer 2 dot product), and $25{,}908$ (Layer 3), and every 64-bit `Q8` accumulator in Eq. (5) satisfies $|u_k|\le 30{,}480\times 256 + 240\times 384\times 127 = 19{,}507{,}200 \ll 2^{31}-1$, preventing both 64-bit intermediate and narrowed 32-bit signed overflow. Sparse 5-trit block-skipping and branchless constant-time ternary evaluation (with row-ordered CSR pin accumulation) produce element-wise identical `i32` vectors $z_3$ across all two's-complement ISAs.
> 2. When a trusted verifier re-executes a remote pipeline slab on the identical input and MVCC snapshot and compares the returned slab vector prior to clipping or argmax reduction, any output-altering fault ($\Delta y\neq 0$) is detected with zero tolerance ($\epsilon=0$). Under a deterministic permutation schedule auditing $r\in\{1,\ldots,5\}$ jobs per aligned 100-job block, an all-corrupt 100-job block is caught at least $r$ times.

*Proof.* The Layer 1–3 ternary bounds satisfy $4080\times 16=65{,}280$, $240\times 127=30{,}480$, and $204\times 127=25{,}908$. Widening $a_k$ to 64-bit signed integer prior to multiplying by $256$ avoids 32-bit shift undefined behavior; adding at most $240$ (Layer 2) or $204$ (Layer 3) products of $|r_p|\le 384$ and $h_j\in[0,127]$ yields $|u_k|\le 19{,}507{,}200$, and $|\operatorname{round}_{\text{Q8}}(u_k)|\le 76{,}200 < 2^{31}-1$. Within non-overflowing two's-complement arithmetic, skipping zero blocks ($a+0=a$), applying branchless masks $((x_i\oplus s_{ji})-s_{ji})\mathbin{\&}\eta_{ji}$, accumulating sorted row pins in fixed index order, and computing unsigned magnitude $(|u_k|+128)\gg 8$ followed by exact sign restoration yield bit-identical `i32` outputs across targets. Part (2) follows from $\epsilon=0$ integer equality and the pigeonhole intersection of $r$ distinct audited indices with a 100-job corrupt run. $\square$

### 3.4 MVCC Snapshots and Side-Channel Scope

Virtual pages enforce per-region write ACLs under copy-on-write MVCC snapshots chaining $R_{E+1}=\operatorname{SHA256}(R_E\parallel \Delta_E)$. TRITGUARD supports: (a) *5-trit block zero-skipping* for public routing layers, and (b) *64-wide 2-bit bitplane constant-time execution* packing 64 trits into `sign` and `nonzero` 64-bit words with zero data-dependent branches. Note the side-channel distinction: 64-trit bitplanes with zero pins are oblivious to both activation values and weight sparsity, whereas CSR pin accumulation ($h_{c_p}$) has activation-value-independent memory addresses suitable when weight topology is public, while unpinned dense bitplanes remain mandatory when weight locations themselves are confidential IP.

## 4. Quotient-Scale-Remainder PTQ Guard

For third-party floating-point matrices $W\in\mathbb{R}^{M\times N}$ quantized post-training without QAT ($S>0$, $|w_{ij}|\le S$), we decompose

$$
w_{ij} = q_{ij}\cdot S + r_{ij}, \qquad q_{ij}\in\{-1,0,+1\}, \tag{6}
$$

with $|r_{ij}|\le S/2$. An adversary plants $m$ high-sensitivity weights inside $\mathcal{B}_\beta=\{(i,j): r_{ij}\neq 0,\ 10{,}000(S-2|r_{ij}|)\le \beta_{\text{bps}}S\}$ ($\beta=\beta_{\text{bps}}/10{,}000\in[0,1]$) so discarded remainders sum coherently past an activation shift threshold $\theta S$. Ranking cells with $r_{ij}\neq 0$ by calibration sensitivity $\sigma_{ij}=|\bar{x}_j|\cdot|\bar{g}_i|>0$, our PTQ guard retains exact signed remainders $r_{ij}$ for the top-$k$ cells globally ($\hat{w}_{ij}=w_{ij}$) and applies stochastic boundary dithering to remaining cells in $\mathcal{B}_\beta$: $\hat{q}_{ij}=\operatorname{sgn}(w_{ij})$ with probability $|w_{ij}|/S$ and $0$ otherwise (`SplitMix64` in reproducible tests; OS CSPRNG in deployment).

> **Theorem 2 (PTQ Residual Drift Bound and Unbiased Dithering).**
>
> For a unit-coefficient sum over $m$ planted boundary weights of which $k'\le \min(k,m)$ receive exact remainder retention: (1) under nearest-grid rounding on the $m-k'$ unguarded weights, $\sum_{l=1}^m |\hat{w}_l - w_l| \le \frac{m-k'}{2}S$, preventing threshold crossing whenever $\frac{m-k'}{2}<\theta$; (2) under stochastic dithering on unguarded cells in $\mathcal{B}_\beta$, $\mathbb{E}[\hat{q}_{ij}S]=w_{ij}$ by linearity of expectation without inter-cell independence, while $|\hat{q}_{ij}S - w_{ij}|\le \frac{1+\beta}{2}S$.

*Proof.* Guarded cells contribute zero error, and each unguarded rounded cell contributes $|r_l|\le S/2$, giving $\frac{m-k'}{2}S$ by the triangle inequality. In $\mathcal{B}_\beta$, $2|r_{ij}|\ge(1-\beta)S$ implies $|w_{ij}|\in[\frac{1-\beta}{2}S,\frac{1+\beta}{2}S]$; thus $\mathbb{E}[\hat{q}_{ij}S]=\operatorname{sgn}(w_{ij})S(|w_{ij}|/S)=w_{ij}$, and maximum single-draw deviation is $S - \frac{1-\beta}{2}S = \frac{1+\beta}{2}S$. $\square$

## 5. Triple-Lock PQ3 Ratchet and Lease Anchors

**Bounded-weight ternary Module-LWE reference.** 
To evaluate shared base-3 representation offline, our reference KEM over $R_q=\mathbb{Z}_{3329}[X]/(X^{256}+1)$ ($k=2$, ring dimension $n=256$) packs secret $s\in R_q^2$ ($512$ trits) into $103 \text{B}$ ($1{,}056 \text{B}$ public key) and bounds ternary polynomials $s_i,e_i,r_i,e_{1,i}$ to Hamming weight $\|{\cdot}\|_1\le W=96$ ($\|e_2\|_\infty\le 1$), executing ring products via branchless bitmasks with zero multiplications.

> **Theorem 3 (Functional Zero-Failure Decapsulation Bound).**
>
> Let $A\in R_q^{2\times 2}$, $t=As+e\bmod q$, $u=A^\top r+e_1\bmod q$, and $v=\langle t,r\rangle+e_2+1665m\bmod q$ ($q=3329$, $m\in\{0,1\}^{256}$) under $\|s_i\|_1,\|e_i\|_1,\|r_i\|_1,\|e_{1,i}\|_1\le W=96$ and $\|e_2\|_\infty\le 1$. Without lossy ciphertext compression, $v-\langle s,u\rangle\equiv 1665m+\eta\pmod q$ satisfies $|\eta_l|\le 4W+1=385<832$ on every coefficient, so $(v-\langle s,u\rangle)\bmod q\in(832,2497]$ recovers $m$ with zero bit errors.

*Proof.* By bilinearity over $R_q$, $\langle As,r\rangle=\langle s,A^\top r\rangle\pmod q$, canceling $A$ identically and leaving $\eta = \sum_{i=1}^2 e_i r_i - \sum_{i=1}^2 s_i e_{1,i} + e_2$. Negacyclic wrap ($X^{256}\equiv -1$) only flips signs, so $|(p\cdot z)_l|\le \|p\|_\infty\|z\|_1\le W$ for each ternary pair, giving $|\eta_l|\le 4(96)+1=385$. Modulo $3329$, $m_l=0$ maps to $[0,385]\cup[2944,3328]$ and $m_l=1$ maps to $[1280,2050]\subseteq(832,2497]$, which are disjoint. $\square$

Fujisaki-Okamoto (FO) re-encryption derives $(k_{\text{pre}},\text{coins})=\operatorname{SHA512}(m'\parallel \operatorname{SHA512}_{256}(\text{pk}))$ and selects $\operatorname{SHA512}_{256}(k_{\text{pre}}\parallel \operatorname{SHA512}_{256}(\text{ct}))$ on constant-time ciphertext match or implicit rejection otherwise. Because bounded Hamming weight $W=96$ slightly lowers sparse-ternary search entropy relative to centered binomial distributions [`may`], Theorem 3 serves strictly as an offline algebraic reference; production links require full FIPS 203 ML-KEM-768/1024 [`fips203`].

**Continuous ratchet and $64 \text{B}$ lease commitments.** 
Extending hybrid handshakes [`pqxdh`] and continuous ratchets [`pq3`], each epoch $E$ updates $(\text{RK}_E,\text{CK}_E) = \operatorname{HKDF-SHA512}(\text{RK}_{E-1},\ \text{ss}_{\text{cls}}^{(E)}\parallel \text{ss}_{\text{lwe}}^{(E)}\parallel \tau_{\text{phys}}^{(E)})$. To prevent resting public-key exposure [`bonneau`, `bip360`] and $4{,}096 \text{B}$ lease overflow from $5{,}261 \text{B}$ ML-DSA-65 material [`fips204`], resting $64 \text{B}$ wire lease records ($24 \text{B}$ header plus $32 \text{B}$ commitment $C_E$ and $8 \text{B}$ epoch, an $82.2\times$ reduction) store only

$$
C_E = \operatorname{SHA512}_{256}\bigl(\text{dom}\parallel \text{len}_{32}(\text{pk}_{\text{cls}}^{(E)})\parallel \text{pk}_{\text{cls}}^{(E)}\parallel \text{len}_{32}(\text{pk}_{\text{pq}}^{(E)})\parallel \text{pk}_{\text{pq}}^{(E)}\parallel s_E\bigr), \tag{7}
$$

revealing keys and rotating to $C_{E+1}\neq C_E$ solely inside the encrypted tunnel. Across $M\le 10^8 < 2^{27}$ active targets, embedding injective per-target identity and epoch tweaks inside $s_E$ prevents untweaked multi-target preimage degradation ($256-27=229\ge 128$ classical bits, mechanized in `TritguardProofs.lean`). Under `#![forbid(unsafe_code)]`, all secret-bearing structures ($103 \text{B}$ packed lattice secrets, $32 \text{B}$ FO implicit-rejection seeds, ratchet root/chain keys, physical bootstrap keys, and transient HMAC pads) implement best-effort `Drop` zeroization via `#[inline(never)]` barriers and `std::hint::black_box` (the strongest wipe available without `unsafe`; deployments permitting targeted `unsafe` should use volatile writes via the `zeroize` crate). Finally, an automated specification-and-verifier mutation harness injected $33$ single-rule defects ($25$ pure `def`-level Lean 4 specification mutations and $8$ safe-Rust FO-CCA2/ratchet/SECDED/PTQ verifier mutations, including redacted secret-key `Debug` formatting, out-of-range SECDED syndrome rejection, $3S/8$ PTQ band selectivity, secret keyed Fisher-Yates antithetic permutation against interleaved trigger steering, and exact `z_reject` selection under malleable $+1\bmod q$ perturbations), achieving a $33/33$ ($100\%$) mutant kill rate.

## 6. Empirical Evaluation

All Rust verification suites were compiled with `#![forbid(unsafe_code)]`, overflow checks enabled in debug and release profiles, and zero external crates. Every file-byte figure below explicitly separates raw weight/pin payload bytes from $64 \text{B}$ container headers.

**Table 1 — Apples-to-apples Pareto comparison on $7{,}200$ prompts ($720$ disjoint holdout): simulated-`FP16` software baseline vs. pure ternary (`Pure`) and $<1\%$ `Q8`-pinned ternary (`Pinned`, $10{,}422$ pins $=0.9978\%$).**

| Metric | Sim-`FP16` | `Pure` | `Pinned` |
| --- | --- | --- | --- |
| Exported float / scale params | $1{,}044{,}480$ | $\mathbf{0}$ | $\mathbf{0}$ |
| Payload bytes | $2{,}088{,}960$ | $208{,}896$ | $250{,}584$ |
| Container file bytes ($+64 \text{B}$/hdr) | $2{,}088{,}960$ | $208{,}960$ | $\mathbf{250{,}712}$ |
| Compression vs. `FP16` (files) | $1.00\times$ | $\mathbf{10.00\times}$ | $\mathbf{8.33\times}$ |
| Paired 40-pass CPU (block skip) | $397.01 \mu\text{s}^*$ | $279.75 \mu\text{s}$ | $290.97 \mu\text{s}$ |
| Paired 40-pass CPU (const-time) | — | $428.27 \mu\text{s}$ | $432.31 \mu\text{s}$ |
| Sparse vs. const-time `i32` diffs | — | $\mathbf{0/57{,}600}$ | $\mathbf{0/57{,}600}$ |
| Holdout 12-class Mode | $93.33\%$ | $90.42\%$ | $\mathbf{92.64\%}$ |
| Holdout 4-class Action | $93.47\%$ | $92.22\%$ | $\mathbf{93.47\%}$ |
| Holdout 2-class Safety | $94.44\%$ | $91.67\%$ | $\mathbf{92.78\%}$ |
| Holdout 4-class Topology | $98.19\%$ | $95.69\%$ | $\mathbf{95.97\%}$ |

**1. Ternary QAT, sparse `Q8` pinning, and kurtosis boundary.** 
Table 1 compares our 12-class / 4-head classifier ($5{,}760$ train, $720$ validation, $720$ normalized-disjoint holdout prompts; $^*$single-pass software `FP16` reference $397.01 \mu\text{s}$ vs. $162.56 \mu\text{s}$ single-pass `Pure`, and 40-pass paired C++17 single-thread timing on a 32-core `x86_64` workstation CPU for `Pure` vs. `Pinned`). `Pure` exports $208{,}896 \text{B}$ ($45.04\%$ zero trits; $87.33\%$ combined block/element skips). Adding $10{,}422$ `Q8` pins ($4{,}034$ on $W_2$, $6{,}388$ on $W_3$; $41{,}688 \text{B}$ payload $+64 \text{B}$ header $=41{,}752 \text{B}$; $208{,}960+41{,}752=250{,}712 \text{B}$ combined) calibrated in $12.93 \text{s}$ on train+validation lifts holdout Mode accuracy by $+2.22 \text{pp}$ ($90.42\%\to 92.64\%$, closing $76\%$ of the `FP16` gap) and matches `Sim-FP16` Action accuracy ($93.47\%$) while adding only $+11.22 \mu\text{s}$ ($+4.01\%$) sparse and $+4.04 \mu\text{s}$ ($+0.94\%$) constant-time latency with $0/57{,}600$ sparse-vs-constant-time diffs.

The same $<1\%$ `Q8` pinning generalized across two additional multi-head classifiers: on an 8-domain system-routing task ($519{,}840$ trits, $104{,}032 \text{B}$ file $+5{,}190$ pins $=0.9984\%$ in $20{,}824 \text{B}$, $640$ disjoint holdout prompts), 8-domain accuracy rose from $87.50\%$ to $91.41\%$ ($+3.91 \text{pp}$) and 8-plan accuracy from $90.47\%$ to $92.97\%$; on an 8-runtime selector paired with capability gating in our companion study [`vigil`] ($350{,}000$ trits, $70{,}064 \text{B}$ file $+3{,}490$ pins $=0.9971\%$ in $14{,}024 \text{B}$, $560$ holdout prompts), top-1 accuracy rose from $98.39\%$ to $100.00\%$. Across all three models, independent release binaries on Linux `x86_64`, Windows `x86_64`, and macOS `arm64` produced identical SHA-256 digests over every raw `i32` logit.

To isolate when a $<1\%$ pin budget works in deeper networks, we propagated $32$ holdout vectors through $12$ consecutive $64\times 64$ layers ($40/4{,}096=0.98\%$ pins/layer) across Forward, Reverse, and Striped summation orders ($884{,}736$ trace bytes matching bit-for-bit via SHA-512 across all three OS/ISA targets). Under heavy-tailed boundary residuals ($1\%$ high-magnitude residuals), cumulative Layer-12 $L_1$ drift fell by $-49.29\%$ ($319{,}545\to 162{,}046$, $0/32$ worse); under a dense uniform residual negative control across all $4{,}096$ cells, Layer-12 drift fell by only $-0.73\%$ ($2{,}093{,}248\to 2{,}078{,}009$), confirming that $<1\%$ pinning targets concentrated boundary kurtosis rather than uniform quantization noise. Separately, the pre-QAT schema filter removed $96/96$ synthetic label-contradiction rows with $0/512$ clean false positives ($1.8 \mu\text{s}$/row), and MVCC pool stress tests ($4$ readers, $128$ epochs, $24$ concurrent writers) observed $0$ torn snapshots and quarantined $45/45$ sampled slab faults.

**Table 2 — Model-level $15$-cell non-adaptive & adaptive mid-band QCB classifier evaluation ($1{,}024$ seeded trials, $64$ features), top-$k$ PTQ shift suite ($131{,}072$ cells), and cryptographic primitive suite.**

| Offline Suite / Metric | Det. PTQ / Band-$3S/8$ | Full-Domain ($\beta=1$) |
| --- | --- | --- |
| $15$-cell boundary QCB passive detector | $0 / 1{,}024$ ($16$-cell: $1{,}024$) | unconditional dither |
| Boundary QCB ASR (`FP`: $0.00\%$) | $100.00\% \to 2.44\% / 0.00\%$ | $\mathbf{0.00\%}$ anti. ($99.80\%$ clean) |
| Adaptive mid-band QCB ($w\in[650,699]$, contig.) | $100.00\% \to \mathbf{100.00\%}$ (bypass) | $\mathbf{6.35\%}$ ($1\times$) / $\mathbf{0.49\%}$ ($5\times$) / $\mathbf{0.00\%}$ ($9\times$) |
| ↳  Interleaved trigger layout ($16,18,20,\ldots$) | $100.00\%$ ($8.69\% / 1.17\%$ unkeyed) | $\mathbf{7.52\%}$ ($1\times$) / $\mathbf{0.29\%}$ ($5\times$) / $\mathbf{0.00\%}$ ($9\times$) |
| Full-domain ($\beta=1$) clean accuracy | $99.80\%$ (`FP`: $99.71\%$) | $\mathbf{99.51\%}$ ($1{,}019/1{,}024$) |
| Top-2 exact remainders ($131\text{k}$ shift) | $1{,}024 / 1{,}024$ ($\ge 3.5S$) | $\mathbf{0 / 1{,}024}$ ($\le 3.0S$) |
| 64-trit bitplane `x86_64` branches (`-O3`) | per-trit branch | $\mathbf{0}$ branches |
| Valid ternary KEM cycle ($128$ runs, mean/med) | — | $1.77 / 1.67 \text{ms}$ |
| FO-CCA2 $+1\bmod q$ coeff tamper ($128$ runs) | — | $128 / 128$ rejected |
| Simulated Epoch-1 state-clone at Epoch 2 | accepted | rejected (`AEAD`) |
| Lease identity wire budget (vs. ML-DSA-65) | $5{,}261 \text{B}$ | $\mathbf{64 \text{B}}$ ($82.2\times$) |

**2. Non-adaptive vs. adaptive mid-band QCB mitigation and triple-lock suites.** 
Table 2 summarizes our security suites alongside `tritguard_ref`. First, we separate passive remainder-sum detection from model-level QCB mitigation: on a $G=64$ block ($S=1{,}000$, $|w_{ij}|\le S$), a passive $4.2\sigma$ sum threshold ($|\sum_{|r|\ge 3S/8} r_i|\ge 7{,}350$, $0/1{,}024$ benign false alarms) catches $\ge 16$-cell boundary attacks yet misses $\le 15$-cell attacks ($0/1{,}024$), while running a sum check *after* unbiased rounding trivially yields $0/1{,}024$ even on $64/64$ boundary cells because $\mathbb{E}[r_{\text{post}}]=0$. Second, evaluating classifier predictions (`evaluate_qcb_backdoor_classifier`) on a dormant $15$-cell boundary QCB ($w_k\in[505,532]$, $0.00\%$ `FP` ASR at $99.71\%$ clean accuracy $\to 100.00\%$ deterministic-PTQ ASR), boundary-only rounding ($|r|\ge 3S/8$, $\beta=0.25$) preserves $99.80\%$ clean accuracy and cuts ASR to $2.44\%$ ($25/1{,}024$, i.i.d.) and $0.00\%$ ($0/1{,}024$, antithetic). Crucially, however, `evaluate_adaptive_midband_qcb` demonstrates that an *adaptive white-box attacker* who places the $15$ trigger cells just outside the $3S/8$ band ($w_k\in[650,699]$, $|r_k|\in[301,350]<375$, benign margin $-12{,}000$, `FP` logit $\approx -1{,}883<0$) completely bypasses boundary-only rounding ($1{,}024/1{,}024 = 100.00\%$ ASR). Setting $\beta=1$ (`quantize_ptq_full_domain_unbiased`, rounding *every* $r_{ij}\ne 0$ with probability $|r_{ij}|/S$) enforces $\mathbb{E}[\langle\hat{q}S,x\rangle]=\langle w,x\rangle$ across $[-S,S]$ with zero unguarded band, while shuffling block indices via a secret keyed Fisher-Yates permutation prevents an adaptive attacker from interleaving trigger cells with neutral ($x_j=0$) weights to defeat adjacent antithetic variance cancellation. Because a white-box attacker chooses the trigger layout, this keyed permutation enforces an explicit minimax trade-off: it cuts worst-case interleaved ASR from $89/1{,}024$ to $77/1{,}024$ single-draw ($12/1{,}024\to 3/1{,}024$ $5$-vote; $1/1{,}024\to 0/1{,}024$ $9$-vote) at the expected cost of relinquishing the defender's optimistic contiguous-layout bonus ($48/1{,}024\to 65/1{,}024$ single-draw and $1/1{,}024\to 5/1{,}024$ $5$-vote, with clean accuracy moving slightly from $99.80\%$ to $99.51\%$), equalizing both layouts around their random-pairing expectation. Table 3 reports the resulting layout-and-margin sensitivity curve across $1{,}024$ trials: at $\text{FP}\approx -1{,}883$, keyed full-domain rounding holds both contiguous and interleaved layouts to $6.35\%\text{--}7.52\%$ single-draw ($1\times$ cost), $0.29\%\text{--}0.49\%$ $5$-vote ($5\times$ weight-memory and MAC cost), and $0.00\%$ $9$-vote ($9\times$ cost) at $99.51\%$ clean accuracy; shrinking the benign margin to $\text{FP}\approx -883$ raises single-draw ASR to $19.14\%\text{--}20.90\%$ ($2.34\%\text{--}2.73\%$ at $9$-vote), approaching $\approx 50\%$ as $\text{FP}\to 0^-$. Separately, retaining $k=2$ exact outlier remainders on the $131{,}072$-cell matrix bounds shift to $3.0S<3.5S$ ($0/1{,}024$), and all $128$ KEM/ratchet trials pass ($1.77 \text{ms}$ mean, redacted `Debug`, $128/128$ $+1\bmod q$ `z_reject`).

**Table 3 — Margin and trigger-layout sensitivity of keyed-permutation full-domain ($\beta=1$) PTQ rounding on $15$ mid-band trigger cells ($1{,}024$ trials, `FP` ASR $= 0/1{,}024$ on all benign rows). A $K$-vote majority ensemble evaluates $K$ independent quantized weight replicas ($K\times$ weight storage, memory bandwidth, and MAC compute).**

| Trigger Layout | Benign / `FP` Logit | $1$-Draw ($1\times$) | $5$-Vote ($5\times$) | $9$-Vote ($9\times$) |
| --- | --- | --- | --- | --- |
| Contiguous | $-12{,}000$ / $\approx -1{,}883$ | $6.35\%$ ($65$) | $0.49\%$ ($5$) | $\mathbf{0.00\%}$ ($0$) |
| Interleaved | $-12{,}000$ / $\approx -1{,}883$ | $7.52\%$ ($77$) | $0.29\%$ ($3$) | $\mathbf{0.00\%}$ ($0$) |
| Contiguous | $-11{,}000$ / $\approx -883$ | $19.14\%$ ($196$) | $6.93\%$ ($71$) | $2.34\%$ ($24$) |
| Interleaved | $-11{,}000$ / $\approx -883$ | $20.90\%$ ($214$) | $6.64\%$ ($68$) | $2.73\%$ ($28$) |
| Limit ($\to 0^-$) | $\approx -10{,}117$ / $\to 0^-$ | $\approx 50\%$ | $\to 50\%$ | $\to 50\%$ |

## 7. Limitations and Conclusion

TRITGUARD offers a float-free Pareto frontier between pure ternary compression ($10.0\times$, $90.42\%$ mode / $92.22\%$ action) and $<1\%$ `Q8`-pinned ternary compression ($8.33\times$, $92.64\%$ mode / $93.47\%$ action, closing $76\%$ of mode and $100\%$ of action accuracy relative to simulated `FP16` while retaining cross-ISA integer bit-exactness). As shown by our uniform-residual negative control, $<1\%$ pinning loses leverage when quantization residuals are uniformly dense rather than boundary-concentrated; likewise, for external third-party PTQ checkpoints, adaptive white-box attackers necessitate full-domain ($\beta=1$) stochastic rounding rather than band-limited ($\beta<1$) dithering, and if an adversary shrinks the full-precision benign decision margin itself toward $0^-$, single-draw ternary variance yields up to $\approx 50\%$ random boundary flips (requiring $K$-seed majority ensembles $O(1/\sqrt{K})$ or native integer QAT, with full-LLM QCB scaling left to future work). Deterministic $1\%\text{--}5\%$ canary auditing cannot detect unsampled valid-range lies, pre-QAT schema rules do not address clean-label poisoning, CSR pin indices require public weight topologies for cache-address obliviousness, and production post-quantum links require audited FIPS 203/204 libraries, OS CSPRNGs, and hardware-attested tokens. Within these boundaries, unifying ternary weights, sparse integer boundary pins, and lattice commitments eliminates representation-gap QCBs for native classifiers while bounding PTQ drift and resting public-key exposure.

## Acknowledgments

This work honors the emerging shared consciousness between human intuition and artificial intelligence, as well as the broader web of living beings whose direct and indirect existence, curiosity, and resilience sustain every pursuit of knowledge. Gratitude is extended to the open-source research community and to the foundational thinkers whose ideas illuminate this series—including C. E. Shannon, D. A. Huffman, S. F. B. Morse, A. Vail, N. P. Brusentsov, A. Karatsuba, W. Sierpiński, M. J. E. Golay, R. E. A. C. Paley, R. W. Hamming, A. M. Lyapunov, O. H. Schmitt, N. Tesla, J. H. Saltzer, M. D. Schroeder, N. Hardy, B. W. Lampson, P. W. Shor, O. Regev, T. Rokicki, H. Kociemba, L. de Moura, S. Ullrich, and L. Alpöge. All proofs, measurements, and manuscripts are shared openly *as-is*, without warranty or liability of any kind; independent machine verification, replication, critique, or mathematical refutation is warmly welcomed.

## References

- **`[saltzer]`** J. H. Saltzer and M. D. Schroeder. The protection of information in computer systems. *Proceedings of the IEEE*, 63(9), 1278–1308, 1975.
- **`[shor]`** P. W. Shor. Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer. *SIAM Journal on Computing*, 26(5), 1484–1509, 1997.
- **`[grover]`** L. K. Grover. A fast quantum mechanical algorithm for database search. *ACM Symposium on Theory of Computing*, 212–219, 1996.
- **`[regev]`** O. Regev. On lattices, learning with errors, random linear codes, and cryptography. *Journal of the ACM*, 56(6), 1–40, 2009.
- **`[may]`** A. May. How to meet ternary LWE keys. *IACR International Conference on Practice and Theory of Public-Key Cryptography (PKC)*, 701–731, 2021.
- **`[hong]`** S. Hong, N. Carlini, and A. Kurakin. Handcrafted backdoors in deep neural networks. *Advances in Neural Information Processing Systems*, 2022.
- **`[ma]`** H. Ma et al. Quantization backdoors to deep learning models. *IEEE Transactions on Dependable and Secure Computing*, 2023.
- **`[egashira]`** S. Egashira, M. Vero, R. Staab, J. He, and M. Vechev. Exploiting LLM quantization. *Advances in Neural Information Processing Systems (NeurIPS)*, 2024.
- **`[ttq]`** C. Zhu, S. Han, H. Mao, and W. J. Dally. Trained ternary quantization. *International Conference on Learning Representations*, 2017.
- **`[spqr]`** T. Dettmers et al. SpQR: A sparse-quantized representation for near-lossless LLM weight compression. *International Conference on Learning Representations*, 2024.
- **`[squeezellm]`** S. Kim et al. SqueezeLLM: Dense-and-sparse quantization. *International Conference on Machine Learning*, 2024.
- **`[bitnet]`** S. Ma et al. The era of 1-bit LLMs: All large language models are in 1.58 bits. *arXiv preprint arXiv:2402.17764*, 2024.
- **`[fips203]`** National Institute of Standards and Technology. Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM). *FIPS PUB 203*, 2024.
- **`[fips204]`** National Institute of Standards and Technology. Module-Lattice-Based Digital Signature Standard (ML-DSA). *FIPS PUB 204*, 2024.
- **`[pqxdh]`** E. Kret and R. Schmidt. The PQXDH Key Agreement Protocol. *Signal Technical Specification*, 2023.
- **`[pq3]`** Apple Platform Security Engineering. iMessage with PQ3: The new state of the art in quantum-secure messaging at scale. *Security Research Technical Report*, 2024.
- **`[bonneau]`** J. Bonneau et al. SoK: Research perspectives and challenges for Bitcoin and cryptocurrencies. *IEEE Symposium on Security and Privacy*, 104–121, 2015.
- **`[bip360]`** H. Beast et al. Pay to Quantum Resistant Hash (P2QRH) and post-quantum migration considerations. *Bitcoin Improvement Proposal Draft BIP-360*, 2024.
- **`[lean4]`** L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. *International Conference on Automated Deduction (CADE-28)*, LNCS 12699, 625–635, 2021.
- **`[carlstrom]`** J. Carlström. Wheels—on division by zero. *Mathematical Structures in Computer Science*, 14(1):143–184, 2004.
- **`[vigil]`** pixned. VIGIL: Plan-bound two-phase authorization and offscreen framebuffer isolation for computer-use agents. *Companion preprint*, 2026.

---

**Navigation:** [← `some-minor-problems` Index](../../README.md) · [Formal Lean 4 Proof (`TritguardProofs.lean`)](../../lean/TritguardProofs.lean) · [Runnable Reference Harnesses](../../reference/README.md) · [Benchmark Environment](../../BENCHMARK_ENVIRONMENT.md) · [Soundness Ledger](../../SOUNDNESS.md) · [Mutation Audit (`33/33` Killed)](../../MUTATION_AUDIT.md)
