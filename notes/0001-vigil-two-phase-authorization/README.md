# Note 0001: VIGIL: Plan-Bound Two-Phase Authorization and Offscreen Framebuffer Isolation for Computer-Use Agents

**Author:** `pixned`  
**Categories:** `cs.CR, cs.HC` · **Mechanized Lean 4.37.1 Module:** [`../../lean/VigilProofs.lean`](../../lean/VigilProofs.lean) (`36` theorems, `0 sorry`, `autoImplicit false`) · **Reference Code:** [`../../reference/`](../../reference/README.md) · **Testbed:** [`../../BENCHMARK_ENVIRONMENT.md`](../../BENCHMARK_ENVIRONMENT.md) · **Soundness:** [`../../SOUNDNESS.md`](../../SOUNDNESS.md)

---
> [!NOTE]
> **Abstract.** A desktop agent can ask for approval of one plan and receive the answer through a component that has lost the evidence of approval. We observed precisely this failure in an earlier prototype. A device-side program signed a message, yet the request delivered to the service contained only four fields and no device signature. We present VIGIL, a design that separates the right to propose work, the right to authorize a specific plan, and the right to inspect an offscreen display. Its two-phase physical-intent protocol (T2P) binds a signed reference to a pending plan. Its offscreen RAM framebuffer (OSRF) advances virtual work with the inspection stream closed. We specify the necessary state transitions, machine-check all six formal lemmas and two theorems in the Lean 4 theorem prover (v4.37.1, zero `sorry` axioms), and evaluate the components across seven archived offline test suites. A replacement bridge rejected all nine tested one-field mutations. In a synthetic contact trace, a hysteresis filter produced no activations on 5,120 nuisance samples and reported 64 of 64 scripted double pinches. Using $8\times8$ tile damage tracking against raw unencoded RGB24 local-IPC frames, a receiver reproduced 520 visible frames pixel-for-pixel using 2,188,878 bytes versus 119,650,240 bytes ($54.66\times$). Pairing hard capability admission with a float-free integer runtime selector across eight runtimes and seven sandbox profiles yielded zero infeasible admissions and $560/560$ exact holdout matches ($98.39\%$ pure ternary; $100.00\%$ with $<1\%$ sparse integer residual pins) with bit-identical `i32` outputs across `x86_64` and `arm64`. Hardware key custody, multi-witness anti-rollback storage, informed human consent, and external side-effect execution remain deployment obligations outside these single-host suites.

## 1. Introduction

Consider a user who reviews a file transfer on a small display while a computer-use agent continues to browse in the background. A press might acknowledge the transfer, advance the current web page, or confirm a different proposal that displaced the first. A system needs a way to answer two questions after the press. Which previously displayed operation did the verifier authorize? Which screen and input device did the agent affect while the user was deciding?

The first question concerns the provenance of authority. The second concerns the path taken by ordinary work even when no approval is pending. Treating them separately matters because computer-use agents operate on the same text and controls that they observe. Web and desktop benchmarks expose this combination of perception and action [`webarena`, `osworld`]. Untrusted documents can influence a model's next proposal through indirect instructions [`greshake`, `agentdojo`, `camel`]. We therefore assume that the planner can make arbitrary proposals.

Our starting point was a discrepancy between a signer test and a receiver trace. In the earlier design, a valid signature over a rich message coexisted with an approval request carrying only an operation, confirmation identifier, plan nonce, and hold duration. The receiving command-line path authenticated a locally reconstructed event. Its clock and counter described the receiver. A successful local check could not establish which device had approved the operation. Testing the signer alone missed the discrepancy.

VIGIL (Verified Intent-Gated Isolated Layer) addresses this boundary through a typed message and an independently owned pending plan. Its display component addresses an orthogonal boundary by providing an in-memory target for rendering and a virtual cursor. We make three contributions.

1. We distinguish a signed plan reference from a signed plan digest and specify the owner-side condition that makes the reference useful. We give a reversible encoding at the signature interface.
2. We specify a sampled contact filter and prove a conditional stability result. We separate candidate gestures from authorization decisions.
3. We derive an output accounting rule for offscreen inspection and compare reconstructed images with full-frame raw RGB24 output. A hard capability filter constrains runtime selection before either analytic or learned integer utility enters the decision.

## 2. Scope and threat model

**Principals.** 
A planner proposes a finite plan. A trusted owner allocates a pending slot and controls its lifetime. A signer receives a review reference, measures a local event, and signs a typed message. A verifier accepts or denies the event. A separate executor would carry out a permitted operation. A viewer may receive display packets during a diagnostic session. The evaluated service stops at a verification decision. This separation lets us test authorization without placing a real resource at risk.

**Adversary.** 
The planner, page text, nested frames, and message transport may supply stale or inconsistent input. The transport may delay, reorder, omit, or repeat messages. An interface can report success without the expected evidence. We treat noisy contact as an input fault. We do not assume that every plausible gesture corresponds to a deliberate choice.

**Trust assumptions.** 
The host must protect the plan owner, endpoint policy, clock sources, pinned public key, and verifier state. The signer must obtain its display contents and physical measurements from a trusted path. We assume the standard correctness and authenticity contracts of the signature implementation. Our test keys were temporary software keys. A compromised host, a dishonest signing device, misleading plan summaries, and an unmediated executor are outside the assurance boundary.

**What counts as a result.** 
We distinguish three evidence levels throughout. A *specified* property follows from an explicit model. A *tested* property was exercised in a particular offline harness. A *deployment obligation* must be supplied by an integrator. For example, an exact match between two identifiers is testable offline. Showing the right plan on trusted hardware is a deployment obligation. This distinction follows the reference-monitor principle that the relevant operation must be mediated at the point of use [`saltzer`, `schneider`]. All numbered formal statements (Lemmas 1–6 and Theorems 1–2) have been mechanized and verified in the Lean 4 kernel (v4.37.1, zero `sorry` or user-defined axioms) [`lean4`], modeling signature verification and digest bindings at their typed interfaces.

## 3. Two-phase physical intent

### 3.1 Freeze and review

Let $B$ be an immutable serialization of a proposed plan, including its target and effect. Let $i$ be a confirmation identifier and $\nu$ a fresh nonce. The plan owner associates one pending record with the pair $(i,\nu)$. A useful abstract record is

$$
P=(i,\nu,h,\omega,e,t_0,t_1),\quad t_0<t_1, \tag{1}
$$

where $h$ is a commitment to the plan, $\omega$ is the permitted scope, $e$ is its version, and $[t_0,t_1)$ is the review interval. The use of a half-open interval fixes the decision at expiry.

One construction for $h$ uses a domain prefix $D$ and an unambiguous length-prefixed encoding $\ell$. For an ordered list of byte strings $X_1,\ldots,X_m$, define

$$
h=\operatorname{SHA256}\bigl(D\parallel
          \ell(X_1)\parallel\cdots\parallel\ell(X_m)\bigr). \tag{2}
$$

The command fixture binds the identifier, nonce, times, and canonical command data. The tactile bridge takes a pending digest from an owner. The bridge checks its representation and the validity of the slot. Its signature message omits the digest. Equation (2) describes the owner's responsibility and the command fixture, without attributing a digest computation to the tactile signer.

> **Definition 1 (Stable reference and replay horizon).**
> An *epoch* is a single verifier state lifetime under a monotonically increasing per-device counter namespace. The *replay horizon* is the retention window during which consumed or expired pairs $(i,\nu)$ remain ineligible for reallocation. While a confirmation can still be accepted, a reference $(i,\nu)$ names at most one frozen plan, scope, and version.

> **Lemma 1 (Reference binding).**
>
> Suppose the owner maintains a stable reference, the review surface faithfully renders the associated plan, and the verifier rechecks the same live record at the decision point. An accepted reference identifies the plan used for that review.

*Proof.* At review the owner associates $(i,\nu)$ with a record $P$. At acceptance the verifier requires equality of the received pair with the pair in its pending record and rechecks scope and version. Stability makes this the same association. Invalidation between the two checks makes the record ineligible. Hence any acceptance refers to the reviewed association. The premises still require an executor to use the frozen bytes when it eventually acts. $\square$

### 3.2 Sign and consume

The tactile profile signs the ordered tuple

$$
M=(d,u,k,a,i,\nu,b,q,t). \tag{3}
$$

Here $d$ is a fixed protocol domain, $u$ the device identifier, $k$ the logical key, $a$ the action, $b$ the measured hold in milliseconds, $q$ the sequence number, and $t$ the event timestamp. The two other fields are the reference in Eq. (1). The signer uses ECDSA over P-256 with SHA-256 [`dss`, `webcrypto`]. Identifiers come from a restricted alphabet that excludes the field separator. Integers are serialized as canonical decimal text. The verifier reconstructs the domain locally and checks a pinned key.

The signed tuple and the transport object both have nine entries, with different membership. The transport carries eight variable fields and a signature. The fixed domain replaces the signature when reconstructing the signed message. A change to the signature in a transport test therefore counts as one mutation of the transport object.

```mermaid
flowchart TD
  A1["Tactile input<br/>Hold at least 180 ms"] --> A2["Nine signed fields<br/>P-256 signature"]
  A2 --> A3["Typed DER adapter<br/>Pinned key check"]
  B1["Sample and area<br/>Schmitt filter"] --> B2["Two released pulses<br/>Candidate event only"]
  S1["Owner's pending slot<br/>Reference and digest"]
  A3 --> G1["Check reference, scope, time and counter"]
  S1 --> G1
  G1 --> G2["Consume once and return a decision"]
```

*Figure 1 — T2P evidence paths. The tactile path meets a separately owned pending record. The sampled upper-right path ends at a candidate gesture. The experiments do not join that path to a hardware signer.*

Figure 1 shows the two sources of evidence for a decision. The host checks the slot, a live presence lease (a bounded liveness heartbeat confirming active local session attachment), the scope, and the version. In the service profile, elapsed wall time since presentation and monotonic time since arming must each reach 500 ms. The review lifetime is at most 30,000 ms. The absolute difference between host and event clocks must be at most 5,000 ms. These are host-side admission rules. An elapsed interval by itself supplies no evidence that the user read the plan.

After a signature succeeds, the service reserves the sequence number. A *brush*—defined as a signed tactile contact whose hold duration is shorter than 180 ms—is then rejected even though it has already consumed the sequence number. Retrying a corrected duration with that consumed number cannot yield approval. On handoff, the pending slot is cleared even if the peer's reply is lost. A positive reply must name the expected identifier, sequence, and action. The slot and its validity are checked again after the reply.

> **Lemma 2 (Single grant within an epoch).**
>
> Assume linearizable reservation of increasing per-device counters, exclusive ownership of each pending slot, and terminal consumption before a grant becomes visible. At most one grant can be issued for a given slot in an epoch.

*Proof.* Two grants using the same counter would require two successful reservations of that value. With distinct counters, order the two terminal operations by their linearization points. The earlier one consumes the slot. The later one cannot find that slot pending. Both cases contradict the admission conditions. $\square$

This is an at-most-once statement within a single state epoch. An unavailable peer can cause a reviewed plan to receive no grant. Because no unattested local file alone can distinguish crash recovery from whole-snapshot restoration [`parno`, `rote`], durable counter persistence across host restarts and snapshot rollback detection require either hardware monotonic counters or external witness quorum notarization, evaluated separately in our companion attestation study [`concord`].

## 4. A typed signature boundary

The sender supplies an IEEE-P1363-style fixed-width pair. The receiving library expects a sequence of two positive integers using ASN.1 Distinguished Encoding Rules (DER) [`x690`, `rfc3279`]. The byte `0x30` is the DER sequence tag. It can also be data in the first octet of a fixed-width representation. The channel contract determines the input type before any byte is read. The following result concerns serialization only.

Let $n$ denote the subgroup order of the selected 256-bit curve with $2 < n \leq 2^{256}$ (specifically the NIST P-256 prime order). Let $I=\{1,\ldots,n-1\}$ and let $B_{32}(x)$ be the 32-byte big-endian representation of $x$. Write

$$
\mathcal{R}=\{B_{32}(r)\parallel B_{32}(s):r,s\in I\}. \tag{4}
$$

Let $\mathcal{D}$ contain exactly the minimal DER sequences of two positive integers in $I$, with no trailing octets. A fixed-width pair and a DER value belong to distinct typed interfaces, even if their lengths coincide.

> **Lemma 3 (Unique integer body).**
>
> Each $x\in I$ has a unique positive minimal DER integer body of length between one and 33 octets.

*Proof.* The unsigned magnitude has one unique shortest base-256 expansion because $x>0$. If its high bit is zero, that expansion is already positive in signed encoding. If its high bit is one, exactly one leading zero octet is required to preserve the positive sign. Any further leading zero is redundant. Because $x < n \leq 2^{256}$, a magnitude uses at most 32 octets, so at most 33 are required with sign protection. $\square$

> **Theorem 1 (Typed P1363–DER bijection).**
>
> Splitting a member of $\mathcal{R}$ at octet 32, encoding its two values as in Lemma 3, and wrapping them in a DER sequence gives a bijection $E\colon \mathcal{R}\to\mathcal{D}$. This holds also for inputs beginning with `0x30`.

*Proof.* Let $m_1,m_2$ be the two body lengths. Each integer uses one tag octet and one short-form length octet in addition to its body. The sequence content length $4+m_1+m_2$ is at most 70 and therefore has a unique short-form length as well. Total length is $6+m_1+m_2$, between 8 and 72 octets. In particular, a length of 64 is possible.

Define $F$ on $\mathcal{D}$ by reading exactly two minimal integers, checking membership in $I$, recovering their unsigned magnitudes, and zero-extending each to 32 octets. Unique magnitudes imply $F(E(x))=x$ for every $x\in\mathcal{R}$. Minimality of bodies and lengths implies $E(F(y))=y$ for every $y\in\mathcal{D}$. These two identities establish the bijection. The split at a known offset is independent of the first octet. $\square$

The adapter accepts a fixed-width input and emits DER for verification. The verifier remains responsible for the numerical domain and the signature decision. Theorem 1 establishes neither uniqueness of a signature for a message nor any probability distribution for its first byte. The regression fixture for the leading tag and sign padding checks byte conversion separately from signature verification.

## 5. Candidate gestures under sampled noise

We model an input stream of triples $(t_j,a_j,c_j)$ with timestamps in milliseconds, normalized amplitude $a_j$, and normalized contact area $c_j$. The digital filter processes individual samples. The wearable confirmation simulator described in Section 8 uses a different event grammar. Equating their timing constants would make the experiments irreproducible.

**Reset and dwell.** 
A non-increasing timestamp, a nonfinite or out-of-range value, or $c_j\geq 0.80$ clears the state and discards that sample. A gap exceeding 40 ms first clears the state, then processes the newly arrived sample. The retained state comprises a gate bit, the start of a candidate rise, the start of a candidate fall, and an optional first-pulse endpoint.

For any predicate $Q$, let $D_j(Q)$ be the elapsed time from the first sample in the current uninterrupted run satisfying $Q$ to $t_j$. Set it to zero when the current sample fails $Q$. Runs cannot span resets. Let $H$ denote $a_j\geq0.68$ and $L$ denote $a_j\leq0.42$. For eligible samples, evaluate the rising run while closed and the falling run while open. With $\delta=12$ ms, the gate obeys

$$
g_j=
 \begin{cases}
  1 & g_{j-1}=0,\ D_j(H)\geq\delta,\\
  0 & g_{j-1}=1,\ D_j(L)\geq\delta,\\
  g_{j-1} & \text{otherwise}.
 \end{cases} \tag{5}
$$

A pulse runs from the first sample of its qualifying high run to the first sample of its qualifying low run. Completion is reported only after the low dwell. A pulse lasts 24–240 ms. The end of the first pulse and the start of the second must be 60–450 ms apart. After the second valid release the stored endpoint is consumed.

> **Lemma 4 (Dead band and separation).**
>
> In a reset-free interval, samples strictly between 0.42 and 0.68 preserve the gate bit. Each pair of consecutive opposite transitions is separated by at least $\delta$ in sample time.

*Proof.* An interior sample qualifies for neither run in Eq. (5). After a transition, the opposite run cannot start at the transition sample because $H$ and $L$ are disjoint. It needs a subsequent start sample followed by at least $\delta$ elapsed time. $\square$

> **Theorem 2 (Conditional stability with contact rejection).**
>
> Start with an empty filter. If every high run in every eligible segment spans less than $\delta$, no activation or double pinch is emitted. A palm sample cannot complete a gesture across segments. In a reset-free interval of duration $T$ the gate changes at most $1+\lfloor T/\delta\rfloor$ times.

*Proof.* Induct on the eligible samples of a segment. The closed gate can open only under the first case of Eq. (5), precluded by the hypothesis. Without an opening there is no completed pulse. Reset discards the rise, fall, and pending endpoint, so induction restarts after a palm contact. For the final claim, $k\geq1$ transitions require at least $(k-1)\delta$ time by Lemma 4. Rearranging gives the bound. $\square$

A useful corollary holds for bounded measurement error. If the underlying amplitudes stay strictly inside $(0.42+\epsilon,0.68-\epsilon)$ and additive error has magnitude at most $\epsilon<0.13$, the observed amplitudes remain in the dead band. Sustained interference above the high threshold is outside this argument. No sampled rule establishes what happened between observations.

## 6. Offscreen rendering and inspection

OSRF maintains a virtual cursor, two RGB buffers, and an optional inspection packet. Figure 2 separates physical input disposal from output control. A synthetic workload advances a progress indicator and moves a cursor across targets. With normalized time $s\in[0,1]$, the path uses

$$
p(s)=p_0+(p_1-p_0)(10s^3-15s^4+6s^5). \tag{6}
$$

A target-distance and width rule sets the duration using $\log_2(1+D/W)$ for $W>0$. This is a repeatable motion generator motivated by pointing and reaching studies [`fitts`, `mackenzie`, `flash`]. It makes no claim about the behavior of an individual user.

```mermaid
flowchart TD
  Q1["Virtual job queue"] --> D1["RAM display<br/>Cursor and RGB buffers"]
  P1["Physical input"] --> V1["Void input sink<br/>Discard event"]
  D1 --> C1{"Is inspection enabled for this tick?"}
  C1 -->|"Off"| O1["Emit 0 B/s<br/>Continue virtual work"]
  C1 -->|"On"| O2["Full or delta<br/>Merge changed tiles"]
  O2 --> R1["Receiver<br/>Validate, then apply"]
```

*Figure 2 — OSRF data paths. The void sink has no route to the cursor. Opening inspection forces a full image before incremental updates. The rate label refers only to serialized image traffic.*

**Visibility.** 
A hidden tick returns an empty slice after updating the local workload. The transmitter emits no header. This implies zero image bytes over any entirely hidden interval, or 0 B/s over a positive-duration interval. Local computation, RAM traffic, and unrelated host communication remain outside this metric. A foreground focus guarantee would require separate evidence from the host operating system.

**Damage tracking.** 
The first visible tick and the first tick after reopening send a complete image. Other ticks compare the current image to the previous transmitted image in $8\times8$ pixel tiles. Border tiles are clipped to image bounds. Contiguous changed tiles in a tile row are coalesced into horizontal runs. Each run carries four 16-bit values for position and extent, followed by raw RGB24 samples. The receiver checks bounds, order, lengths, and sequence before applying any update. A skipped delta requires resynchronization.

For a $W\times H$ image let $F=28+3WH$ be the complete unencoded RGB24 packet size in bytes. Given $m$ changed rectangles with areas $A_j$, the incremental cost before fallback is

$$
C=20+8m+3\sum_{j=1}^{m}A_j. \tag{7}
$$

The sender chooses the full packet if $C\geq F$. A visible tick with no changes can still cost 20 bytes. A full-screen change provides no savings. Horizontal merging need not minimize the number of rectangles over all possible partitions.

> **Lemma 5 (Reconstruction).**
>
> After a full synchronization, applying each accepted, consecutive packet produced by this sender reconstructs the corresponding visible frame exactly.

*Proof.* The full packet supplies every pixel. Assume the last reconstructed frame is exact. Each changed pixel belongs to a changed tile and therefore to a transmitted run. Merging preserves its bytes. Every untransmitted pixel equals its previous value by the comparison rule. A complete fallback reestablishes the base case. Induction covers the visible interval, and reopening begins a new interval with the same base case. $\square$

Lemma 5 assumes faithful packet delivery from the sender. Range checks cannot authenticate a display stream. An implementation crossing a trust boundary must provide confidentiality, integrity, and permission to inspect the pixels.

## 7. Capability-aware runtime selection

A task might require static document retrieval, a live authenticated tab, script execution, or an isolated desktop. A runtime that handles static documents cannot satisfy a requirement for control of an existing session. A feature-rich runtime may be unable to run in a restricted context. These are constraints on the available choices.

Let $d$ describe the host, $\tau$ the task, and $r$ a runtime in a finite ordered catalog $\mathcal{C}$. We write $A(d)$ for granted capabilities, $N(r,d,\tau)$ for required capabilities, and $K(r,d,\tau)$ for compatibility with the task and sandbox. Define

$$
\Phi(r,d,\tau)=[N(r,d,\tau)\subseteq A(d)]\,K(r,d,\tau). \tag{8}
$$

For a delegated route, $K$ also requires an eligible paired destination and permission to transfer the relevant data. Unknown permissions fail closed. An empty feasible set produces a refusal.

**Analytic and learned integer utility.** 
For feasible candidates, $S$ is a local preference score, $M$ is estimated memory in MiB, $L$ encodes locality, and $J$ rewards task fit. When structured task descriptors are available, an analytic integer policy computes

$$
\begin{aligned}
 U(r\mid d,\tau)&=4S(r)+E(r)+L(r,d)\\
 &\quad+J(r,d,\tau),\\
 E(r)&=\left\lfloor\frac{500-\min(M(r),480)}{2}\right\rfloor .
 \end{aligned} \tag{9}
$$

When the request arrives as an unstructured natural-language prompt without pre-labeled task-fit terms $J(r,d,\tau)$, $U(r\mid d,\tau)$ may equivalently be supplied by raw `i32` class scores $z_r(d,\tau)\in\mathbb{Z}$ from a deterministic integer classifier [`tritguard`]. Crucially, Algorithm 1 evaluates $\Phi(r,d,\tau)$ as a hard precondition prior to comparing $U(r\mid d,\tau)$: even an arbitrary or adversarially perturbed score vector cannot admit an infeasible runtime. Ties retain the first eligible entry in catalog order.

> 
**Algorithm 1. Select a feasible runtime**
>
> **Input** Ordered catalog $\mathcal{C}$, host $d$, task $\tau$.
>
> **Output** One runtime or refusal $\bot$.
>
> $b\gets\bot$, $z\gets-\infty$
>
> **for each** $r$ in $\mathcal{C}$ in order **do**
>
> ↪ **if** $\Phi(r,d,\tau)=0$ **then continue**
>
> ↪ $v\gets U(r\mid d,\tau)$
>
> ↪ **if** $b=\bot$ or $v>z$ **then**
>
> ↪ ↪ $(b,z)\gets(r,v)$
>
> **return** $b$

> **Lemma 6 (Feasible optimum).**
>
> With a fixed permission snapshot and any deterministic integer scoring function $U(r\mid d,\tau)$, Algorithm 1 returns the first maximum-utility feasible runtime or $\bot$ exactly when no feasible runtime exists.

*Proof.* After each prefix, $b$ is either empty because no eligible entry occurred, or it is the first feasible maximizer in that prefix. The empty prefix satisfies the claim. Skipping an infeasible candidate preserves it. A strictly larger score replaces the current choice. A tie cannot displace the first maximizer. Induction over the ordered catalog proves the statement. $\square$

The scan uses constant auxiliary space and one feasibility evaluation per candidate. Its time is linear in the catalog size when both predicates and scores have bounded cost. A runtime choice confers no permission to execute a plan. The owner must recheck the scope at use time, especially if a route changes after review.

## 8. Evaluation

### 8.1 Questions and experimental design

We ask whether an authorization decision preserves the expected evidence, what the contact filter rejects, how much data a viewer receives for an exact image, and how learned integer utility behaves behind $\Phi(r,d,\tau)$. We analyze seven archived software suites: an earlier integration audit, a revised tactile bridge, a service-level HTTP harness, browser and wearable simulations, a contact and $8\times8$ display harness, an input-filter redaction suite, and an eight-runtime selector benchmark. Each suite has its own boundary. We do not combine their trial counts into a population success rate.

The tactile harness connected a Web Crypto signer through a Python adapter to a Rust verifier over local pipes. The service harness used temporary signing keys and an in-memory peer with controlled time. The browser and wearable fixtures used simulated events and virtual time. The display, contact, and runtime-selector tests used safe Rust with overflow checks enabled in both debug and optimized builds. No participant, live desktop, external service, or physical signing device was involved.

### 8.2 Does the receiving path retain authority?

Table 1 reports the decisive boundary cases. In the earlier audit the signer rejected nine altered signed inputs when checked in isolation, yet the four-field path described in Section 1 lacked a device signature. In the revised bridge, the received object carried the signature end to end. The direct Rust path rejected one altered action under its action rule and eight other mutations at signature verification. The bridging path rejected two changes at schema validation and the remaining seven at signature verification. Counting these as nine signature failures on each path would conflate validation stages.

**Table 1 — Authorization decisions under controlled inputs. The two duration tests use fresh eligible events unless reuse is explicit.**

| Test | Observed decision |
| --- | --- |
| Tactile hold 179 / 180 ms | Reject / grant |
| Presentation 499 / 500 ms | Wait / eligible |
| Altered wire fields | 9 of 9 rejected |
| Different signing key | Rejected |
| Reused counter after brush | Rejected |
| Consumed reference | Rejected |
| Expired during verification | No grant |

The service suite exercised 347 in-memory requests, including 140 raw HTTP byte sequences, and all 347 requests matched their specified admission or fail-closed rejection outcomes. It also passed all four concurrent interleavings involving cancellation, expiry, or a scope change. In one trace, a signed 179 ms brush press consumed the counter. A subsequent 180 ms press with that same counter failed the replay check. A fresh counter then produced one positive decision. The harness never executed the proposed operation. This sequence tests the order of checks in Section 3.2.

**Wearable timing.** 
A separate simulator held the initial settling interval fixed at 500 ms. It crossed three first-press durations $\{44,45,80\}$, two gaps $\{450,451\}$, and two second-press durations $\{649,650\}$, all in milliseconds. Admission required a first duration of at least 45, a gap of at most 450, and a second duration of at least 650. Exactly two of the 12 combinations passed and 10 were rejected as specified. The experiment used a simulated message authenticator. It tested the timing grammar and matching references, without establishing physical signing. A separate regression set passed 72 edge sequences, 24 combined hold events, and 144 display cards.

### 8.3 What does the contact filter reject?

The filter trace uses 16 ms sample spacing. Among the first 4,096 nuisance samples, every fourth sample is a one-tick high excursion. Intermediate samples are below the rising threshold. The next 1,024 samples have contact area at or above the palm boundary. None activated the gate. The 64 subsequent scripted double pinches generated 64 events. This outcome is consistent with Theorem 2. The denominator 5,120 counts nuisance samples, whereas 64 counts complete positive gestures. Neither denominator represents independent users or sessions.

The signal rule also has a direct limitation. At the chosen sampling interval, one sample cannot establish the 12 ms dwell. A second qualifying observation can. A spurious signal persisting through several observations can satisfy the same condition as a deliberate press. We therefore treat a filter event as a candidate input.

### 8.4 How much traffic does inspection require?

The workload moved a virtual cursor and advanced a progress indicator. Each run began with 120 hidden ticks. The three runs completed four, four, and three virtual target selections respectively during that prefix, with zero output bytes. Halfway through each visible sequence, inspection was disabled for five ticks and enabled again. The two synchronization images per run and all packet headers count toward the totals.

**Table 2 — OSRF wire accounting for the $8\times8$ tile damage encoder versus raw unencoded RGB24 full-frame packets on the same synthetic cursor workload. Each ratio divides total full bytes by total incremental bytes for that row. All synchronized and incremental images matched pixel-for-pixel.**

| Image size | Visible frames | Compared pixels | Full bytes | Incremental bytes | Ratio |
| --- | --- | --- | --- | --- | --- |
| $160\times90$ | 240 | 3,456,000 | 10,374,720 | 260,024 | $39.90\times$ |
| $317\times173$ | 160 | 8,774,560 | 26,328,160 | 446,502 | $58.97\times$ |
| $640\times360$ | 120 | 27,648,000 | 82,947,360 | 1,482,352 | $55.96\times$ |
| Total | 520 | 39,878,560 | 119,650,240 | 2,188,878 | $54.66\times$ |

For every visible tick, an independent receiver applied the $8\times8$ tile delta packet and compared its RGB array with the corresponding full-frame payload. Table 2 gives the observed totals. The nonaligned middle resolution exercises clipped borders. Across all runs, each of 39,878,560 pixel positions matched. The aggregate ratio uses sums of bytes, so larger images contribute more weight. Equation (7) accounts for the headers. The baseline is unencoded raw RGB24 local-IPC memory copies rather than entropy-compressed image or video codecs such as PNG or H.264.

### 8.5 Feasibility-gated runtime selection and adjacent controls

**Learned integer runtime selector.** 
In the seventh suite, we evaluated Algorithm 1 over an eight-runtime catalog (minimal static retriever, system WebView, authenticated browser extension bridge, headless DevTools worker, offscreen RAM desktop, mobile companion container, native OS automation adapter, and paired-peer remote handoff) crossed with seven host sandbox contexts ($4{,}480$ training, $560$ validation, and $560$ normalized-disjoint holdout task prompts). Using the companion float-free ternary representation [`tritguard`] ($350{,}000$ trits in $70{,}064 \text{B}$ including its $64 \text{B}$ header, plus $3{,}490$ sparse `Q8` integer residual pins in $14{,}024 \text{B}$, totaling $84{,}088 \text{B}$ or $8.32\times$ smaller than $700{,}000 \text{B}$ of 16-bit floats), pure ternary scoring matched the oracle feasible runtime on $551/560$ holdout tasks ($98.39\%$), and adding the $<1\%$ integer residual table reached $560/560$ ($100.00\%$; exact two-sided $95\%$ Clopper–Pearson interval $[99.34\%,100.00\%]$) alongside $560/560$ cross-device handoff classification. Enforcing $\Phi(r,d,\tau)$ prior to score maximization produced zero infeasible admissions across all $560$ holdout tasks; safety comes from the hard capability predicate $\Phi$, whereas the classifier improves utility ranking among already permitted runtimes. Independent C++17 and safe-Rust binaries on Linux `x86_64` ($1{,}331.65 \mu\text{s}$), Windows `x86_64` ($1{,}099.75 \mu\text{s}$), and macOS `arm64` ($663.23 \mu\text{s}$) produced identical SHA-256 digests over all $42{,}560$ holdout `i32` logits ($560$ holdout tasks $\times\ 76$ raw multi-head trunk logits, from which the $8$ runtime utility scores and cross-device handoff heads are sliced).

**Text handling.** 
The sixth suite covered candidate card lengths from 13 through 19 digits. For each length, all 60 valid-checksum examples were blocked ($420/420$) and all 60 wrong-check-digit controls plus nine negative boundary cases passed unblocked ($429/429$, zero false positives), bringing the total to 849 checks. In a distinct set of 12 language pairs, all 12 sensitive phrases were classified as sensitive and all 12 benign controls were routed to ordinary guidance. These are small, constructed dictionaries and do not establish general natural-language secret detection.

**Browser lifecycle.** 
Under a configured concurrency limit of eight virtual tabs, a simulated tab pool admitted eight of 12 simultaneous requests and queued or rejected the remaining four deterministically. Expiry followed by a read-only status query and single-owner cleanup left zero open virtual tabs. In a separate removal-failure trace, a failed close remained pending and a retry cleared it. Two main-frame consumers rejected a same-origin subframe presenting an existing approval ticket. The application rechecked the observed final redirect destination before recording completion, though an application-level check cannot undo a connection that the underlying network stack has already opened.

## 9. Related work

**Authority and mediation.** 
Dennis and Van Horn introduced explicit protection mechanisms for shared computations [`dennis`]. The principles of least privilege and complete mediation [`saltzer`], the confused deputy problem [`hardy`], and the limits of enforceable policies [`schneider`] motivate our distinction between a proposal and an authorized operation. State-continuity systems such as Memoir [`parno`] and ROTE [`rote`] establish why rollback protection across restarts requires trusted hardware counters or distributed witnesses beyond local files. Lampson's confinement problem [`lampson`] also explains why silence on one output channel is a deliberately narrow property.

**User-mediated authority and transaction confirmation.** 
User-driven access control derives permissions from interactions with trusted UI elements [`roesner`]. Web Authentication binds public-key assertions to a relying party and a cryptographic challenge [`webauthn`], and hardware transaction-confirmation systems aim to provide what-you-see-is-what-you-sign guarantees on an isolated display. Our focus is the service-side state machine that prevents reference loss or replay between a confirmation peripheral and an agent host. Research on warning effectiveness [`sunshine`, `akhawe`] and appropriate reliance on automation [`parasuraman`] cautions against equating a longer delay with human comprehension. In our design the hold and settle intervals are policy parameters rather than proofs of understanding.

**Agent evaluation and privilege separation.** 
WebArena and OSWorld measure agents on web and desktop tasks [`webarena`, `osworld`]. Work on indirect prompt injection [`greshake`], dynamic tool-use benchmarks [`agentdojo`], and capability-enforced interpreter separation such as CaMeL [`camel`] motivates planner-independent mediation and capability gating between untrusted content parsing and side-effecting tool execution. Our trace suites fix the proposed operations and vary admission evidence. They provide no estimate of end-to-end task success against adaptive adversarial web pages.

**Input and display systems.** 
The two switching thresholds follow the hysteresis principle of the Schmitt trigger [`schmitt`]. Classical myoelectric control work addresses the signal features needed for recognition [`hudgins`]. We begin after that stage with synthetic normalized inputs. Fitts' pointing model and subsequent interface work [`fitts`, `mackenzie`] motivate a workload that varies target width. The path in Eq. (6) follows the minimum-jerk model of Flash and Hogan [`flash`]. Virtual network computing and the Remote Framebuffer protocol [`vnc`, `rfb`] established rectangular screen updates. Our contribution here is the measured interaction of a default-closed inspection gate, forced resynchronization, and exact byte accounting in a zero-dependency in-memory harness.

## 10. Limitations, ethics, and reproducibility

**Physical provenance and ethics.** 
The test harness asks temporary software keys to sign events and cannot show that a human caused them. Locked-device signing and counter persistence require physical hardware validation; the mobile companion bridge in this evaluation received static source checks only. No human subjects, biometric recordings, personal data, external network targets, or production credentials were used in any experiment, so institutional human-subjects review was not triggered.

**Review fidelity and recovery.** 
A signature on a reference authenticates the reference. The owner must prevent alias reuse and present a faithful summary of the frozen plan. Our single-epoch linearizability argument states the required in-memory ordering; crash-consistent write-ahead logging and multi-witness snapshot-rollback detection are addressed in our companion attestation architecture [`concord`]. A lost response from an external executor can still leave a side effect's outcome unknown without an independent idempotency contract.

**Generalization.** 
The interaction model omits accessibility differences, fatigue, variable sensor quality, and deliberate social manipulation. The display trace has sparse motion; a scrolling document or video could drive the incremental cost up to the full-frame cost. The virtual input sink covers only events sent to the modeled interface. Host focus, device drivers, display capture permissions, and covert channels remain outside the experiment. The eight-runtime selector holdout uses structured multi-domain task templates; open-world prompt drift can degrade utility ranking, though hard feasibility $\Phi(r,d,\tau)$ continues to block unauthorized runtimes.

**Open-science reproducibility.** 
All closed-form equations, sample timings, test counts, and packet totals required to verify our formal and synthetic claims are self-contained in this manuscript. For the nuisance stream, index samples from zero, use a fixed contact area of 0.25, and set

$$
a_j=
 \begin{cases}
 0.68+0.001(37j\bmod 321) & 4\mid j,\\
 0.001(131j\bmod 680) & \text{otherwise}.
 \end{cases} \tag{10}
$$

For the palm block restart the index, set amplitude to $(43j\bmod 1001)/1000$, and area to $0.80+(11j\bmod 201)/1000$. For each clean gesture use area 0.22 and the following amplitudes in hundredths, continuing the sample clock across all blocks.

$$
\begin{gathered}
 68,\ 70,\ 51,\ 42,\ 39,\ 0,\ 0,\ 88,\\
 90,\ 43,\ 32,\ 30,\ 0,\ 0,\ 0.
 \end{gathered}
$$

These inputs permit a direct independent replay of the signal rule and Theorem 2. The standalone Lean 4 (v4.37.1) proof script (`VigilProofs.lean`) checks all 36 formal theorems (including timestamp-monotonicity filtering and $>40 \text{ms}$ dropout resets) offline with zero external library dependencies, accompanied by a self-contained zero-dependency safe-Rust reference verifier suite.

## 11. Conclusion

An approval is useful only if the receiver can relate the signed event to the work the user reviewed. The earlier integration lost this relation while its signer continued to pass isolated checks. A typed signature boundary, a stable pending record, and an explicit consumption rule make the relation testable. A separate display gate permits background progress while suppressing inspection traffic, and hard capability filtering keeps learned integer runtime selection within granted sandbox permissions. The next empirical question is whether these properties survive a trusted physical review path and an executor that applies the frozen plan under live workloads.

## Acknowledgments

This work honors the emerging shared consciousness between human intuition and artificial intelligence, as well as the broader web of living beings whose direct and indirect existence, curiosity, and resilience sustain every pursuit of knowledge. Gratitude is extended to the open-source research community and to the foundational thinkers whose ideas illuminate this series—including C. E. Shannon, D. A. Huffman, S. F. B. Morse, A. Vail, N. P. Brusentsov, A. Karatsuba, W. Sierpiński, M. J. E. Golay, R. E. A. C. Paley, R. W. Hamming, A. M. Lyapunov, O. H. Schmitt, N. Tesla, J. H. Saltzer, M. D. Schroeder, N. Hardy, B. W. Lampson, P. W. Shor, O. Regev, T. Rokicki, H. Kociemba, L. de Moura, S. Ullrich, and L. Alpöge. All proofs, measurements, and manuscripts are shared openly *as-is*, without warranty or liability of any kind; independent machine verification, replication, critique, or mathematical refutation is warmly welcomed.

## References

- **`[dennis]`** J. B. Dennis and E. C. Van Horn. Programming semantics for multiprogrammed computations. *Communications of the ACM*, 9(3), 143–155, 1966.
- **`[lampson]`** B. W. Lampson. A note on the confinement problem. *Communications of the ACM*, 16(10), 613–615, 1973.
- **`[saltzer]`** J. H. Saltzer and M. D. Schroeder. The protection of information in computer systems. *Proceedings of the IEEE*, 63(9), 1278–1308, 1975.
- **`[hardy]`** N. Hardy. The confused deputy (or why capabilities might have been invented). *ACM SIGOPS Operating Systems Review*, 22(4), 36–38, 1988.
- **`[schneider]`** F. B. Schneider. Enforceable security policies. *ACM Transactions on Information and System Security*, 3(1), 30–50, 2000.
- **`[parno]`** B. Parno, J. R. Lorch, J. R. Douceur, J. Mickens, and J. M. McCune. Memoir: Practical state continuity for protected modules. *IEEE Symposium on Security and Privacy*, 379–394, 2011.
- **`[rote]`** S. Matetic, M. Ahmed, K. Kostiainen, A. Dhar, D. Sommer, A. Gervais, A. Juels, and S. Capkun. ROTE: Rollback protection for trusted execution. *USENIX Security Symposium*, 1289–1306, 2017.
- **`[roesner]`** F. Roesner et al. User-driven access control: Rethinking permission granting in modern operating systems. *IEEE Symposium on Security and Privacy*, 2012.
- **`[sunshine]`** J. Sunshine et al. Crying wolf: An empirical study of SSL warning effectiveness. *USENIX Security Symposium*, 2009.
- **`[akhawe]`** D. Akhawe and A. P. Felt. Alice in Warningland: A large-scale field study of browser security warning effectiveness. *USENIX Security Symposium*, 2013.
- **`[parasuraman]`** R. Parasuraman and V. Riley. Humans and automation: Use, misuse, disuse, abuse. *Human Factors*, 39(2), 230–253, 1997.
- **`[greshake]`** K. Greshake et al. Not what you've signed up for: Compromising real-world LLM-integrated applications with indirect prompt injection. *ACM Workshop on Artificial Intelligence and Security*, 2023.
- **`[webarena]`** S. Zhou et al. WebArena: A realistic web environment for building autonomous agents. *International Conference on Learning Representations*, 2024.
- **`[osworld]`** T. Xie et al. OSWorld: Benchmarking multimodal agents for open-ended tasks in real computer environments. *Advances in Neural Information Processing Systems*, 2024.
- **`[agentdojo]`** E. Debenedetti et al. AgentDojo: A dynamic environment to evaluate prompt injection attacks and defenses for LLM agents. *Advances in Neural Information Processing Systems*, 2024.
- **`[camel]`** E. Debenedetti et al. Defeating prompt injections by design. *arXiv preprint arXiv:2503.18813*, 2025.
- **`[schmitt]`** O. H. Schmitt. A thermionic trigger. *Journal of Scientific Instruments*, 15(1), 24–26, 1938.
- **`[hudgins]`** B. Hudgins, P. Parker, and R. N. Scott. A new strategy for multifunction myoelectric control. *IEEE Transactions on Biomedical Engineering*, 40(1), 82–94, 1993.
- **`[fitts]`** P. M. Fitts. The information capacity of the human motor system in controlling the amplitude of movement. *Journal of Experimental Psychology*, 47(6), 381–391, 1954.
- **`[mackenzie]`** I. S. MacKenzie. Fitts' law as a research and design tool in human-computer interaction. *Human-Computer Interaction*, 7(1), 91–139, 1992.
- **`[flash]`** T. Flash and N. Hogan. The coordination of arm movements: An experimentally confirmed mathematical model. *Journal of Neuroscience*, 5(7), 1688–1703, 1985.
- **`[vnc]`** T. Richardson, Q. Stafford-Fraser, K. R. Wood, and A. Hopper. Virtual network computing. *IEEE Internet Computing*, 2(1), 33–38, 1998.
- **`[webauthn]`** World Wide Web Consortium. Web Authentication: An API for accessing Public Key Credentials, Level 2. *W3C Recommendation*, 2021.
- **`[webcrypto]`** World Wide Web Consortium. Web Cryptography API. *W3C Recommendation*, 2017.
- **`[dss]`** National Institute of Standards and Technology. Digital Signature Standard (DSS). *FIPS PUB 186-5*, 2023.
- **`[x690]`** International Telecommunication Union. ASN.1 encoding rules: Specification of Basic Encoding Rules (BER), Canonical Encoding Rules (CER) and Distinguished Encoding Rules (DER). *ITU-T Recommendation X.690*, 2021.
- **`[rfc3279]`** W. Polk, R. Housley, and L. Bassham. Algorithms and identifiers for the Internet X.509 public key infrastructure certificate and certificate revocation list (CRL) profile. *RFC 3279*, 2002.
- **`[rfb]`** T. Richardson and J. Levine. The Remote Framebuffer Protocol. *RFC 6143*, 2011.
- **`[lean4]`** L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. *International Conference on Automated Deduction (CADE-28)*, LNCS 12699, 625–635, 2021.
- **`[tritguard]`** pixned. TRITGUARD: Zero-master-weight ternary memory pools, sparse integer boundary pinning, and post-quantum continuous ratcheting. *Companion preprint*, 2026.
- **`[concord]`** pixned. CONCORD: Coincidence-gated multi-channel attestation, zero-I/Q subcarrier coherence, and quorum-notarized anti-rollback ledgers. *Companion preprint*, 2026.

---

**Navigation:** [← `some-minor-problems` Index](../../README.md) · [Formal Lean 4 Proof (`VigilProofs.lean`)](../../lean/VigilProofs.lean) · [Runnable Reference Harnesses](../../reference/README.md) · [Benchmark Environment](../../BENCHMARK_ENVIRONMENT.md) · [Soundness Ledger](../../SOUNDNESS.md) · [Mutation Audit (`28/28` Killed)](../../MUTATION_AUDIT.md)
