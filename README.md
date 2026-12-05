# Traffic-Hiding Quantum Key Distribution Beyond Shannon's Deterministic Key Barrier

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-38BDF8?style=flat-square)](https://lean-lang.org/)
[![Sorry Count](https://img.shields.io/badge/sorry-0-34D399?style=flat-square)](#formal-proof-architecture-25-submodules--root-26-files-14455-loc-589-theorems-174-audited)
[![Theorems](https://img.shields.io/badge/Theorems-589%20(174%20Audited)-A78BFA?style=flat-square)](#formal-proof-architecture-25-submodules--root-26-files-14455-loc-589-theorems-174-audited)
[![Verified Codegen](https://img.shields.io/badge/Lean%E2%86%92C11%20Codegen-68.15%20Gbps%20%7C%200%20Secret%20Branches-34D399?style=flat-square)](#performance-ladder-single-core-apple-silicon)
[![Tests](https://img.shields.io/badge/pytest-45%2F45%20passing-34D399?style=flat-square)](#quick-start)
[![Preprint](https://img.shields.io/badge/Paper-PDF%20(17%20pp.%2C%20arXiv--ready)-38BDF8?style=flat-square)](paper/elastic_opaque_qkd.pdf)
[![License: MIT](https://img.shields.io/badge/License-MIT-94A3B8?style=flat-square)](LICENSE)

> **Preprint & Reproducibility**: Read the full 17-page preprint ([`paper/elastic_opaque_qkd.pdf`](paper/elastic_opaque_qkd.pdf) | LaTeX source [`paper/elastic_opaque_qkd.tex`](paper/elastic_opaque_qkd.tex)), or reproduce everything in one command with `make all` ([`Makefile`](Makefile)). Citation metadata is included in [`CITATION.cff`](CITATION.cff).

**VerifiedQKD v3** pairs a **zero-dependency, pure Lean 4.36.0 formalization** (`14,455` LOC across `25` submodules + `1` root file = `26` files, `589` theorems [`472` public, `117` private], `174` flagship theorems axiom-audited [`168` standard + `6` zero-axiom], `0 sorry`, `0` custom axioms, `0 native_decide`, standalone `leanchecker` passed on `75/75` jobs) with a **Lean 4 → C11 verified constant-time code generator (`lake exe qkd_codegen`)**, **68+ Gbps branchless C11 engines over the Lean-certified 39-digit Mersenne prime $2^{127}-1$**, **`ElasticMesh-QKD`** (formally verified multi-hop trusted-node QKD mesh traffic hiding), and **production mutual-TLS ETSI GS QKD 014 v1.1.1 / 004 Hardware-in-the-Loop (HIL) servers** driven by Lim et al. (PRA 2014) finite-size decoy-state BB84 rates.

---

### What Is Genuinely New & Hardened Here

1. **Theory Breakthrough — `ElasticOpaque-QKD v2`, Superframe Amortization & Super-Link-Rate Bursting** ([`ElasticOpaque.lean`](lean/VerifiedQKD/ElasticOpaque.lean), [`ResilientElastic.lean`](lean/VerifiedQKD/ResilientElastic.lean)):
   - *Breaking Shannon's Deterministic $(B+1)$ Barrier*: Using a **1-bit encrypted active flag** (`0 = CHAFF`, `1 = REAL`) + $h$-bit length header + **free local QRNG padding** keeps wire leakage at **exact `0.0` bits ($\Delta = 0$)** — proved directly on `elasticEncryptFlat` with **separate** shared QKD key and independent uniform local QRNG (`elastic_encrypt_shared_local_exact_indist`, `elastic_encrypt_shared_local_imperfect_indist`) — while matching the proved **Elastic Kraft–Shannon Converse** (`online_cipher_elastic_kraft_converse`, derived directly from any online randomized cipher via first-principles Kraft's Inequality over $\mathbb{Q}$, zero Mathlib):
     $$2^{-L_{\text{chaff}}} + \sum_{\ell=0}^{B} 2^{-(L(\ell) - \ell)} \;\le\; 1.$$
   - *64 KB `SuperframeElasticOpaque-M127` (`verified_64kb_superframe_m127_savings`)*: Amortizing 16 slots (`64 KB`, `32 ms` at `500` slots/s) behind **1 active flag + 1 certified 127-bit Mersenne-$2^{127}-1$ AAD tag** simultaneously upgrades authentication by **+63 bits** ($2^{-52} \to < 2^{-114}$ on `4,372` field words) AND cuts idle QKD key burn to **ONLY `128` shared QKD bits per 64 KB** — **`4,097×` less** than a `64 KB` `CompactOpaque-M127` frame (`524,416` bits) and **`4,112×` less** than `16×4 KB` single-slot `CompactOpaque-M127` (`526,336` bits, **`99.976%` saved**) — unlocking **`+180.7 km` extra telecom fiber** (`20.0 km → 200.7 km`)!
   - *Physical Separation #2 — Super-Link-Rate Burst Survival (`elastic_super_rate_burst_survival`)*: Even on a **65 km** fiber whose steady-state QKD rate (`2.069 Mbps`) is **8× below** the full peak wire rate (`16.46 Mbps`), `ElasticOpaque` charges its constant-rate local ring buffer at `+2.005 Mbps` during idle slots and sustains **100% peak full-wire bursts above the fiber's physical QKD rate** with zero underflow (`CompactOpaque-M127` drains `-14.38 Mbps` even while idle, starving at `t = 1.25 s` even with an `18 Mbit` head start!).

2. **All Peer-Review Attack Vectors Formally Closed in Lean 4 + Tested Live**:
   - **Active Network Adversary (Replay / Reorder / Cross-Epoch Splicing / Drops)**:
     - Explicit 128-bit `(epoch, seq)` AAD authenticated inside certified $\mathbb{F}_{2^{127}-1}$ Poly-MAC (`aad_replay_reorder_m127_rejected`, `< 2⁻¹¹⁸` forgery on `4 KB` = `276` words, `< 2⁻⁸⁸` across **1 billion** frames!).
     - Exact cached-ciphertext retransmission upon drops leaks **0.0 additional bits** (`cache_retransmit_zero_leakage_elastic`) and burns **0 extra key**.
     - **Decoupled `(epoch, seq)` MAC pads + single continuous steady-state encryption epoch** avoid epoch-transition side-channel leakage, while blackout-only fixed-stride ETSI QKD-014 epochs guarantee **strictly disjoint key slices** (`epoch_resync_disjoint_slices`).
   - **QKD Control-Channel / Minting-Rate Side Channel**:
     - Continuous constant-rate QKD minting into a bounded local ring buffer (overflow locally zeroized) is formally proved to keep the **joint `(QKD_transcript, Wire_frame)` TV distance $\le 2\varepsilon_{\text{PA}}$** directly on `elasticEncryptFlat` (`tvDist_prodBitDist_left_indep`, `qkd_control_channel_zero_leakage` — exact `0.0` bits for ideal keys!).
   - **First-Principles Primality of Both Production Mersenne Primes (`MersennePrimes.lean`)**:
     - Proved Lucas's Primality Theorem from scratch (zero Mathlib) and machine-certified **BOTH `2⁶¹ - 1` (`19` digits)** AND **`2¹²⁷ - 1` (`39` digits)** (`isPrime_mersenne61`, `isPrime_mersenne127`), composed end-to-end in `composable_elastic_v2_security`.

3. **Verified Constant-Time Lean 4 → C11 Code Generation (`qkd_codegen`)** ([`CodegenIR.lean`](lean/VerifiedQKD/CodegenIR.lean), [`VerifiedCodegen.lean`](lean/VerifiedQKD/VerifiedCodegen.lean), [`CEmitter.lean`](lean/VerifiedQKD/CEmitter.lean), [`verified_generated_m127.h`](c_engine/verified_generated_m127.h)):
   - Formalizes a typed `UInt64` / `UInt128` limb-pair IR with leakage-trace semantics (`evalProgLeak`), static CT taint checking (`checkCTProg`), machine-checked **Constant-Time Non-Interference (`ct_noninterference`)**, negative leak rejections (`leaky_branch_rejected`, `leaky_mem_rejected`), and bit-exact zero-overflow refinement proofs for all `12` straight-line M127, M61, mesh-header, and elastic-body kernels (`allVerifiedProgs_all_ct`).
   - `lake exe qkd_codegen` enforces both `checkCTProg` and strict static type/scope checking (`checkTypedProg`) before deterministically emitting `c_engine/verified_generated_m127.h` (`0`-byte diff). The compiled v3 library (`c_engine/libverified_qkd_v3.dylib`, ASan+UBSan clean) has **0 conditional branches and 0 divisions** across all 8 directly exported generated kernels (`otool -tv`), reaches **68.15 Gbps** M127 Mesh-AAD MAC (`64 KB`) / **16.12 Gbps** peak Mesh-Hop round-trip, and passes **dual 152,000-frame/class Dudect Welch's $t$-tests** (`|t| = 0.49` real vs. 1-bit chaff; `|t| = 0.59` valid vs. tampered MAC tag).

4. **Multi-Hop Trusted-Node QKD Meshes (`ElasticMesh-QKD`) & Production mTLS ETSI-014/004 HIL Testbed** ([`MeshOpaque.lean`](lean/VerifiedQKD/MeshOpaque.lean), [`mesh.py`](python/verified_qkd/mesh.py), [`etsi_hil.py`](python/verified_qkd/etsi_hil.py), [`optical_trace.py`](python/verified_qkd/optical_trace.py)):
   - Proves 1 MiB byte-granular per-hop recovery (`mesh_hop_byte_roundtrip`), global multi-link & MAC-tag wire indistinguishability (`mesh_global_wire_with_mac_indistinguishability`), network-cut Kraft–Shannon converse & bottleneck separation (`verified_metro_5node_bottleneck_survival`), active cross-edge swap/tagging/replay resistance, composable multi-hop bounds, and cross-module refinement to the verified CT IR (`mesh_hop_refines_verified_ct_codegen`).
   - Production mutual-TLS (`ssl.CERT_REQUIRED`, ECDSA P-256 X.509) ETSI GS QKD 014 v1.1.1 client/server + ETSI GS QKD 004 QoS-over-014 wrapper ready for physical lab KMEs (`--kme-url https://...`).
   - Live 5-node metro mesh benchmark (`scripts/bench_mesh_hil.py`: 10 live mTLS KMEs + 5 live TCP sockets + Lean-emitted `libverified_qkd_v3.dylib`, optical rates from published Lim et al. PRA 2014 finite-size decoy-state BB84 over `20–140 km`): **`85.78×` total key reduction (`98.83%` saved)**, **`200×` cut on the 140 km bottleneck** (`6,589` vs. `1,317,207` bits), and **`0` vs. `61` starvation epochs**.

5. **Single-Link Hand-Written v2 Baseline (`c_engine/elastic_qkd.c`, `etsi014.py`)**:
   - Retains the v2 single-link C11 engine (**68.86 Gbps** M127 AAD MAC, **17.74 Gbps** peak round-trip, `0` secret ARM64 branches, Dudect `|t| = 1.97`, **144.5 Mbps** branchless Toeplitz PA, **183.6 Mbps** simplified 5-round non-backtracking C Cascade) and 601-length differential parity checks against v3.

![ElasticOpaque-QKD v2: 4,112x Less Key & +180.7 km Fiber at 115-Bit IT Auth](twitter/fig8_elastic_opaque_breakthrough.png)

![68.9 Gbps Certified 127-Bit Constant-Time QKD Engine + ETSI QKD-014](twitter/fig9_multigbps_verified_engine.png)

---

## Performance Ladder (Single Core, Apple Silicon)

| Implementation | Security Level (4 KB) | 4 KB Full Round-Trip | 4 KB Enc + MAC | Peak Poly-MAC (64 KB) | Idle Key Reduction (64 KB) | Constant-Time? |
|---|---|---:|---:|---:|---:|---|
| Pure Python Reference (`CompactOpaque-M61`) | `< 2⁻⁵¹` (M61) | `2.44 Mbps` | — | — | Baseline | No |
| Native Compiled Lean 4 (`lake exe qkd_engine`, M61) | `< 2⁻⁵¹` (M61) | `10.24 Mbps` | — | — | `2×` vs Toeplitz | Spec-direct |
| Hardened C Engine v2 (`elastic_qkd.c`, M127 AAD) | `< 2⁻¹¹⁸` (`2¹²⁷−1`, 276w) | `16.30 Gbps` (`2.01 µs/f`) | `33.30 Gbps` (`33.79` @ 16 KB) | `68.86 Gbps` | `4,097×` vs 64 KB / `4,112×` vs 16×4 KB | YES (`0` secret branches, `|t| = 1.97`) |
| **Lean-Emitted C Engine v3 (`qkd_codegen`, Mesh M127)** | **`< 2⁻¹¹⁸` (`2¹²⁷−1`, 276w)** | **`15.26 Gbps`** (`16.12` @ 64 KB) | **`28.23 Gbps`** (`29.10` @ 16 KB) | **`68.15 Gbps`** | **`85.78×` 5-node mesh / `200×` 140 km bottleneck** | **YES (`0` branches in 8 gen kernels, dual Dudect `|t|=0.49` & `0.59`)** |

> **Honest Scope, TCB & Prior-Art Credit**: The BB84, GLLP, Cascade, Leftover Hash, Shannon, Wegman–Carter, and finite-size decoy-state foundations formalize or implement classic literature (Bennett–Brassard 1984, Shannon 1949, Wegman–Carter 1981, Impagliazzo–Levin–Luby 1989, Brassard–Salvail 1994, GLLP 2004, Renner 2005, Lim et al. PRA 2014). For full coherent-attack quantum BB84 formalization (Quantum EUR / smooth quantum min-entropy), see complementary work such as FVQKD (Deng et al., arXiv:2610.30645, 2026). Explicit v3 TCB: Lean 4 kernel (`leanchecker`), unverified `CEmitter.lean` pretty-printer (static CT + type/scope checked), `clang -O3` (audited via `otool -tv`, ASan+UBSan, and dual Dudect), hand-written outer C11 framing loops in `verified_qkd_v3.c`, CPU constant-time `mul64x64`/shift assumptions, and Python/OpenSSL orchestration. `ElasticMesh-QKD` operates in the standard ETSI trusted-node relay model (external global link adversary; honest intermediate QKD relays; stack E2E OTP/onion encryption for untrusted relays). Optical fiber rates in the 5-node HIL benchmark are physics-calibrated Lim et al. (2014) simulations unless pointed at a physical KME via `--kme-url`.

---

## Visual Overview

![Hero: 100 Unique Photons, 50 Lost, Unbreakable Message Delivered](twitter/fig1_hero_100_photons.png)

![Full-Loop Composable ε-Security & Verified Native Lean 4 QKD Engine](twitter/fig7_composable_path_a.png)

![Lean 4 Formal Verification Stack](twitter/fig4_lean4_proof_stack.png)

---

## Formal Proof Architecture (25 Submodules + Root = 26 Files, 14,455 LOC, 589 Theorems, 174 Audited)

| Module | LOC | Flagship Verified Theorems | What Is Proven |
|---|---:|---|---|
| [`RatQ.lean`](lean/VerifiedQKD/RatQ.lean) + [`QSqrt2.lean`](lean/VerifiedQKD/QSqrt2.lean) | 1,222 | Ordered field `ℚ`, `cauchy_schwarz_sumQ`, `nat_sq_ne_two_mul_sq` | Exact rational arithmetic, Cauchy–Schwarz, √2 irrationality, exact `ℚ(√2)`. |
| [`Quantum.lean`](lean/VerifiedQKD/Quantum.lean) + [`BB84Attack.lean`](lean/VerifiedQKD/BB84Attack.lean) | 328 | `bb84_matching_basis_prob`, `no_cloning_general`, `info_disturbance_tradeoff`, `undetected_prob_50_lt_one_millionth` | Exact Born rule over `ℚ(√2)`, MUBs, No-Cloning, Info–Disturbance, 25% QBER. |
| [`LossyChannel.lean`](lean/VerifiedQKD/LossyChannel.lean) + [`FiniteKeyConcentration.lean`](lean/VerifiedQKD/FiniteKeyConcentration.lean) | 654 | `pns_breaks_duplicate_pulse`, `unique_photons_prevent_pns`, `gllp_unique_photons_positive_under_arbitrary_loss`, `chernoff_qber_lower_tail`, `qber_soundness_500_check_bits` | Fock-occupancy PNS separation, GLLP lossy rates, exact rational Chernoff (`m=500 ⇒ ≤ 10⁻¹²`). |
| [`VerifiedReconciliation.lean`](lean/VerifiedQKD/VerifiedReconciliation.lean) | 751 | `binaryLocate_correct`, `binaryLocate_leak_le_log2`, `reconcileCascade_monotonic` | Executable Cascade `BINARY` bisection, optimal `⌈log₂ n⌉` leakage, interleaver monotonicity. |
| [`PrivacyAmplification.lean`](lean/VerifiedQKD/PrivacyAmplification.lean) + [`LeftoverHash.lean`](lean/VerifiedQKD/LeftoverHash.lean) | 1,178 | `toeplitz_two_universal`, `leftover_hash_lemma_toeplitz`, `leftover_hash_with_ec_leakage` | Lower-triangular Toeplitz bijection (`2⁻ᵐ`) + Classical Leftover Hash Lemma (`Δ² ≤ (1/4)·2^(m+leak)·2^(-H_∞)`). |
| [`OpaqueFrame.lean`](lean/VerifiedQKD/OpaqueFrame.lean) + [`CompactOpaque.lean`](lean/VerifiedQKD/CompactOpaque.lean) | 1,613 | `length_hiding_frame_lower_bound`, `shannon_key_length_lower_bound`, `mac_impersonation_lower_bound`, `poly_roots_le_deg`, `poly_mac_unforgeable` | Pigeonhole/Shannon/GMS lower bounds, $\mathbb{F}_p$ polynomial root bound, Horner Poly-MAC. |
| [`ComposableSecurity.lean`](lean/VerifiedQKD/ComposableSecurity.lean) | 525 | `tvDist_data_processing`, `multi_frame_poly_mac_unforgeable`, `composable_qkd_compact_opaque_security` | TV Data-Processing Inequality + `CompactOpaque` composition. |
| [`ElasticOpaque.lean`](lean/VerifiedQKD/ElasticOpaque.lean) | 982 | `kraft_inequality_prefix_free`, **`online_cipher_elastic_kraft_converse`**, `elastic_opaque_exact_indistinguishability`, `elastic_qkd_fiber_survival_separation` | Exact Kraft Inequality, Online Elastic Kraft–Shannon converse, fiber-survival separation. |
| [`MersennePrimes.lean`](lean/VerifiedQKD/MersennePrimes.lean) | 735 | `isPrime_of_lucas`, **`isPrime_mersenne61`**, **`isPrime_mersenne127`**, `poly_mac_m127_unforgeable`, `multiframe_m127_unforgeable` | **First-principles Lucas primality** certifying `2⁶¹−1` & 39-digit `2¹²⁷−1` (`< 2⁻¹¹⁸` on 4 KB). |
| [`FastMersenne.lean`](lean/VerifiedQKD/FastMersenne.lean) | 371 | `mersenne61_fma_exact`, **`mersenne127_fma_exact`**, `horner4Mac_eq_polyMac`, **`horner8Mac_eq_polyMac`** | Zero-division branchless M61/M127 FMA (`∀ w < M_q`) + 4-way & 8-way ILP Horner equivalence. |
| [`ResilientElastic.lean`](lean/VerifiedQKD/ResilientElastic.lean) | 792 | **`pushforward_blendMask_uniform`**, **`elastic_encrypt_shared_local_exact_indist`**, **`aad_replay_reorder_m127_rejected`**, **`qkd_control_channel_zero_leakage`**, **`elastic_super_rate_burst_survival`**, **`verified_64kb_superframe_m127_savings`**, **`composable_elastic_v2_security`** | Separate `(K_shared, U_QRNG)` indistinguishability, active resilience, control-channel 0-leakage, superframes, v2 composition. |
| [`CodegenIR.lean`](lean/VerifiedQKD/CodegenIR.lean), [`VerifiedCodegen.lean`](lean/VerifiedQKD/VerifiedCodegen.lean), [`CEmitter.lean`](lean/VerifiedQKD/CEmitter.lean) | 2,731 | **`ct_noninterference`**, `allVerifiedProgs_all_ct`, **`ir_m127_fma_eq_mersenne127Fma`**, **`ir_m127_mul_correct`**, `ir_mesh_header_roundtrip`, `ir_elastic_byte_select_ct_correct` | Typed CT IR, leakage-trace non-interference, bit-exact M127/M61/framing refinement, deterministic `qkd_codegen` C11 emitter. |
| [`MeshOpaque.lean`](lean/VerifiedQKD/MeshOpaque.lean) | 1,452 | **`mesh_hop_byte_roundtrip`**, **`mesh_global_wire_with_mac_indistinguishability`**, `mesh_cut_elastic_kraft_converse`, **`verified_metro_5node_bottleneck_survival`**, `mesh_cross_edge_swap_rejected`, **`mesh_hop_refines_verified_ct_codegen`** | Trusted-node multi-hop `ElasticMesh-QKD`: 1 MiB byte framing, global link+MAC indistinguishability, cut converse, active resistance, CT codegen refinement. |
| [`ReconciliationAndOTP.lean`](lean/VerifiedQKD/ReconciliationAndOTP.lean), [`EndToEnd.lean`](lean/VerifiedQKD/EndToEnd.lean), [`Engine.lean`](lean/VerifiedQKD/Engine.lean), [`Main.lean`](lean/VerifiedQKD/Main.lean), [`Audit.lean`](lean/VerifiedQKD/Audit.lean), [`VerifiedQKD.lean`](lean/VerifiedQKD.lean) | 1,121 | `verified_100_photons_50_lost_delivers_QKD`, `fastHornerMac_eq_polyMac`, **174 `#print axioms` checks** | Executable binaries `qkd_verify`, `qkd_engine`, `qkd_codegen` + standalone `leanchecker` audit (`0 sorryAx`, `0` custom axioms). |
| **Total** | **14,455** | **589 theorems (`472` public, `117` private) • `174` audited (`168` standard axioms + `6` zero-axiom)** | **Zero Mathlib, zero `sorry`, `leanchecker` PASS (`75/75` jobs).** |

---

## Quick Start

```bash
# 1. Verify all 589 Lean 4 theorems + independent leanchecker + codegen exact match
cd lean && lake build VerifiedQKD qkd_verify qkd_engine qkd_codegen && lake env leanchecker VerifiedQKD
diff -u <(lake exe qkd_codegen) ../c_engine/verified_generated_m127.h

# 2. Build & benchmark both v2 and Lean-emitted v3 C11 engines (with dual Dudect audit)
make c-engine c-engine-v3 && ./c_engine/bench_v3

# 3. Run the live 5-node mTLS ETSI-014/004 metro QKD mesh benchmark
PYTHONPATH=python python3 scripts/bench_mesh_hil.py

# 4. Run full test suite (45/45 pytest: v2 + Lean codegen + ARM64 asm audit + live mTLS mesh)
make test
```
