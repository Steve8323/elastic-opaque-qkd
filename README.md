# Traffic-Hiding Quantum Key Distribution Beyond Shannon's Deterministic Key Barrier

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-38BDF8?style=flat-square)](https://lean-lang.org/)
[![Sorry Count](https://img.shields.io/badge/sorry-0-34D399?style=flat-square)](#formal-proof-architecture-29-submodules--root-30-files-17087-loc-654-theorems-204-audited)
[![Theorems](https://img.shields.io/badge/Theorems-654%20(204%20Audited)-A78BFA?style=flat-square)](#formal-proof-architecture-29-submodules--root-30-files-17087-loc-654-theorems-204-audited)
[![Verified Codegen](https://img.shields.io/badge/Lean%E2%86%92MiniC%E2%86%92ARM64-75.77%20Gbps%20%7C%200%20Secret%20Branches-34D399?style=flat-square)](#head-to-head-performance-single-core-apple-m4-vs-openssl-364)
[![Tests](https://img.shields.io/badge/pytest-59%2F59%20passing-34D399?style=flat-square)](#quick-start)
[![Preprint](https://img.shields.io/badge/Paper-PDF%20(16%20pp.%2C%20arXiv--ready)-38BDF8?style=flat-square)](paper/elastic_opaque_qkd.pdf)
[![License: MIT](https://img.shields.io/badge/License-MIT-94A3B8?style=flat-square)](LICENSE)

> **Preprint & Reproducibility**: Read the unified 16-page preprint ([`paper/elastic_opaque_qkd.pdf`](paper/elastic_opaque_qkd.pdf) | LaTeX source [`paper/elastic_opaque_qkd.tex`](paper/elastic_opaque_qkd.tex) | arXiv bundle in [GitHub Releases](https://github.com/Steve8323/elastic-opaque-qkd/releases/latest)), or reproduce everything with `make all` ([`Makefile`](Makefile)). Citation metadata is included in [`CITATION.cff`](CITATION.cff).

**VerifiedQKD v4** pairs a **zero-dependency, pure Lean 4.36.0 formalization** (`17,087` LOC across `29` submodules + `1` root file = `30` files, `654` theorems [`513` public, `141` private], `204` flagship theorems axiom-audited [`198` standard + `6` zero-axiom], `0 sorry`, `0` custom axioms, `0 native_decide`, standalone `leanchecker` passed on `87/87` jobs) with a **verified Lean 4 → `MiniC` → C11 constant-time code generator (`lake exe qkd_codegen`)**, a **Lean-verified ARM64 disassembly checker (`lake exe qkd_arm64_audit`)**, **75.77 Gbps branchless C11 engines over the Lean-certified 39-digit Mersenne prime $2^{127}-1$** (beating OpenSSL 3 Poly1305 at every frame size and tracking hardware ARMv8 AES-256-GMAC within `0.7%`), **`ElasticMesh-QKD`** (formally verified multi-hop trusted-node QKD mesh traffic hiding), and **production mutual-TLS ETSI GS QKD 014 v1.1.1 / 004 Hardware-in-the-Loop (HIL) servers** evaluated across realistic multi-application bursty traces (VoIP, SCADA, TLS 1.3 RPC, DASH video) driven by Lim et al. (PRA 2014) finite-size decoy-state BB84 rates.

---

### Core Innovations & Formal Guarantees

1. **Tight Randomized Converse, Stateful Adaptive-Cursor Security & PQ-Hybrid Dual Fallback** ([`ElasticOpaque.lean`](lean/VerifiedQKD/ElasticOpaque.lean), [`ResilientElastic.lean`](lean/VerifiedQKD/ResilientElastic.lean), [`StatefulCursor.lean`](lean/VerifiedQKD/StatefulCursor.lean)):
   - *Breaking Shannon's Deterministic $(B+1)$ Barrier*: Using a **1-bit encrypted active flag** (`0 = CHAFF`, `1 = REAL`) + header + **free local QRNG padding** keeps wire leakage at **exact `0.0` bits ($\Delta = 0$)** (`elastic_encrypt_shared_local_exact_indist`, `elastic_encrypt_shared_local_imperfect_indist`) while matching the proved **Elastic Kraft–Shannon Converse** (`online_cipher_elastic_kraft_converse`, derived from first-principles Kraft's Inequality over $\mathbb{Q}$, zero Mathlib):
     $$2^{-L_{\text{chaff}}} + \sum_{\ell=0}^{B} 2^{-(L(\ell) - \ell)} \;\le\; 1.$$
   - *Stateful Adaptive-Cursor Block-Tight Bound (`stateful_adaptive_cursor_block_bound`)*: Proves that slicing $R$ privacy-amplified QKD blocks dynamically across $T$ epochs under an **adaptive** distinguisher satisfies $\text{TV} \le 2 R \varepsilon_{\text{PA}}$ (exact $0$ for ideal keys) rather than the naive $2 T \varepsilon_{\text{PA}}$ per-epoch union bound — tightening security by **$65{,}536\times$** when one `65,536`-bit PA block covers `65,536` idle 1-bit chaff slots (`verified_65536_chaff_block_tightening`). Also proves bounded blackout-resync wastage ($\le k E_{\text{cap}}$ bits, `blackout_resync_wastage_bound`).
   - *Dual-Fallback PQ-Hybrid Overlay (`hybrid_elastic_{it,pqc}_fallback`, `hybrid_chaff_zero_extra_qkd_bits`)*: XORing a free shared computational/PQC stream (`ChaCha20`) onto the elastic wire frame consumes **`0` extra QKD bits** (preserving 1-bit chaff) while guaranteeing everlasting IT secrecy ($\text{TV} \le 2\varepsilon_{\text{PA}}$) if PQC breaks **and** computational secrecy ($\text{TV} \le 2\varepsilon_{\text{PQC}}$) even if optical QKD + QRNG hardware is compromised.
   - *64 KB Superframes & Super-Link-Rate Bursting (`verified_64kb_superframe_m127_savings`, `elastic_super_rate_burst_survival`)*: Cuts idle QKD burn to **`128` bits per 64 KB** (**`4,097×` less** than 64 KB CompactOpaque-M127 and **`4,112×` less** than 16×4 KB single slots at forgery $< 2^{-114}$), adding **`+180.7 km` extra telecom fiber** (`20.0 → 200.7 km`) and sustaining **100%-peak `16.46 Mbps` bursts over a `65 km` (`2.07 Mbps`) fiber** with zero underflow.

2. **Verified Lean 4 → `MiniC` → C11 Codegen & Verified ARM64 Binary Checker** ([`CodegenIR.lean`](lean/VerifiedQKD/CodegenIR.lean), [`VerifiedCodegen.lean`](lean/VerifiedQKD/VerifiedCodegen.lean), [`MiniCSound.lean`](lean/VerifiedQKD/MiniCSound.lean), [`Arm64CTVerify.lean`](lean/VerifiedQKD/Arm64CTVerify.lean), [`CEmitter.lean`](lean/VerifiedQKD/CEmitter.lean)):
   - Formalizes a typed `UInt64` / `UInt128` limb-pair IR with leakage-trace semantics (`evalProgLeak`), static CT taint checking (`ct_noninterference`), and bit-exact refinement for all `12` M127, M61, mesh-header, and elastic-body kernels (`allVerifiedProgs_all_ct`).
   - **Mechanized `MiniC` Compiler Soundness (`MiniCSound.lean`)**: Proves `compileToMiniC_preserves_semantics` and `compileToMiniC_preserves_ct` across all `12` kernels (`allVerifiedProgs_miniC_sound_and_ct`). `CEmitter.lean` delegates directly to `renderMiniCFunc (compileToMiniC prog)`, eliminating any duplicate unverified AST-to-C emitter (`0`-byte diff vs. `c_engine/verified_generated_m127.h`).
   - **Verified ARM64 Disassembly Checker (`Arm64CTVerify.lean`, `lake exe qkd_arm64_audit`)**: Proves zero conditional/indirect branch and zero `udiv`/`sdiv` PC leakage (`verifySymbolCT_zero_branch_no_pc_leak`) and directly audits `otool -tv c_engine/libverified_qkd_v3.dylib` -> **`12/12` primary symbols PASS** (`0` conditional branches, `0` indirect branches, `0` divisions across all `8` Lean-emitted kernels; `0` secret branches in all `4` framing wrappers + outlined `_v3_ct_body_encrypt`).

3. **External OpenSSL 3.6.4 Baselines & Dual Dudect Audit** ([`c_engine/bench_baselines.c`](c_engine/bench_baselines.c), [`twitter/v4_paper_eval.json`](twitter/v4_paper_eval.json)):
   - On a single Apple M4 core, the Lean-emitted information-theoretic $\mathbb{F}_{2^{127}-1}$ MAC reaches **`75.77 Gbps`** (`16 KB`) and **`72.52 Gbps`** (`4 KB`), **outperforming OpenSSL 3 Poly1305 at every payload size** (`69.28 / 68.06 Gbps`), **beating hardware ARMv8 AES-256-GMAC at `64–512 B`**, and **tracking it within `0.7%` at `4–16 KB`** (`76.30 / 72.91 Gbps`).
   - Full Lean-emitted Mesh AEAD runs **`1.76×` faster than OpenSSL ChaCha20-Poly1305 at `4 KB`** (`31.17` vs. `17.68 Gbps`; `1.82×` at `16 KB`), full-frame (`wire||tag`) PQ-Hybrid runs at **`13.00 Gbps`** at `4 KB` (**`13.76 Gbps`** peak, `+0` QKD bits), and dual `152,000`-frame/class Dudect Welch's $t$-tests pass (`|t| = 0.49` real vs. 1-bit chaff; `|t| = 0.59` valid vs. tampered MAC tag).

4. **Multi-Hop Trusted-Node QKD Meshes (`ElasticMesh-QKD`) & Live Multi-App mTLS ETSI-014/004 Evaluation** ([`MeshOpaque.lean`](lean/VerifiedQKD/MeshOpaque.lean), [`mesh.py`](python/verified_qkd/mesh.py), [`etsi_hil.py`](python/verified_qkd/etsi_hil.py), [`scripts/bench_paper_eval.py`](scripts/bench_paper_eval.py)):
   - Proves 1 MiB byte-granular per-hop recovery (`mesh_hop_byte_roundtrip`), global multi-link & MAC-tag indistinguishability (`mesh_global_wire_with_mac_indistinguishability`), network-cut converse & bottleneck separation (`verified_metro_5node_bottleneck_survival`), active cross-edge/hop anti-tagging & replay rejection, and refinement to the verified CT IR (`mesh_hop_refines_verified_ct_codegen`).
   - Evaluated live on a 5-node (`20–140 km`) mTLS ETSI-014/004 TCP mesh (`10` live mTLS KMEs + `5` TCP sockets + Lean-emitted `libverified_qkd_v3.dylib`, Lim et al. PRA 2014 rates):
     - **Sparse baseline (40 ep)**: `85.78×` total key cut (`98.83%`), `200×` on 140 km bottleneck, `100.0%` vs `69.5%` uptime.
     - **120-epoch Multi-Application bursty trace (6.0 s, VoIP + SCADA + TLS 1.3 RPC + DASH)**: `85/85` (`100%`) lossless, `16.73×` (`94.02%`) key cut, `100.0%` vs `69.5%` uptime (`4.17%` det. on 140 km E5), queuing `p50/p95/p99 = 0/50/58 ms`.
     - **140 km Overload (`6.30×` physical QKD rate)**: `10/10` (`100%`) lossless, `73.88×` key cut, `30` graceful 128-bit chaff backpressure events, `0` vs `58/60` E5 starvation (`3.33%` det. uptime).
     - **1–8 hop scaling (`50–400 km`)**: `100%` lossless, exact `H`-epoch latency, `19.64×` savings; amortized mTLS slab cost = **`4.32 µs` per 128-bit elastic chaff slot**.

![ElasticOpaque-QKD: 4,112x Less Key & +180.7 km Fiber at 115-Bit IT Auth](twitter/fig8_elastic_opaque_breakthrough.png)

![68.9 Gbps Certified 127-Bit Constant-Time QKD Engine + ETSI QKD-014](twitter/fig9_multigbps_verified_engine.png)

---

## Head-to-Head Performance (Single Core, Apple M4 vs. OpenSSL 3.6.4)

Measured with `c_engine/bench_baselines` (`clang -O3 -mcpu=native -std=c11`, linking OpenSSL 3.6.4 `libcrypto`, median of 3 runs):

| Payload Size | Lean-Emitted IT M127 MAC | Hand-C M127 MAC | OpenSSL Poly1305 | OpenSSL AES-256-GMAC | Lean-Emitted Mesh AEAD | Hand-C Elast. AEAD | OpenSSL AES-256-GCM | OpenSSL ChaCha20-Poly1305 | PQ-Hybrid (+0 QKD b) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `64 B` | **`17.80 Gbps`** | `16.23` | `15.37` | `10.47` | **`11.81 Gbps`** | `11.36` | `8.46` | `2.47` | `2.62` |
| `512 B` | **`52.35 Gbps`** | `48.72` | `43.14` | `39.42` | `25.96 Gbps` | `29.16` | `34.35` | `10.90` | `10.73` |
| `4 KB` | **`72.52 Gbps`** | `71.19` | `68.06` | `72.91` | `31.17 Gbps` | `36.79` | `70.59` | `17.68` | `13.00` |
| `16 KB` | **`75.77 Gbps`** | `73.30` | `69.28` | `76.30` | `31.16 Gbps` | `36.87` | `75.65` | `17.14` | `13.71` |
| `64 KB` | **`74.05 Gbps`** | `74.32` | `70.05` | `78.98` | `30.75 Gbps` | `35.38` | `77.53` | `18.58` | `13.76` |

> **Honest Scope, TCB & Prior-Art Credit**: The BB84, GLLP, Cascade, Leftover Hash, Shannon, Wegman–Carter, and finite-size decoy-state foundations formalize or implement classic literature (Bennett–Brassard 1984, Shannon 1949, Wegman–Carter 1981, Impagliazzo–Levin–Luby 1989, Brassard–Salvail 1994, GLLP 2004, Renner 2005, Lim et al. PRA 2014). For full coherent-attack quantum BB84 formalization (Quantum EUR / smooth quantum min-entropy), see complementary work such as FVQKD (Deng et al., arXiv:2610.30645, 2026). Explicit TCB: Lean 4 kernel (`leanchecker`), `renderMiniCFunc` pretty-printer (AST compilation semantics & CT proved in `MiniCSound.lean` and called directly by `CEmitter.lean`), `clang -O3` functional semantics (constant-time branches & divisions audited directly on compiled ARM64 disassembly by `qkd_arm64_audit` + ASan/UBSan + dual Dudect), hand-written outer C11 framing/Horner-4 loops in `verified_qkd_v3.c`, CPU constant-time `mul64x64`/shift assumptions, and Python/OpenSSL orchestration. `ElasticMesh-QKD` operates in the standard ETSI trusted-node relay model (external global link adversary; honest intermediate QKD relays; stack E2E OTP/onion encryption for untrusted relays). Optical fiber rates in the HIL benchmark are physics-calibrated Lim et al. (2014) simulations unless pointed at a physical KME via `--kme-url`.

---

## Formal Proof Architecture (29 Submodules + Root = 30 Files, 17,087 LOC, 654 Theorems, 204 Audited)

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
| [`ResilientElastic.lean`](lean/VerifiedQKD/ResilientElastic.lean) | 792 | **`pushforward_blendMask_uniform`**, **`elastic_encrypt_shared_local_exact_indist`**, **`aad_replay_reorder_m127_rejected`**, **`qkd_control_channel_zero_leakage`**, **`elastic_super_rate_burst_survival`**, **`verified_64kb_superframe_m127_savings`**, **`composable_elastic_v2_security`** | Separate `(K_shared, U_QRNG)` indistinguishability, active resilience, control-channel 0-leakage, superframes, composition. |
| [`CodegenIR.lean`](lean/VerifiedQKD/CodegenIR.lean), [`VerifiedCodegen.lean`](lean/VerifiedQKD/VerifiedCodegen.lean), [`CEmitter.lean`](lean/VerifiedQKD/CEmitter.lean) | 2,515 | **`ct_noninterference`**, `allVerifiedProgs_all_ct`, **`ir_m127_fma_eq_mersenne127Fma`**, **`ir_m127_mul_correct`**, `ir_mesh_header_roundtrip`, `ir_elastic_byte_select_ct_correct` | Typed CT IR, leakage-trace non-interference, bit-exact M127/M61/framing refinement, `qkd_codegen` via `MiniCSound`. |
| [`MiniCSound.lean`](lean/VerifiedQKD/MiniCSound.lean), [`Arm64CTVerify.lean`](lean/VerifiedQKD/Arm64CTVerify.lean), [`Arm64AuditMain.lean`](lean/VerifiedQKD/Arm64AuditMain.lean) | 1,581 | **`compileToMiniC_preserves_semantics`**, **`compileToMiniC_preserves_ct`**, `allVerifiedProgs_miniC_sound_and_ct`, **`verifySymbolCT_zero_branch_no_pc_leak`** | Mechanized `MiniC` compiler semantics & CT soundness (`12/12` kernels) + verified ARM64 disassembly auditor (`qkd_arm64_audit`). |
| [`MeshOpaque.lean`](lean/VerifiedQKD/MeshOpaque.lean) | 1,452 | **`mesh_hop_byte_roundtrip`**, **`mesh_global_wire_with_mac_indistinguishability`**, `mesh_cut_elastic_kraft_converse`, **`verified_metro_5node_bottleneck_survival`**, `mesh_cross_edge_swap_rejected`, **`mesh_hop_refines_verified_ct_codegen`** | Trusted-node multi-hop `ElasticMesh-QKD`: 1 MiB byte framing, global link+MAC indistinguishability, cut converse, active resistance, CT codegen refinement. |
| [`StatefulCursor.lean`](lean/VerifiedQKD/StatefulCursor.lean) | 1,230 | **`stateful_adaptive_cursor_block_bound`**, `verified_65536_chaff_block_tightening`, `blackout_resync_wastage_bound`, **`hybrid_elastic_it_fallback`**, **`hybrid_elastic_pqc_fallback`**, `hybrid_chaff_zero_extra_qkd_bits` | Adaptive stateful `BitKeyCursor` multi-block bound ($\text{TV} \le 2R\varepsilon_{\text{PA}}$), blackout-resync bound, zero-QKD-cost PQ-Hybrid dual fallback. |
| [`ReconciliationAndOTP.lean`](lean/VerifiedQKD/ReconciliationAndOTP.lean), [`EndToEnd.lean`](lean/VerifiedQKD/EndToEnd.lean), [`Engine.lean`](lean/VerifiedQKD/Engine.lean), [`Main.lean`](lean/VerifiedQKD/Main.lean), [`Audit.lean`](lean/VerifiedQKD/Audit.lean), [`VerifiedQKD.lean`](lean/VerifiedQKD.lean) | 1,158 | `verified_100_photons_50_lost_delivers_QKD`, `fastHornerMac_eq_polyMac`, **204 `#print axioms` checks** | Executable binaries `qkd_verify`, `qkd_engine`, `qkd_codegen`, `qkd_arm64_audit` + standalone `leanchecker` audit (`0 sorryAx`, `0` custom axioms). |
| **Total (30 files)** | **17,087** | **654 theorems (`513` public, `141` private) • `204` audited (`198` standard + `6` zero-axiom)** | **Zero Mathlib, zero `sorry`, `leanchecker` PASS (`87/87` jobs).** |

---

## Quick Start

```bash
# 1. Verify all 654 Lean 4 theorems + independent leanchecker + codegen exact match
cd lean && lake build && lake env leanchecker VerifiedQKD
diff -u <(lake exe qkd_codegen) ../c_engine/verified_generated_m127.h

# 2. Build C11 engines & run the Lean-verified ARM64 disassembly auditor (12/12 PASS)
cd .. && make c-engine c-engine-v3 arm64-audit

# 3. Run OpenSSL 3 head-to-head baselines + full multi-app/overload/scaling evaluation
make bench-baselines && PYTHONPATH=python python3 scripts/bench_paper_eval.py

# 4. Run full test suite (59/59 pytest: Lean codegen, MiniC, ARM64 audit, OpenSSL, live mTLS mesh)
make test
```
