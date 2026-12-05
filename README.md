# Traffic-Hiding Quantum Key Distribution Beyond Shannon's Deterministic Key Barrier

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-38BDF8?style=flat-square)](https://lean-lang.org/)
[![Sorry Count](https://img.shields.io/badge/sorry-0-34D399?style=flat-square)](#formal-verification-structure-30-files-17087-loc-654-theorems-204-audited)
[![Theorems](https://img.shields.io/badge/Theorems-654%20(204%20Audited)-A78BFA?style=flat-square)](#formal-verification-structure-30-files-17087-loc-654-theorems-204-audited)
[![Verified Codegen](https://img.shields.io/badge/Lean%E2%86%92MiniC%E2%86%92ARM64-75.77%20Gbps%20%7C%200%20Secret%20Branches-34D399?style=flat-square)](#benchmarks-single-core-apple-m4-vs-openssl-364)
[![Tests](https://img.shields.io/badge/pytest-59%2F59%20passing-34D399?style=flat-square)](#quick-start)
[![Preprint](https://img.shields.io/badge/Paper-PDF%20(18%20pp.%2C%20arXiv--ready)-38BDF8?style=flat-square)](paper/elastic_opaque_qkd.pdf)
[![License: MIT](https://img.shields.io/badge/License-MIT-94A3B8?style=flat-square)](LICENSE)

> **Preprint & Artifacts**: Full preprint ([`paper/elastic_opaque_qkd.pdf`](paper/elastic_opaque_qkd.pdf) | LaTeX source [`paper/elastic_opaque_qkd.tex`](paper/elastic_opaque_qkd.tex) | arXiv bundle in [GitHub Releases](https://github.com/Steve8323/elastic-opaque-qkd/releases/latest)). Everything reproduces locally via [`Makefile`](Makefile); citation metadata is in [`CITATION.cff`](CITATION.cff).

This repository contains the Lean 4.36.0 proofs, verified C11 code generator, ARM64 disassembly checker, and mutual-TLS ETSI GS QKD 014/004 testbed for **ElasticOpaque-QKD** (single-link) and **ElasticMesh-QKD** (multi-hop trusted-node).

Standard QKD with a one-time pad hides message contents but leaks packet lengths and link activity. Deterministic fixed-width cover traffic closes that leak at the cost of burning at least $B+1$ bits of fiber-distributed shared QKD key on every $B$-bit wire slot, including idle chaff, which starves telecom fiber beyond `20.0 km`. Because every QKD transmitter already contains a local QRNG, ElasticOpaque encrypts a 1-bit active flag and active payload bytes with shared QKD key while filling unused bytes and idle slots with local QRNG randomness under a certified $\mathbb{F}_{2^{127}-1}$ Wegman–Carter polynomial MAC. Idle chaff encryption drops from $B+1$ shared QKD bits to `1` bit with exact `0.0`-bit wire leakage ($\Delta = 0$).

---

### Summary of Results

1. **Information-Theoretic Bounds, Stateful Cursor Security & PQ-Hybrid Fallback** ([`ElasticOpaque.lean`](lean/VerifiedQKD/ElasticOpaque.lean), [`ResilientElastic.lean`](lean/VerifiedQKD/ResilientElastic.lean), [`StatefulCursor.lean`](lean/VerifiedQKD/StatefulCursor.lean)):
   - **Elastic Kraft–Shannon Converse (`online_cipher_elastic_kraft_converse`)**: Proved over $\mathbb{Q}$ from first principles without Mathlib. Any zero-leakage online randomized cipher consuming $L_{\text{chaff}}$ shared key bits on idle slots and $L(\ell)$ bits on $\ell$-bit messages satisfies
     $$2^{-L_{\text{chaff}}} + \sum_{\ell=0}^{B} 2^{-(L(\ell) - \ell)} \;\le\; 1,$$
     which ElasticOpaque matches with equality at $L_{\text{chaff}} = 1$.
   - **Stateful Adaptive-Cursor Multi-Block Bound (`stateful_adaptive_cursor_block_bound`)**: Slicing $R$ privacy-amplified QKD blocks dynamically across $T$ slots under an adaptive distinguisher satisfies $\text{TV} \le 2 R \varepsilon_{\text{PA}}$ (exact $0$ for ideal keys), tightening the naive $2 T \varepsilon_{\text{PA}}$ per-epoch union bound by `65,536×` when one `65,536`-bit PA block covers `65,536` idle 1-bit chaff slots (`verified_65536_chaff_block_tightening`). Blackout resynchronization wastage is bounded by $k E_{\text{cap}}$ bits (`blackout_resync_wastage_bound`).
   - **Dual-Fallback PQ-Hybrid (`hybrid_elastic_{it,pqc}_fallback`, `hybrid_chaff_zero_extra_qkd_bits`)**: Masking the authenticated wire frame `(wire || tag)` with a shared PQC/ChaCha20 keystream uses `0` extra QKD bits (keeping 1-bit chaff intact) while retaining everlasting IT security if PQC breaks and computational traffic hiding if both QKD and local QRNG hardware are compromised.
   - **Fiber Range & Super-Rate Bursting (`verified_64kb_superframe_m127_savings`, `elastic_super_rate_burst_survival`)**: `64 KB` superframes burn `128` shared QKD bits when idle (`4,097×` less than a `64 KB` deterministic CompactOpaque-M127 frame and `4,112×` less than `16×4 KB` single slots at forgery $< 2^{-114}$), extending zero-leakage telecom fiber from `20.0 km` to `200.7 km` (`+180.7 km`) and sustaining repeated `16.46 Mbps` full-wire bursts over a `65 km` (`2.07 Mbps`) link.

2. **Verified Lean 4 → `MiniC` → C11 Codegen & ARM64 Disassembly Checker** ([`CodegenIR.lean`](lean/VerifiedQKD/CodegenIR.lean), [`VerifiedCodegen.lean`](lean/VerifiedQKD/VerifiedCodegen.lean), [`MiniCSound.lean`](lean/VerifiedQKD/MiniCSound.lean), [`Arm64CTVerify.lean`](lean/VerifiedQKD/Arm64CTVerify.lean), [`CEmitter.lean`](lean/VerifiedQKD/CEmitter.lean)):
   - Formalizes a typed `UInt64` / `UInt128` limb-pair IR with leakage-trace operational semantics (`evalProgLeak`), static constant-time taint checking (`ct_noninterference`), and bit-exact refinement for all `12` M127, M61, mesh-header, and elastic-body kernels (`allVerifiedProgs_all_ct`).
   - `MiniCSound.lean` proves `compileToMiniC_preserves_semantics` and `compileToMiniC_preserves_ct` across all `12` kernels (`allVerifiedProgs_miniC_sound_and_ct`). `CEmitter.lean` (`lake exe qkd_codegen`) compiles directly through `compileToMiniC` and `renderMiniCFunc`, producing a `0`-byte diff against [`c_engine/verified_generated_m127.h`](c_engine/verified_generated_m127.h).
   - `Arm64CTVerify.lean` (`lake exe qkd_arm64_audit`) proves zero branch/division PC leakage (`verifySymbolCT_zero_branch_no_pc_leak`) and audits `otool -tv c_engine/libverified_qkd_v3.dylib` directly: `12/12` primary symbols pass (`0` conditional branches, `0` indirect branches, and `0` divisions across all `8` Lean-emitted kernels; `0` secret branches in all `4` framing wrappers and the outlined `_v3_ct_body_encrypt` helper).

3. **OpenSSL 3.6.4 Baselines & Dual Dudect Audit** ([`c_engine/bench_baselines.c`](c_engine/bench_baselines.c), [`twitter/v4_paper_eval.json`](twitter/v4_paper_eval.json)):
   - On a single Apple M4 core, the Lean-emitted $\mathbb{F}_{2^{127}-1}$ MAC reaches `75.77 Gbps` (`16 KB`) and `72.52 Gbps` (`4 KB`), outperforming OpenSSL 3 Poly1305 (`69.28 / 68.06 Gbps`) at every payload size, beating hardware ARMv8 AES-256-GMAC at `64–512 B`, and tracking it within `0.7%` at `4–16 KB` (`76.30 / 72.91 Gbps`).
   - Full Lean-emitted Mesh AEAD runs `1.76×` faster than OpenSSL ChaCha20-Poly1305 at `4 KB` (`31.17` vs. `17.68 Gbps`; `1.82×` at `16 KB`), full-frame `(wire || tag)` PQ-Hybrid runs at `13.00 Gbps` at `4 KB` (`13.76 Gbps` peak, `+0` QKD bits), and dual `152,000`-frame/class Dudect Welch's $t$-tests pass (`|t| = 0.49` real vs. 1-bit chaff; `|t| = 0.59` valid vs. tampered MAC tag).

4. **Multi-Hop Trusted-Node Meshes & Live mTLS ETSI-014/004 Testbed** ([`MeshOpaque.lean`](lean/VerifiedQKD/MeshOpaque.lean), [`mesh.py`](python/verified_qkd/mesh.py), [`etsi_hil.py`](python/verified_qkd/etsi_hil.py), [`scripts/bench_paper_eval.py`](scripts/bench_paper_eval.py)):
   - Proves 1 MiB byte-granular per-hop recovery (`mesh_hop_byte_roundtrip`), global multi-link + MAC-tag wire indistinguishability (`mesh_global_wire_with_mac_indistinguishability`), network-cut bounds and bottleneck survival (`verified_metro_5node_bottleneck_survival`), cross-edge/hop anti-tagging and replay rejection, and refinement to the CT codegen IR (`mesh_hop_refines_verified_ct_codegen`).
   - Evaluated live on a 5-node (`20–140 km`) mTLS ETSI-014/004 TCP mesh (`10` live mTLS KMEs, `5` TCP sockets, Lean-emitted `libverified_qkd_v3.dylib`, Lim et al. PRA 2014 finite-size decoy-state BB84 rates):
     - Sparse baseline (`40` epochs): `85.78×` total key reduction (`98.83%`), `200×` on the `140 km` bottleneck, `100.0%` vs. `69.5%` uptime.
     - Multi-application bursty trace (`120` epochs = `6.0 s`, VoIP + SCADA + TLS 1.3 RPC + DASH): `85/85` (`100%`) lossless, `16.73×` (`94.02%`) key reduction, `100.0%` vs. `69.5%` uptime (`4.17%` deterministic uptime on `140 km` E5), queuing `p50/p95/p99 = 0/50/58 ms`.
     - `140 km` bottleneck overload (`6.30×` physical QKD rate): `10/10` (`100%`) lossless, `73.88×` key reduction, `30` graceful `128`-bit chaff backpressure events, `0` vs. `58/60` E5 starvation (`3.33%` deterministic uptime).
     - `1–8` hop chains (`50–400 km`): `100%` lossless, exact `H`-epoch latency, `19.64×` savings, amortized mTLS slab cost of `4.32 µs` per `128`-bit elastic chaff slot.

![ElasticOpaque-QKD & ElasticMesh-QKD Architecture: Reservoir, Verified Codegen & Local-QRNG Framing](twitter/fig_v4_architecture.png)

![Apple M4 Lean-Emitted IT M127 vs OpenSSL 3 Baselines and Live 5-Node Metro QKD Mesh Workloads](twitter/fig_v4_eval.png)

---

## Benchmarks (Single Core, Apple M4 vs. OpenSSL 3.6.4)

Measured with `c_engine/bench_baselines` (`clang -O3 -mcpu=native -std=c11`, linking OpenSSL 3.6.4 `libcrypto`, median of 3 runs, pre-filled QKD/QRNG buffers and pre-expanded OpenSSL keys):

| Payload Size | Lean-Emitted IT M127 MAC | Hand-C M127 MAC | OpenSSL Poly1305 | OpenSSL AES-256-GMAC | Lean-Emitted Mesh AEAD | Hand-C Elast. AEAD | OpenSSL AES-256-GCM | OpenSSL ChaCha20-Poly1305 | PQ-Hybrid (+0 QKD b) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `64 B` | **`17.80 Gbps`** | `16.23` | `15.37` | `10.47` | **`11.81 Gbps`** | `11.36` | `8.46` | `2.47` | `2.62` |
| `512 B` | **`52.35 Gbps`** | `48.72` | `43.14` | `39.42` | `25.96 Gbps` | `29.16` | `34.35` | `10.90` | `10.73` |
| `4 KB` | **`72.52 Gbps`** | `71.19` | `68.06` | `72.91` | `31.17 Gbps` | `36.79` | `70.59` | `17.68` | `13.00` |
| `16 KB` | **`75.77 Gbps`** | `73.30` | `69.28` | `76.30` | `31.16 Gbps` | `36.87` | `75.65` | `17.14` | `13.71` |
| `64 KB` | **`74.05 Gbps`** | `74.32` | `70.05` | `78.98` | `30.75 Gbps` | `35.38` | `77.53` | `18.58` | `13.76` |

---

## Trust Model and Scope

The underlying BB84, GLLP, Cascade, Leftover Hash, Shannon, Kraft, Wegman–Carter, and finite-size decoy-state models formalize or implement established literature (Bennett–Brassard 1984, Shannon 1949, Kraft 1949, Carter–Wegman 1979/1981, Impagliazzo–Levin–Luby 1989, Brassard–Salvail 1994, GLLP 2004, Renner 2005, Lim et al. PRA 2014). Full coherent-attack quantum BB84 verification via smooth quantum entropic uncertainty relations is addressed by complementary work such as FVQKD (Deng et al., arXiv:2610.30645, 2026).

Explicit residual TCB: the Lean 4 kernel (`leanchecker`), the `renderMiniCFunc` pretty-printer (AST compilation semantics and CT are proved in `MiniCSound.lean` and called directly by `CEmitter.lean`), `clang -O3` functional semantics (branch and division CT behavior is audited on the compiled ARM64 binary by `qkd_arm64_audit`, ASan/UBSan, and dual Dudect), hand-written outer C11 framing and Horner-4 loops in `c_engine/verified_qkd_v3.c`, CPU constant-time `mul64x64`/shift execution, and Python/OpenSSL orchestration. `ElasticMesh-QKD` operates in the standard ETSI trusted-node relay model (SECOQC, Tokyo QKD, Beijing–Shanghai); protecting payloads from untrusted relays requires stacking end-to-end OTP or onion encryption inside payloads. Optical key-fill rates in the HIL benchmark come from Lim et al. (2014) unless pointed at a physical KME via `--kme-url`.

---

## Formal Verification Structure (30 Files, 17,087 LOC, 654 Theorems, 204 Audited)

| Module | LOC | Key Verified Theorems | Summary |
|---|---:|---|---|
| [`RatQ.lean`](lean/VerifiedQKD/RatQ.lean) + [`QSqrt2.lean`](lean/VerifiedQKD/QSqrt2.lean) | 1,222 | Ordered field `ℚ`, `cauchy_schwarz_sumQ`, `nat_sq_ne_two_mul_sq` | Exact rational arithmetic, Cauchy–Schwarz, √2 irrationality, `ℚ(√2)`. |
| [`Quantum.lean`](lean/VerifiedQKD/Quantum.lean) + [`BB84Attack.lean`](lean/VerifiedQKD/BB84Attack.lean) | 328 | `bb84_matching_basis_prob`, `no_cloning_general`, `info_disturbance_tradeoff`, `undetected_prob_50_lt_one_millionth` | Born rule over `ℚ(√2)`, MUBs, No-Cloning, Info–Disturbance, 25% QBER. |
| [`LossyChannel.lean`](lean/VerifiedQKD/LossyChannel.lean) + [`FiniteKeyConcentration.lean`](lean/VerifiedQKD/FiniteKeyConcentration.lean) | 654 | `pns_breaks_duplicate_pulse`, `unique_photons_prevent_pns`, `gllp_unique_photons_positive_under_arbitrary_loss`, `chernoff_qber_lower_tail`, `qber_soundness_500_check_bits` | Fock-occupancy PNS separation, GLLP rates, rational Chernoff (`m=500 ⇒ ≤ 10⁻¹²`). |
| [`VerifiedReconciliation.lean`](lean/VerifiedQKD/VerifiedReconciliation.lean) | 751 | `binaryLocate_correct`, `binaryLocate_leak_le_log2`, `reconcileCascade_monotonic` | Executable Cascade `BINARY` bisection, `⌈log₂ n⌉` leakage bound, monotonicity. |
| [`PrivacyAmplification.lean`](lean/VerifiedQKD/PrivacyAmplification.lean) + [`LeftoverHash.lean`](lean/VerifiedQKD/LeftoverHash.lean) | 1,178 | `toeplitz_two_universal`, `leftover_hash_lemma_toeplitz`, `leftover_hash_with_ec_leakage` | Toeplitz 2-universality (`2⁻ᵐ`) and Classical Leftover Hash Lemma. |
| [`OpaqueFrame.lean`](lean/VerifiedQKD/OpaqueFrame.lean) + [`CompactOpaque.lean`](lean/VerifiedQKD/CompactOpaque.lean) | 1,613 | `length_hiding_frame_lower_bound`, `shannon_key_length_lower_bound`, `mac_impersonation_lower_bound`, `poly_roots_le_deg`, `poly_mac_unforgeable` | Pigeonhole/Shannon/GMS lower bounds, $\mathbb{F}_p$ root bound, Horner Poly-MAC. |
| [`ComposableSecurity.lean`](lean/VerifiedQKD/ComposableSecurity.lean) | 525 | `tvDist_data_processing`, `multi_frame_poly_mac_unforgeable`, `composable_qkd_compact_opaque_security` | TV Data-Processing Inequality and `CompactOpaque` composition. |
| [`ElasticOpaque.lean`](lean/VerifiedQKD/ElasticOpaque.lean) | 982 | `kraft_inequality_prefix_free`, `online_cipher_elastic_kraft_converse`, `elastic_opaque_exact_indistinguishability`, `elastic_qkd_fiber_survival_separation` | Rational Kraft Inequality, Elastic Kraft–Shannon converse, fiber separation. |
| [`MersennePrimes.lean`](lean/VerifiedQKD/MersennePrimes.lean) | 735 | `isPrime_of_lucas`, `isPrime_mersenne61`, `isPrime_mersenne127`, `poly_mac_m127_unforgeable`, `multiframe_m127_unforgeable` | Lucas–Pratt primality certificates for `2⁶¹−1` and 39-digit `2¹²⁷−1`. |
| [`FastMersenne.lean`](lean/VerifiedQKD/FastMersenne.lean) | 371 | `mersenne61_fma_exact`, `mersenne127_fma_exact`, `horner4Mac_eq_polyMac`, `horner8Mac_eq_polyMac` | Division-free M61/M127 FMA (`∀ w < M_q`) and 4-way/8-way ILP Horner equivalence. |
| [`ResilientElastic.lean`](lean/VerifiedQKD/ResilientElastic.lean) | 792 | `pushforward_blendMask_uniform`, `elastic_encrypt_shared_local_exact_indist`, `aad_replay_reorder_m127_rejected`, `qkd_control_channel_zero_leakage`, `elastic_super_rate_burst_survival`, `verified_64kb_superframe_m127_savings`, `composable_elastic_v2_security` | Separate-source indistinguishability, active resilience, control-channel isolation, superframes. |
| [`CodegenIR.lean`](lean/VerifiedQKD/CodegenIR.lean), [`VerifiedCodegen.lean`](lean/VerifiedQKD/VerifiedCodegen.lean), [`CEmitter.lean`](lean/VerifiedQKD/CEmitter.lean) | 2,515 | `ct_noninterference`, `allVerifiedProgs_all_ct`, `ir_m127_fma_eq_mersenne127Fma`, `ir_m127_mul_correct`, `ir_mesh_header_roundtrip`, `ir_elastic_byte_select_ct_correct` | Typed CT IR, non-interference, bit-exact M127/M61/framing refinement, `qkd_codegen` via `MiniCSound`. |
| [`MiniCSound.lean`](lean/VerifiedQKD/MiniCSound.lean), [`Arm64CTVerify.lean`](lean/VerifiedQKD/Arm64CTVerify.lean), [`Arm64AuditMain.lean`](lean/VerifiedQKD/Arm64AuditMain.lean) | 1,581 | `compileToMiniC_preserves_semantics`, `compileToMiniC_preserves_ct`, `allVerifiedProgs_miniC_sound_and_ct`, `verifySymbolCT_zero_branch_no_pc_leak` | `MiniC` compiler semantics and CT soundness (`12/12` kernels) plus verified ARM64 disassembly checker. |
| [`MeshOpaque.lean`](lean/VerifiedQKD/MeshOpaque.lean) | 1,452 | `mesh_hop_byte_roundtrip`, `mesh_global_wire_with_mac_indistinguishability`, `mesh_cut_elastic_kraft_converse`, `verified_metro_5node_bottleneck_survival`, `mesh_cross_edge_swap_rejected`, `mesh_hop_refines_verified_ct_codegen` | Multi-hop trusted-node `ElasticMesh-QKD` security, cuts, anti-tagging, and CT codegen refinement. |
| [`StatefulCursor.lean`](lean/VerifiedQKD/StatefulCursor.lean) | 1,230 | `stateful_adaptive_cursor_block_bound`, `verified_65536_chaff_block_tightening`, `blackout_resync_wastage_bound`, `hybrid_elastic_it_fallback`, `hybrid_elastic_pqc_fallback`, `hybrid_chaff_zero_extra_qkd_bits` | Adaptive stateful `BitKeyCursor` multi-block bound ($\text{TV} \le 2R\varepsilon_{\text{PA}}$), blackout bound, PQ-hybrid dual fallback. |
| [`ReconciliationAndOTP.lean`](lean/VerifiedQKD/ReconciliationAndOTP.lean), [`EndToEnd.lean`](lean/VerifiedQKD/EndToEnd.lean), [`Engine.lean`](lean/VerifiedQKD/Engine.lean), [`Main.lean`](lean/VerifiedQKD/Main.lean), [`Audit.lean`](lean/VerifiedQKD/Audit.lean), [`VerifiedQKD.lean`](lean/VerifiedQKD.lean) | 1,158 | `verified_100_photons_50_lost_delivers_QKD`, `fastHornerMac_eq_polyMac`, 204 `#print axioms` checks | Binaries `qkd_verify`, `qkd_engine`, `qkd_codegen`, `qkd_arm64_audit` and `leanchecker` audit. |
| **Total (30 files)** | **17,087** | **654 theorems (`513` public, `141` private); `204` audited (`198` standard + `6` zero-axiom)** | **Zero Mathlib, zero `sorry`, `leanchecker` PASS (`87/87` jobs).** |

---

## Repository Layout

| Path | Contents |
|---|---|
| [`lean/`](lean/) | Zero-Mathlib Lean 4.36.0 proofs (`30` files, `17,087` LOC, `654` theorems), `MiniCSound` compiler pass, `qkd_codegen`, and `qkd_arm64_audit`. |
| [`c_engine/`](c_engine/) | Auto-generated [`verified_generated_m127.h`](c_engine/verified_generated_m127.h), C11 framing/MAC engines (`verified_qkd_v3.c`, `elastic_qkd.c`), Dudect harness, and OpenSSL 3 baseline harness (`bench_baselines.c`). |
| [`python/verified_qkd/`](python/verified_qkd/) | Reference framing/QKD modules, Lim et al. (2014) finite-size decoy-state rate model (`optical_trace.py`), mutual-TLS ETSI GS QKD 014/004 server & client (`etsi_hil.py`), and multi-hop mesh simulator (`mesh.py`). |
| [`tests/`](tests/) | End-to-end `pytest` suite (`59` tests covering QKD primitives, Lean codegen parity, `MiniC` delegation, ARM64 disassembly rejection, OpenSSL baselines, and live mTLS mesh fault injection). |
| [`scripts/`](scripts/) | Reproducible benchmark runners (`bench_paper_eval.py`, `bench_mesh_hil.py`), paper figure generator (`generate_paper_figures.py`), and check scripts. |
| [`paper/`](paper/) | 18-page preprint ([`elastic_opaque_qkd.pdf`](paper/elastic_opaque_qkd.pdf)), LaTeX source ([`elastic_opaque_qkd.tex`](paper/elastic_opaque_qkd.tex)), BibTeX ([`references.bib`](paper/references.bib), 38 entries), and vector figures. |

---

## Quick Start

```bash
# 1. Verify all 654 Lean 4 theorems, run leanchecker, and check 0-byte codegen diff
cd lean && lake build && lake env leanchecker VerifiedQKD
diff -u <(lake exe qkd_codegen) ../c_engine/verified_generated_m127.h

# 2. Build C11 engines and run the Lean-verified ARM64 disassembly checker (12/12 PASS)
cd .. && make c-engine c-engine-v3 arm64-audit

# 3. Run OpenSSL 3 head-to-head baselines and full multi-app/overload/scaling evaluation
make bench-baselines && PYTHONPATH=python python3 scripts/bench_paper_eval.py

# 4. Run full test suite (59/59 pytest)
make test
```

---

## Citation

If you use this code, formalization, or preprint, please cite it using [`CITATION.cff`](CITATION.cff) or:

```bibtex
@misc{hou2026elasticopaque,
  author       = {Steven Hou},
  title        = {Traffic-Hiding Quantum Key Distribution Beyond Shannon's Deterministic Key Barrier},
  year         = {2026},
  howpublished = {\url{https://github.com/Steve8323/elastic-opaque-qkd}}
}
```
