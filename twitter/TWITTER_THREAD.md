# Research Summary Thread (`v4.0.1`)

Draft thread summarizing the 18-page preprint and artifact repository (`https://github.com/Steve8323/elastic-opaque-qkd`).

---

### Post 1 (Problem & Core Idea)
> Attach: `twitter/fig_v4_architecture.png`

Standard QKD + one-time pad hides message contents, but leaks packet lengths and link activity. Deterministic fixed-width cover traffic closes that leak at a steep physical cost: Shannon's secrecy bound forces every $B$-bit wire slot, including idle chaff, to burn at least $B+1$ bits of shared QKD key. On standard telecom fiber (0.2 dB/km), that starves a 100 MHz single-photon link past 20.0 km.

I wrote a preprint and Lean 4 formalization of ElasticOpaque-QKD (single-link) and ElasticMesh-QKD (multi-hop trusted-node) exploiting a physical asymmetry inside every QKD transceiver: shared fiber-distributed key is scarce, while local QRNG entropy is plentiful and never crosses the fiber.

By encrypting a 1-bit active flag and active payload bytes with shared QKD key and filling unused bytes and idle slots with local QRNG randomness under a certified $\mathbb{F}_{2^{127}-1}$ polynomial MAC, idle chaff drops from $B+1$ shared QKD bits to 1 encryption bit (+127-bit MAC pad) with exact 0.0-bit wire leakage.

---

### Post 2 (Tight Converse, Stateful Cursor & PQ-Hybrid Fallback)
How close is 1-bit chaff to optimal? Proving Kraft's inequality over $\mathbb{Q}$ in Lean 4 without Mathlib yields the Elastic Kraft–Shannon Converse for any online randomized zero-leak cipher:

`2^(-L_chaff) + sum_{l=0}^B 2^(-(L(l) - l)) <= 1`

which ElasticOpaque matches with equality.

In `StatefulCursor.lean`, I also prove two deployment-level bounds:
- Adaptive stateful cursor security across $R$ privacy-amplified QKD blocks: $\text{TV} \le 2R\varepsilon_{\text{PA}}$ rather than the naive $2T\varepsilon_{\text{PA}}$ per-epoch union bound (65,536x tighter when one 65,536-bit PA block spans 65,536 idle slots).
- Dual-Fallback PQ-Hybrid: masking `(wire || tag)` with a shared PQC/ChaCha20 stream costs 0 extra QKD bits while retaining everlasting IT security if PQC breaks and computational traffic hiding if optical QKD hardware is compromised.

---

### Post 3 (Fiber Range, Superframes & Multi-Hop Metro Meshes)
> Attach: `twitter/fig_v4_eval.png`

With 64 KB superframes behind a single 127-bit $\mathbb{F}_{2^{127}-1}$ MAC (forgery $< 2^{-114}$), idle key burn drops to 128 shared QKD bits (4,097x less than 64 KB CompactOpaque; 4,112x less than 16x4 KB slots), extending zero-leakage fiber from 20.0 km to 200.7 km (+180.7 km) and supporting repeated 16.46 Mbps full-wire bursts over a 65 km (2.07 Mbps) link.

On a live 5-node (20–140 km) mTLS ETSI GS QKD 014/004 TCP mesh driven by Lim et al. (2014) finite-size decoy-state BB84 rates:
- Sparse baseline: 85.78x total key reduction (200x on the 140 km bottleneck), 0 vs. 61 starved epochs.
- 120-epoch mixed multi-app trace (VoIP, SCADA, TLS 1.3 RPC, DASH): 85/85 lossless, 16.73x key cut, 100.0% vs. 69.5% key-buffer uptime (4.17% deterministic uptime on 140 km E5).
- 6.3x overload on E5: 10/10 lossless via 30 graceful 128-bit chaff backpressure events.

---

### Post 4 (Lean 4 -> MiniC -> C11 Codegen, ARM64 Audit & OpenSSL 3 Baselines)
The full stack is verified in 30 zero-Mathlib Lean 4.36.0 files (17,087 LOC, 654 theorems, 204 `#print axioms` audited, 0 `sorry`, `leanchecker` passed across 87 jobs), including:
- Lucas–Pratt primality certificates for both `2^61 - 1` and 39-digit `2^127 - 1`.
- Constant-time IR non-interference (`CodegenIR.lean`) and mechanized `MiniC` compiler soundness (`MiniCSound.lean`) feeding `lake exe qkd_codegen` directly (0-byte diff vs. `verified_generated_m127.h`).
- Verified ARM64 disassembly checker (`lake exe qkd_arm64_audit`) passing 12/12 primary symbols on `otool -tv` (0 branches / 0 divisions in all 8 exported generated kernels; 0 secret branches in framing wrappers).

On a single Apple M4 core vs. OpenSSL 3.6.4:
- Lean-emitted IT M127 MAC: 75.77 Gbps (16 KB) / 72.52 Gbps (4 KB), beating OpenSSL Poly1305 (69.28 / 68.06 Gbps) at every size and tracking hardware ARMv8 AES-256-GMAC within 0.7%.
- Mesh AEAD: 31.17 Gbps at 4 KB (1.76x faster than OpenSSL ChaCha20-Poly1305); full-frame PQ-Hybrid: 13.00 Gbps (+0 QKD bits).
- Dual 152k-frame/class Dudect passes (`|t| = 0.49` real/chaff; `|t| = 0.59` valid/bad MAC).

Preprint PDF (18 pp., 38 references) and reproducible code (`59/59` pytest):
https://github.com/Steve8323/elastic-opaque-qkd
