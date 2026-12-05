# Launch Checklist: Public GitHub + arXiv + IACR ePrint + X/Twitter

Everything in this repository is built, verified, and independently re-audited for Release **v4.0.1**.

---

## 1. Public GitHub Repository (`v4.0.1`)

Live repository: `https://github.com/Steve8323/elastic-opaque-qkd` (embedded in `paper/elastic_opaque_qkd.tex`, `paper/elastic_opaque_qkd.pdf`, `paper/arxiv_submission.tar.gz`, `CITATION.cff`, and `README.md`).

- **Repo Description**:
  > Traffic-Hiding QKD in pure Lean 4 (654 thms, 204 audited, 0 sorry) + verified Lean->MiniC->C11 codegen & ARM64 binary verifier (75.77 Gbps M127 MAC beating OpenSSL 3 Poly1305) + live mTLS ETSI-014/004 ElasticMesh-QKD

---

## 2. arXiv & IACR ePrint Submission

### arXiv (`https://arxiv.org/submit`)
- **Upload file**: `paper/arxiv_submission.tar.gz` (contains `elastic_opaque_qkd.tex`, `elastic_opaque_qkd.bbl`, `references.bib`, and the 5 used PDF figures in `figures/`, with ZERO `.aux`/`.pdf` root artifacts).
- **Recommended Categories**:
  - **Primary**: `cs.CR` (Cryptography and Security)
  - **Cross-list**: `quant-ph` (Quantum Physics) and `cs.LO` (Logic in Computer Science)
- **Title**:
  > Traffic-Hiding Quantum Key Distribution Beyond Shannon's Deterministic Key Barrier
- **Comments field**:
  > 18 pages (14 pp. main body, 38 references, Appendices A-C), 6 figures (5 plots/diagrams and 1 algorithm figure), 7 tables. Pure zero-Mathlib Lean 4.36.0 formalization (30 files, 17,087 LOC, 654 theorems, 204 kernel-audited, 0 sorry, leanchecker passed), stateful adaptive-cursor multi-block and zero-QKD-cost PQ-hybrid dual-fallback proofs, mechanized MiniC compiler soundness feeding deterministic Lean->C11 constant-time codegen, verified ARM64 disassembly checker (75.77 Gbps IT M127 MAC beating OpenSSL 3 Poly1305 and tracking ARMv8 AES-256-GMAC within 0.7%; dual Dudect |t|=0.49, 0.59), and live mTLS ETSI GS QKD 014/004 multi-hop ElasticMesh-QKD evaluation at https://github.com/Steve8323/elastic-opaque-qkd
- **License**: arXiv.org perpetual non-exclusive license (or CC BY 4.0).

### IACR ePrint (`https://eprint.iacr.org/submit`)
- **Upload file**: `paper/elastic_opaque_qkd.pdf` (plus optional source tarball `paper/arxiv_submission.tar.gz`).
- **Category**: *Foundations* / *Implementation*
- **Keywords**: `quantum key distribution`, `traffic analysis`, `one-time pad`, `formal verification`, `Lean 4`, `constant-time`, `verified compilation`, `post-quantum hybrid`
- **Tip**: IACR ePrint typically publishes within 24 hours without requiring an arXiv endorser, giving an immediate citable preprint link (`eprint.iacr.org/2026/XXXX`).
