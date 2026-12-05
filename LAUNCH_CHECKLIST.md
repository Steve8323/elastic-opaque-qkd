# Preprint Submission Notes (`v4.0.1`)

Submission metadata for the repository (`https://github.com/Steve8323/elastic-opaque-qkd`), arXiv, and IACR ePrint.

---

## Repository Metadata

- **Description**:
  > Traffic-hiding QKD (ElasticOpaque & ElasticMesh) formally verified in Lean 4, with MiniC-to-C11 constant-time codegen, ARM64 binary auditing, and mTLS ETSI GS QKD 014/004.
- **Preprint PDF**: `paper/elastic_opaque_qkd.pdf` (18 pages)
- **Source Bundle**: `paper/arxiv_submission.tar.gz` (attached to GitHub Release `v4.0.1`; contains `elastic_opaque_qkd.tex`, `elastic_opaque_qkd.bbl`, `references.bib`, and the 5 vector PDF figures in `figures/`)

---

## arXiv (`https://arxiv.org/submit`)

- **Upload**: `paper/arxiv_submission.tar.gz`
- **Categories**: Primary `cs.CR` (Cryptography and Security); cross-list `quant-ph` and `cs.LO`
- **Title**:
  > Traffic-Hiding Quantum Key Distribution Beyond Shannon's Deterministic Key Barrier
- **Comments**:
  > 18 pages (14 pp. main body, 38 references, Appendices A-C), 6 figures (5 plots/diagrams and 1 algorithm figure), 7 tables. Dependency-free Lean 4.36.0 formalization (30 files, 17,087 LOC, 654 theorems, 204 kernel-audited, 0 sorry, leanchecker passed), stateful adaptive-cursor multi-block and zero-QKD-cost PQ-hybrid dual-fallback proofs, mechanized MiniC compiler soundness feeding deterministic Lean->C11 constant-time codegen, verified ARM64 disassembly checker (75.77 Gbps IT M127 MAC beating OpenSSL 3 Poly1305 and tracking ARMv8 AES-256-GMAC within 0.7%; dual Dudect |t|=0.49, 0.59), and live mTLS ETSI GS QKD 014/004 multi-hop ElasticMesh-QKD evaluation at https://github.com/Steve8323/elastic-opaque-qkd
- **License**: arXiv.org perpetual non-exclusive license (or CC BY 4.0)

---

## IACR ePrint (`https://eprint.iacr.org/submit`)

- **Upload**: `paper/elastic_opaque_qkd.pdf` (optional source tarball: `paper/arxiv_submission.tar.gz`)
- **Category**: *Foundations* / *Implementation*
- **Keywords**: `quantum key distribution`, `traffic analysis`, `one-time pad`, `formal verification`, `Lean 4`, `constant-time`, `verified compilation`, `post-quantum hybrid`
