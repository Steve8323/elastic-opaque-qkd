# Launch Checklist: Public GitHub + arXiv + IACR ePrint + X/Twitter

Everything in this repository is built, verified, and independently re-audited. Follow these exact steps in order to publish cleanly.

---

## 1. Public GitHub Repository Launch (~5 min)

1. Review `git status` and confirm zero build/temp files are tracked:
   ```bash
   git status
   ```
2. Create a new public GitHub repository (e.g., `verified-qkd` or `elastic-opaque-qkd`):
   - **With GitHub CLI**:
     ```bash
     gh repo create elastic-opaque-qkd --public --source=. --remote=origin --push \
       --description "VerifiedQKD v3: ElasticOpaque/ElasticMesh-QKD in pure Lean 4 (589 thms, 174 audited, 0 sorry) + Lean->C11 verified CT codegen (68.15 Gbps M127 MAC, 0 secret branches) + mTLS ETSI GS QKD 014/004 HIL"
     ```
   - **Or manually** on github.com -> New Repository -> copy remote URL:
     ```bash
     git remote add origin https://github.com/Steve8323/elastic-opaque-qkd.git
     git branch -M main
     git push -u origin main
     ```
3. Live repository URL (`https://github.com/Steve8323/elastic-opaque-qkd`) is already embedded in `paper/elastic_opaque_qkd.tex`, `paper/elastic_opaque_qkd.pdf`, `paper/arxiv_submission.tar.gz`, `CITATION.cff`, and `twitter/TWITTER_THREAD.md`.

---

## 2. arXiv & IACR ePrint Submission (~10 min)

### arXiv (`https://arxiv.org/submit`)
- **Upload file**: `paper/arxiv_submission.tar.gz` (already includes `elastic_opaque_qkd.tex`, `elastic_opaque_qkd.bbl`, `references.bib`, and `figures/*.pdf`, with ZERO `.aux`/`.pdf` artifacts).
- **Recommended Categories**:
  - **Primary**: `cs.CR` (Cryptography and Security)
  - **Cross-list**: `quant-ph` (Quantum Physics) and `cs.LO` (Logic in Computer Science)
- **Title**:
  > Traffic-Hiding Quantum Key Distribution Beyond Shannon's Deterministic Key Barrier
- **Comments field**:
  > 17 pages, 5 figures, 4 tables. Pure Lean 4.36.0 formalization (25 submodules + root = 26 files, 14,455 LOC, 589 theorems, 174 kernel-audited, 0 sorry, leanchecker passed), verified Lean 4 -> C11 constant-time codegen (68.15 Gbps M127 Mesh-AAD MAC, 0 branches in 8 generated kernels, dual Dudect |t|=0.49 & 0.59), and multi-hop ElasticMesh-QKD + mTLS ETSI GS QKD 014/004 HIL testbed available at https://github.com/Steve8323/elastic-opaque-qkd
- **License**: arXiv.org perpetual non-exclusive license (or CC BY 4.0).

### IACR ePrint (`https://eprint.iacr.org/submit`)
- **Upload file**: `paper/elastic_opaque_qkd.pdf` (plus optional source tarball `paper/arxiv_submission.tar.gz`).
- **Category**: *Foundations* / *Implementation* (keywords: `quantum key distribution`, `traffic analysis`, `one-time pad`, `formal verification`, `Lean 4`, `constant-time`).
- **Tip**: IACR ePrint usually publishes within 24 hours without requiring an arXiv endorser, giving you an immediate citable preprint link (`eprint.iacr.org/2026/XXXX`) even if arXiv asks for a first-time endorser!

---

## 3. X / Twitter Launch Thread (~5 min)

Post the 7-tweet thread from `twitter/TWITTER_THREAD.md` on the same day your GitHub repo and ePrint/arXiv links go live:
- **Tweet 1**: Attach `twitter/fig8_elastic_opaque_breakthrough.png` (4,097×/4,112× key cut + 180.7 km fiber + Super-Rate Bursting)
- **Tweet 4**: Attach `twitter/fig9_multigbps_verified_engine.png` (68.9 Gbps certified 39-digit `2^127-1` + 0 secret ARM64 conditional branches + ETSI 014)
- **Tweet 6**: Attach `twitter/fig1_hero_100_photons.png` (100 unique photons, 50 lost, `"QKD!"` delivered)
- **Tweet 7**: Attach `twitter/fig4_lean4_proof_stack.png` (and `paper/figures/fig_mesh_hil_v3.pdf` for the v3 26-file, 14,455-LOC, 589-theorem, 174-audited, 0-sorry Lean 4 stack + Lean→C11 codegen + 5-node mesh!) + link to GitHub + arXiv/ePrint!
