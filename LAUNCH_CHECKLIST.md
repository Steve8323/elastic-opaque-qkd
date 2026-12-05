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
       --description "ElasticOpaque-QKD v2: 4,097x/4,112x less QKD key & +180.7 km fiber in pure Lean 4 (459 thms, 131 audited, 0 sorry) + 68.9 Gbps certified M127 constant-time C engine + ETSI GS QKD 014"
     ```
   - **Or manually** on github.com -> New Repository -> copy remote URL:
     ```bash
     git remote add origin https://github.com/<YOUR_USERNAME>/elastic-opaque-qkd.git
     git branch -M main
     git push -u origin main
     ```
3. Once pushed, copy your live GitHub URL into:
   - `paper/elastic_opaque_qkd.tex` footnote (`\thanks{...}`), then re-run `make paper` to refresh `paper/elastic_opaque_qkd.pdf` and `paper/arxiv_submission.tar.gz`.
   - `twitter/TWITTER_THREAD.md` (replace `[INSERT GITHUB LINK]` in Tweet 7).

---

## 2. arXiv & IACR ePrint Submission (~10 min)

### arXiv (`https://arxiv.org/submit`)
- **Upload file**: `paper/arxiv_submission.tar.gz` (already includes `elastic_opaque_qkd.tex`, `elastic_opaque_qkd.bbl`, `references.bib`, and `figures/*.pdf`, with ZERO `.aux`/`.pdf` artifacts).
- **Recommended Categories**:
  - **Primary**: `cs.CR` (Cryptography and Security)
  - **Cross-list**: `quant-ph` (Quantum Physics) and `cs.LO` (Logic in Computer Science)
- **Title**:
  > ElasticOpaque-QKD: Breaking Shannon's Deterministic Key Barrier for Traffic-Hiding Quantum Key Distribution with Machine-Checked Lean 4 Proofs and a 68.9 Gbps Constant-Time Engine
- **Comments field**:
  > 13 pages, 4 figures, 3 tables. Pure Lean 4.36.0 formalization (21 submodules + root = 22 files, 10,221 LOC, 459 theorems, 131 kernel-audited, 0 sorry, leanchecker passed), 68.9 Gbps constant-time C11 engine (0 secret ARM64 conditional branches), and ETSI GS QKD 014 implementation available at https://github.com/<YOUR_USERNAME>/elastic-opaque-qkd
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
- **Tweet 7**: Attach `twitter/fig4_lean4_proof_stack.png` (Full 22-file, 10,221-LOC, 459-theorem, 131-audited, 0-sorry Lean 4 DAG) + link to GitHub + arXiv/ePrint!
