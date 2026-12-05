#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PYTHONPATH="${ROOT_DIR}/python"

echo "=========================================="
echo " 1. Running Full Python + C11 + Mesh Test Suite (pytest)"
echo "=========================================="
python3 -m pytest -v "${ROOT_DIR}/tests/"

echo ""
echo "=========================================="
echo " 2. Running 100-Photon / 50-Lost Demo"
echo "=========================================="
python3 -m verified_qkd demo-100

echo ""
echo "=========================================="
echo " 3. Running OpaqueFrame, CompactOpaque & ElasticOpaque"
echo "=========================================="
python3 -m verified_qkd demo-opaque
echo ""
python3 -m verified_qkd demo-compact
echo ""
python3 -m verified_qkd demo-elastic
echo ""
echo "=========================================="
echo " 3b. Running Live ETSI GS QKD 014 + Multi-Gbps C Engine"
echo "=========================================="
python3 -m verified_qkd etsi-demo
if [ -x "${ROOT_DIR}/c_engine/bench_qkd" ]; then
  echo ""
  "${ROOT_DIR}/c_engine/bench_qkd"
fi
if [ -x "${ROOT_DIR}/c_engine/bench_v3" ]; then
  echo ""
  "${ROOT_DIR}/c_engine/bench_v3"
fi
echo ""
echo "=========================================="
echo " 3c. Running Live 5-Node mTLS ETSI-014/004 ElasticMesh-QKD Benchmark"
echo "=========================================="
python3 "${ROOT_DIR}/scripts/bench_mesh_hil.py"

echo ""
echo "=========================================="
echo " 4. Benchmarking Loss Rates (0% - 99%)"
echo "=========================================="
python3 -m verified_qkd benchmark-loss

echo ""
echo "=========================================="
echo " 5. Cross-Checking Python vs Lean 4 Witness"
echo "=========================================="
if [ -f "${ROOT_DIR}/twitter/lean_verify_report.json" ]; then
  python3 -m verified_qkd cross-check-lean --lean-json "${ROOT_DIR}/twitter/lean_verify_report.json"
else
  echo "Skipping cross-check (twitter/lean_verify_report.json not found yet)."
fi

echo ""
echo "All checks completed successfully!"
