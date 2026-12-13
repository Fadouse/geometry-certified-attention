#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python_bin=${PYTHON:-python3}

"$python_bin" -B verification/verify.py
if [[ -n "${HEADS_DIR:-}" ]]; then
    "$python_bin" -B verification/heads.py "$HEADS_DIR"
fi
if [[ -n "${CONTEXT_DIR:-}" ]]; then
    "$python_bin" -B verification/context.py "$CONTEXT_DIR"
fi
"$python_bin" -B verification/make_math_figures.py
./paper/build.sh

cd lean
lake build CertifiedAttention
lake env lean CertifiedAttention/AxiomCheck.lean
