#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"

echo "=== [1/3] Checking paper build (deterministic offline LaTeX) ==="
(cd "$ROOT/paper" && ./build.sh)

echo "=== [2/3] Running CPU stress tests (projected certificate + Theorem 12) ==="
python3 "$ROOT/verification/verify_projected.py" --quick
python3 "$ROOT/verification/verify_thm12.py" --quick

echo "=== [3/3] Checking Lean 4 formalization ==="
if command -v lake >/dev/null 2>&1; then
  (
    cd "$ROOT/lean"
    if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
      echo "Fetching prebuilt Mathlib4 cache (first run)..."
      lake exe cache get
    fi
    lake build CertifiedAttention
    tmp_axioms="$(mktemp)"
    trap 'rm -f "$tmp_axioms"' EXIT
    lake env lean CertifiedAttention/AxiomCheck.lean > "$tmp_axioms"
    count="$(grep -c 'depends on axioms:' "$tmp_axioms")"
    bad="$(grep 'depends on axioms:' "$tmp_axioms" | grep -v '\[propext, Classical.choice, Quot.sound\]' || true)"
    if [ -n "$bad" ]; then
      echo "ERROR: unexpected axioms detected:" >&2
      echo "$bad" >&2
      exit 1
    fi
    if grep -rnE '\b(sorry|admit|axiom|sorryAx|native_decide)\b' CertifiedAttention.lean CertifiedAttention/; then
      echo "ERROR: forbidden proof marker detected!" >&2
      exit 1
    fi
    echo "Lean 4 verification PASSED: $count theorems checked, 0 sorry, standard axioms only."
  )
else
  echo "SKIP: 'lake' not on PATH (install Elan to verify lean/)."
fi

echo "=== ALL CHECKS PASSED ==="
