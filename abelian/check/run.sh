#!/usr/bin/env bash
# Checks the proof with two kernels that share no code. Needs elan (https://github.com/leanprover/elan),
# git, and about 7 GB of disk for the compiled Mathlib. The checks themselves take about a minute.
set -euo pipefail
cd "$(dirname "$0")/.."
[ "${1:-}" = "--no-cache-get" ] || lake exe cache get
BIN="$(lake env lean --print-prefix)/bin"
THEOREMS="GraevZeroDim.zeroDimensional_graev_iff GraevZeroDim.zeroDimensional_free_iff GraevZeroDim.zeroDimensional_free_iff_graev GraevZeroDim.exists_metric_zeroDimensional_both GraevZeroDim.exists_complete GraevZeroDim.mem_nhds_graev GraevZeroDim.isTopologicalGroup_free GraevZeroDim.nhds_one_free"

echo "== 1. Lean: compile the file and print the axioms"
lake build
echo "== 2. Lean's own kernel again, reading the compiled file (leanchecker-paranoid)"
lake env "$BIN/leanchecker-paranoid" GraevGroupCriterion
echo "accepted"
echo "== 3. nanoda, an independent kernel written in Rust, on the exported proof"
lake env "$BIN/leanexport" GraevGroupCriterion -- $THEOREMS > check/export.ndjson
: > check/nanoda_statements.txt
"$BIN/nanoda_bin" check/nanoda.json
echo "The statements as nanoda reads them are in check/nanoda_statements.txt"
