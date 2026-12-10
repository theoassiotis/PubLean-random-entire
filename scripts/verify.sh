#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
python3 verification/check.py
lake build
lake build +ComparatorChecks.Core.Solution +ComparatorChecks.Analysis.Solution +ComparatorChecks.Probability.Solution +ComparatorChecks.Ensembles.Solution
mkdir -p .lake/release-verification
log=$(mktemp .lake/release-verification/axioms.XXXXXX)
lake env lean verification/Check.lean > "$log" 2>&1
python3 verification/check.py --axiom-log "$log"
exec bash scripts/verify-comparator.sh "$@"
