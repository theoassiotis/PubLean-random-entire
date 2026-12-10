#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
unset COMPARATOR_BWRAP LAKE_CHECK_EXPORT
paranoid=()
if [[ "${1:-}" == --paranoid ]]; then
  paranoid=(--paranoid)
  shift
fi
if (( $# == 0 )); then set -- Core Analysis Probability Ensembles; fi
for suite in "$@"; do
  case "$suite" in Core|Analysis|Probability|Ensembles) ;;
    *) echo "Unknown suite $suite" >&2; exit 2 ;; esac
done
python3 verification/check.py
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/comparator.XXXXXX)
lean --version | tee "$logs/lean-version.log"
grep -Fq 'version 4.36.0-rc2,' "$logs/lean-version.log"
command -v bwrap >/dev/null
bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc /bin/true
result=0
for suite in "$@"; do
  code=0
  timeout --kill-after=30s "${COMPARATOR_TIMEOUT:-45m}" lake comparator \
    --config "comparators/$suite/comparator.json" "${paranoid[@]}" \
    > "$logs/$suite.log" 2>&1 || code=$?
  printf '%s\t%s\n' "$suite" "$code" | tee -a "$logs/status.tsv"
  tail -n 5 "$logs/$suite.log"
  if (( code != 0 )); then result=1; fi
done
echo "Logs: $logs"
exit "$result"
