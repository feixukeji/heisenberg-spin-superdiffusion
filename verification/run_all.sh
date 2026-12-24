#!/bin/bash
# Run all checks.  Needs python3 with numpy and scipy.  Output goes to output/; compare with
# reference_output/.  Usage: bash run_all.sh [number of parallel jobs, default 4]
cd "$(dirname "$0")" || exit 1
mkdir -p output
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
run() {
  local start=$SECONDS
  if python3 "$1" > "output/${1%.py}.txt" 2>&1; then
    echo "ok      $1  ($((SECONDS - start)) s)"
  else
    echo "FAILED  $1"; return 1
  fi
}
export -f run
ls s[0-9]*.py | sort | xargs -P "${1:-4}" -I{} bash -c 'run {}'
status=$?
[ $status -eq 0 ] && echo "all checks passed" || echo "some checks failed"
exit $status
