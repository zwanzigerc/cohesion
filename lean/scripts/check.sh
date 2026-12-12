#!/usr/bin/env bash
# Run from any directory. Pass --cache on a fresh checkout to download mathlib artifacts.
set -euo pipefail
cd "$(dirname "$0")/.."
export MATHLIB_NO_CACHE_ON_UPDATE=1

if [[ ${1:-} == --cache ]]; then
  # Resolve the manifest before reading imports from dependency checkouts.
  lake env true
  # The cache tool follows transitive imports inside mathlib. Supply every
  # directly imported mathlib module, including those used only by tests.
  imports=$(
    find . .lake/packages/elementaryToposes -name .lake -prune -o -name '*.lean' -type f -exec \
      awk '$1 == "public" { $1 = $2; $2 = $3 }
           $1 == "import" && $2 ~ /^Mathlib(\.|$)/ { print $2 }' {} + | sort -u
  )
  [[ -n "$imports" ]]
  # Lean module names are whitespace-free.
  printf '%s\n' "$imports" | xargs lake exe cache get
fi

lake build
# Also build the library aggregates used only by the full audit.
lake build elementaryToposes/ElementaryToposes elementaryToposes/ToposPort
for test in ProofAudit.lean IntegrationAudit.lean scripts/CheckPackage.lean \
    {Counterexample,RealContinuity,Positive}/Audit.lean \
    verification-*/*.lean *Statements.lean; do
  lake env lean "$test"
done
lake env leanchecker --verbose Cohesion Counterexample Positive RealContinuity \
  PointlessEnd InternalHeight ContinuityChoice ModalForm ElementaryToposes ToposPort
