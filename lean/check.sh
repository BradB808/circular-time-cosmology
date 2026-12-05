#!/usr/bin/env bash
# Build the Lean 4 formalization from scratch and audit it.
#
# Usage:  cd lean && bash check.sh
#
# Needs elan (the Lean toolchain manager): https://github.com/leanprover/elan
# The Lean version (lean-toolchain) and the exact Mathlib commit (lake-manifest.json)
# are pinned, so elan installs the right compiler and Lake fetches the right Mathlib.
#
# The script fails if the build fails, if any theorem is missing from Audit.lean, if any
# theorem depends on an axiom other than Lean's three standard ones (a `sorry` shows up
# as `sorryAx`, an added axiom under its own name), or if the regenerated audit differs
# from the committed AXIOM_AUDIT.txt.
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1/4  Fetching the prebuilt Mathlib cache (first run downloads about 1 GB)"
lake exe cache get

echo "== 2/4  Building every module"
lake build

echo "== 3/4  Checking that every theorem is in the axiom audit"
missing=0
for f in CircularTime/*.lean; do
  for t in $(grep -h -o -E '^(theorem|lemma) [A-Za-z0-9_.'"'"']+' "$f" | awk '{print $2}'); do
    if ! grep -q -E "^#print axioms CircularTime\.[A-Za-z]+\.${t}\$" Audit.lean; then
      echo "   not audited: $f: $t"
      missing=$((missing + 1))
    fi
  done
done
declared=$(grep -h -c -E '^(theorem|lemma) ' CircularTime/*.lean | awk '{s += $1} END {print s}')
audited=$(grep -c '^#print axioms' Audit.lean)
echo "   theorems declared: $declared, audited: $audited"
if [ "$missing" -ne 0 ] || [ "$declared" -ne "$audited" ]; then
  echo "FAILED: the audit does not cover every theorem"; exit 1
fi

echo "== 4/4  Regenerating the axiom audit"
audit_now="$(mktemp)"
lake env lean Audit.lean > "$audit_now"
bad=$(grep -v -E "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]\$|does not depend on any axioms" "$audit_now" || true)
if [ -n "$bad" ]; then
  echo "FAILED: non-standard axioms (or sorry) found:"; echo "$bad"; exit 1
fi
if ! diff -u AXIOM_AUDIT.txt "$audit_now"; then
  echo "FAILED: the regenerated audit differs from AXIOM_AUDIT.txt"; exit 1
fi
count=$(grep -c "depends on axioms" "$audit_now" || true)
rm -f "$audit_now"
echo
echo "OK: $count theorems build and depend only on propext, Classical.choice and Quot.sound."
