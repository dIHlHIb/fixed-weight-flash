#!/bin/sh
# Rebuild every module from source, then check each reported dependency list.
set -eu
CDPATH=''
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
version=$("$LEAN" --version)
case "$version" in
  'Lean (version 4.19.0,'*) printf '%s\n' "$version" ;;
  *) echo "Expected Lean 4.19.0, found $version" >&2; exit 1 ;;
esac
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|opaque|ofReduceBool|ofReduceNat)([^[:alnum:]_]|$)' Flash/*.lean; then
  echo 'Unexpected declaration or proof shortcut' >&2
  exit 1
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/lean-check.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$out/Flash"
export LEAN_PATH="$out"
for m in Statement Basics Cycle Tile Join Adjust Geometry Connect Many Words Balance Lift Orbit     Layer Binomial Main Examples Audit; do
  echo "$m"
  "$LEAN" -j1 -o "$out/Flash/$m.olean" "Flash/$m.lean" >"$out/log" 2>&1 || {
    cat "$out/log" >&2
    exit 1
  }
  cat "$out/log"
done
# Audit is last. Check both the count of reports and the names in each list.
awk '
  NR==FNR { if ($1=="#print" && $2=="axioms") want++; next }
  /does not depend on any axioms/ { seen++; next }
  /depends on axioms:/ {
    seen++
    sub(/^.*depends on axioms: /,"")
    if ($0 !~ /^\[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$/) bad=1
  }
  END { if (bad || !want || seen!=want) exit 1 }
' Flash/Audit.lean "$out/log" || { echo "Unexpected or missing axiom report" >&2; exit 1; }
echo 'All Lean checks passed.'
