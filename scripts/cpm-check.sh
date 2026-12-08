#!/bin/sh
# The cpm-lean gate — one command, seven rules (cpm-lean/PLAN.md §4).
#
# GREEN requires ALL of:
#   1. no sorry/admit token in any Lean source of the lane;
#   2. offline `lake build` with ZERO requires (pure core Lean: no mathlib);
#   3. no `declaration uses 'sorry'` in the build log (a build reports it as a
#      WARNING, so only this rule turns one into a failure);
#   4. the axiom audit runs; `sorryAx` and `Lean.ofReduceBool` are BANNED; every
#      axiom printed is in {propext, Quot.sound, Classical.choice} — and the
#      choice-free count is printed, because PLAN.md §5 asked for {propext,
#      Quot.sound} only and MEASURED that is unattainable over core `Rat`;
#   5. audit completeness in both directions: every theorem declared in
#      Cpm/*.lean appears in Audit.lean, and every stage-1 theorem name of
#      PLAN.md §6 is declared AND audited;
#   6. cpm-lean's own content manifest matches, and dcare/lean still matches
#      geometry-lean/scripts/dcare-lean.manifest (this lane must not dirty the
#      calculus it sits beside) — except a known-stale set pinned to recorded
#      (path, sha256) pairs, so a fresh edit to an exempted path still fails;
#   7. probe discipline: every probe under notes/probes/ compiles standalone
#      via `lake env lean` with no sorryAx — the rule a later paper slot needs —
#      and the Dcare bridge (`Bridge.lean`) compiles standalone against dcare's
#      prebuilt oleans, its own `#print axioms` inside rule 4's allowlist.
#
# A FAIL names its symptom. The exit code is the verdict.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"
BUILD_LOG=/tmp/cpm-build.txt
AUDIT_LOG=/tmp/cpm-audit.txt

fail() { echo "FAIL: $*" >&2; exit 1; }
pass() { echo "PASS  $*"; }

echo '=== rule 1: token ban (sorry / admit) ==='
if rg -n '\b(sorry|admit)\b' Cpm/ Audit.lean Cpm.lean Bridge.lean; then
  fail 'rule 1: a sorry/admit token in the Lean sources'
fi
pass 'rule 1: no sorry/admit token'

echo '=== rule 2: offline build, zero requires ==='
if rg -n '^\[\[require\]\]|^ *require ' lakefile.toml; then
  fail 'rule 2: a lake requirement — the lane is pure core (no mathlib)'
fi
if ! lake build > "$BUILD_LOG" 2>&1; then
  cat "$BUILD_LOG"
  fail 'rule 2: lake build'
fi
cat "$BUILD_LOG"
pass 'rule 2: lake build (no requires, offline)'

echo '=== rule 3: no live sorry in the build log ==='
if rg -n "declaration uses 'sorry'" "$BUILD_LOG"; then
  fail 'rule 3: a declaration uses sorry'
fi
pass 'rule 3: no live sorry'

echo '=== rule 4: axiom audit ==='
if ! lake env lean Audit.lean > "$AUDIT_LOG" 2>&1; then
  cat "$AUDIT_LOG"
  fail 'rule 4: the axiom audit errored'
fi
cat "$AUDIT_LOG"
if rg -n 'sorryAx' "$AUDIT_LOG"; then
  fail 'rule 4: sorryAx in a public theorem'
fi
if rg -n 'Lean\.ofReduceBool|Lean\.trustCompiler' "$AUDIT_LOG"; then
  fail 'rule 4: Lean.ofReduceBool / trustCompiler (native_decide) in a public theorem'
fi
outside=$(rg -o --no-filename 'depends on axioms: \[([^]]*)\]' -r '$1' "$AUDIT_LOG" \
  | tr ',' '\n' | sed 's/^ *//; s/ *$//' | sort -u \
  | rg -v '^(propext|Quot\.sound|Classical\.choice)$' || true)
if [ -n "$outside" ]; then
  echo "$outside" >&2
  fail 'rule 4: an axiom outside the allowlist {propext, Quot.sound, Classical.choice}'
fi
total=$(rg -c 'depends on axioms:|does not depend on any axioms' "$AUDIT_LOG" || echo 0)
free=$(rg -v 'Classical\.choice' "$AUDIT_LOG" | rg -c 'depends on axioms:|does not depend on any axioms' || echo 0)
echo "axiom policy: $total theorems audited, $free of them choice-free."
echo "               Classical.choice is allowed ONLY because core Rat's own algebra"
echo "               lemmas carry it (MEASURED: Rat.add_assoc, Rat.mul_comm, ... all do),"
echo "               which makes PLAN.md §5's zero-choice allowlist unattainable here."
pass 'rule 4: axiom audit + allowlist'

echo '=== rule 5: audit completeness (both directions) + the stage-1 theorem list ==='
count=0
for t in $(rg -o --no-filename -r '$1' '^theorem ([A-Za-z_][A-Za-z0-9_]*)' Cpm/*.lean); do
  if ! rg -q "^#print axioms (C\.)?$t\$" Audit.lean; then
    fail "rule 5: theorem $t is not audited in Audit.lean"
  fi
  count=$((count + 1))
done
for t in C.conj_conj C.conj_mul dagger_dagger dagger_id dagger_comp comp_assoc \
         id_left id_right dagger_kron kron_assoc trace_kron trace_dagger \
         hermitian_dagger psd_kron psd_trace_nonneg; do
  base=${t#C.}
  if ! rg -q "^theorem $base " Cpm/*.lean; then
    fail "rule 5: the stage-1 theorem $t of PLAN.md §6 is missing"
  fi
  if ! rg -q "^#print axioms $t\$" Audit.lean; then
    fail "rule 5: the stage-1 theorem $t of PLAN.md §6 is not audited"
  fi
done
pass "rule 5: $count theorems all audited; all 15 stage-1 names present"

echo '=== rule 6: cpm-lean content manifest + dcare/lean read-only re-verify ==='
find . -name .lake -prune -o -name cpm-lean.manifest -prune -o -type f -print \
  | LC_ALL=C sort | xargs sha256sum | sed 's#\./##' > /tmp/cpm-manifest-now.txt
want=$(sha256sum scripts/cpm-lean.manifest | awk '{print $1}')
got=$(sha256sum /tmp/cpm-manifest-now.txt | awk '{print $1}')
if [ "$want" != "$got" ]; then
  echo '--- recorded manifest vs the tree now (changed files) ---' >&2
  if command -v diff >/dev/null 2>&1; then
    diff scripts/cpm-lean.manifest /tmp/cpm-manifest-now.txt >&2 || true
  fi
  echo 'regenerate only when the change is intended:' >&2
  echo '  find . -name .lake -prune -o -name cpm-lean.manifest -prune -o -type f -print \' >&2
  echo '    | sort | xargs sha256sum | sed "s#\./##" > scripts/cpm-lean.manifest' >&2
  fail 'rule 6: cpm-lean differs from scripts/cpm-lean.manifest'
fi
echo "$(wc -l < /tmp/cpm-manifest-now.txt) files under cpm-lean match the manifest"

# dcare/lean is READ-ONLY for this lane: re-verify it against geometry-lean's
# recorded manifest, so a change here is caught. MEASURED 2026-11-27 in this
# container: that manifest is STALE ON MAIN — dcare/lean gained five files and
# changed two after the manifest was recorded, so geometry-lean's own
# geo-check.sh rule 6 is already RED on main, independently of this lane. The
# check below therefore HARD-FAILS on any divergence outside the recorded
# known-stale set, and prints that set, rather than making this lane red for a
# pre-existing condition it must not repair (dcare/ and geometry-lean/ are
# read-only here, and regenerating their manifest is forbidden).
#
# The known-stale set is pinned to (path, sha256) PAIRS, not to paths: the
# hashes below are the ones MEASURED on the main tree for those seven entries.
# A fresh edit to any of them is therefore a CHANGED line whose hash is not in
# the set, and it FAILS — matching by path alone would have hidden exactly the
# edit this rule exists to catch.
find ../dcare/lean -name .lake -prune -o -type f -print | sort | xargs sha256sum \
  | sed 's#\.\./##' > /tmp/cpm-dcare-now.txt
awk 'NR==FNR { rec[$2] = $1; next }
     { now[$2] = $1 }
     END {
       for (p in now) if (!(p in rec)) print "ADDED " p " " now[p];
       for (p in rec) if (!(p in now)) print "REMOVED " p " " rec[p];
       for (p in now) if ((p in rec) && rec[p] != now[p]) print "CHANGED " p " " now[p];
     }' ../geometry-lean/scripts/dcare-lean.manifest /tmp/cpm-dcare-now.txt | sort \
  > /tmp/cpm-dcare-delta.txt
cat > /tmp/cpm-dcare-known.txt <<'KNOWN'
ADDED dcare/lean/Dcare/Bridge.lean 2d438d8bfa67a27bc35567feb21ee9018238e6f574bd25ab8c78acb89c89d49b
ADDED dcare/lean/Dcare/CompSubst.lean 2d797f21def4ed033ce833229729548ed6d99370a5ad99eadb746aa1be8db567
ADDED dcare/lean/Dcare/DerivSubst.lean 11974ae11c71fccaf3decace39a95a2ae831570840be845a32d501e66a77c6a8
ADDED dcare/lean/Dcare/Reduction.lean 86021d3463d124e39d46631b4fcc58db6daa1eabc6a9c44d79897acf426bc473
ADDED dcare/lean/Dcare/Rename.lean 7bcb226842fcf446beb50e93e3fbbb45137f1cd7b5e816354e5d4ec3179585f9
CHANGED dcare/lean/Audit.lean fb28366a01ad24858d3f23a39385769d0595692bb871ac7ffd3a895b7f3933cf
CHANGED dcare/lean/Dcare.lean 006cae0c32c64309e2a1c5a97492cf735f6aa9f5815f8e2382dfe964211ad979
KNOWN
sort /tmp/cpm-dcare-known.txt > /tmp/cpm-dcare-known-sorted.txt
unexplained=$(awk 'NR==FNR { known[$0] = 1; next } !($0 in known)' \
  /tmp/cpm-dcare-known-sorted.txt /tmp/cpm-dcare-delta.txt)
if [ -n "$unexplained" ]; then
  echo "$unexplained" >&2
  fail 'rule 6: dcare/lean diverges from geometry-lean/scripts/dcare-lean.manifest beyond the known-stale set — the calculus is read-only here'
fi
stale=$(wc -l < /tmp/cpm-dcare-delta.txt)
if [ "$stale" -eq 0 ]; then
  echo 'dcare/lean matches geometry-lean/scripts/dcare-lean.manifest exactly'
  echo '(the known-stale exemption below is now unused: the manifest was regenerated upstream)'
else
  echo "dcare/lean matches geometry-lean's manifest except the $stale KNOWN-STALE entries"
  echo '(pre-existing on main, not caused by this lane, not repaired here):'
  sed 's/^/  /' /tmp/cpm-dcare-delta.txt
fi
pass 'rule 6: own-tree manifest + dcare/lean read-only re-verify'

echo '=== rule 7: probe discipline (+ the dcare bridge) ==='
# Every probe a later paper slot cites lives here and must stand on its own: a
# `.lean` probe compiles with `lake env lean` and shows no sorryAx, and a `.py`
# probe (the independent re-implementation used for falsification) exits 0.
#
# ONE probe is exempt from the bare compile below: `falsify-bridge.lean` imports
# the calculus, so it is compiled WITH dcare's oleans by the bridge step at the
# end of this rule. The other probes stay dcare-free on purpose — a probe that
# could only run beside the calculus would not be an independent control.
DCARE_PROBES="notes/probes/falsify-bridge.lean"
nlean=0
if [ -d notes/probes ]; then
  for p in notes/probes/*.lean; do
    [ -e "$p" ] || continue
    skip=0
    for q in $DCARE_PROBES; do
      if [ "$p" = "$q" ]; then skip=1; fi
    done
    if [ "$skip" -eq 1 ]; then continue; fi
    if ! lake env lean "$p" > /tmp/cpm-probe.txt 2>&1; then
      cat /tmp/cpm-probe.txt
      fail "rule 7: the probe $p does not compile standalone"
    fi
    if rg -n 'sorryAx' /tmp/cpm-probe.txt; then
      fail "rule 7: sorryAx in the probe $p"
    fi
    if rg -n "declaration uses 'sorry'" /tmp/cpm-probe.txt; then
      fail "rule 7: a declaration in the probe $p uses sorry"
    fi
    nlean=$((nlean + 1))
  done
fi
if [ "$nlean" -eq 0 ]; then
  echo 'note: no notes/probes/*.lean yet — a probe a later paper slot cites MUST'
  echo '      live there and MUST compile under this rule.'
else
  pass "rule 7: $nlean Lean probe(s) compile standalone"
fi
npython=0
if [ -d notes/probes ]; then
  for p in notes/probes/*.py; do
    [ -e "$p" ] || continue
    if command -v python3 >/dev/null 2>&1; then
      if ! python3 "$p" > /tmp/cpm-probe-py.txt 2>&1; then
        cat /tmp/cpm-probe-py.txt
        fail "rule 7: the python probe $p is red"
      fi
      npython=$((npython + 1))
    else
      echo "note: python3 is absent, so $p was not run"
    fi
  done
fi
if [ "$npython" -gt 0 ]; then
  pass "rule 7: $npython independent python probe(s) green"
fi

# THE Dcare BRIDGE (`Bridge.lean`). It is NOT in the lake library — the library
# stays require-free (rule 2) and the lane stays pure core — so it is compiled
# standalone here with dcare's PREBUILT oleans on LEAN_PATH, the
# `geometry-lean/Geo/Bridge.lean` pattern (`geo-check.sh:18-28`). Because it is
# outside the library, rule 4's `Audit.lean` (compiled without this LEAN_PATH)
# and rule 5's completeness check over `Cpm/*.lean` cannot see its theorems, so
# the file carries its own `#print axioms` block and rule 4's allowlist is
# applied to THAT output here. Its falsifier is compiled beside it, since only a
# probe with dcare on the path can refute the bridge's near-misses.
# repo-relative first (the lane lives beside dcare/lean in the workspace repo);
# the planning-container absolute path is the fallback.
DCARE_OLEANS="$ROOT/../dcare/lean/.lake/build/lib/lean"
[ -d "$DCARE_OLEANS" ] || DCARE_OLEANS=/workspace/dcare/lean/.lake/build/lib/lean
if [ ! -f "$DCARE_OLEANS/Dcare/Phase.olean" ]; then
  fail "rule 7: dcare's oleans are missing at $DCARE_OLEANS — build dcare/lean first (cd dcare/lean && lake build)"
fi
: > /tmp/cpm-bridge-all.txt
for p in Bridge.lean $DCARE_PROBES; do
  [ -e "$p" ] || fail "rule 7: $p is missing"
  if ! LEAN_PATH="$DCARE_OLEANS:$ROOT/.lake/build/lib/lean" lake env lean "$p" \
      > /tmp/cpm-bridge.txt 2>&1; then
    cat /tmp/cpm-bridge.txt
    fail "rule 7: $p does not compile standalone against dcare's oleans"
  fi
  cat /tmp/cpm-bridge.txt >> /tmp/cpm-bridge-all.txt
  if rg -n 'sorryAx' /tmp/cpm-bridge.txt; then
    fail "rule 7: sorryAx in $p"
  fi
  if rg -n "declaration uses 'sorry'" /tmp/cpm-bridge.txt; then
    fail "rule 7: a declaration in $p uses sorry"
  fi
done
cat /tmp/cpm-bridge-all.txt
outside=$(rg -o --no-filename 'depends on axioms: \[([^]]*)\]' -r '$1' /tmp/cpm-bridge-all.txt \
  | tr ',' '\n' | sed 's/^ *//; s/ *$//' | sort -u \
  | rg -v '^(propext|Quot\.sound|Classical\.choice)$' || true)
if [ -n "$outside" ]; then
  echo "$outside" >&2
  fail "rule 7: the bridge prints an axiom outside rule 4's allowlist"
fi
pass 'rule 7: the dcare bridge + its falsifier compile standalone, axioms in the allowlist'

echo
echo 'ALL 7 RULES PASS'
