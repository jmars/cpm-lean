#!/usr/bin/env bash
# sync-check.sh — every theorem name the cpm-lean paper cites must exist.
#
# Modeled on physical-iso/scripts/sync-check.sh, with the lanes swapped: the paper
# cites THIS lane's declarations (`Cpm.*`, `CpmBridge.*`), the calculus's
# (`Dcare.*`), and the companion lane's (`Companion.*`). The gate that matters is the
# first: a [MEASURED] label whose voucher
# does not resolve in the tree is a false claim, and a paper is the one place nobody
# re-runs the proof.
#
#   * `Cpm.<name>` / `CpmBridge.<name>` — must be a top-level
#     theorem/def/class/structure/inductive/abbrev in Cpm/*.lean or Bridge.lean.
#     Namespaced cites (`Cpm.SO3.sl2_irred`) are normalized to their LAST component
#     before matching, which is the physical-iso convention.
#   * `C.<name>` — the scalars' own namespace (`Cpm/C.lean` is not in namespace
#     `Cpm`, so `C.IsNonneg` is neither a `Cpm.` nor a top-level name). Same
#     last-component normalization. WIDENED at P3: the paper's §3 intro promises
#     that every backticked lane name resolves, and before this the `C.*` names
#     were pinned by nothing — mutating `C.IsNonneg` to `C.IsNonnegg` left both
#     gates green (the w313 review's should-fix, MEASURED).
#   * `Dcare.<name>` — must be a top-level declaration anywhere under the calculus
#     (`dcare/lean`), the whole tree, because the bridge cites
#     `Dcare.Serialization.chain_tick_buys_one` from Dcare/Phase.lean. A cite that
#     names a MODULE rather than a declaration (`Dcare.Stream`, `Dcare.Phase`, the
#     bridge's imports) passes when `Dcare/<Name>.lean` exists, and is reported as a
#     module so it cannot be mistaken for a theorem.
#   * `Companion.<name>` — the sibling lane's names (§2.5, §4). Its NUMBERS are the
#     companion's own measurement and this lane never re-runs them; its NAMES are a
#     different question, and before this pass nothing pinned them (the w343 review's
#     should-fix: renaming `Companion.growInd_universal` in a paper copy left this
#     gate green). Same last-component normalization, resolved against a top-level
#     declaration under `cpm-lean-mathlib/Companion/` — a top-level declaration there
#     sits INSIDE `namespace Companion`, so the pattern allows leading indentation.
#
# Only BACKTICKED spans are scanned: prose may mention a file (`Cpm/Mat.lean`), and a
# file is not a declaration. A span containing `/` is a PATH and is dropped before the
# name scan, so `Cpm/C.lean` cannot be read as the name `C.lean`.
# Exit 0 = ALL GREEN.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
LANE="$(cd "$HERE/.." && pwd)"
PAPER="${1:-$LANE/paper/paper.md}"
# The calculus beside this lane (the worktree's own copy, which gate rule 6
# re-verifies read-only); the absolute path is the fallback for a paper run from
# outside a worktree.
LEAN="$LANE/../dcare/lean"
[ -d "$LEAN" ] || LEAN="/workspace/dcare/lean"
fail=0
red()   { printf '\033[31m%s\033[0m\n' "$*"; }
green() { printf '\033[32m%s\033[0m\n' "$*"; }

[ -f "$PAPER" ] || { red "FAIL: no paper at $PAPER"; exit 1; }
[ -d "$LANE/Cpm" ] || { red "FAIL: no lane sources at $LANE/Cpm"; exit 1; }
[ -d "$LEAN" ] || { red "FAIL: no calculus at $LEAN"; exit 1; }

ticks=$(rg -o '`[^`]+`' "$PAPER" | rg -v '/' || true)

# --- 1. this lane's names ------------------------------------------------
names=$(printf '%s\n' "$ticks" \
  | rg -o 'Cpm(Bridge)?\.[A-Za-z0-9_.]*[A-Za-z0-9_]|C\.[A-Za-z0-9_.]*[A-Za-z0-9_]' | sort -u)
if [ -z "$names" ]; then
  red "FAIL: the paper cites no Cpm.* / CpmBridge.* / C.* declaration"; exit 1
fi
if ! printf '%s\n' "$names" | rg -q '^CpmBridge[.]'; then
  red "FAIL: the paper cites no CpmBridge.* name — the Dcare bridge of §2.4 must be vouched for"; fail=1
fi
n=0
while IFS= read -r full; do
  [ -z "$full" ] && continue
  nm="${full##*.}"
  if rg -q "^(theorem|def|class|structure|inductive|abbrev) $nm\b" \
       "$LANE/Cpm"/*.lean "$LANE/Bridge.lean"; then
    green "PASS $full"
  else
    red "FAIL $full — no such declaration in $LANE/Cpm/*.lean or Bridge.lean"; fail=1
  fi
  n=$((n + 1))
done <<< "$names"

# --- 2. the calculus's names (the bridge's citations) --------------------
dnames=$(printf '%s\n' "$ticks" \
  | rg -o 'Dcare\.[A-Za-z0-9_.]*[A-Za-z0-9_]' | sort -u)
if [ -z "$dnames" ]; then
  red "FAIL: the paper cites no Dcare.* declaration (the bridge must cite one)"; exit 1
fi
m=0
while IFS= read -r full; do
  [ -z "$full" ] && continue
  nm="${full##*.}"
  if rg -q "^(theorem|def|class|structure|inductive|abbrev) $nm\b" \
       "$LEAN" -g '*.lean'; then
    green "PASS $full"
  elif [ -f "$LEAN/Dcare/$nm.lean" ]; then
    green "PASS $full (module, not a declaration)"
  else
    red "FAIL $full — no such declaration or module under $LEAN"; fail=1
  fi
  m=$((m + 1))
done <<< "$dnames"

# --- 3. the companion's names (cited, never re-run) ----------------------
COMPANION="$LANE/../cpm-lean-mathlib"
[ -d "$COMPANION/Companion" ] || COMPANION="/workspace/cpm-lean-mathlib"
[ -d "$COMPANION/Companion" ] \
  || { red "FAIL: no companion at $COMPANION/Companion — §2.5's cites cannot be resolved"; exit 1; }
# The name class is NEGATED rather than `[A-Za-z0-9_]`: `_ℂ` ends in a non-ASCII
# letter, and the ASCII class truncates it to `choi_psd_iff_kraus_` — a name that
# does not exist, which would red this gate on a correct paper.
cnames=$(printf '%s\n' "$ticks" | rg -o 'Companion\.[^`[:space:]]+' | sort -u)
if [ -z "$cnames" ]; then
  red "FAIL: the paper cites no Companion.* name — §2.5's payoffs must be vouched for"; fail=1
fi
k=0
while IFS= read -r full; do
  [ -z "$full" ] && continue
  nm="${full##*.}"
  # Leading indentation, and modifiers before the keyword (`noncomputable def`):
  # a top-level declaration under `namespace Companion` is indented, and the
  # name-end guard is a negated class because ℂ is not a word character.
  if rg -q "^[[:space:]]*([a-z]+[[:space:]]+)*(theorem|def|structure|class|instance) $nm([^A-Za-z0-9_]|$)" \
       "$COMPANION/Companion" -g '*.lean'; then
    green "PASS $full"
  else
    red "FAIL $full — no such declaration under $COMPANION/Companion/*.lean"; fail=1
  fi
  k=$((k + 1))
done <<< "$cnames"

echo "----------------------------------------"
echo "sync-check: $n lane name(s), $m calculus name(s) and $k companion name(s) pinned to the tree"
[ "$fail" -eq 0 ] && green "SYNC-CHECK: ALL GREEN" || red "SYNC-CHECK: FAILURES ABOVE"
exit $fail
