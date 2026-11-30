#!/usr/bin/env bash
# paper-check.sh — structural / label / register gate for the cpm-lean paper.
#
# Modeled line-by-line on physical-iso/scripts/paper-check.sh (the sibling paper's
# gate): required sections, mandatory plain scope sentences (the fences, as literal
# strings, so a fence cannot be paraphrased away), the label legend plus per-section
# label coverage, the register's forbidden overclaims, no line-number citations (they
# drift; cite names and files), the citation ledger's no-row-no-reference rule, and a
# word budget. Exit 0 = ALL GREEN.
#
# What this gate does NOT do, by design: it does not check that a cited theorem
# exists. That is scripts/sync-check.sh's job (every `Cpm.*` / `CpmBridge.*` name in
# the paper must be a top-level declaration in this lane, and every `Dcare.*` name
# must exist under the calculus). Two gates, two questions.
set -u

HERE="$(cd "$(dirname "$0")" && pwd)"
PAPER="${1:-$HERE/../paper/paper.md}"
CITS="${2:-${PAPER%/*}/citations.md}"
fail=0
red()   { printf '\033[31m%s\033[0m\n' "$*"; }
green() { printf '\033[32m%s\033[0m\n' "$*"; }

[ -f "$PAPER" ] || { red "FAIL: no paper at $PAPER"; exit 1; }
[ -f "$CITS" ] || { red "FAIL: no citations ledger at $CITS"; exit 1; }

# --- 1. required sections ------------------------------------------------
for s in "Abstract" "Introduction" "The lane and its gate" \
         "The constructions" "MatHilb skeleton" "Kraus-primary" \
         "The Dcare bridge" "The presheaf, the shift, and the guarded fixpoint" \
         "Colimits: the universal property" "The sl2 rung" \
         "Scope and limits" "The experiments that would settle the rest" "References"; do
  if rg -q "$s" "$PAPER"; then green "PASS section: $s"
  else red "FAIL section missing: $s"; fail=1; fi
done

# --- 2. mandatory plain scope sentences (the fences, literal) ------------
# These are the sentences that make the paper honest. `-F` because a regex would
# let a rewrite of the punctuation slip past the fence it is meant to enforce.
for s in "The bridge is a count-level comparison" \
         "No denotation is proved" \
         "SO(3) is not built" \
         "ℚ(i), not ℂ" \
         "There are no products in CPM" \
         "The growing chain's universal property is claimed in a covariant home" \
         "No experiment can settle the denotation" \
         "A named gap is the result" \
         "There is no mathlib" \
         "414 theorems audited" \
         "one channel per tick"; do
  if rg -qF "$s" "$PAPER"; then green "PASS scope sentence: '$s'"
  else red "FAIL scope sentence missing: '$s'"; fail=1; fi
done

# --- 3. labels legend + per-section coverage -----------------------------
if rg -q "MEASURED" "$PAPER" && rg -q "INTERPRETATION" "$PAPER" && rg -q "PROJECTION" "$PAPER"; then
  green "PASS labels legend terms present"
else red "FAIL label legend incomplete"; fail=1; fi

count_labels() { # start-regex end-regex
  awk -v a="$1" -v b="$2" '
    $0 ~ a {insec=1} $0 ~ b {insec=0}
    insec {n+=gsub(/MEASURED|INTERPRETATION|PROJECTION/,"&")} END{print n+0}' "$PAPER"
}
# Sections 1-3 are the ones that make claims; each must label them.
n1=$(count_labels '^## 1[.]' '^## 2[.]')
n2=$(count_labels '^## 2[.]' '^## 3[.]')
n3=$(count_labels '^## 3[.]' '^## 4[.]')
i=1
for v in "$n1" "$n2" "$n3"; do
  if [ "$v" -ge 3 ]; then green "PASS labels in section $i: $v"
  else red "FAIL section $i has only $v label markers (need >=3)"; fail=1; fi
  i=$((i+1))
done

# --- 4. FORBIDDEN patterns: this register's overclaims -------------------
# Each is a sentence the paper must never ship. Note what is NOT here and why:
# "is cartesian closed" is forbidden, but "is not cartesian closed" is the wall-1
# fence and does not contain it; likewise "SO(3) is built" versus the fence
# "SO(3) is not built". A pattern that a fence would trip is a badly chosen
# pattern, not a badly written fence.
patterns=(
  "proves quantum gravity"
  "SO\(3\) is built"
  "a denotation of the calculus"
  "the continuous group is constructed"
  "the full ladder is derived"
  "is cartesian closed"
  "exact isomorphism"
  "the guard fixes a scale"
  "the universe runs"
  "serializes the tick"
  "denotes the calculus"
)
for p in "${patterns[@]}"; do
  if rg -qi "$p" "$PAPER"; then red "FAIL forbidden pattern present: '$p'"; fail=1
  else green "PASS forbidden absent: '$p'"; fi
done

# --- 5. the superseded name must never appear unqualified ----------------
# `choi_psd_iff_kraus` is the two-way Choi-Kraus equivalence the plan asked for and
# the lane MEASURED false over ℚ(i) (J = [[3]]). It was never declared; the lane
# ships `Cpm.kraus_choi_form` one-way. A paper that cites the dead name is citing a
# theorem that does not exist, so the bare token is a failure even in prose.
# The companion's `choi_psd_iff_kraus_ℂ` (§2.5) is a DIFFERENT statement in a
# different namespace — the two-way form over ℂ — so the pattern below lets exactly
# that one continuation through. It excluded EVERY underscore continuation until
# w343, so a suffixed variant (`choi_psd_iff_kraus_x`) — also undeclared, and pinned
# by no other rule — ran the gate green.
bad=$(rg -n -P 'choi_psd_iff_kraus(?!_ℂ)' "$PAPER" || true)
if [ -n "$bad" ]; then
  red "FAIL the superseded name 'choi_psd_iff_kraus' appears (never declared; the lane ships kraus_choi_form one-way):"
  echo "$bad"; fail=1
else green "PASS no superseded Choi-Kraus name"; fi

# --- 6. no line-number citations (they drift; cite names + files) --------
bad=$(rg -n '\.(lean|md|tex|sh):[0-9]+' "$PAPER" || true)
if [ -n "$bad" ]; then red "FAIL line-number citation(s):"; echo "$bad"; fail=1
else green "PASS no line-number citations"; fi

# --- 7. citation discipline, BOTH directions ----------------------------
#     (a) every References key has a citations.md row AND appears in the body
#         outside References;
#     (b) every citation key in the body has a References entry — the mirror of
#         the no-row-no-reference rule, so a key cannot be cited into the paper
#         without a row and a References line (citations.md:3-5).
keys=$(awk '/^## .*References/{ref=1} ref && /^- \[/{print}' "$PAPER" \
  | rg -o '\[[A-Za-z][A-Za-z0-9-]*\]' | sort -u)
if [ -z "$keys" ]; then red "FAIL: no References keys found"; fail=1; fi
body=$(awk '/^## .*References/{exit} {print}' "$PAPER")
# body keys: expand bracket groups ([A] and [A, B] both count) to one key per line
bodykeys=$(printf '%s\n' "$body" | rg -o '\[[A-Za-z0-9 ,&–-]+\]' \
  | sed 's/^\[//; s/\]$//' | tr ',' '\n' | sed 's/^ *//; s/ *$//' | sort -u)
while IFS= read -r k; do
  [ -z "$k" ] && continue
  kk="${k//[][\\]/}"
  if rg -q "^\| *$kk *\|" "$CITS" || rg -qF "[$kk]" "$CITS"; then :; else
    red "FAIL reference $k has no citations.md row"; fail=1; continue; fi
  if rg -qxF "$kk" <<<"$bodykeys"; then green "PASS reference used in body: $k"
  else red "FAIL reference $k never cited in body"; fail=1; fi
done <<< "$keys"

# --- 7b. the mirror: a body citation with no References entry ------------
# Three kinds of bracket group are NOT citations and are skipped, each for a
# reason the paper needs: a Lean attribute or a double-bracket construct
# (`@[irreducible]`, `[[require]]`, `[[3]]`) is code; a numeric list (`[0, 1]`)
# is mathematics, and a citation key always starts with a letter; and the
# paper's own label vocabulary is a label, not a reference (the four labels of the
# Labels section, [COMPANION] included) — matched by its FIRST
# word, so a label bracket whose separator is an ASCII hyphen rather than an em
# dash stays a label instead of becoming a spurious citation (w313's nice-to-have,
# MEASURED: `[MEASURED - x]` used to fail this rule).
bodycites=$(printf '%s\n' "$body" \
  | rg -o -P '(?<![@\[])\[[A-Za-z0-9 ,&–-]+\]' \
  | sed 's/^\[//; s/\]$//' | tr ',' '\n' | sed 's/^ *//; s/ *$//' \
  | rg '^[A-Za-z]' \
  | rg -v '^(MEASURED|INTERPRETATION|PROJECTION|COMPANION)([^A-Za-z]|$)' | sort -u)
refbare=$(printf '%s\n' "$keys" | sed 's/[][]//g')
while IFS= read -r k; do
  [ -z "$k" ] && continue
  if rg -qxF "$k" <<<"$refbare"; then green "PASS body citation has a References entry: $k"
  else red "FAIL body citation $k has no References entry"; fail=1; fi
done <<< "$bodycites"

# --- 8. word count -------------------------------------------------------
# Raised 11000 -> 11350 by S9 (the §4 denotation amendment): the campaign's measured
# results are new prose and the paper stood at 10991 of 11000, so the amendment needs
# room. Deliberate, not a silent widening — the amendment's word count is reported.
wc=$(wc -w < "$PAPER")
if [ "$wc" -ge 800 ] && [ "$wc" -le 11350 ]; then green "PASS word count: $wc"
else red "FAIL word count $wc outside 800-11350"; fail=1; fi

echo "----------------------------------------"
[ "$fail" -eq 0 ] && green "PAPER-CHECK: ALL GREEN" || red "PAPER-CHECK: FAILURES ABOVE"
exit $fail
