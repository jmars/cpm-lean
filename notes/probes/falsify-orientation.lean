/-
  The stage-1 falsifier (PLAN.md §8: "the hand-rolled ℚ[i] algebra and the
  dagger's orientation are the named risks").

  Every claim below is a COMPUTATION over the literal enumeration `[0, 1]` of
  `Fin 2`, and the last three assert that a WRONG statement is FALSE:

  - the two matrices do not commute, so the orientation question is not
    vacuous;
  - the contravariant law `(A*B)† = B†*A†` holds at the entry where the
    forward orientation `A†*B†` fails — the transposed orientation of
    PLAN.md §7 is the one that is true;
  - `id_left` is FALSE without a complete enumeration, which is why it takes
    `Nodup` and `∀ b, b ∈ βs` as hypotheses.

  Why a literal list: `List.finRange` reduces through `List.ofFn`, and core
  `Rat`'s operations are `@[irreducible]`, so the kernel cannot evaluate a
  concrete rational (MEASURED). The entries here are 0, 1 and -1, so every
  product is discharged by `C.one_mul` / `C.mul_one` / `C.zero_mul` /
  `C.mul_zero` and no rational arithmetic is needed.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`), from /tmp only.
-/
import Cpm

set_option linter.unusedSimpArgs false

/-- The literal two-element enumeration (not `List.finRange`, see the header). -/
def probeBasis : List (Fin 2) := [0, 1]

/-- Hadamard over `Fin 2`. -/
def probeH : Mat (Fin 2) (Fin 2) :=
  fun i j => if i = 0 then C.one else if j = 0 then C.one else C.neg C.one

/-- The swap matrix over `Fin 2`. -/
def probeS : Mat (Fin 2) (Fin 2) := fun i j => if i = j then C.zero else C.one

macro "probe_simp" : tactic =>
  `(tactic| simp [dagger, mcomp, sumL, probeBasis, probeH, probeS, matId,
      List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      C.mul, C.add, C.neg, C.conj, C.zero, C.one, Rat.sub_eq_add_neg,
      Rat.add_zero, Rat.zero_add, Rat.neg_zero, Rat.neg_neg, Rat.sub_self,
      Rat.mul_one, Rat.one_mul, Rat.mul_zero, Rat.zero_mul, Rat.add_neg_cancel,
      Rat.neg_add])

/-- The pair does not commute. -/
theorem probe_noncommuting :
    (mcomp probeBasis probeH probeS) 0 1 ≠ (mcomp probeBasis probeS probeH) 0 1 := by
  probe_simp
  decide

/-- The contravariant law holds at the entry where the forward one fails. -/
theorem probe_contravariant :
    (dagger (mcomp probeBasis probeH probeS)) 1 0
      = (mcomp probeBasis (dagger probeS) (dagger probeH)) 1 0 := by
  probe_simp

/-- The forward orientation is FALSE at that same entry: the plan's named risk,
falsified by computation rather than smoothed by fiat. -/
theorem probe_forward_orientation_false :
    (dagger (mcomp probeBasis probeH probeS)) 1 0
      ≠ (mcomp probeBasis (dagger probeH) (dagger probeS)) 1 0 := by
  probe_simp
  decide

/-- `id_left` without a complete enumeration is false: over the empty list the
identity sum vanishes. -/
theorem probe_id_left_needs_complete :
    (mcomp ([] : List (Fin 2)) (matId (Fin 2)) probeH) 0 0 ≠ probeH 0 0 := by
  probe_simp

/-- The scalar multiplication's sign: `i * i = -1`. -/
theorem probe_ii_sq : C.mul C.ii C.ii = C.neg C.one := by
  simp only [C.mul, C.neg, C.one, C.ii, Rat.sub_eq_add_neg, Rat.add_zero,
    Rat.zero_add, Rat.neg_zero, Rat.mul_zero, Rat.zero_mul, Rat.mul_one,
    Rat.one_mul, Rat.sub_self]

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx`
would fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_noncommuting
#print axioms probe_contravariant
#print axioms probe_forward_orientation_false
#print axioms probe_id_left_needs_complete
#print axioms probe_ii_sq
