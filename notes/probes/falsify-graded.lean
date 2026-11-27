/-
  falsify-graded.lean — the GROWING-SPACE falsifier (U3 of the colimits
  campaign), written BEFORE `Cpm/Graded.lean` and committed first.

  The shapes are COPIED rather than imported for the same reason as
  `falsify-colimit.lean`: this probe is committed before the construction
  exists, and a control that imports the thing it controls is not independent.

  What it FALSIFIES — each theorem asserts that a WRONG candidate really fails,
  on concrete data, so the growing chain cannot quietly assume its answer:

  - `probe_offbyone_not_identity_law`: the OFF-BY-ONE embed
    (`a.val = b.val + 1`) is a channel — a basis shift is still an isometry —
    but it does NOT satisfy the identity law: at level 1 it carries the seed
    `|0⟩⟨0|` to `|1⟩⟨1|`, so its diagonal action is not the identity. The
    falsifier's point: TP alone does not pin the embed; the LAW does.
  - `probe_contravariant_embed_not_tp`: the same family read in the
    PRESHEAF direction (restriction `obj m → obj n` for `m > n`, i.e. keep the
    first coordinates) is NOT trace-preserving: at the top source coordinate
    the TP sum is `0` where the identity's entry is `1`. That is why the
    concrete growing chain is stated in the COVARIANT direction
    (`Cpm/Graded.lean`'s `GradedChain`), and why the planner's total
    `res_tp : ∀ n m` field of `GradedPresheaf` cannot be inhabited by this
    family.

  Positive controls (the things that must NOT be refused): the true embed
  (`a.val = b.val`) IS TP, and the shifted one is too — so the TP arm cannot
  be what separates them.

  MUTATION-TESTED in /tmp (each measurement quoted with the error it printed):
  (a) the off-by-one arm with the TRUE family in place of `offbyoneV` leaves
      `hseed : True ⊢ False` — i.e. the arm is FALSE for the true embed, so it
      is not vacuous (`/tmp/cpm-g/mut1.lean`);
  (b) claiming the wrong-direction embed TP leaves unsolved goals at the top
      coordinate (`/tmp/cpm-g/mut2.lean`);
  (c) putting the off-by-one into the TRUE embed's definition breaks
      `grow_delta`'s collapse (the ite pattern no longer matches,
      `/tmp/cpm-g/mut3.lean`).

  NOT REBUILT, cited: the leg-forced uniqueness arm of
  `notes/probes/falsify-colimit.lean` (`probe_uniqueness_needs_every_level`)
  is about the CONSTANT-space chain and is exactly the claim this unit does
  NOT transport to a growing space; and the non-idempotent-tick refutation is
  `notes/probes/falsify-fixpoint.py` F5.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`).
-/
import Cpm.Colimit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. The shapes (copied: this probe precedes the construction) -/

/-- Level `n` of the growing chain: dimension `n+1`. -/
abbrev probeObj (n : Nat) : Type := Fin (n+1)

/-- The basis enumeration at level `n`. -/
def probeBasis (n : Nat) : List (probeObj n) := List.finRange (n+1)

/-- The embed `obj n → obj m` (rows target), total in `n m` like a presheaf's
`res`: the identity on the diagonal, the basis shift off it. -/
def probeRes (n m : Nat) : Mat (probeObj n) (probeObj m) :=
  fun a b => if a.val = b.val then C.one else C.zero

/-- The OFF-BY-ONE embed: `a.val = b.val + 1`. -/
def probeOffByOne (n m : Nat) : Mat (probeObj n) (probeObj m) :=
  fun a b => if a.val = b.val + 1 then C.one else C.zero

/-- The small index read at the big level: the witness a `finRange` sum needs. -/
def probeCast {n m : Nat} (h : m ≤ n) (b : probeObj m) : probeObj n :=
  ⟨b.val, by omega⟩

theorem probeCast_val {n m : Nat} (h : m ≤ n) (b : probeObj m) :
    (probeCast h b).val = b.val := rfl

/-- One term of the TP sum, as a delta over the TARGET enumeration. -/
theorem probe_delta {n m : Nat} (h : m ≤ n) (a : probeObj n) (b b' : probeObj m) :
    C.mul (C.conj (probeRes n m a b)) (probeRes n m a b')
      = if a = probeCast h b then (if a.val = b'.val then C.one else C.zero) else C.zero := by
  simp only [probeRes, probeCast_val]
  by_cases h1 : a.val = b.val
  · rw [ite_eq_left h1, C.conj_one, C.one_mul,
      ite_eq_left (Fin.ext_iff.mpr (by rw [probeCast_val]; exact h1))]
  · rw [ite_eq_right h1, C.conj_zero, C.zero_mul, ite_eq_right]
    intro hh
    exact h1 (by rw [← probeCast_val (h := h) b]; exact Fin.ext_iff.mp hh)

/-! ## 2. Positive control: the true embed tick IS a channel

This is the fact the falsifier must NOT refuse, and it is the same `finRange`
induction the real file runs — `sumL_map_ite` collapses the sum once the
condition is read as an equality of `Fin`s. -/

/-- **The true embed is TP.** -/
theorem probe_embed_tp (n : Nat) :
    IsTP (probeBasis (n+1)) [()] (fun _ => probeRes (n+1) n) := by
  simp only [IsTP]
  funext b b'
  simp only [tpSum, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.add_zero]
  rw [sumL_map_congr (l := probeBasis (n+1))
    (f := fun a => C.mul (C.conj (probeRes (n+1) n a b)) (probeRes (n+1) n a b'))
    (g := fun a => if a = probeCast (Nat.le_succ n) b then
        (if a.val = b'.val then C.one else C.zero) else C.zero)
    (fun a _ => probe_delta (Nat.le_succ n) a b b')]
  rw [sumL_map_ite (probeCast (Nat.le_succ n) b)
    (fun a => if a.val = b'.val then C.one else C.zero)
    (probeBasis (n+1)) (List.nodup_finRange (n+2))
    (List.mem_finRange (probeCast (Nat.le_succ n) b))]
  simp only [matId]
  by_cases h2 : b = b'
  · rw [ite_eq_left (by rw [probeCast_val, h2]), ite_eq_left h2]
  · rw [ite_eq_right (fun hh => h2 (Fin.ext (by rw [← probeCast_val]; exact hh))),
      ite_eq_right h2]

/-- **The off-by-one embed is ALSO TP** — a basis shift is still an isometry.
So the TP arm cannot be what separates the right embed from the shifted one. -/
theorem probe_offbyone_tp (n : Nat) :
    IsTP (probeBasis (n+1)) [()] (fun _ => probeOffByOne (n+1) n) := by
  simp only [IsTP]
  funext b b'
  simp only [tpSum, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.add_zero]
  rw [sumL_map_congr (l := probeBasis (n+1))
    (f := fun a => C.mul (C.conj (probeOffByOne (n+1) n a b))
      (probeOffByOne (n+1) n a b'))
    (g := fun a => if a = ⟨b.val + 1, by omega⟩ then
        (if a.val = b'.val + 1 then C.one else C.zero) else C.zero)
    (fun a _ => by
      simp only [probeOffByOne]
      by_cases h1 : a.val = b.val + 1
      · rw [ite_eq_left h1, C.conj_one, C.one_mul, ite_eq_left (Fin.ext_iff.mpr h1)]
      · rw [ite_eq_right h1, C.conj_zero, C.zero_mul, ite_eq_right]
        intro hh
        exact h1 (Fin.ext_iff.mp hh))]
  rw [sumL_map_ite ⟨b.val + 1, by omega⟩ (fun a => if a.val = b'.val + 1 then C.one else C.zero)
    (probeBasis (n+1)) (List.nodup_finRange (n+2))
    (List.mem_finRange ⟨b.val + 1, by omega⟩)]
  simp only [matId]
  by_cases h2 : b = b'
  · rw [ite_eq_left (by rw [h2]), ite_eq_left h2]
  · rw [ite_eq_right (fun hh => h2 (Fin.ext (Nat.succ.inj hh))), ite_eq_right h2]

/-! ## 3. The two RED arms -/

/-- The seed `|0⟩⟨0|` at level 1. -/
def probeSeed1 : Mat (probeObj 1) (probeObj 1) :=
  fun a a' => if a.val = 0 then (if a'.val = 0 then C.one else C.zero) else C.zero

theorem probeSeed1_11 : probeSeed1 ⟨1, by omega⟩ ⟨1, by omega⟩ = C.zero := by
  simp [probeSeed1]

/-- **The off-by-one embed fails the identity law.** At level 1 it carries
`|0⟩⟨0|` to `|1⟩⟨1|`, so the diagonal action is not the identity — the law,
not TP, is what refuses it. -/
theorem probe_offbyone_not_identity_law :
    ¬ (∀ ρ : Mat (probeObj 1) (probeObj 1),
        chanApply (probeBasis 1) [()] (fun _ => probeOffByOne 1 1) ρ = ρ) := by
  intro h
  have hseed := congrFun (congrFun (h probeSeed1) ⟨1, by omega⟩) ⟨1, by omega⟩
  have hleft : chanApply (probeBasis 1) [()] (fun _ => probeOffByOne 1 1) probeSeed1
      ⟨1, by omega⟩ ⟨1, by omega⟩ = C.one := by
    simp [chanApply, msuml, kSandwich, mcomp, dagger, probeOffByOne, probeSeed1, probeBasis,
      List.finRange, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      C.conj_one, C.conj_zero, C.one_mul, C.zero_mul, C.mul_one, C.mul_zero,
      C.add_zero, C.zero_add]
  have hright : probeSeed1 ⟨1, by omega⟩ ⟨1, by omega⟩ = C.zero := probeSeed1_11
  rw [hleft, hright] at hseed
  exact one_ne_zero_C hseed

/-- **The contravariant (presheaf-direction) embed is NOT TP**: at the top
source coordinate the TP sum is `0` where the identity's entry is `1`. This is
the measured reason the growing chain is stated in the covariant direction. -/
theorem probe_contravariant_embed_not_tp :
    ¬ IsTP (probeBasis 0) [()] (fun _ => probeRes 0 1) := by
  intro h
  have hentry := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
  have hzero : tpSum (probeBasis 0) [()] (fun _ => probeRes 0 1)
      ⟨1, by omega⟩ ⟨1, by omega⟩ = C.zero := by
    simp [tpSum, probeBasis, probeRes, List.finRange, List.map_cons, List.map_nil,
      sumL_cons, sumL_nil, C.conj_zero, C.zero_mul, C.add_zero]
  have hone : matId (probeObj 1) ⟨1, by omega⟩ ⟨1, by omega⟩ = C.one := by
    simp [matId]
  rw [hzero, hone] at hentry
  exact one_ne_zero_C hentry.symm

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx`
would fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_delta
#print axioms probe_embed_tp
#print axioms probe_offbyone_tp
#print axioms probe_offbyone_not_identity_law
#print axioms probe_contravariant_embed_not_tp
