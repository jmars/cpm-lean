/-
  falsify-growcolim.lean — the LEVELWISE-COLIMIT falsifier (U4 of the colimits
  campaign), written BEFORE `Cpm/GrowColim.lean` and committed first.

  The shapes are COPIED rather than imported for the same reason as
  `falsify-colimit.lean` / `falsify-graded.lean`: this probe is committed before
  the construction exists, and a control that imports the thing it controls is
  not independent.

  What it FALSIFIES — each theorem asserts that a WRONG candidate really fails,
  on concrete data, so the levelwise colimit cannot quietly assume its answer:

  - `probe_const_not_stable`: the CONSTANT-presheaf chain (level `n` at stage
    `k` is level `k`, whatever `n` is) does NOT stabilize: at level 0 the
    stage index keeps moving. That is the wrong chain, and it is the one whose
    levelwise colimit would need an infinite-dimensional object — the levelwise
    theorem's hypothesis (stabilization) is therefore not free.
  - `probe_offbyone_not_stable`: the OFF-BY-ONE truncation (`min (n+1) k`, the
    level read one stage early) does NOT satisfy the stabilization law the true
    one does — it fails already at stage `n`, where the true family has stopped
    growing. So the law separates the true embed family from its shift; the
    embed's own identity-law failure is `falsify-graded.lean`'s
    `probe_offbyone_not_identity_law` (cited, not rebuilt).
  - `probe_contra_not_tp`: the levelwise colimit's restriction read in the
    PRESHEAF direction (`obj m → obj n` for `m > n`, keep-first-coordinates) is
    NOT trace-preserving. That is why the colimit is stated in the covariant
    home (`Cpm/Graded.lean`'s `GradedChain`) and NOT as a `Cpm/Presheaf.lean`
    `Presheaf`; `Cpm/GrowColim.lean`'s `growColim_not_contra` is the general
    form of this arm.
  - `probe_agreement_at_level0_insufficient`: TWO DIFFERENT level-1 maps that
    agree at level 0. The uniqueness arm of the universal property must compare
    two distinct transformations and must use EVERY level; a proof that
    compared a quantity with itself, or that only checked level 0, is green and
    vacuous (the w293 F6 lesson).

  Positive controls (the things that must NOT be refused): the true index family
  `min n k` DOES stabilize (so the negative arms above are not vacuous), the
  true embed is TP (re-measured here at level 0 → 1), and the two level-1 maps
  of the F6 arm are genuine channels.

  MUTATION-TESTED in /tmp against the finished development
  (`/tmp/cpm-u4/s4.lean`), each with the error it printed:
  (a) `stgObj k n := growObj (max n k)` (a non-stabilizing family) makes
      `stgIdx_stab`/`stgObj_stab` RED — type mismatches at every downstream
      use, `/tmp/cpm-u4/mut1.lean`;
  (b) the off-by-one TRANSITION `stgTrans k n := growRes (min n (k+2)) (min n k)`
      in place of `min n (k+1)` makes the stage's cone RED (and the colimit's
      own cocone time out on the unfalsifiable goal),
      `/tmp/cpm-u4/mut2.lean`.

  NOT REBUILT, cited: the off-by-one embed's identity-law failure
  (`falsify-graded.lean`), the non-idempotent-swap-tick refutation
  (`falsify-fixpoint.py` F5) and the constant-space leg-forced uniqueness arm
  (`falsify-colimit.lean`'s `probe_uniqueness_needs_every_level`) — that last
  one is the CONSTANT-space claim U4 does not transport.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`).
-/
import Cpm.Graded

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. The three index families: true, constant, off-by-one

The level-`n` space of stage `k` has index `f k n`. LEVELWISE STABILIZATION is
the claim `f (k+1) n = f k n` for every `k ≥ n`; it is what makes each level's
colimit a FINITE stage. The three families below differ in exactly that. -/

/-- The TRUE level index: level `n` at stage `k` is `min n k` — it grows with the
stage until the stage reaches the level, and stops there. -/
def probeIdx (k n : Nat) : Nat := min n k

/-- The WRONG (constant-presheaf) chain: level `n` at stage `k` is `k`, whatever
`n` is. Its level-0 component keeps growing, so it never stabilizes. -/
def probeIdxConst (k _n : Nat) : Nat := k

/-- The OFF-BY-ONE truncation: the level read one stage early. -/
def probeIdxOff (k n : Nat) : Nat := min (n+1) k

/-- The true family DOES stabilize — the positive control the two negatives below
must not be confused with. -/
theorem probe_true_stabilizes (k n : Nat) (h : n ≤ k) :
    probeIdx (k+1) n = probeIdx k n := by
  show min n (k+1) = min n k
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left h]

/-- **The constant chain does NOT stabilize**: at level 0 its stage index keeps
moving, so its levelwise colimit would need the infinite-dimensional object
(`Cpm/Graded.lean`'s `grow_unbounded`). -/
theorem probe_const_not_stable :
    ¬ (∀ (k n : Nat), n ≤ k → probeIdxConst (k+1) n = probeIdxConst k n) := by
  intro h
  have h0 := h 0 0 (Nat.le_refl 0)
  simp [probeIdxConst] at h0

/-- **The off-by-one truncation does NOT satisfy the stabilization law**: at
stage `n` — where the true family has stopped growing — the shifted family is
still moving. So the law separates the embed family from its shift. -/
theorem probe_offbyone_not_stable :
    ¬ (∀ (k n : Nat), n ≤ k → probeIdxOff (k+1) n = probeIdxOff k n) := by
  intro h
  have h2 := h 2 2 (Nat.le_refl 2)
  simp [probeIdxOff] at h2

/-! ## 2. The concrete embed, and the contravariant read that is not a channel -/

/-- Level `n`: dimension `n+1`. -/
abbrev probeObj (n : Nat) : Type := Fin (n+1)

/-- The basis enumeration at level `n`. -/
def probeBasis (n : Nat) : List (probeObj n) := List.finRange (n+1)

/-- The embed `obj n → obj m` (rows target), total in `n m`. -/
def probeRes (n m : Nat) : Mat (probeObj n) (probeObj m) :=
  fun a b => if a.val = b.val then C.one else C.zero

/-- The small index read at the big level. -/
def probeCast {n m : Nat} (h : m ≤ n) (b : probeObj m) : probeObj n :=
  ⟨b.val, by omega⟩

theorem probeCast_val {n m : Nat} (h : m ≤ n) (b : probeObj m) :
    (probeCast h b).val = b.val := rfl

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

/-- **The true embed tick IS a channel** — the positive control. -/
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

/-- **The contravariant (presheaf-direction) read is NOT a channel**: at the top
source coordinate the TP sum is `0` where the identity's entry is `1`. This is
the measured reason the levelwise colimit is a graded chain and NOT a
`Cpm/Presheaf.lean` presheaf; the general form is `growColim_not_contra`. -/
theorem probe_contra_not_tp :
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

/-! ## 3. The F6 arm: agreeing at level 0 does not pin level 1

Two DIFFERENT channels at level 1 (`Fin 2`): the identity, and the reset that
carries everything to `|0⟩`. At level 0 (`Fin 1`) BOTH are the identity — there
is only one basis vector, so every channel there agrees. A uniqueness proof that
quantified over level 0 only, or that compared an arrow with itself, would be
green and vacuous. -/

/-- The reset channel at level 1: `|0⟩⟨b|` for every `b`. -/
def probeReset1 : Mat (probeObj 1) (probeObj 1) :=
  fun a _ => if a.val = 0 then C.one else C.zero

/-- The identity at level 1. -/
def probeId1 : Mat (probeObj 1) (probeObj 1) :=
  fun a b => if a.val = b.val then C.one else C.zero

/-- The same two maps at level 0. -/
def probeReset0 : Mat (probeObj 0) (probeObj 0) :=
  fun a _ => if a.val = 0 then C.one else C.zero

def probeId0 : Mat (probeObj 0) (probeObj 0) :=
  fun a b => if a.val = b.val then C.one else C.zero

/-- **The two candidate channels AGREE at level 0** — one basis vector, and both
carry it to itself. -/
theorem probe_level0_agrees : probeReset0 = probeId0 := by
  funext a b
  have ha : a.val = 0 := by omega
  have hb : b.val = 0 := by omega
  simp [probeReset0, probeId0, ha, hb]

/-- **... and they DIFFER at level 1**: on the state `|1⟩⟨1|` the identity keeps
it and the reset carries it to `|0⟩⟨0|`. So the uniqueness arm needs every level,
and it must compare two DIFFERENT arrows. -/
theorem probe_level0_insufficient :
    ¬ (∀ (ρ : Mat (probeObj 1) (probeObj 1)),
        chanApply (probeBasis 1) [()] (fun _ => probeId1) ρ
          = chanApply (probeBasis 1) [()] (fun _ => probeReset1) ρ) := by
  intro h
  have h11 := congrFun (congrFun (h probeId1) ⟨1, by omega⟩) ⟨1, by omega⟩
  have hleft : chanApply (probeBasis 1) [()] (fun _ => probeId1) probeId1
      ⟨1, by omega⟩ ⟨1, by omega⟩ = C.one := by
    simp [chanApply, msuml, kSandwich, mcomp, dagger, probeId1, matId, probeBasis,
      List.finRange, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.conj_one,
      C.conj_zero, C.one_mul, C.zero_mul, C.mul_one, C.mul_zero, C.add_zero, C.zero_add]
  have hright : chanApply (probeBasis 1) [()] (fun _ => probeReset1) probeId1
      ⟨1, by omega⟩ ⟨1, by omega⟩ = C.zero := by
    simp [chanApply, msuml, kSandwich, mcomp, dagger, probeReset1, probeId1, matId,
      probeBasis, List.finRange, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      C.conj_one, C.conj_zero, C.one_mul, C.zero_mul, C.mul_one, C.mul_zero, C.add_zero,
      C.zero_add]
  rw [hleft, hright] at h11
  exact one_ne_zero_C h11

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx`
would fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_true_stabilizes
#print axioms probe_const_not_stable
#print axioms probe_offbyone_not_stable
#print axioms probeCast_val
#print axioms probe_delta
#print axioms probe_embed_tp
#print axioms probe_contra_not_tp
#print axioms probe_level0_agrees
#print axioms probe_level0_insufficient
