/-
  falsify-denote.lean — the PRODUCT-AND-RECORD falsifier (W1 units B2 + C1),
  written BEFORE `Cpm/Classical.lean`'s B2 section and before `Cpm/Denote.lean`
  and committed alone, the `falsify-classical.lean` / `falsify-exponential.lean`
  pattern.

  Every object below is RESTATED under its own name rather than imported from the
  theorems it checks, so a wrong proof in `Cpm/Classical.lean` cannot make this
  file green. Each arm asserts that a WRONG candidate is really false and that the
  RIGHT one really holds on the same data.

  1. THE PAIRING'S TP TEST IS NOT OBJECT-BLIND.
     - CONTROL `probe_pair_id_tp`: the Kronecker pairing of two identity channels
       IS trace-preserving — the positive half, without which arm 1b would be a
       test that refuses everything.
     - REFUTATION `probe_pair_coproduct_not_tp`: pair the same copy with the
       DIRECT SUM's projection `projOps` (the "non-classical object": the block
       sum, whose projection is `proj_not_tp`, `Cpm/Colimit.lean`) and the
       Kronecker list is NOT trace-preserving — its entry at
       `((true, Sum.inr true), (true, Sum.inr true))` is `0` where the identity
       has `1`. So `tpSum_kron`/`pair_tp` are about the KRONECKER PAIR, and the
       classical restriction is load-bearing rather than decorative.

  2. THE TWO TRIANGLE LAWS (`π₁ ∘ Δ = id`, `π₂ ∘ Δ = id`), with a MUTATION ARM
     EACH. Both triangles are computed on the diagonal state `matId`:
     - CONTROLS `probe_triangle_left_*` / `probe_triangle_right_*`: with the
       basis-indexed copy they return the state, on ANY dephasing-invariant `ρ`
       (the off-diagonals are what the hypothesis kills) — the classical grain
       the landed `copy_counit_up_to_dephase_*` restricted to.
     - MUTATIONS `probe_triangle_mutant_{left,right}_fails`: the SAME preparation
       with the MEASUREMENT dropped (the Kraus blind to its input — the shape the
       landed `copy_no_measure_not_tp` refuses) gives `1 + 1` at `(true,true)`
       where `matId` has `1`, closed with the lane's `one_add_one_ne_one`. So the
       triangle is not a formality of the shape: the input index is what it
       spends.
     - THE DIAGONAL RESTRICTION IS LOAD-BEARING, cited from the tree:
       `probe_triangle_off_classical_cited` is the landed
       `counit_fails_off_classical` — the same composite on `|0⟩⟨1|` is not the
       state. The triangles above are statements about the dephasing-invariant
       sector, NOT about CPM.

  WHAT THIS PROBE DOES **NOT** CLAIM (INTERPRETATION, stated so it is not
  over-read): the general universal property `π₁ ∘ ⟨f,g⟩ = f` for ARBITRARY
  classical `f, g` is NOT among these arms and is NOT in `Cpm/Classical.lean`'s
  B2 section. Working it out at this grain shows why: `Tr₂ ∘ (f ⊗ g) = f ∘ Tr₂`
  needs the partner factor UNITAL (`Σ_c L(c,c₁) conj(L(c,c₁')) = δ`), and the
  basis copy is NOT unital (`Σ_c |c,c⟩⟨c,c| ≠ I` on the pair) — so the provable
  triangle is the DIAGONAL one (`f = g = id`), on dephasing-invariant states,
  which is what is measured here.

  The record arms (a `Denote` record is DATA: a value with a field missing does
  not typecheck, two values differing in `obj` both exist so the record asserts
  nothing) are appended to this file in the commit that lands `Cpm/Denote.lean`,
  with the compiler's own missing-field error quoted beside them.

  Run by `scripts/cpm-check.sh` rule 7 (`lake env lean`).
-/
import Cpm.Classical
import Cpm.Denote

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `0 ≠ 1` in ℚ — the arithmetic the refutations close with. -/
theorem probe_zero_ne_one_C : C.zero ≠ C.one := by
  intro h
  have hre : (0 : Rat) = 1 := congrArg C.re h
  exact absurd hre (by decide)

/-! ## 1. The Kronecker pairing: TP for two channels, NOT TP with a coproduct factor -/

def probeIdOps : Unit → Mat Bool Bool := fun _ => matId Bool

theorem probe_pair_id_tp :
    IsTP (kronElems bitAs bitAs) (kronElems [()] [()])
      (fun p : Unit × Unit => kron (probeIdOps p.1) (probeIdOps p.2)) := by
  simp only [IsTP]
  funext p q
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [tpSum, probeIdOps, bitAs, kronElems, kron, matId, sumL, List.map_cons, List.map_nil,
      sumL_cons, sumL_nil, C.conj_one, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero,
      C.zero_mul, C.add_zero, C.zero_add]

/-- The copy along the basis, restated independently of `Cpm/Classical.lean`. -/
def probeCopyOps : Bool → Mat (Bool × Bool) Bool :=
  fun c p a => C.mul (if p.1 = c then C.one else C.zero)
                  (C.mul (if p.2 = c then C.one else C.zero) (if a = c then C.one else C.zero))

theorem probe_pair_coproduct_not_tp :
    ¬ IsTP (kronElems bit4As bitAs) (kronElems bitAs [()])
        (fun p : Bool × Unit => kron (probeCopyOps p.1) (projOps Bool Bool p.2)) := by
  intro h
  simp only [IsTP] at h
  have hentry := congrFun (congrFun h (true, Sum.inr true)) (true, Sum.inr true)
  have hzero : tpSum (kronElems bit4As bitAs) (kronElems bitAs [()])
      (fun p : Bool × Unit => kron (probeCopyOps p.1) (projOps Bool Bool p.2))
      (true, Sum.inr true) (true, Sum.inr true) = C.zero := by
    simp [tpSum, kronElems, bitAs, bit4As, kron, probeCopyOps, projOps, sumL,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, sumL_cons, sumL_nil,
      C.conj_zero, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]
  have hone : matId (Bool × (Bool ⊕ Bool)) (true, Sum.inr true) (true, Sum.inr true) = C.one := by
    simp [matId]
  rw [hzero, hone] at hentry
  exact probe_zero_ne_one_C hentry

/-! ## 2. The triangles: right on the classical sector, refuted by a mutation -/

def probeMarg1 : Bool → Mat Bool (Bool × Bool) :=
  fun c a p => C.mul (if p.1 = a then C.one else C.zero) (if p.2 = c then C.one else C.zero)

def probeMarg2 : Bool → Mat Bool (Bool × Bool) :=
  fun c b p => C.mul (if p.1 = c then C.one else C.zero) (if p.2 = b then C.one else C.zero)

/-- **CONTROL: the left triangle holds on the diagonal state** `matId`. -/
theorem probe_triangle_left_holds (ρ : Mat Bool Bool) (h : ρ true false = C.zero)
    (h2 : ρ false true = C.zero) :
    chanApply bit4As bitAs probeMarg1 (chanApply bitAs bitAs probeCopyOps ρ) = ρ := by
  funext a a'
  cases a <;> cases a' <;>
    simp [chanApply, kSandwich, probeCopyOps, probeMarg1, probeMarg2, msuml, mcomp, dagger, sumL,
      bitAs, bit4As, kronElems, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, sumL_cons, C.conj_one, C.conj_zero, C.mul_one,
      C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add, h, h2]

/-- **CONTROL: the right triangle holds on the diagonal state.** -/
theorem probe_triangle_right_holds (ρ : Mat Bool Bool) (h : ρ true false = C.zero)
    (h2 : ρ false true = C.zero) :
    chanApply bit4As bitAs probeMarg2 (chanApply bitAs bitAs probeCopyOps ρ) = ρ := by
  funext a a'
  cases a <;> cases a' <;>
    simp [chanApply, kSandwich, probeCopyOps, probeMarg1, probeMarg2, msuml, mcomp, dagger, sumL,
      bitAs, bit4As, kronElems, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, sumL_cons, C.conj_one, C.conj_zero, C.mul_one,
      C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add, h, h2]

/-- The MUTATED copy: the preparation is right, the MEASUREMENT is dropped (the
Kraus is blind to the input), so its TP matrix is `2 · ones` — the shape the
landed `copy_no_measure_not_tp` refuses. -/
def probeMutantCopyOps : Bool → Mat (Bool × Bool) Bool :=
  fun c p _ =>
    C.mul (if p.1 = c then C.one else C.zero) (if p.2 = c then C.one else C.zero)

/-- **REFUTED: the mutant fails the LEFT triangle on `matId`** — the entry
`(true,true)` is `1 + 1`, where `matId` has `1`. So the triangle is not a
formality of the shape: the MEASUREMENT index is what the triangle spends. -/
theorem probe_triangle_mutant_left_fails :
    chanApply bit4As bitAs probeMarg1
        (chanApply bitAs bitAs probeMutantCopyOps (matId Bool)) ≠ matId Bool := by
  intro h
  have h1 : chanApply bit4As bitAs probeMarg1
      (chanApply bitAs bitAs probeMutantCopyOps (matId Bool)) true true = C.one := by
    rw [h]; simp [matId]
  have h2 : chanApply bit4As bitAs probeMarg1
      (chanApply bitAs bitAs probeMutantCopyOps (matId Bool)) true true
        = C.add C.one C.one := by
    simp [chanApply, kSandwich, probeMarg1, probeMutantCopyOps, bit4As, bitAs, kronElems,
      msuml, mcomp, dagger, sumL, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, sumL_cons, sumL_nil, matId, C.conj_one, C.conj_zero, C.mul_one,
      C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]
  rw [h2] at h1
  exact one_add_one_ne_one h1

/-- **REFUTED: the mutant fails the RIGHT triangle too.** -/
theorem probe_triangle_mutant_right_fails :
    chanApply bit4As bitAs probeMarg2
        (chanApply bitAs bitAs probeMutantCopyOps (matId Bool)) ≠ matId Bool := by
  intro h
  have h1 : chanApply bit4As bitAs probeMarg2
      (chanApply bitAs bitAs probeMutantCopyOps (matId Bool)) true true = C.one := by
    rw [h]; simp [matId]
  have h2 : chanApply bit4As bitAs probeMarg2
      (chanApply bitAs bitAs probeMutantCopyOps (matId Bool)) true true
        = C.add C.one C.one := by
    simp [chanApply, kSandwich, probeMarg2, probeMutantCopyOps, bit4As, bitAs, kronElems,
      msuml, mcomp, dagger, sumL, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, sumL_cons, sumL_nil, matId, C.conj_one, C.conj_zero, C.mul_one,
      C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]
  rw [h2] at h1
  exact one_add_one_ne_one h1

/-- The diagonal-restriction arm, CITED from the tree: off the classical sector
the same composite is not the identity (`counit_fails_off_classical`), so the
triangles above are about the dephasing-invariant sector, not about CPM. -/
theorem probe_triangle_off_classical_cited :
    chanApply bit4As bitAs (traceOutOps Bool Bool)
        (chanApply bitAs bitAs (probeCopyOps) offDiag) ≠ offDiag :=
  counit_fails_off_classical

/-! ## 3. The `Denote` record is DATA — appended after `Cpm/Denote.lean` landed

This section was appended in the commit that lands `Cpm/Denote.lean`, so arms 1
and 2 above were already committed (8b4fd68) when the record under test existed.
It carries the two structural arms the brief names.

THE MISSING-FIELD ARM, MEASURED (not provable inside a compiling file: the whole
point is that the literal does NOT compile). A `Denote` literal that omits the
`classical` field, compiled with this lane's oleans on `LEAN_PATH`, answers:

    error: Fields missing: `classical`

so the table cannot be half-filled — a `Denote` value always carries every field.

THE DATA-ONLY ARM (provable): a SECOND record value typechecks, so inhabiting
`Denote` says nothing about the lane; the canonical record's content is
`denote_sound`'s citations, and a junk record beside it is refuted by
`record_is_data_only`. Restated here independently of the lane's own
`junkDenote`, and paired with the check that the record's objects ARE the lane's
(`denote.obj Typ.knower` is `Bool`, the basis type `copy_tp` is stated over). -/

/-- The probe's own junk record: the canonical objects, the canonical chain, and
a marking that calls every sort duplicable. -/
def probeJunkDenote : Denote where
  obj := denote.obj
  basis := denote.basis
  decEq := denote.decEq
  classical := fun _ => true
  guarded := denote.guarded

/-- **REFUTED: the record forces nothing.** The junk marking disagrees with the
canonical one at the content sort, so two different `Denote` values exist — the
structure is data, and only `denote_sound`'s citations are evidence. -/
theorem probe_denote_is_data :
    probeJunkDenote.classical ≠ denote.classical := by
  intro h
  have hcontent : true = false := congrFun h Typ.content
  exact absurd hcontent (by decide)

/-- **CONTROL: the record's objects are the lane's, not invented.** The knower's
object is the two-element basis the landed `copy_tp` is stated over, and the
arrow's object is the Choi carrier's index — both by `rfl`, i.e. by the record's
own definitions. -/
theorem probe_denote_objects_are_the_lanes :
    (denote.obj Typ.knower = Bool)
      ∧ (denote.obj (Typ.hom Typ.content Typ.content) = (Bool × Bool)) :=
  ⟨rfl, rfl⟩

/-! ## The probe's own audit

Same net as `Audit.lean`, so a falsifier that started leaning on `sorryAx` would
fail rule 7 instead of quietly becoming evidence. -/
#print axioms probe_zero_ne_one_C
#print axioms probe_pair_id_tp
#print axioms probe_pair_coproduct_not_tp
#print axioms probe_triangle_left_holds
#print axioms probe_triangle_right_holds
#print axioms probe_triangle_mutant_left_fails
#print axioms probe_triangle_mutant_right_fails
#print axioms probe_triangle_off_classical_cited
#print axioms probe_denote_is_data
#print axioms probe_denote_objects_are_the_lanes
