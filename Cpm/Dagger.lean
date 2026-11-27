/-
  Cpm/Dagger.lean — the dagger (conjugate transpose), the Hermitian and
  positive-semidefinite predicates, and the dagger laws of the stage-1
  skeleton.

  `dagger` is `(A†) b a = conj (A a b)`: conjugate transpose. The laws below
  are the dagger-category axioms (`dagger_dagger`, `dagger_id`, `dagger_comp`
  with its contravariance) plus the tensor's compatibility (`dagger_kron`) and
  the trace's (`trace_dagger`), which is the scalar-level shadow of the
  orientation wall the QGDT probes measured (PLAN.md §7).
-/
import Cpm.Mat

/-- The conjugate transpose. -/
def dagger {α β : Type} (A : Mat α β) : Mat β α :=
  fun b a => C.conj (A a b)

/-- `A` is Hermitian when it is its own conjugate transpose. -/
def IsHermitian {α : Type} (A : Mat α α) : Prop := dagger A = A

/-- `A` is positive semidefinite when it is a Hermitian square `B† * B`.

This is the "sum of Hermitian squares" reading, which is the one the stage-1
theorems (`psd_kron`, `psd_trace_nonneg`) are stated for; over the rationals it
is strictly stronger than "the quadratic form is non-negative", and PLAN.md §6
records that distinction for stage 2. -/
def IsPSD {α : Type} (αs : List α) (A : Mat α α) : Prop :=
  ∃ B : Mat α α, A = mcomp αs (dagger B) B

/-- Conjugation distributes over a sum: the scalar lemma `dagger_comp` needs. -/
theorem conj_sumL (l : List C) : C.conj (sumL l) = sumL (l.map C.conj) := by
  induction l with
  | nil => simp [sumL, C.conj_zero]
  | cons z zs ih => simp only [sumL_cons, List.map_cons, C.conj_add, ih]

/-- Conjugation of a sum over a map, in the shape the dagger laws consume. -/
theorem sumL_map_conj {β : Type} (l : List β) (f : β → C) :
    C.conj (sumL (l.map f)) = sumL (l.map (fun b => C.conj (f b))) := by
  induction l with
  | nil => simp [sumL, C.conj_zero]
  | cons b bs ih => simp only [List.map_cons, sumL_cons, C.conj_add, ih]

theorem dagger_dagger {α β : Type} (A : Mat α β) : dagger (dagger A) = A := by
  funext b a
  simp only [dagger, C.conj_conj]

theorem dagger_id {α : Type} [DecidableEq α] : dagger (matId α) = matId α := by
  funext b a
  by_cases h : a = b
  · subst h
    simp [dagger, matId, C.conj_one]
  · have h' : b ≠ a := fun hh => h hh.symm
    simp [dagger, matId, h, h', C.conj_zero]

theorem dagger_comp {α β γ : Type} (βs : List β) (A : Mat α β) (B : Mat β γ) :
    dagger (mcomp βs A B) = mcomp βs (dagger B) (dagger A) := by
  funext c a
  simp only [dagger, mcomp]
  rw [sumL_map_conj]
  refine sumL_map_congr (fun b _ => ?_)
  rw [C.conj_mul, C.mul_comm]

theorem dagger_kron {α β γ δ : Type} (A : Mat α β) (B : Mat γ δ) :
    dagger (kron A B) = kron (dagger A) (dagger B) := by
  funext bd ac
  simp only [dagger, kron, C.conj_mul]

theorem trace_dagger {α : Type} (αs : List α) (A : Mat α α) :
    trace αs (dagger A) = C.conj (trace αs A) := by
  simp only [trace, dagger]
  rw [← sumL_map_conj]

theorem hermitian_dagger {α : Type} {A : Mat α α} (h : IsHermitian A) :
    IsHermitian (dagger A) := by
  simp only [IsHermitian] at h ⊢
  rw [dagger_dagger, h]

theorem psd_kron {α γ : Type} (αs : List α) (γs : List γ) {A : Mat α α} {B : Mat γ γ}
    (hA : IsPSD αs A) (hB : IsPSD γs B) : IsPSD (kronElems αs γs) (kron A B) := by
  obtain ⟨P, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := hB
  refine ⟨kron P Q, ?_⟩
  rw [hP, hQ]
  funext ac a'c'
  simp only [kron, mcomp, dagger]
  rw [← sumL_map_kronElems αs γs
    (fun b => C.mul (C.conj (P b ac.1)) (P b a'c'.1))
    (fun d => C.mul (C.conj (Q d ac.2)) (Q d a'c'.2))]
  refine sumL_map_congr (fun p _ => ?_)
  rw [C.conj_mul]
  simp [C.mul_comm, C.mul_left_comm]

theorem psd_trace_nonneg {α : Type} (αs : List α) {A : Mat α α} (h : IsPSD αs A) :
    C.IsNonneg (trace αs A) := by
  obtain ⟨P, hP⟩ := h
  rw [hP]
  simp only [trace, mcomp, dagger]
  apply sumL_isNonneg_map
  intro a _
  apply sumL_isNonneg_map
  intro b _
  rw [C.conj_mul_self]
  exact ⟨rfl, C.normSq_nonneg _⟩
