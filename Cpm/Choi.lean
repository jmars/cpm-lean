/-
  Cpm/Choi.lean — the Choi matrix, the partial trace, and the ONE-WAY relation
  between Kraus form and Choi positivity.

  Over ℚ(i) the direction that holds is `kraus_choi_form`: a Kraus list's Choi
  matrix is a sum of Hermitian squares. The converse FAILS, and the falsifier
  carries the witness (`notes/probes/falsify-choi.py`): `J = [[3]]` has a
  non-negative quadratic form but is not `B†B`, because `3 = x² + y²` has no
  rational solution. So this file deliberately states NO `choi_iff_kraus`; the
  channel DEFINITION stays Kraus-primary (`Cpm/Kraus.lean`) and the Choi matrix
  is derived, which is the correction PLAN.md §6/§10.2 records.

  `partial_trace` and `trace_preserving_iff` are still two-way: the partial
  trace of the Choi matrix over the OUTPUT factor is the conjugate of the TP
  matrix, and over ℚ(i) conjugating is a bijection, so "TP" has both readings.
-/
import Cpm.Kraus

/-! ## The Choi matrix -/

/-- `Σᵢ vec(Kᵢ) vec(Kᵢ)†` on the index `β × α`: the Choi matrix of the Kraus
list `K`. Written out rather than via `kron` because the row/column index of
`vec (Kᵢ) vec (Kᵢ)†` is `β × α` on BOTH sides, which `kron Kᵢ (dagger Kᵢ)`
(index `(β × α) × (α × β)`) is not. -/
def choi {κ α β : Type} (κs : List κ) (K : κ → Mat β α) : Mat (β × α) (β × α) :=
  fun p q => sumL (κs.map (fun i => C.mul (K i p.1 p.2) (C.conj (K i q.1 q.2))))

/-- **Kraus → Choi, the one direction that holds.** The Choi matrix of a Kraus
list is a sum of Hermitian squares (of the rectangular `vec`s, whose row index
is the Kraus index — that is why `IsSumSq` keeps a free row type).

Not an iff: over ℚ(i) `∃B, A = B†B` is strictly stronger than
quadratic-form non-negativity (witness `J = [[3]]`), so a Choi-PSD ⟺ Kraus
statement would be FALSE in the ⟸ direction. -/
theorem kraus_choi_form {κ α β : Type} (κs : List κ) (K : κ → Mat β α) :
    IsSumSq κs (choi κs K) := by
  refine ⟨fun i q => C.conj (K i q.1 q.2), ?_⟩
  funext p q
  simp only [choi, mcomp, dagger]
  refine sumL_map_congr (fun i _ => ?_)
  rw [C.conj_conj]

/-- Entrywise conjugation. -/
def conjMat {α β : Type} (A : Mat α β) : Mat α β := fun a b => C.conj (A a b)

theorem conjMat_conjMat {α β : Type} (A : Mat α β) : conjMat (conjMat A) = A := by
  funext a b
  simp only [conjMat, C.conj_conj]

theorem conjMat_matId {α : Type} [DecidableEq α] : conjMat (matId α) = matId α := by
  funext a b
  simp only [conjMat, matId]
  exact conj_delta a b

/-! ## The partial trace -/

/-- Trace out the SECOND component of a product index. For a Choi matrix on
`β × α` this traces out the INPUT factor `α`. -/
def ptrace2 {α γ : Type} (γs : List γ) (A : Mat (α × γ) (α × γ)) : Mat α α :=
  fun a a' => sumL (γs.map (fun c => A (a, c) (a', c)))

/-- Trace out the FIRST component of a product index. For a Choi matrix on
`β × α` this traces out the OUTPUT factor `β`, which is the index the TP
condition lives on. -/
def ptrace1 {α γ : Type} (γs : List γ) (A : Mat (γ × α) (γ × α)) : Mat α α :=
  fun a a' => sumL (γs.map (fun c => A (c, a) (c, a')))

/-- **`partial_trace`** — the trace-out formula: tracing the OUTPUT factor out
of the Choi matrix gives the conjugate of the TP matrix `Σᵢ Kᵢ†Kᵢ`. Over ℚ(i)
this is not the TP matrix itself, and that is the point of stating it rather
than glossing it. -/
theorem partial_trace {κ α β : Type} (βs : List β) (κs : List κ) (K : κ → Mat β α) :
    ptrace1 βs (choi κs K) = conjMat (tpSum βs κs K) := by
  funext a a'
  simp only [ptrace1, choi, conjMat, tpSum]
  rw [sumL_comm βs κs (fun c i => C.mul (K i c a) (C.conj (K i c a')))]
  rw [sumL_map_conj]
  refine sumL_map_congr (fun i _ => ?_)
  rw [sumL_map_conj]
  refine sumL_map_congr (fun c _ => ?_)
  rw [C.conj_mul, C.conj_conj]

/-- **`trace_preserving_iff`** — the two readings of TP agree: the Kraus
condition `ΣᵢKᵢ†Kᵢ = I` holds iff the Choi matrix's output-partial-trace is the
identity. Both directions, because conjugation is an involution. -/
theorem trace_preserving_iff {κ α β : Type} [DecidableEq α] (βs : List β)
    (κs : List κ) (K : κ → Mat β α) :
    IsTP βs κs K ↔ ptrace1 βs (choi κs K) = matId α := by
  simp only [IsTP]
  rw [partial_trace]
  constructor
  · intro h
    rw [h]
    exact conjMat_matId
  · intro h
    have h2 := congrArg conjMat h
    rw [conjMat_conjMat, conjMat_matId] at h2
    exact h2

/-! ## Effects on `A ⊗ B` (the Q1 joint-observable form)

An effect is a PSD element below the identity. Over ℚ(i) "below the identity"
is spelled as "the complement is again a sum of Hermitian squares", not as a
quadratic-form inequality — the same choice PLAN.md §6 records for channels. -/

/-- Pointwise sum of matrices. -/
def madd {α β : Type} (A D : Mat α β) : Mat α β := fun a b => C.add (A a b) (D a b)

/-- Pointwise difference of matrices. -/
def msub {α β : Type} (A D : Mat α β) : Mat α β := fun a b => C.sub (A a b) (D a b)

namespace C

/-- `-z + z = 0` (core `C` states only `z + -z = 0`). -/
theorem neg_add_cancel (z : C) : C.add (C.neg z) z = C.zero := by
  rw [C.add_comm, C.add_neg_cancel]

end C

/-- The scalar identity behind the tensor-of-effects complement:
`d₁d₂ - xy = (d₁-x)d₂ + x(d₂-y)`. -/
theorem sub_mul_sub (d₁ d₂ x y : C) :
    C.sub (C.mul d₁ d₂) (C.mul x y)
      = C.add (C.mul (C.sub d₁ x) d₂) (C.mul x (C.sub d₂ y)) := by
  rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_mul, C.mul_add,
    C.neg_mul, C.mul_neg]
  rw [← C.add_assoc (C.add (C.mul d₁ d₂) (C.neg (C.mul x d₂))) (C.mul x d₂)
    (C.neg (C.mul x y))]
  rw [C.add_assoc (C.mul d₁ d₂) (C.neg (C.mul x d₂)) (C.mul x d₂), C.neg_add_cancel, C.add_zero]

/-- The identity matrix on a product index is the tensor of the two identities,
entrywise — what makes the complement identity below pointwise. -/
theorem matId_kron_apply {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (a a' : α) (c c' : γ) :
    matId (α × γ) (a, c) (a', c') = C.mul (matId α a a') (matId γ c c') := by
  simp only [matId, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : c = c' <;>
    simp [h1, h2, C.mul_one, C.mul_zero]

/-- `I_{A⊗B} - E⊗F = (I_A - E)⊗I_B + E⊗(I_B - F)`: the complement of a tensor
of effects is a sum of two sums of Hermitian squares. -/
theorem msub_matId_kron {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (E : Mat α α) (F : Mat γ γ) :
    msub (matId (α × γ)) (kron E F)
      = madd (kron (msub (matId α) E) (matId γ)) (kron E (msub (matId γ) F)) := by
  funext p q
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := q
  simp only [msub, madd, kron]
  rw [matId_kron_apply a a' c c']
  exact sub_mul_sub (matId α a a') (matId γ c c') (E a a') (F c c')

/-- A tensor of two sums of Hermitian squares is one, with the product row
index: `(B†B)⊗(E†E) = (B⊗E)†(B⊗E)`. -/
theorem isSumSq_kron {κ μ α γ : Type} (κs : List κ) (μs : List μ) {A : Mat α α}
    {D : Mat γ γ} (hA : IsSumSq κs A) (hD : IsSumSq μs D) :
    IsSumSq (kronElems κs μs) (kron A D) := by
  obtain ⟨B, rfl⟩ := hA
  obtain ⟨E, rfl⟩ := hD
  refine ⟨kron B E, ?_⟩
  funext ac a'c'
  simp only [kron, mcomp, dagger]
  rw [← sumL_map_kronElems κs μs
    (fun b => C.mul (C.conj (B b ac.1)) (B b a'c'.1))
    (fun d => C.mul (C.conj (E d ac.2)) (E d a'c'.2))]
  refine sumL_map_congr (fun p _ => ?_)
  rw [C.conj_mul]
  simp [C.mul_comm, C.mul_left_comm]

/-- The identity matrix is a sum of Hermitian squares (witness: itself). -/
theorem isSumSq_matId {α : Type} [DecidableEq α] (αs : List α) (hnd : αs.Nodup)
    (hc : ∀ a, a ∈ αs) : IsSumSq αs (matId α) := by
  refine ⟨matId α, ?_⟩
  rw [dagger_id]
  exact (id_left αs hnd hc (matId α)).symm

/-- **An effect on `A`** — the Q1 joint-observable form: a PSD element whose
complement in the identity is PSD too. Both halves carry their own row index,
because over ℚ(i) the witnessing factorisation is not unique and its rank is
not the matrix size. -/
def IsEffect {κ μ α : Type} (κs : List κ) (μs : List μ) (E : Mat α α)
    [DecidableEq α] : Prop :=
  IsSumSq κs E ∧ IsSumSq μs (msub (matId α) E)

/-- **Effects are closed under tensor** — the Lean statement the channel-sim
probes (which have no tensor of effects) could not write: if `E ≤ I_A` and
`F ≤ I_B` then `E ⊗ F ≤ I_{A⊗B}`, with the complement exhibited as the sum of
`(I-E)⊗I` and `E⊗(I-F)`. -/
theorem effect_tensor {κ μ ρ ν α γ : Type} [DecidableEq α] [DecidableEq γ]
    (κs : List κ) (μs : List μ) (ρs : List ρ) (νs : List ν) (γs : List γ)
    (hndγ : γs.Nodup) (hcγ : ∀ c, c ∈ γs)
    {E : Mat α α} {F : Mat γ γ} (hE : IsEffect κs μs E) (hF : IsEffect ρs νs F) :
    IsEffect (kronElems κs ρs)
      ((kronElems μs γs).map Sum.inl ++ (kronElems κs νs).map Sum.inr)
      (kron E F) := by
  obtain ⟨hEpsd, hEcomp⟩ := hE
  obtain ⟨hFpsd, hFcomp⟩ := hF
  refine ⟨isSumSq_kron κs ρs hEpsd hFpsd, ?_⟩
  rw [msub_matId_kron]
  exact isSumSq_add (kronElems μs γs) (kronElems κs νs)
    (isSumSq_kron μs γs hEcomp (isSumSq_matId γs hndγ hcγ))
    (isSumSq_kron κs νs hEpsd hFcomp)
