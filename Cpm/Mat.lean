/-
  Cpm/Mat.lean — matrices, sums, composition, tensor, trace.

  A matrix is *all* the linear maps between two finite-dimensional complex
  vector spaces, indexed by their bases: `Mat α β = α → β → C`. The plan's
  `Mat m n = Fin m → Fin n → C` is the instance `Mat (Fin m) (Fin n)`.

  Sums run over an explicit enumeration list rather than a `Finset` (core Lean
  4.35.0 has none). An enumeration that is meant to be a *basis* must be
  duplicate-free and complete; the two theorems that need that (`id_left`,
  `id_right`) take it as an explicit hypothesis.

  The tensor product's index type is the product of the two index types
  (`α × γ`), not a flattened `Fin (m * p)`: core has no `Fin.divNat`/`Fin.modNat`,
  and the flattened form would make `trace_kron` and `kron_assoc` depend on
  division/modulus reindexing. The two forms are canonically isomorphic
  (INTERPRETATION); see `PLAN.md` §6 and the stage-1 report.
-/
import Cpm.C

/-- Every linear map from the space spanned by `α` to the one spanned by `β`. -/
abbrev Mat (α β : Type) : Type := α → β → C

/-- The sum of a list of scalars, right-nested. -/
def sumL : List C → C
  | [] => C.zero
  | z :: zs => C.add z (sumL zs)

/-- The sum of `f` over `Fin n`, i.e. the finite sum the plan calls `sumFin`. -/
def sumFin (n : Nat) (f : Fin n → C) : C := sumL ((List.finRange n).map f)

/-- The enumeration of a product index type, in row-major order. -/
def kronElems {α γ : Type} (αs : List α) (γs : List γ) : List (α × γ) :=
  αs.flatMap (fun a => γs.map (fun c => (a, c)))

theorem sumL_nil : sumL [] = C.zero := rfl

theorem sumL_cons (z : C) (zs : List C) : sumL (z :: zs) = C.add z (sumL zs) := rfl

theorem sumL_append : ∀ (l₁ l₂ : List C),
    sumL (l₁ ++ l₂) = C.add (sumL l₁) (sumL l₂)
  | [], l₂ => by simp [sumL, C.zero_add]
  | z :: zs, l₂ => by
      simp only [List.cons_append, sumL_cons, sumL_append zs l₂, C.add_assoc]

theorem sumL_map_congr {β : Type} {l : List β} {f g : β → C}
    (h : ∀ b, b ∈ l → f b = g b) : sumL (l.map f) = sumL (l.map g) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, sumL_cons, h b (List.mem_cons_self ..),
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem sumL_map_eq_zero {β : Type} (l : List β) (f : β → C)
    (h : ∀ b, b ∈ l → f b = C.zero) : sumL (l.map f) = C.zero := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, sumL_cons, h b (List.mem_cons_self ..),
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), C.zero_add]

theorem sumL_map_add {β : Type} (l : List β) (f g : β → C) :
    sumL (l.map (fun b => C.add (f b) (g b)))
      = C.add (sumL (l.map f)) (sumL (l.map g)) := by
  induction l with
  | nil => simp [sumL, C.zero_add]
  | cons b bs ih =>
      simp only [List.map_cons, sumL_cons, ih]
      simp [C.add_assoc, C.add_left_comm]

theorem sumL_map_mul_left {β : Type} (z : C) (l : List β) (f : β → C) :
    C.mul z (sumL (l.map f)) = sumL (l.map (fun b => C.mul z (f b))) := by
  induction l with
  | nil => simp [sumL, C.mul_zero]
  | cons b bs ih =>
      simp only [List.map_cons, sumL_cons, C.mul_add, ih]

theorem sumL_map_mul_right {β : Type} (z : C) (l : List β) (f : β → C) :
    C.mul (sumL (l.map f)) z = sumL (l.map (fun b => C.mul (f b) z)) := by
  induction l with
  | nil => simp [sumL, C.zero_mul]
  | cons b bs ih =>
      simp only [List.map_cons, sumL_cons, C.add_mul, ih]

/-- Sums over two enumerations commute: the reindexing `comp_assoc` needs. -/
theorem sumL_comm {α β : Type} (αs : List α) (βs : List β) (g : α → β → C) :
    sumL (αs.map (fun a => sumL (βs.map (g a))))
      = sumL (βs.map (fun b => sumL (αs.map (fun a => g a b)))) := by
  induction βs with
  | nil =>
      simp only [List.map_nil, sumL_nil]
      exact sumL_map_eq_zero αs _ (fun a _ => rfl)
  | cons b bs ih =>
      simp only [List.map_cons, sumL_cons]
      rw [sumL_map_add αs (fun a => g a b) (fun a => sumL (bs.map (g a))), ih]

/-- The sum over a concatenation of enumerations is the sum of the sums: the
general form `kronElems` needs. -/
theorem sumL_map_flatMap {α γ : Type} (l : List α) (F : α → List γ) (h : γ → C) :
    sumL ((l.flatMap F).map h) = sumL (l.map (fun a => sumL ((F a).map h))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, sumL_append, List.map_cons,
        sumL_cons, ih]

/-- The sum of a product over a product enumeration factors: this one lemma is
both `trace_kron` and the heart of `psd_kron`. -/
theorem sumL_map_kronElems {α γ : Type} (αs : List α) (γs : List γ) (f : α → C) (g : γ → C) :
    sumL ((kronElems αs γs).map (fun p => C.mul (f p.1) (g p.2)))
      = C.mul (sumL (αs.map f)) (sumL (γs.map g)) := by
  rw [kronElems, sumL_map_flatMap]
  rw [sumL_map_congr (l := αs)
    (f := fun a => sumL ((γs.map (fun c => (a, c))).map (fun p => C.mul (f p.1) (g p.2))))
    (g := fun a => C.mul (f a) (sumL (γs.map g)))
    (fun a _ => by
      rw [List.map_map]
      exact (sumL_map_mul_left (f a) γs g).symm)]
  exact (sumL_map_mul_right (sumL (γs.map g)) αs f).symm

/-- A sum of non-negative real scalars is non-negative — the last step of
`psd_trace_nonneg`. -/
theorem sumL_isNonneg (l : List C) (h : ∀ z, z ∈ l → C.IsNonneg z) : C.IsNonneg (sumL l) := by
  induction l with
  | nil => exact C.isNonneg_zero
  | cons z zs ih =>
      exact C.isNonneg_add (h z (List.mem_cons_self ..))
        (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- A sum of non-negative scalars over an enumeration is non-negative. -/
theorem sumL_isNonneg_map {β : Type} (l : List β) (f : β → C)
    (h : ∀ b, b ∈ l → C.IsNonneg (f b)) : C.IsNonneg (sumL (l.map f)) := by
  apply sumL_isNonneg
  intro z hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  exact h b hb

/-- Composition: `(A * B) a c = Σ_b A a b · B b c`, summed over the middle basis. -/
def mcomp {α β γ : Type} (βs : List β) (A : Mat α β) (B : Mat β γ) : Mat α γ :=
  fun a c => sumL (βs.map (fun b => C.mul (A a b) (B b c)))

/-- The identity matrix on a basis with decidable equality. -/
def matId (α : Type) [DecidableEq α] : Mat α α :=
  fun a b => if a = b then C.one else C.zero

/-- The trace of a square matrix, summed over the enumeration. -/
def trace {α : Type} (αs : List α) (A : Mat α α) : C :=
  sumL (αs.map (fun a => A a a))

/-- The tensor product (Kronecker product) on product bases. -/
def kron {α β γ δ : Type} (A : Mat α β) (B : Mat γ δ) : Mat (α × γ) (β × δ) :=
  fun ac bd => C.mul (A ac.1 bd.1) (B ac.2 bd.2)

/-- The Hilbert–Schmidt inner product `⟨A, B⟩ = Σ_{a,b} conj (A a b) · B a b`. -/
def inner {α β : Type} (αs : List α) (βs : List β) (A B : Mat α β) : C :=
  sumL (αs.map (fun a => sumL (βs.map (fun b => C.mul (C.conj (A a b)) (B a b)))))

theorem sumL_map_ite {β : Type} [DecidableEq β] (b0 : β) (f : β → C) :
    ∀ (l : List β), l.Nodup → b0 ∈ l →
      sumL (l.map (fun b => if b = b0 then f b else C.zero)) = f b0 := by
  intro l
  induction l with
  | nil => intro _ hmem; exact absurd hmem (List.not_mem_nil)
  | cons b bs ih =>
      intro hnd hmem
      have hnot : b ∉ bs := (List.nodup_cons.mp hnd).1
      have htail : bs.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.map_cons, sumL_cons]
      by_cases hb : b = b0
      · rw [ite_eq_left hb,
          show sumL (bs.map (fun b' => if b' = b0 then f b' else C.zero)) = C.zero from
            sumL_map_eq_zero bs _
              (fun b' hbmem => ite_eq_right (fun h => hnot (by simpa [h, hb] using hbmem))),
          C.add_zero, ← hb]
      · have hb0 : b0 ∈ bs := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm hb
          · exact h
        rw [ite_eq_right hb, C.zero_add, ih htail hb0]

/-- An identity entry on the left leaves the entry alone, and a zero entry
kills it: what `id_left` sums over. -/
theorem matId_mul_apply {β : Type} [DecidableEq β] (a b' : β) (z : C) :
    C.mul (if a = b' then C.one else C.zero) z = if b' = a then z else C.zero := by
  by_cases h : a = b'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, C.one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm), C.zero_mul]

/-- The same on the right, for `id_right`. -/
theorem mul_matId_apply {β : Type} [DecidableEq β] (z : C) (b' b : β) :
    C.mul z (if b' = b then C.one else C.zero) = if b' = b then z else C.zero := by
  by_cases h : b' = b <;> simp [h, C.mul_one, C.mul_zero]

/-! ## The category laws -/

theorem comp_assoc {α β γ δ : Type} (βs : List β) (γs : List γ)
    (A : Mat α β) (B : Mat β γ) (D : Mat γ δ) :
    mcomp γs (mcomp βs A B) D = mcomp βs A (mcomp γs B D) := by
  funext a d
  simp only [mcomp]
  simp only [sumL_map_mul_right]
  rw [sumL_comm γs βs (fun c b => C.mul (C.mul (A a b) (B b c)) (D c d))]
  refine sumL_map_congr (fun b _ => ?_)
  simp only [C.mul_assoc]
  exact (sumL_map_mul_left (A a b) γs (fun c => C.mul (B b c) (D c d))).symm

theorem id_left {β γ : Type} [DecidableEq β] (βs : List β) (hnd : βs.Nodup)
    (hc : ∀ b : β, b ∈ βs) (A : Mat β γ) : mcomp βs (matId β) A = A := by
  funext a b
  simp only [mcomp, matId]
  rw [sumL_map_congr (fun b' _ => matId_mul_apply a b' (A b' b))]
  rw [sumL_map_ite a (fun b' => A b' b) βs hnd (hc a)]

theorem id_right {α β : Type} [DecidableEq β] (βs : List β) (hnd : βs.Nodup)
    (hc : ∀ b : β, b ∈ βs) (A : Mat α β) : mcomp βs A (matId β) = A := by
  funext a b
  simp only [mcomp, matId]
  rw [sumL_map_congr (fun b' _ => mul_matId_apply (A a b') b' b)]
  rw [sumL_map_ite b (fun b' => A a b') βs hnd (hc b)]

/-! ## The tensor laws -/

theorem kron_assoc {α β γ δ ε ζ : Type} (A : Mat α β) (B : Mat γ δ) (D : Mat ε ζ)
    (a : α) (c : γ) (e : ε) (b : β) (d : δ) (f : ζ) :
    kron (kron A B) D ((a, c), e) ((b, d), f)
      = kron A (kron B D) (a, (c, e)) (b, (d, f)) := by
  simp only [kron]
  exact C.mul_assoc _ _ _

theorem trace_kron {α γ : Type} (αs : List α) (γs : List γ)
    (A : Mat α α) (B : Mat γ γ) :
    trace (kronElems αs γs) (kron A B)
      = C.mul (trace αs A) (trace γs B) := by
  simp only [trace, kron]
  exact sumL_map_kronElems αs γs (fun a => A a a) (fun c => B c c)
