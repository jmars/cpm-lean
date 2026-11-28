/-
  Cpm/Kraus.lean — channels in KRAUS-PRIMARY form.

  A channel `A → B` is a list of Kraus maps with `Σᵢ Kᵢ† Kᵢ = I`. This is the
  PRIMARY representation of stage 2, not a derived one: over ℚ(i) the
  "Choi matrix PSD" reading is STRICTLY WEAKER than "a sum of Hermitian
  squares" (witness `J = [[3]]`, 3 not a sum of two rational squares — PLAN.md
  §6 stage-1 note), so an existence-of-Kraus statement is the definition that
  does not silently drop channels. `Cpm/Choi.lean` derives the Choi matrix and
  proves the one direction that is true (`kraus_choi_form`).

  Type convention. `Mat α β` has rows `α` and columns `β`, so the linear map
  `V_α → V_β` is `Mat β α`: a Kraus map of a channel `α → β` is typed
  `Mat β α` (rows target). The brief wrote `Kᵢ : Mat α β` for "rows source";
  same objects, transposed spelling, recorded in PLAN.md §6 stage 2. The TP
  condition is then `Σᵢ Kᵢ†Kᵢ = matId α` on the SOURCE, which is the standard
  statement and what `tp_comp` composes.

  Everything here is built out of the stage-1 sum machinery: `sumL` over
  explicit enumerations, `mcomp` for composition, `dagger` for the adjoint.
  Matrix-level sums (`msuml`) exist so that composition can be proved by
  ASSOCIATIVITY (`comp_assoc`) instead of by distributing products of sums,
  which is what makes `cpm_comp` and `tp_comp` tractable without a `ring`
  tactic.
-/
import Cpm.Dagger

/-! ## Matrix-level sums and the scalar helpers they need -/

/-- The sum of a list of matrices, entrywise. -/
def msuml {α β : Type} (ls : List (Mat α β)) : Mat α β :=
  fun a b => sumL (ls.map (fun A => A a b))

theorem msuml_apply {α β : Type} (ls : List (Mat α β)) (a : α) (b : β) :
    msuml ls a b = sumL (ls.map (fun A => A a b)) := rfl

/-- Two nested maps as one: core's `List.map_map` leaves a `∘` behind, which
`rfl` then removes only when the composite is applied. -/
theorem list_map_map {κ β γ : Type} (l : List κ) (G : κ → β) (h : β → γ) :
    (l.map G).map h = l.map (fun x => h (G x)) := by
  rw [List.map_map]
  rfl

/-- A list of matrices mapped entrywise: the bridge between `msuml` and the
scalar sums it is built from. -/
theorem map_map_apply {κ α β : Type} (l : List κ) (G : κ → Mat α β) (a : α) (b : β) :
    (l.map G).map (fun A => A a b) = l.map (fun x => G x a b) :=
  list_map_map l G (fun A => A a b)

/-- `Σᵢ fᵢ · Σⱼ gⱼ` as the double sum: the distribution step that a product
of two sums needs, proved once instead of inside every composition lemma. -/
theorem sumL_mul_sumL {β γ : Type} (ls : List β) (ms : List γ)
    (f : β → C) (g : γ → C) :
    C.mul (sumL (ls.map f)) (sumL (ms.map g))
      = sumL (ls.map (fun b => sumL (ms.map (fun c => C.mul (f b) (g c))))) := by
  rw [sumL_map_mul_right]
  exact sumL_map_congr (fun b _ => sumL_map_mul_left (f b) ms g)

/-- A sum over a product enumeration is a sum of sums. -/
theorem sumL_map_kronElems_flat {κ μ : Type} (κs : List κ) (μs : List μ)
    (f : κ → μ → C) :
    sumL ((kronElems κs μs).map (fun p => f p.1 p.2))
      = sumL (κs.map (fun i => sumL (μs.map (fun j => f i j)))) := by
  rw [kronElems, sumL_map_flatMap]
  refine sumL_map_congr (fun i _ => ?_)
  rw [List.map_map]
  rfl

/-- The same for matrices: `msuml` over a product enumeration. -/
theorem msuml_map_kronElems {κ μ α β : Type} (κs : List κ) (μs : List μ)
    (F : κ → μ → Mat α β) :
    msuml ((kronElems κs μs).map (fun p => F p.1 p.2))
      = msuml (κs.map (fun i => msuml (μs.map (fun j => F i j)))) := by
  funext a b
  rw [msuml_apply, msuml_apply]
  simp only [msuml_apply, map_map_apply]
  exact sumL_map_kronElems_flat κs μs (fun i j => F i j a b)

theorem msuml_map_congr {κ α β : Type} {κs : List κ} {F G : κ → Mat α β}
    (h : ∀ i, i ∈ κs → F i = G i) :
    msuml (κs.map F) = msuml (κs.map G) := by
  funext a b
  rw [msuml_apply, msuml_apply, map_map_apply, map_map_apply]
  exact sumL_map_congr (fun i hi => congrArg (fun M => M a b) (h i hi))

/-- `(A · Σⱼ Mⱼ) = Σⱼ A · Mⱼ` — composition distributes over a matrix sum. -/
theorem mcomp_msuml {α β γ : Type} (αs : List α) (A : Mat β α)
    (ls : List (Mat α γ)) :
    mcomp αs A (msuml ls) = msuml (ls.map (fun M => mcomp αs A M)) := by
  funext b c
  simp only [mcomp, msuml_apply, List.map_map]
  rw [sumL_map_congr (fun a _ => sumL_map_mul_left (A b a) ls (fun M => M a c))]
  exact sumL_comm αs ls (fun a M => C.mul (A b a) (M a c))

/-- `((Σᵢ Mᵢ) · B) = Σᵢ Mᵢ · B`. -/
theorem msuml_mcomp {α β γ : Type} (βs : List β) (ls : List (Mat α β))
    (B : Mat β γ) :
    mcomp βs (msuml ls) B = msuml (ls.map (fun M => mcomp βs M B)) := by
  funext a c
  simp only [mcomp, msuml_apply, List.map_map]
  rw [sumL_map_congr (fun b _ => sumL_map_mul_right (B b c) ls (fun M => M a b))]
  exact sumL_comm βs ls (fun b M => C.mul (M a b) (B b c))

/-- `C.mul (if b = b0 then 1 else 0) z` is a projection: what the trace-out
Kraus maps are made of. -/
theorem mul_delta {β : Type} [DecidableEq β] (b b0 : β) (z : C) :
    C.mul (if b = b0 then C.one else C.zero) z = if b = b0 then z else C.zero := by
  by_cases h : b = b0 <;> simp [h, C.one_mul, C.zero_mul]

/-- Conjugation fixes the 0/1 scalars the projections are built from. -/
theorem conj_delta {β : Type} [DecidableEq β] (b b0 : β) :
    C.conj (if b = b0 then C.one else C.zero) = if b = b0 then C.one else C.zero := by
  by_cases h : b = b0 <;> simp [h, C.conj_one, C.conj_zero]

/-! ## Sums of Hermitian squares -/

/-- `A` is a sum of Hermitian squares with rows indexed by `κ`: `A = B†B` for a
`κ`-indexed family of rows. `IsPSD αs A` is the special case `κ = α`; the
general row index is what a Choi matrix needs, since its rank is bounded by the
number of Kraus maps rather than by its own size. -/
def IsSumSq {κ α : Type} (κs : List κ) (A : Mat α α) : Prop :=
  ∃ B : Mat κ α, A = mcomp κs (dagger B) B

/-- Stage 1's `IsPSD` is the square-indexed case — the two definitions agree
definitionally, so stage-1 results carry over with no re-proof. -/
theorem isPSD_to_isSumSq {α : Type} (αs : List α) {A : Mat α α} (h : IsPSD αs A) :
    IsSumSq αs A := h

/-- A sum of two Hermitian squares is a Hermitian square: stack the rows on the
`Sum` of the two index types. -/
theorem isSumSq_add {κ μ α : Type} (κs : List κ) (μs : List μ) {A D : Mat α α}
    (hA : IsSumSq κs A) (hD : IsSumSq μs D) :
    IsSumSq (κs.map Sum.inl ++ μs.map Sum.inr) (fun a a' => C.add (A a a') (D a a')) := by
  obtain ⟨B, hB⟩ := hA
  obtain ⟨E, hE⟩ := hD
  refine ⟨fun s a => match s with | Sum.inl i => B i a | Sum.inr j => E j a, ?_⟩
  rw [hB, hE]
  funext a a'
  simp only [mcomp, dagger]
  rw [List.map_append, sumL_append, list_map_map, list_map_map]

/-! ## TP, unitality, and the sandwich -/

/-- The TP matrix `Σᵢ Kᵢ† Kᵢ` of a Kraus list, written out: `Σᵢ Σ_b conj (Kᵢ b a) · Kᵢ b a'`.
The entry form (rather than `msuml` of `mcomp`s) is what a concrete instance
can be computed against. -/
def tpSum {κ α β : Type} (βs : List β) (κs : List κ) (K : κ → Mat β α) : Mat α α :=
  fun a a' => sumL (κs.map (fun i => sumL (βs.map (fun b => C.mul (C.conj (K i b a)) (K i b a')))))

/-- Trace preservation: the Kraus list is TP on its source index. -/
def IsTP {κ α β : Type} (βs : List β) (κs : List κ) (K : κ → Mat β α)
    [DecidableEq α] : Prop :=
  tpSum βs κs K = matId α

namespace Cpm

/-- Unitality: the same condition read on the target (`Σᵢ Kᵢ Kᵢ† = I`). A TP
map need not be unital and vice versa — that asymmetry IS wall 2's delicate
clause (`trace_out_dagger_eq_prepare_unit` below). -/
def IsUnital {κ α β : Type} (αs : List α) (κs : List κ) (K : κ → Mat β α)
    [DecidableEq β] : Prop :=
  msuml (κs.map (fun i => mcomp αs (K i) (dagger (K i)))) = matId β

end Cpm

/-! ## The sandwich identity: `tpSum` is `Σᵢ Kᵢ† I Kᵢ`

`tpSum` is written out entrywise (so a concrete instance can be computed), while
composition wants the matrix form `Σᵢ Kᵢ† matId Kᵢ`. This section proves the two
agree: the difference is only the identity matrix's `if b = b' then 1 else 0`,
which `sumL_map_ite` collapses. -/

/-- The entrywise form of one sandwich term `(Kᵢ† I Kᵢ) a a'`. -/
theorem sandwich_matId_entry {α β : Type} [DecidableEq β] (βs : List β)
    (hnd : βs.Nodup) (hc : ∀ b, b ∈ βs) (K : Mat β α) (a a' : α) :
    mcomp βs (mcomp βs (dagger K) (matId β)) K a a'
      = sumL (βs.map (fun b => C.mul (C.conj (K b a)) (K b a'))) := by
  simp only [mcomp, matId, dagger]
  refine sumL_map_congr (fun b' _ => ?_)
  rw [sumL_map_congr (fun b _ => mul_matId_apply (C.conj (K b a)) b b')]
  rw [sumL_map_ite b' (fun b => C.conj (K b a)) βs hnd (hc b')]

/-- `Σᵢ Kᵢ† matId Kᵢ = Σᵢ Kᵢ† Kᵢ`, i.e. the matrix sandwich and the entrywise
TP matrix are the same object. -/
theorem sandwich_matId {κ α β : Type} [DecidableEq β] (βs : List β) (κs : List κ)
    (hnd : βs.Nodup) (hc : ∀ b, b ∈ βs) (K : κ → Mat β α) :
    msuml (κs.map (fun i => mcomp βs (mcomp βs (dagger (K i)) (matId β)) (K i)))
      = tpSum βs κs K := by
  funext a a'
  rw [msuml_apply, map_map_apply]
  simp only [tpSum]
  exact sumL_map_congr (fun i _ => sandwich_matId_entry βs hnd hc (K i) a a')

/-! ## Composition of channels -/

/-- The Kraus product: `Φ` (ops `K`, `A → B`) then `Ψ` (ops `L`, `B → C`) has
ops `(Lⱼ Kᵢ)` over the product index. -/
def compOps {κ μ α β γ : Type} (βs : List β) (K : κ → Mat β α) (L : μ → Mat γ β) :
    κ × μ → Mat γ α :=
  fun p => mcomp βs (L p.2) (K p.1)

/-- `K X K†`: the sandwich one Kraus map applies to a matrix. -/
def kSandwich {α β : Type} (αs : List α) (K : Mat β α) (X : Mat α α) : Mat β β :=
  mcomp αs (mcomp αs K X) (dagger K)

/-- `L (K X K†) L† = (L K) X (L K)†` — pure associativity (`comp_assoc`,
`dagger_comp`), no distribution of sums. This is why the composition theorems
need no `ring` tactic. -/
theorem mcomp_sandwich {α β γ : Type} (αs : List α) (βs : List β)
    (K : Mat β α) (L : Mat γ β) (X : Mat α α) :
    mcomp βs (mcomp βs L (kSandwich αs K X)) (dagger L)
      = mcomp αs (mcomp αs (mcomp βs L K) X) (dagger (mcomp βs L K)) := by
  simp only [kSandwich]
  rw [dagger_comp βs L K]
  rw [comp_assoc (α := γ) (β := β) (γ := α) (δ := α) βs αs L K X]
  rw [comp_assoc (α := γ) (β := β) (γ := α) (δ := γ) βs αs L (mcomp αs K X)
    (mcomp βs (dagger K) (dagger L))]
  rw [← comp_assoc (α := β) (β := α) (γ := β) (δ := γ) αs βs (mcomp αs K X) (dagger K)
    (dagger L)]
  rw [← comp_assoc (α := γ) (β := β) (γ := β) (δ := γ) βs βs L
    (mcomp αs (mcomp αs K X) (dagger K)) (dagger L)]

/-- The adjoint-side sandwich: `(L K)† X (L K) = K† ((L† X L) K)`. -/
theorem sandwich_assoc {α β γ : Type} (_αs : List α) (βs : List β) (γs : List γ)
    (K : Mat β α) (L : Mat γ β) (X : Mat γ γ) :
    mcomp γs (mcomp γs (dagger (mcomp βs L K)) X) (mcomp βs L K)
      = mcomp βs (dagger K) (mcomp βs (mcomp γs (mcomp γs (dagger L) X) L) K) := by
  rw [dagger_comp βs L K]
  rw [comp_assoc (α := α) (β := β) (γ := γ) (δ := γ) βs γs (dagger K) (dagger L) X]
  rw [comp_assoc (α := α) (β := β) (γ := γ) (δ := α) βs γs (dagger K)
    (mcomp γs (dagger L) X) (mcomp βs L K)]
  rw [← comp_assoc (α := β) (β := γ) (γ := β) (δ := α) γs βs (mcomp γs (dagger L) X) L K]

/-- The X-free sandwich: `(L K)† (L K) = K† (L† L) K` — the TP-closure engine.
Associativity only, so no distribution and no `ring`. -/
theorem dagger_sandwich_assoc {α β γ : Type} (_αs : List α) (βs : List β) (γs : List γ)
    (K : Mat β α) (L : Mat γ β) :
    mcomp γs (dagger (mcomp βs L K)) (mcomp βs L K)
      = mcomp βs (dagger K) (mcomp βs (mcomp γs (dagger L) L) K) := by
  rw [dagger_comp βs L K]
  rw [comp_assoc (α := α) (β := β) (γ := γ) (δ := α) βs γs (dagger K) (dagger L)
    (mcomp βs L K)]
  rw [← comp_assoc (α := β) (β := γ) (γ := β) (δ := α) γs βs (dagger L) L K]

/-- `tpSum` in matrix form: `Σᵢ Kᵢ† Kᵢ`, with no identity matrix to collapse. -/
theorem tpSum_eq_msuml {κ α β : Type} (βs : List β) (κs : List κ) (K : κ → Mat β α) :
    tpSum βs κs K = msuml (κs.map (fun i => mcomp βs (dagger (K i)) (K i))) := by
  funext a a'
  rw [msuml_apply, map_map_apply]
  simp only [tpSum, mcomp, dagger]

/-- Sums over two index families commute (entrywise `sumL_comm`). -/
theorem msuml_comm {κ μ α β : Type} (κs : List κ) (μs : List μ) (H : κ → μ → Mat α β) :
    msuml (κs.map (fun i => msuml (μs.map (fun j => H i j))))
      = msuml (μs.map (fun j => msuml (κs.map (fun i => H i j)))) := by
  funext a b
  simp only [msuml_apply, map_map_apply]
  exact sumL_comm κs μs (fun i j => H i j a b)

/-- Pulling a channel's action out of a sandwich: `Σⱼ Lⱼ (Σᵢ Nᵢ) Lⱼ†` is the
double sum `Σⱼ Σᵢ Lⱼ Nᵢ Lⱼ†`. -/
theorem msuml_pull {κ μ β γ : Type} (βs : List β) (κs : List κ)
    (μs : List μ) (L : μ → Mat γ β) (N : κ → Mat β β) :
    msuml (μs.map (fun j => mcomp βs (mcomp βs (L j) (msuml (κs.map N))) (dagger (L j))))
      = msuml (μs.map
          (fun j => msuml (κs.map (fun i => mcomp βs (mcomp βs (L j) (N i)) (dagger (L j)))))) := by
  refine msuml_map_congr (fun j _ => ?_)
  rw [mcomp_msuml, msuml_mcomp]
  simp only [list_map_map]

/-- The action of a channel on a matrix: `ρ ↦ Σᵢ Kᵢ ρ Kᵢ†`. A channel is CP by
*being* a Kraus list, so this is where CP-ness is used rather than assumed. -/
def chanApply {κ α β : Type} (αs : List α) (κs : List κ) (K : κ → Mat β α)
    (ρ : Mat α α) : Mat β β :=
  msuml (κs.map (fun i => kSandwich αs (K i) ρ))

/-- Composition of channels, as an equality of ACTIONS: applying the composite
is applying the two channels in turn. The ops themselves are `compOps` by
definition, so this is the substantive half of `cpm_comp`. -/
theorem cpm_comp {κ μ α β γ : Type} (αs : List α) (βs : List β) (_γs : List γ)
    (κs : List κ) (μs : List μ) (K : κ → Mat β α) (L : μ → Mat γ β) (ρ : Mat α α) :
    chanApply αs (kronElems κs μs) (compOps βs K L) ρ
      = chanApply βs μs L (chanApply αs κs K ρ) := by
  simp only [chanApply, compOps, kSandwich]
  rw [show msuml ((kronElems κs μs).map (fun p =>
          mcomp αs (mcomp αs (mcomp βs (L p.2) (K p.1)) ρ)
            (dagger (mcomp βs (L p.2) (K p.1)))))
      = msuml (κs.map (fun i => msuml (μs.map (fun j =>
          mcomp αs (mcomp αs (mcomp βs (L j) (K i)) ρ) (dagger (mcomp βs (L j) (K i)))))))
      from msuml_map_kronElems κs μs
        (fun i j => mcomp αs (mcomp αs (mcomp βs (L j) (K i)) ρ)
          (dagger (mcomp βs (L j) (K i))))]
  rw [msuml_pull βs κs μs L (fun i => mcomp αs (mcomp αs (K i) ρ) (dagger (K i)))]
  rw [msuml_comm κs μs
    (fun i j => mcomp αs (mcomp αs (mcomp βs (L j) (K i)) ρ) (dagger (mcomp βs (L j) (K i))))]
  refine msuml_map_congr (fun j _ => ?_)
  refine msuml_map_congr (fun i _ => ?_)
  exact (mcomp_sandwich αs βs (K i) (L j) ρ).symm

/-- Associativity of channel composition, up to the canonical reassociation of
the Kraus index: `((i,j),k) ↦ (i,(j,k))`. Named `chan_comp_assoc` because
`comp_assoc` is already stage 1's matrix associativity (PLAN.md §6 stage 2). -/
theorem chan_comp_assoc {κ μ ν α β γ δ : Type} (βs : List β) (γs : List γ)
    (K : κ → Mat β α) (L : μ → Mat γ β) (M : ν → Mat δ γ) (i : κ) (j : μ) (k : ν) :
    compOps γs (compOps βs K L) M ((i, j), k)
      = compOps βs K (compOps γs L M) (i, (j, k)) :=
  (comp_assoc γs βs (M k) (L j) (K i)).symm

/-- The identity channel's ops. -/
def idOps (α : Type) [DecidableEq α] : Unit → Mat α α := fun _ => matId α

/-- Left unit of channel composition. -/
theorem comp_id_left {κ α β : Type} [DecidableEq α] (αs : List α) (hnd : αs.Nodup)
    (hc : ∀ a, a ∈ αs) (K : κ → Mat β α) (_βs : List β) (j : κ) :
    compOps αs (idOps α) K ((), j) = K j := by
  simp only [compOps, idOps]
  exact id_right αs hnd hc (K j)

/-- Right unit of channel composition. -/
theorem comp_id_right {κ α β : Type} [DecidableEq β] (βs : List β) (hnd : βs.Nodup)
    (hc : ∀ b, b ∈ βs) (K : κ → Mat β α) (j : κ) :
    compOps (γ := β) βs K (idOps β) (j, ()) = K j := by
  simp only [compOps, idOps]
  exact id_left βs hnd hc (K j)

/-- The identity is a channel: its single Kraus map is the identity matrix. -/
theorem id_channel {α : Type} [DecidableEq α] (αs : List α) (hnd : αs.Nodup)
    (hc : ∀ a, a ∈ αs) : IsTP αs [()] (idOps α) := by
  simp only [IsTP]
  funext a a'
  simp only [tpSum, matId, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.add_zero]
  rw [sumL_map_congr (fun b _ => ?_)]
  · rw [sumL_map_ite a (fun b => if b = a' then C.one else C.zero) αs hnd (hc a)]
  · show C.mul (C.conj (if b = a then C.one else C.zero))
        (if b = a' then C.one else C.zero)
      = if b = a then (if b = a' then C.one else C.zero) else C.zero
    rw [conj_delta b a]
    exact mul_delta b a (if b = a' then C.one else C.zero)

/-- A left-constant factor pulls out of a matrix sum. -/
theorem msuml_mcomp_const_left {μ α β γ : Type} (αs : List α) (μs : List μ)
    (A : Mat β α) (Y : μ → Mat α γ) :
    msuml (μs.map (fun j => mcomp αs A (Y j))) = mcomp αs A (msuml (μs.map Y)) := by
  rw [mcomp_msuml, list_map_map]

/-- A right-constant factor pulls out of a matrix sum. -/
theorem msuml_mcomp_const_right {μ α β γ : Type} (βs : List β) (μs : List μ)
    (Y : μ → Mat α β) (B : Mat β γ) :
    msuml (μs.map (fun j => mcomp βs (Y j) B)) = mcomp βs (msuml (μs.map Y)) B := by
  rw [msuml_mcomp, list_map_map]

/-- One Kraus product's TP term, summed over the inner index:
`Σⱼ (Lⱼ Kᵢ)†(Lⱼ Kᵢ) = Kᵢ† (Σⱼ Lⱼ†Lⱼ) Kᵢ` — the reindexing `tp_comp` needs. -/
theorem msuml_dagger_assoc {μ α β γ : Type} (αs : List α) (βs : List β) (γs : List γ)
    (μs : List μ) (K : Mat β α) (L : μ → Mat γ β) :
    msuml (μs.map (fun j => mcomp γs (dagger (mcomp βs (L j) K)) (mcomp βs (L j) K)))
      = mcomp βs (dagger K)
          (mcomp βs (msuml (μs.map (fun j => mcomp γs (dagger (L j)) (L j)))) K) := by
  rw [msuml_map_congr (fun j _ => dagger_sandwich_assoc αs βs γs K (L j))]
  rw [msuml_mcomp_const_left βs μs (dagger K)
    (fun j => mcomp βs (mcomp γs (dagger (L j)) (L j)) K)]
  rw [msuml_mcomp_const_right βs μs (fun j => mcomp γs (dagger (L j)) (L j)) K]

/-- `tp_comp`'s reindexing, stated with its types spelled out so the elaborator
never has to guess them: pull `Σⱼ` out of the product index. -/
theorem msuml_map_dagger_assoc {κ μ α β γ : Type} (αs : List α) (βs : List β)
    (γs : List γ) (κs : List κ) (μs : List μ) (K : κ → Mat β α) (L : μ → Mat γ β) :
    msuml (κs.map (fun i => msuml (μs.map
        (fun j => mcomp γs (dagger (mcomp βs (L j) (K i))) (mcomp βs (L j) (K i))))))
      = msuml (κs.map (fun i => mcomp βs (dagger (K i))
          (mcomp βs (msuml (μs.map (fun j => mcomp γs (dagger (L j)) (L j)))) (K i)))) :=
  msuml_map_congr (fun i _ => msuml_dagger_assoc αs βs γs μs (K i) L)

/-- Absorbing the identity matrix inside a Kraus sandwich. -/
theorem msuml_map_id_left {κ α β : Type} [DecidableEq β] (βs : List β) (κs : List κ)
    (hnd : βs.Nodup) (hc : ∀ b, b ∈ βs) (K : κ → Mat β α) :
    msuml (κs.map (fun i => mcomp βs (dagger (K i)) (mcomp βs (matId β) (K i))))
      = msuml (κs.map (fun i => mcomp βs (dagger (K i)) (K i))) :=
  msuml_map_congr (fun i _ => by rw [id_left βs hnd hc (K i)])

/-- Trace preservation is closed under composition — the theorem that makes the
Kraus representation a category of channels rather than a set of lists. -/
theorem tp_comp {κ μ α β γ : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
    (K : κ → Mat β α) (L : μ → Mat γ β)
    (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs)
    (hK : IsTP βs κs K) (hL : IsTP γs μs L) :
    IsTP γs (kronElems κs μs) (compOps βs K L) := by
  simp only [IsTP] at hK hL ⊢
  rw [tpSum_eq_msuml]
  rw [show msuml ((kronElems κs μs).map (fun p =>
          mcomp γs (dagger (compOps βs K L p)) (compOps βs K L p)))
      = msuml (κs.map (fun i => msuml (μs.map (fun j =>
          mcomp γs (dagger (compOps βs K L (i, j))) (compOps βs K L (i, j))))))
      from msuml_map_kronElems κs μs
        (fun i j => mcomp γs (dagger (compOps βs K L (i, j))) (compOps βs K L (i, j)))]
  simp only [compOps]
  rw [msuml_map_dagger_assoc αs βs γs κs μs K L]
  rw [show msuml (μs.map (fun j => mcomp γs (dagger (L j)) (L j))) = tpSum γs μs L from
    (tpSum_eq_msuml γs μs L).symm]
  rw [hL]
  rw [msuml_map_id_left βs κs hndβ hcβ K]
  rw [← tpSum_eq_msuml βs κs K]
  exact hK
