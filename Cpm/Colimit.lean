/-
  Cpm/Colimit.lean — COLIMITS in `[ωᵒᵖ, CPM]`: the ω-chain universal property
  (U1) and finite coproducts in CPM (U2).

  THE TWO HALVES, and what each one honestly claims:

  1. **U1 — the ω-chain universal property.** `Cpm/Fixpoint.lean` built the
     colimit of a chain as an explicit presheaf and proved that functoriality
     plus the one-tick data FORCE its restriction family (`colim_unique`). What
     was missing is the FACTORING direction: every cocone over the chain
     factors through the colimit as a natural transformation. That is what this
     file adds: `Cocone` (legs `φₙ : A → Q.obj n`, each a channel, with the
     one-step square `φₙ ∘ step = Q.res n (n+1) ∘ φₙ₊₁` — the chain map INSIDE
     the leg), `coconeNT` (the presented transformation), `cocone_gap` (the
     square at every gap, by induction), `cocone_factors` (the mediating arrow
     IS natural), `cocone_unique` (two mediating arrows agreeing with the legs
     are equal), and the headline `omega_chain_colimit_up`.

     THE CAVEAT, stated rather than smoothed: the chain space is CONSTANT
     (`chainP C`'s level `n` is `C.A` for every `n`), and the colimit's own legs
     are the identity presentation. That is why uniqueness is leg-forced and
     nearly immediate: `u ∘ ιₙ = φₙ` with `ιₙ = id` says `u`'s level-`n`
     action IS the leg's. This is the universal property of the colimit of a
     chain of a FIXED space — the form the guarded fixpoint needs — and NOT a
     general colimit universal property. Growing-space chains are deferred (see
     the named-not-built list at the end of this header).

  2. **U2 — finite coproducts in CPM.** The direct sum of two channels: the
     block Kraus list over the `Sum` index (`blkL`/`blkR`/`blockOps`), proved
     trace-preserving in general (`blockOps_tp`) and run concretely on
     `Bool ⊕ Bool` (`block_dephase_tp`). The injections `injL`/`injR` are
     channels, and the two-channel coproduct universal property holds: the
     mediating block map `[f g]` (`copairOps`, over the DISJOINT UNION index
     `κ ⊕ μ` — over the product index its cross terms `fᵢ†gⱼ` would make the TP
     sum fail) is a channel (`copair_tp`) and it composes back to the given pair
     (`copair_comp_injL`, `copair_comp_injR`). The NEGATIVE half is stated
     beside the positive one: `proj_not_tp` — the projection
     `π₁ : Bool ⊕ Bool → Bool` is NOT a channel, so CPM has finite coproducts
     and NOT products. The mechanism is the same `1 + 1 ≠ 1`-free one as
     `Cpm/CPM.lean`'s `prepare_not_tp`: the TP sum loses the second block
     entirely, and `0 ≠ 1`.

  NAMED-NOT-BUILT (so a later slot cannot read more into this file than it
  says): growing-space (`GradedPresheaf`) chains — deferred as its own unit,
  they are where a stream of growing dimension would live; products in CPM
  (refuted, not built); coequalizers; arbitrary-diagram colimits; the
  Grothendieck construction / ind-completion. `kron` (`Cpm/Mat.lean:151`) is the
  TENSOR, not the direct sum: the coproduct needs the `Sum` index, which is what
  is used here.

  The falsifier is `notes/probes/falsify-colimit.lean` (written first): a
  nonzero off-diagonal block is not TP, the diagonal-only cocone square does not
  force naturality, and the uniqueness arm is exercised against a DIFFERENT
  natural transformation, never against itself.
-/
import Cpm.Fixpoint

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. U1 — the general ω-chain universal property

A cocone over the chain `C` into a presheaf `Q` is a level-indexed family of
CHANNELS `φₙ : C.A → Q.obj n` commuting with the chain's one-step map: the
chain's tick enters the leg first, and the target's restriction comes out after
the next leg. The square is stated as an equality of ACTIONS (`ChanEq`'s
discipline, `Cpm/Presheaf.lean:47`), because a Kraus list is not a canonical
presentation of its map. -/

/-- **A cocone over the ω-chain** `C` with vertex `Q`: legs `φₙ : A → Q.obj n`,
each a channel, with the ONE-STEP square at every level. The chain map sits
INSIDE the leg (`φₙ ∘ step = Q.res n (n+1) ∘ φₙ₊₁`); the other orientation does
not even typecheck against `cocone_gap`'s goal (MEASURED in /tmp, and the
falsifier's positive control re-checks the orientation that is true). -/
structure Cocone (C : Chain) (Q : Presheaf) where
  /-- The Kraus index of the legs. -/
  κφ : Type
  /-- The Kraus list of the legs. -/
  φs : List κφ
  /-- The leg `C.A → Q.obj n`, as Kraus ops. -/
  ops : (n : Nat) → κφ → Mat (Q.obj n) C.A
  /-- Every leg is a channel: the cocone is CPM-valued. -/
  tp : ∀ n, @IsTP κφ C.A (Q.obj n) (Q.basis n) φs (ops n) C.decEq
  /-- The one-step square: `φₙ ∘ step = Q.res n (n+1) ∘ φₙ₊₁`. -/
  step_ok : ∀ (n : Nat) (ρ : Mat C.A C.A),
    chanApply C.basis φs (ops n) (chanApply C.basis C.κs C.step ρ)
      = chanApply (Q.basis (n + 1)) Q.κs (Q.res n (n + 1))
          (chanApply C.basis φs (ops (n + 1)) ρ)

/-- The natural transformation a cocone presents: the same legs, read as a
`NatTrans (chainP C) Q`. -/
def coconeNT (C : Chain) (Q : Presheaf) (co : Cocone C Q) : NatTrans (chainP C) Q where
  κ := co.κφ
  κs := co.φs
  ops n := co.ops n
  tp n := co.tp n

/-- **The factoring TRIANGLE**: the mediating arrow's level-`n` action IS the
leg's. It is definitional because the colimit's own leg at level `n` is the
identity presentation (`colimCocone`), so `u ∘ ιₙ = u` — which is exactly the
hypothesis `cocone_unique` takes. Stated anyway, so "every cocone factors" is
existence (`coconeNT`), naturality (`cocone_factors`) and this triangle, not
just the first two. -/
theorem cocone_triangle (C : Chain) (Q : Presheaf) (co : Cocone C Q) (n : Nat) :
    ChanEq C.basis (coconeNT C Q co).κs ((coconeNT C Q co).ops n) co.φs (co.ops n) :=
  fun _ => rfl

/-- **The square at every gap**, by induction on `k`: the one-step square plus
the target's functoriality plus the chain's own functoriality give
`φₙ ∘ ρ_{n≤n+k} = ρ_{n≤n+k} ∘ φ_{n+k}`. This is the induction `colim_unique_gap`
(`Cpm/Fixpoint.lean:224`) runs in the other direction: there the FAMILY was
forced, here an ARBITRARY cocone is propagated. -/
theorem cocone_gap (C : Chain) (Q : Presheaf) (co : Cocone C Q) (hQ : IsPresheaf Q)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    ∀ (n k : Nat) (ρ : Mat C.A C.A),
      chanApply C.basis co.φs (co.ops n) (chanApply C.basis C.κs (chainRes C n (n + k)) ρ)
        = chanApply (Q.basis (n + k)) Q.κs (Q.res n (n + k))
            (chanApply C.basis co.φs (co.ops (n + k)) ρ) := by
  intro n k
  induction k with
  | zero =>
    intro ρ
    show chanApply C.basis co.φs (co.ops n) (chanApply C.basis C.κs (chainRes C n n) ρ)
      = chanApply (Q.basis n) Q.κs (Q.res n n) (chanApply C.basis co.φs (co.ops n) ρ)
    rw [chainRes_self C n, C.idStep_apply]
    exact (hQ.1 n _).symm
  | succ k ih =>
    intro ρ
    rw [show n + (k + 1) = (n + k) + 1 from rfl]
    rw [chainRes_comp C hidem n (n + k) ((n + k) + 1)
      (Nat.le_add_right n k) (Nat.le_succ (n + k)) ρ]
    rw [chainRes_off C (by omega : ¬ (n + k) = (n + k) + 1)]
    rw [ih (chanApply C.basis C.κs C.step ρ)]
    rw [co.step_ok (n + k) ρ]
    rw [← hQ.2 n (n + k) ((n + k) + 1) (Nat.le_add_right n k) (Nat.le_succ (n + k))]

/-- **The FACTORING direction**: every cocone over the chain is a natural
transformation out of the colimit — the mediating arrow exists. This is the half
`colim_unique` (`Cpm/Fixpoint.lean:259`) did not state: there the colimit's own
family was forced from one-tick data, here an arbitrary cocone is factored. -/
theorem cocone_factors (C : Chain) (Q : Presheaf) (co : Cocone C Q)
    (hQ : IsPresheaf Q)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    IsNatural (chainP C) Q (coconeNT C Q co) := by
  intro n m hle ρ
  obtain ⟨k, hk⟩ := Nat.le.dest hle
  rw [← hk]
  exact cocone_gap C Q co hQ hidem n k ρ

/-- **The UNIQUENESS direction**, stated between two DIFFERENT natural
transformations: if `Ξ` and `Ξ'` both agree with the cocone's legs at every
level (the factoring condition `u ∘ ιₙ = φₙ`, with the colimit's legs `ιₙ` the
identity presentation), then they agree with EACH OTHER on every matrix.

Why two arrows and not "`Ξ` equals the legs": comparing an arrow with itself is
green for any hypothesis (the w293 F6 lesson). The content is that the mediating
arrow is FORCED — its level-`n` action is pinned by the leg at level `n`, for
every `n`, which is exactly what the falsifier's
`probe_uniqueness_needs_every_level` shows cannot be weakened to one level. -/
theorem cocone_unique (C : Chain) (Q : Presheaf) (co : Cocone C Q)
    (Ξ Ξ' : NatTrans (chainP C) Q)
    (hΞ : ∀ (n : Nat) (ρ : Mat C.A C.A),
      chanApply C.basis Ξ.κs (Ξ.ops n) ρ = chanApply C.basis co.φs (co.ops n) ρ)
    (hΞ' : ∀ (n : Nat) (ρ : Mat C.A C.A),
      chanApply C.basis Ξ'.κs (Ξ'.ops n) ρ = chanApply C.basis co.φs (co.ops n) ρ) :
    ∀ (n : Nat), ChanEq C.basis Ξ.κs (Ξ.ops n) Ξ'.κs (Ξ'.ops n) := by
  intro n ρ
  rw [hΞ n ρ, hΞ' n ρ]

/-- **The colimit's OWN cocone**: the identity presentation at every level. Its
one-step square holds because the chain's off-diagonal restriction IS the tick
and the identity presentation changes nothing. This is the cocone the universal
property factors every other one through. -/
def colimCocone (C : Chain) : Cocone C (chainP C) where
  κφ := C.κ
  φs := C.κs
  ops _ := C.idStep
  tp _ := C.idStep_tp
  step_ok := by
    intro n ρ
    show chanApply C.basis C.κs C.idStep (chanApply C.basis C.κs C.step ρ)
      = chanApply C.basis C.κs (chainRes C n (n + 1))
          (chanApply C.basis C.κs C.idStep ρ)
    rw [C.idStep_apply, chainRes_off C (by omega), C.idStep_apply]

/-- **`omega_chain_colimit_up`** — the ω-chain colimit's universal property, as
one compiled statement:

(a) the colimit EXISTS as a presheaf (`IsPresheaf (chainP C)` — `Fixpoint.lean`'s
    `omega_chain_colimit`'s first conjunct);
(b) every cocone over the chain into a presheaf FACTORS through it
    (`cocone_factors`);
(c) the mediating arrow is UNIQUE, compared between two different arrows
    (`cocone_unique`).

The caveat is the header's: the chain space is constant, so (c) is leg-forced.
This is not a general colimit universal property, and the file does not claim
one. -/
theorem omega_chain_colimit_up (C : Chain)
    (hidem : ∀ ρ : Mat C.A C.A,
      chanApply C.basis C.κs C.step (chanApply C.basis C.κs C.step ρ)
        = chanApply C.basis C.κs C.step ρ) :
    IsPresheaf (chainP C)
      ∧ (∀ (Q : Presheaf) (co : Cocone C Q), IsPresheaf Q →
          IsNatural (chainP C) Q (coconeNT C Q co))
      ∧ (∀ (Q : Presheaf) (co : Cocone C Q) (Ξ Ξ' : NatTrans (chainP C) Q),
          (∀ (n : Nat) (ρ : Mat C.A C.A),
            chanApply C.basis Ξ.κs (Ξ.ops n) ρ = chanApply C.basis co.φs (co.ops n) ρ) →
          (∀ (n : Nat) (ρ : Mat C.A C.A),
            chanApply C.basis Ξ'.κs (Ξ'.ops n) ρ = chanApply C.basis co.φs (co.ops n) ρ) →
          ∀ (n : Nat), ChanEq C.basis Ξ.κs (Ξ.ops n) Ξ'.κs (Ξ'.ops n)) :=
  ⟨chainP_isPresheaf C hidem,
   fun Q co hQ => cocone_factors C Q co hQ hidem,
   fun Q co Ξ Ξ' hΞ hΞ' => cocone_unique C Q co Ξ Ξ' hΞ hΞ'⟩

/-- The colimit's own cocone factors through itself: the identity presentation
is a natural transformation out of the colimit. The positive control for the
factoring direction, at the concrete dephasing chain. -/
theorem dephase_colim_cocone_natural :
    IsNatural (chainP dephaseChain) (chainP dephaseChain)
      (coconeNT dephaseChain (chainP dephaseChain) (colimCocone dephaseChain)) :=
  cocone_factors dephaseChain (chainP dephaseChain) (colimCocone dephaseChain)
    (dephase_colim) dephase_idem

/-! ## 2. U2 — finite coproducts in CPM: the block direct sum

The coproduct of two spaces is their direct sum `α ⊕ β`, and the coproduct of
two CHANNELS is the block Kraus list: `K` on the `inl` block, `L` on the `inr`
block, and ZERO off the diagonal. The zero off-diagonal blocks are what makes
the TP sum split into the two given ones; the falsifier refuses a nonzero
off-diagonal block (`probe_off_diagonal_not_tp`). -/

/-- The enumeration of a direct sum: the `inl` block, then the `inr` block. -/
def sumAs {α β : Type} (αs : List α) (βs : List β) : List (α ⊕ β) :=
  αs.map Sum.inl ++ βs.map Sum.inr

/-- `sumAs` is duplicate-free when its parts are. -/
theorem sumAs_nodup {α β : Type} {αs : List α} {βs : List β}
    (hα : αs.Nodup) (hβ : βs.Nodup) : (sumAs αs βs).Nodup := by
  simp only [sumAs]
  rw [List.nodup_append]
  exact ⟨List.Pairwise.map Sum.inl (fun a b h hh => h (Sum.inl.inj hh)) hα,
    List.Pairwise.map Sum.inr (fun a b h hh => h (Sum.inr.inj hh)) hβ,
    by intro x _ y _ h; cases x <;> cases y <;> simp_all⟩

/-- `sumAs` is complete when its parts are. -/
theorem sumAs_complete {α β : Type} {αs : List α} {βs : List β}
    (hα : ∀ a, a ∈ αs) (hβ : ∀ b, b ∈ βs) : ∀ p, p ∈ sumAs αs βs := by
  intro p
  cases p with
  | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (hα a))
  | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (hβ b))

/-- A sum over a direct-sum enumeration is the sum of the two block sums. -/
theorem sumL_map_sumAs {α β : Type} (αs : List α) (βs : List β) (f : α ⊕ β → C) :
    sumL ((sumAs αs βs).map f)
      = C.add (sumL (αs.map (fun a => f (Sum.inl a))))
          (sumL (βs.map (fun b => f (Sum.inr b)))) := by
  rw [sumAs, List.map_append, sumL_append, list_map_map, list_map_map]

/-- The left block of a direct sum: `K` on the `inl` block, zero elsewhere. -/
def blkL {κ α β : Type} (K : κ → Mat α α) (i : κ) : Mat (α ⊕ β) (α ⊕ β) :=
  fun p q => match p, q with
    | Sum.inl a, Sum.inl a' => K i a a'
    | _, _ => C.zero

/-- The right block of a direct sum. -/
def blkR {μ α β : Type} (L : μ → Mat β β) (j : μ) : Mat (α ⊕ β) (α ⊕ β) :=
  fun p q => match p, q with
    | Sum.inr b, Sum.inr b' => L j b b'
    | _, _ => C.zero

/-- The direct sum of two Kraus lists: `K` on the left block, `L` on the right,
over the disjoint-union index `κ ⊕ μ`. -/
def blockOps {κ μ α β : Type} (K : κ → Mat α α) (L : μ → Mat β β) :
    (κ ⊕ μ) → Mat (α ⊕ β) (α ⊕ β) :=
  fun s => match s with
    | Sum.inl i => blkL K i
    | Sum.inr j => blkR L j

/-- `matId` on the `inl` block is `matId` on the part: the identity of a direct
sum restricts to the identities of its summands. -/
theorem matId_inl {α β : Type} [DecidableEq α] [DecidableEq β] (a a' : α) :
    matId (α ⊕ β) (Sum.inl a) (Sum.inl a') = matId α a a' := by
  simp only [matId]
  by_cases h : a = a'
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (Sum.inl.inj hh))]

/-- ... and the same on the `inr` block. -/
theorem matId_inr {α β : Type} [DecidableEq α] [DecidableEq β] (b b' : β) :
    matId (α ⊕ β) (Sum.inr b) (Sum.inr b') = matId β b b' := by
  simp only [matId]
  by_cases h : b = b'
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (Sum.inr.inj hh))]

/-- The identity's entry on a MIXED pair of a direct sum is zero — the
no-confusion step the coproduct's off-diagonal needs. -/
theorem matId_mixed_l {α β : Type} [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    matId (α ⊕ β) (Sum.inl a) (Sum.inr b) = C.zero := by
  simp only [matId]
  rw [ite_eq_right (fun h => by cases h)]

/-- ... and on the other mixed pair. -/
theorem matId_mixed_r {α β : Type} [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    matId (α ⊕ β) (Sum.inr b) (Sum.inl a) = C.zero := by
  simp only [matId]
  rw [ite_eq_right (fun h => by cases h)]

/-- One term of a TP sum vanishes when the op's entry at the FIRST source index
is zero: the zero column of a block op. -/
theorem tpSum_zero_left {γ σ : Type} (γs : List γ) (W : Mat γ σ) (p q : σ)
    (h : ∀ c, W c p = C.zero) :
    sumL (γs.map (fun c => C.mul (C.conj (W c p)) (W c q))) = C.zero :=
  sumL_map_eq_zero γs _ (fun c _ => by rw [h c, C.conj_zero, C.zero_mul])

/-- ... and the same at the SECOND source index. -/
theorem tpSum_zero_right {γ σ : Type} (γs : List γ) (W : Mat γ σ) (p q : σ)
    (h : ∀ c, W c q = C.zero) :
    sumL (γs.map (fun c => C.mul (C.conj (W c p)) (W c q))) = C.zero :=
  sumL_map_eq_zero γs _ (fun c _ => by rw [h c, C.mul_zero])

/-- A WHOLE half of a family's TP sum vanishes when every op's entry at the
first source index is zero. -/
theorem half_zero_left {ν γ σ : Type} (νs : List ν) (γs : List γ) (W : ν → Mat γ σ)
    (p q : σ) (h : ∀ k c, W k c p = C.zero) :
    sumL (νs.map (fun k => sumL (γs.map (fun c => C.mul (C.conj (W k c p)) (W k c q)))))
      = C.zero :=
  sumL_map_eq_zero νs _ (fun k _ => tpSum_zero_left γs (W k) p q (fun c => h k c))

/-- ... and at the second source index. -/
theorem half_zero_right {ν γ σ : Type} (νs : List ν) (γs : List γ) (W : ν → Mat γ σ)
    (p q : σ) (h : ∀ k c, W k c q = C.zero) :
    sumL (νs.map (fun k => sumL (γs.map (fun c => C.mul (C.conj (W k c p)) (W k c q)))))
      = C.zero :=
  sumL_map_eq_zero νs _ (fun k _ => tpSum_zero_right γs (W k) p q (fun c => h k c))

/-- The `inl` half of a block op's TP sum at `inl` source entries: exactly `K`'s
own TP sum term. -/
theorem blockOps_tp_inl {κ μ α β : Type} (αs : List α) (βs : List β)
    (K : κ → Mat α α) (L : μ → Mat β β) (i : κ) (a a' : α) :
    sumL ((sumAs αs βs).map
        (fun c => C.mul (C.conj (blockOps K L (Sum.inl i) c (Sum.inl a)))
          (blockOps K L (Sum.inl i) c (Sum.inl a'))))
      = sumL (αs.map (fun x => C.mul (C.conj (K i x a)) (K i x a'))) := by
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero βs _ (fun b _ => by
    simp only [blockOps, blkL, C.conj_zero, C.zero_mul]), C.add_zero]
  exact sumL_map_congr (fun x _ => by simp only [blockOps, blkL])

/-- The `inr` half of a block op's TP sum at `inr` source entries: exactly `L`'s
own TP sum term. -/
theorem blockOps_tp_inr {κ μ α β : Type} (αs : List α) (βs : List β)
    (K : κ → Mat α α) (L : μ → Mat β β) (j : μ) (b b' : β) :
    sumL ((sumAs αs βs).map
        (fun c => C.mul (C.conj (blockOps K L (Sum.inr j) c (Sum.inr b)))
          (blockOps K L (Sum.inr j) c (Sum.inr b'))))
      = sumL (βs.map (fun y => C.mul (C.conj (L j y b)) (L j y b'))) := by
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero αs _ (fun x _ => by
    simp only [blockOps, blkR, C.conj_zero, C.zero_mul]), C.zero_add]
  exact sumL_map_congr (fun y _ => by simp only [blockOps, blkR])

/-- **`blockOps_tp`** — the direct sum of two channels IS a channel: CPM has
finite coproducts. The TP sum splits along the `Sum` index (the off-diagonal
blocks are zero — the falsifier's `probe_off_diagonal_not_tp` refuses a nonzero
one), and each half is the corresponding given TP sum. -/
theorem blockOps_tp {κ μ α β : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (κs : List κ) (μs : List μ)
    (K : κ → Mat α α) (L : μ → Mat β β)
    (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs)
    (hK : IsTP αs κs K) (hL : IsTP βs μs L) :
    IsTP (sumAs αs βs) (κs.map Sum.inl ++ μs.map Sum.inr) (blockOps K L) := by
  simp only [IsTP] at hK hL ⊢
  funext p q
  simp only [tpSum, List.map_append, sumL_append, list_map_map]
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      rw [show sumL (κs.map (fun i => sumL ((sumAs αs βs).map
              (fun c => C.mul (C.conj (blockOps K L (Sum.inl i) c (Sum.inl a)))
                (blockOps K L (Sum.inl i) c (Sum.inl a'))))))
            = sumL (κs.map (fun i => sumL (αs.map
                (fun x => C.mul (C.conj (K i x a)) (K i x a'))))) from
          sumL_map_congr (fun i _ => blockOps_tp_inl αs βs K L i a a')]
      rw [half_zero_left μs (sumAs αs βs) (fun j => blockOps K L (Sum.inr j)) (Sum.inl a) (Sum.inl a')
          (fun k c => by cases c <;> simp only [blockOps, blkR]),
        C.add_zero, matId_inl]
      exact congrFun (congrFun hK a) a'
    | inr b =>
      rw [half_zero_right κs (sumAs αs βs) (fun i => blockOps K L (Sum.inl i)) (Sum.inl a) (Sum.inr b)
          (fun k c => by cases c <;> simp only [blockOps, blkL]),
        half_zero_left μs (sumAs αs βs) (fun j => blockOps K L (Sum.inr j)) (Sum.inl a) (Sum.inr b)
          (fun k c => by cases c <;> simp only [blockOps, blkR]),
        C.zero_add, matId_mixed_l]
  | inr b =>
    cases q with
    | inl a =>
      rw [half_zero_left κs (sumAs αs βs) (fun i => blockOps K L (Sum.inl i)) (Sum.inr b) (Sum.inl a)
          (fun k c => by cases c <;> simp only [blockOps, blkL]),
        half_zero_right μs (sumAs αs βs) (fun j => blockOps K L (Sum.inr j)) (Sum.inr b) (Sum.inl a)
          (fun k c => by cases c <;> simp only [blockOps, blkR]),
        C.zero_add, matId_mixed_r]
    | inr b' =>
      rw [show sumL (μs.map (fun j => sumL ((sumAs αs βs).map
              (fun c => C.mul (C.conj (blockOps K L (Sum.inr j) c (Sum.inr b)))
                (blockOps K L (Sum.inr j) c (Sum.inr b'))))))
            = sumL (μs.map (fun j => sumL (βs.map
                (fun y => C.mul (C.conj (L j y b)) (L j y b'))))) from
          sumL_map_congr (fun j _ => blockOps_tp_inr αs βs K L j b b')]
      rw [half_zero_left κs (sumAs αs βs) (fun i => blockOps K L (Sum.inl i)) (Sum.inr b) (Sum.inr b')
          (fun k c => by cases c <;> simp only [blockOps, blkL]),
        C.zero_add, matId_inr]
      exact congrFun (congrFun hL b) b'

/-! ## 3. U2 — the injections and the two-channel coproduct universal property -/

/-- The left injection `ι₁ : A → A ⊕ B` as a channel: the Kraus op
`|inl a⟩⟨a|`. -/
def injLOps (α β : Type) [DecidableEq α] : Unit → Mat (α ⊕ β) α :=
  fun _ p a => match p with
    | Sum.inl a' => if a' = a then C.one else C.zero
    | Sum.inr _ => C.zero

/-- The right injection `ι₂ : B → A ⊕ B`. -/
def injROps (α β : Type) [DecidableEq β] : Unit → Mat (α ⊕ β) β :=
  fun _ p b => match p with
    | Sum.inr b' => if b' = b then C.one else C.zero
    | Sum.inl _ => C.zero

/-- The left injection's TP sum at `inl` entries is the identity's. -/
theorem injL_tp_sum_inl {α β : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) (a a' : α) :
    sumL (αs.map (fun x => C.mul (C.conj (injLOps α β () (Sum.inl x) a))
        (injLOps α β () (Sum.inl x) a'))) = matId α a a' := by
  rw [show sumL (αs.map (fun x => C.mul (C.conj (injLOps α β () (Sum.inl x) a))
        (injLOps α β () (Sum.inl x) a')))
      = sumL (αs.map (fun x => if x = a then (if x = a' then C.one else C.zero)
          else C.zero)) from
    sumL_map_congr (fun x _ => by
      simp only [injLOps, conj_delta]
      rw [matId_mul_apply x a (if x = a' then C.one else C.zero)]
      by_cases h : x = a
      · rw [ite_eq_left (by rw [h]), ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h])]
  rw [sumL_map_ite a (fun x => if x = a' then C.one else C.zero) αs hndα (hcα a)]
  simp only [matId]

/-- **The left injection is a channel.** -/
theorem injL_tp {α β : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) :
    IsTP (sumAs αs βs) [()] (injLOps α β) := by
  simp only [IsTP]
  funext a a'
  simp only [tpSum, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.add_zero]
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero βs _
      (fun b _ => by simp only [injLOps, C.conj_zero, C.zero_mul]), C.add_zero]
  exact injL_tp_sum_inl αs hndα hcα a a'

/-- The right injection's TP sum at `inr` entries is the identity's. -/
theorem injR_tp_sum_inr {α β : Type} [DecidableEq α] [DecidableEq β]
    (βs : List β) (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs) (b b' : β) :
    sumL (βs.map (fun y => C.mul (C.conj (injROps α β () (Sum.inr y) b))
        (injROps α β () (Sum.inr y) b'))) = matId β b b' := by
  rw [show sumL (βs.map (fun y => C.mul (C.conj (injROps α β () (Sum.inr y) b))
        (injROps α β () (Sum.inr y) b')))
      = sumL (βs.map (fun y => if y = b then (if y = b' then C.one else C.zero)
          else C.zero)) from
    sumL_map_congr (fun y _ => by
      simp only [injROps, conj_delta]
      rw [matId_mul_apply y b (if y = b' then C.one else C.zero)]
      by_cases h : y = b
      · rw [ite_eq_left (by rw [h]), ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h])]
  rw [sumL_map_ite b (fun y => if y = b' then C.one else C.zero) βs hndβ (hcβ b)]
  simp only [matId]

/-- **The right injection is a channel.** -/
theorem injR_tp {α β : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs) :
    IsTP (sumAs αs βs) [()] (injROps α β) := by
  simp only [IsTP]
  funext b b'
  simp only [tpSum, List.map_cons, List.map_nil, sumL_cons, sumL_nil, C.add_zero]
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero αs _
      (fun a _ => by simp only [injROps, C.conj_zero, C.zero_mul]), C.zero_add]
  exact injR_tp_sum_inr βs hndβ hcβ b b'

/-- **The copair** `[f g] : A ⊕ B → C` of two channels. Its Kraus index is the
DISJOINT UNION `κ ⊕ μ`, not the product: over the product index the cross terms
`fᵢ†gⱼ` enter the TP sum and it fails. -/
def copairOps {κ μ α β γ : Type} (K : κ → Mat γ α) (L : μ → Mat γ β) :
    (κ ⊕ μ) → Mat γ (α ⊕ β) :=
  fun s c p => match s, p with
    | Sum.inl i, Sum.inl a => K i c a
    | Sum.inr j, Sum.inr b => L j c b
    | _, _ => C.zero

/-- The `inl` half of the copair's TP sum at `inl` entries is `K`'s own term. -/
theorem copair_tp_inl {κ μ α β γ : Type} (γs : List γ)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (i : κ) (a a' : α) :
    sumL (γs.map (fun c => C.mul (C.conj (copairOps K L (Sum.inl i) c (Sum.inl a)))
        (copairOps K L (Sum.inl i) c (Sum.inl a'))))
      = sumL (γs.map (fun c => C.mul (C.conj (K i c a)) (K i c a'))) :=
  sumL_map_congr (fun c _ => by simp only [copairOps])

/-- The `inr` half of the copair's TP sum at `inr` entries is `L`'s own term. -/
theorem copair_tp_inr {κ μ α β γ : Type} (γs : List γ)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (j : μ) (b b' : β) :
    sumL (γs.map (fun c => C.mul (C.conj (copairOps K L (Sum.inr j) c (Sum.inr b)))
        (copairOps K L (Sum.inr j) c (Sum.inr b'))))
      = sumL (γs.map (fun c => C.mul (C.conj (L j c b)) (L j c b'))) :=
  sumL_map_congr (fun c _ => by simp only [copairOps])

/-- **`copair_tp`** — the mediating block map of two channels is a CHANNEL. This
is the positive half of "CPM has finite coproducts": `[f g]` exists as a
channel, so the coproduct's universal property is inhabited. -/
theorem copair_tp {κ μ α β γ : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
    (K : κ → Mat γ α) (L : μ → Mat γ β)
    (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs)
    (hK : IsTP γs κs K) (hL : IsTP γs μs L) :
    IsTP γs (κs.map Sum.inl ++ μs.map Sum.inr) (copairOps K L) := by
  simp only [IsTP] at hK hL ⊢
  funext p q
  simp only [tpSum, List.map_append, sumL_append, list_map_map]
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      rw [show sumL (κs.map (fun i => sumL (γs.map
              (fun c => C.mul (C.conj (copairOps K L (Sum.inl i) c (Sum.inl a)))
                (copairOps K L (Sum.inl i) c (Sum.inl a'))))))
            = sumL (κs.map (fun i => sumL (γs.map
                (fun c => C.mul (C.conj (K i c a)) (K i c a'))))) from
          sumL_map_congr (fun i _ => copair_tp_inl γs K L i a a')]
      rw [half_zero_left μs γs (fun j => copairOps K L (Sum.inr j))
          (Sum.inl a) (Sum.inl a') (fun k c => by simp only [copairOps]),
        C.add_zero, matId_inl]
      exact congrFun (congrFun hK a) a'
    | inr b =>
      rw [half_zero_right κs γs (fun i => copairOps K L (Sum.inl i))
          (Sum.inl a) (Sum.inr b) (fun k c => by simp only [copairOps]),
        half_zero_left μs γs (fun j => copairOps K L (Sum.inr j))
          (Sum.inl a) (Sum.inr b) (fun k c => by simp only [copairOps]),
        C.zero_add, matId_mixed_l]
  | inr b =>
    cases q with
    | inl a =>
      rw [half_zero_left κs γs (fun i => copairOps K L (Sum.inl i))
          (Sum.inr b) (Sum.inl a) (fun k c => by simp only [copairOps]),
        half_zero_right μs γs (fun j => copairOps K L (Sum.inr j))
          (Sum.inr b) (Sum.inl a) (fun k c => by simp only [copairOps]),
        C.zero_add, matId_mixed_r]
    | inr b' =>
      rw [show sumL (μs.map (fun j => sumL (γs.map
              (fun c => C.mul (C.conj (copairOps K L (Sum.inr j) c (Sum.inr b)))
                (copairOps K L (Sum.inr j) c (Sum.inr b'))))))
            = sumL (μs.map (fun j => sumL (γs.map
                (fun c => C.mul (C.conj (L j c b)) (L j c b'))))) from
          sumL_map_congr (fun j _ => copair_tp_inr γs K L j b b')]
      rw [half_zero_left κs γs (fun i => copairOps K L (Sum.inl i))
          (Sum.inr b) (Sum.inr b') (fun k c => by simp only [copairOps]),
        C.zero_add, matId_inr]
      exact congrFun (congrFun hL b) b'

/-! ## 4. The coproduct's universal property: `[f g] ∘ ι₁ = f` and `[f g] ∘ ι₂ = g`

The equations are stated as equalities of ACTIONS (`ChanEq`'s discipline): the
composite's Kraus list is not a canonical presentation of its map. The two
halves of the computation are the injection's action (`injL_apply`: it presents
the block diagonal) and the copair's action on a block diagonal
(`copair_apply_blkDiag`: only the `inl` block survives, because the copair's
`inr` ops are zero on it). -/

/-- The block diagonal of `ρ`: `ρ` on the `inl` block, zero elsewhere. -/
def blkDiag {α β : Type} (ρ : Mat α α) : Mat (α ⊕ β) (α ⊕ β) :=
  fun p q => match p, q with
    | Sum.inl a, Sum.inl a' => ρ a a'
    | _, _ => C.zero

/-- The block diagonal of `ρ` on the `inr` block. -/
def blkDiagR {α β : Type} (ρ : Mat β β) : Mat (α ⊕ β) (α ⊕ β) :=
  fun p q => match p, q with
    | Sum.inr b, Sum.inr b' => ρ b b'
    | _, _ => C.zero

/-- One inner sum of the left injection's action, collapsed over the row index. -/
theorem injL_mcomp {α β : Type} [DecidableEq α] (αs : List α) (hndα : αs.Nodup)
    (hcα : ∀ a, a ∈ αs) (ρ : Mat α α) (a x : α) :
    sumL (αs.map (fun y => C.mul (injLOps α β () (Sum.inl a) y) (ρ y x))) = ρ a x := by
  rw [show sumL (αs.map (fun y => C.mul (injLOps α β () (Sum.inl a) y) (ρ y x)))
      = sumL (αs.map (fun y => if y = a then ρ y x else C.zero)) from
    sumL_map_congr (fun y _ => by
      simp only [injLOps]
      rw [matId_mul_apply a y (ρ y x)])]
  exact sumL_map_ite a (fun y => ρ y x) αs hndα (hcα a)

/-- ... and the same for the right injection. -/
theorem injR_mcomp {α β : Type} [DecidableEq β] (βs : List β) (hndβ : βs.Nodup)
    (hcβ : ∀ b, b ∈ βs) (ρ : Mat β β) (b y : β) :
    sumL (βs.map (fun x => C.mul (injROps α β () (Sum.inr b) x) (ρ x y))) = ρ b y := by
  rw [show sumL (βs.map (fun x => C.mul (injROps α β () (Sum.inr b) x) (ρ x y)))
      = sumL (βs.map (fun x => if x = b then ρ x y else C.zero)) from
    sumL_map_congr (fun x _ => by
      simp only [injROps]
      rw [matId_mul_apply b x (ρ x y)])]
  exact sumL_map_ite b (fun x => ρ x y) βs hndβ (hcβ b)

/-- The left injection's inner sum vanishes off its own block. -/
theorem injL_mcomp_zero {α β : Type} [DecidableEq α] (αs : List α) (ρ : Mat α α) (b : β) (x : α) :
    sumL (αs.map (fun y => C.mul (injLOps α β () (Sum.inr b) y) (ρ y x))) = C.zero :=
  sumL_map_eq_zero αs _ (fun y _ => by simp only [injLOps, C.zero_mul])

/-- ... and the right injection's, on the other side. -/
theorem injR_mcomp_zero {α β : Type} [DecidableEq β] (βs : List β) (ρ : Mat β β) (a : α) (x : β) :
    sumL (βs.map (fun y => C.mul (injROps α β () (Sum.inl a) y) (ρ y x))) = C.zero :=
  sumL_map_eq_zero βs _ (fun y _ => by simp only [injROps, C.zero_mul])

/-- **The left injection's action**: it presents the block diagonal. -/
theorem injL_apply {α β : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) (ρ : Mat α α) :
    chanApply αs [()] (injLOps α β) ρ = blkDiag ρ := by
  funext p q
  simp only [chanApply, msuml_apply, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
    C.add_zero, kSandwich, mcomp, dagger, blkDiag]
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      rw [show sumL (αs.map (fun x =>
            C.mul (sumL (αs.map (fun y => C.mul (injLOps α β () (Sum.inl a) y) (ρ y x))))
              (C.conj (injLOps α β () (Sum.inl a') x))))
          = sumL (αs.map (fun x => if x = a' then ρ a x else C.zero)) from
        sumL_map_congr (fun x _ => by
          rw [injL_mcomp αs hndα hcα ρ a x]
          simp only [injLOps, conj_delta]
          by_cases h : x = a'
          · rw [ite_eq_left (by rw [h]), ite_eq_left h, C.mul_one]
          · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h, C.mul_zero])]
      exact sumL_map_ite a' (fun x => ρ a x) αs hndα (hcα a')
    | inr b =>
      exact sumL_map_eq_zero αs _ (fun x _ => by
        simp only [injLOps, C.conj_zero, C.mul_zero])
  | inr b =>
    cases q with
    | inl a' =>
      exact sumL_map_eq_zero αs _ (fun x _ => by
        rw [injL_mcomp_zero αs ρ b x]
        simp only [injLOps, C.conj_zero, C.zero_mul])
    | inr b' =>
      exact sumL_map_eq_zero αs _ (fun x _ => by
        rw [injL_mcomp_zero αs ρ b x]
        simp only [injLOps, C.conj_zero, C.zero_mul])

/-- **The right injection's action**: the block diagonal on the `inr` block. -/
theorem injR_apply {α β : Type} [DecidableEq α] [DecidableEq β]
    (βs : List β) (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs) (ρ : Mat β β) :
    chanApply βs [()] (injROps α β) ρ = blkDiagR ρ := by
  funext p q
  simp only [chanApply, msuml_apply, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
    C.add_zero, kSandwich, mcomp, dagger, blkDiagR]
  cases p with
  | inl a =>
    cases q with
    | inl a' =>
      exact sumL_map_eq_zero βs _ (fun x _ => by
        rw [injR_mcomp_zero βs ρ a x]
        simp only [injROps, C.conj_zero, C.zero_mul])
    | inr b =>
      exact sumL_map_eq_zero βs _ (fun x _ => by
        rw [injR_mcomp_zero βs ρ a x]
        simp only [injROps, C.conj_zero, C.zero_mul])
  | inr b =>
    cases q with
    | inl a =>
      exact sumL_map_eq_zero βs _ (fun x _ => by
        simp only [injROps, C.conj_zero, C.mul_zero])
    | inr b' =>
      rw [show sumL (βs.map (fun x =>
            C.mul (sumL (βs.map (fun y => C.mul (injROps α β () (Sum.inr b) y) (ρ y x))))
              (C.conj (injROps α β () (Sum.inr b') x))))
          = sumL (βs.map (fun x => if x = b' then ρ b x else C.zero)) from
        sumL_map_congr (fun x _ => by
          rw [injR_mcomp βs hndβ hcβ ρ b x]
          simp only [injROps, conj_delta]
          by_cases h : x = b'
          · rw [ite_eq_left (by rw [h]), ite_eq_left h, C.mul_one]
          · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h, C.mul_zero])]
      exact sumL_map_ite b' (fun x => ρ b x) βs hndβ (hcβ b')

/-- One entry of a product with the block diagonal: only the `inl` block of the
right factor survives. -/
theorem sumL_blkDiag_inl {γ α β : Type} (αs : List α) (βs : List β)
    (W : Mat γ (α ⊕ β)) (ρ : Mat α α) (c : γ) (a' : α) :
    sumL ((sumAs αs βs).map (fun p => C.mul (W c p) (blkDiag ρ p (Sum.inl a'))))
      = sumL (αs.map (fun x => C.mul (W c (Sum.inl x)) (ρ x a'))) := by
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero βs _ (fun b _ => by simp only [blkDiag, C.mul_zero]), C.add_zero]
  exact sumL_map_congr (fun x _ => by simp only [blkDiag])

/-- ... and the `inr` entry of that product is zero. -/
theorem sumL_blkDiag_inr {γ α β : Type} (αs : List α) (βs : List β)
    (W : Mat γ (α ⊕ β)) (ρ : Mat α α) (c : γ) (b : β) :
    sumL ((sumAs αs βs).map (fun p => C.mul (W c p) (blkDiag ρ p (Sum.inr b)))) = C.zero := by
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero βs _ (fun b' _ => by simp only [blkDiag, C.mul_zero]),
    sumL_map_eq_zero αs _ (fun x _ => by simp only [blkDiag, C.mul_zero]), C.add_zero]

/-- The `inr` entry of a product with the RIGHT block diagonal. -/
theorem sumL_blkDiagR_inr {γ α β : Type} (αs : List α) (βs : List β)
    (W : Mat γ (α ⊕ β)) (ρ : Mat β β) (c : γ) (b' : β) :
    sumL ((sumAs αs βs).map (fun p => C.mul (W c p) (blkDiagR ρ p (Sum.inr b'))))
      = sumL (βs.map (fun y => C.mul (W c (Sum.inr y)) (ρ y b'))) := by
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero αs _ (fun a _ => by simp only [blkDiagR, C.mul_zero]), C.zero_add]
  exact sumL_map_congr (fun y _ => by simp only [blkDiagR])

/-- ... and the `inl` entry of that product is zero. -/
theorem sumL_blkDiagR_inl {γ α β : Type} (αs : List α) (βs : List β)
    (W : Mat γ (α ⊕ β)) (ρ : Mat β β) (c : γ) (a : α) :
    sumL ((sumAs αs βs).map (fun p => C.mul (W c p) (blkDiagR ρ p (Sum.inl a)))) = C.zero := by
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero βs _ (fun b _ => by simp only [blkDiagR, C.mul_zero]),
    sumL_map_eq_zero αs _ (fun x _ => by simp only [blkDiagR, C.mul_zero]), C.add_zero]

/-- One sandwich of the copair on a block diagonal, `inl` side: it is `K`'s own
sandwich. -/
theorem kSandwich_copair_inl {κ μ α β γ : Type} (αs : List α) (βs : List β)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (i : κ) (ρ : Mat α α) (c c' : γ) :
    kSandwich (sumAs αs βs) (copairOps K L (Sum.inl i)) (blkDiag ρ) c c'
      = kSandwich αs (K i) ρ c c' := by
  simp only [kSandwich, mcomp, dagger]
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero βs _ (fun b _ => by
    rw [sumL_blkDiag_inr αs βs (copairOps K L (Sum.inl i)) ρ c b]
    simp only [C.zero_mul]), C.add_zero]
  refine sumL_map_congr (fun x' _ => ?_)
  rw [sumL_blkDiag_inl αs βs (copairOps K L (Sum.inl i)) ρ c x']
  rfl

/-- ... and the `inr` side of the same sandwich is zero. -/
theorem kSandwich_copair_inr_of_inl {κ μ α β γ : Type} (αs : List α) (βs : List β)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (j : μ) (ρ : Mat α α) (c c' : γ) :
    kSandwich (sumAs αs βs) (copairOps K L (Sum.inr j)) (blkDiag ρ) c c' = C.zero := by
  simp only [kSandwich, mcomp, dagger]
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero βs _ (fun b _ => by
    rw [sumL_blkDiag_inr αs βs (copairOps K L (Sum.inr j)) ρ c b]
    simp only [C.zero_mul]),
    sumL_map_eq_zero αs _ (fun x' _ => by
      rw [sumL_blkDiag_inl αs βs (copairOps K L (Sum.inr j)) ρ c x']
      rw [sumL_map_eq_zero αs _ (fun x _ => by simp only [copairOps, C.zero_mul]),
        C.zero_mul]), C.add_zero]

/-- One sandwich of the copair on a RIGHT block diagonal. -/
theorem kSandwich_copair_inr {κ μ α β γ : Type} (αs : List α) (βs : List β)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (j : μ) (ρ : Mat β β) (c c' : γ) :
    kSandwich (sumAs αs βs) (copairOps K L (Sum.inr j)) (blkDiagR ρ) c c'
      = kSandwich βs (L j) ρ c c' := by
  simp only [kSandwich, mcomp, dagger]
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero αs _ (fun a _ => by
    rw [sumL_blkDiagR_inl αs βs (copairOps K L (Sum.inr j)) ρ c a]
    simp only [C.zero_mul]), C.zero_add]
  refine sumL_map_congr (fun y' _ => ?_)
  rw [sumL_blkDiagR_inr αs βs (copairOps K L (Sum.inr j)) ρ c y']
  rfl

/-- ... and the `inl` side of that sandwich is zero. -/
theorem kSandwich_copair_inl_of_inr {κ μ α β γ : Type} (αs : List α) (βs : List β)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (i : κ) (ρ : Mat β β) (c c' : γ) :
    kSandwich (sumAs αs βs) (copairOps K L (Sum.inl i)) (blkDiagR ρ) c c' = C.zero := by
  simp only [kSandwich, mcomp, dagger]
  rw [sumL_map_sumAs]
  rw [sumL_map_eq_zero αs _ (fun a _ => by
    rw [sumL_blkDiagR_inl αs βs (copairOps K L (Sum.inl i)) ρ c a]
    simp only [C.zero_mul]),
    sumL_map_eq_zero βs _ (fun y' _ => by
      rw [sumL_blkDiagR_inr αs βs (copairOps K L (Sum.inl i)) ρ c y']
      rw [sumL_map_eq_zero βs _ (fun y _ => by simp only [copairOps, C.zero_mul]),
        C.zero_mul]), C.add_zero]

/-- **The copair's action on a block diagonal**: only the `inl` half survives,
because the copair's `inr` ops are zero there. -/
theorem copair_apply_blkDiag {κ μ α β γ : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (κs : List κ) (μs : List μ)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (ρ : Mat α α) :
    chanApply (sumAs αs βs) (κs.map Sum.inl ++ μs.map Sum.inr) (copairOps K L) (blkDiag ρ)
      = chanApply αs κs K ρ := by
  funext c c'
  simp only [chanApply, msuml_apply, list_map_map, List.map_append, sumL_append]
  rw [sumL_map_congr (fun i _ => kSandwich_copair_inl αs βs K L i ρ c c')]
  rw [sumL_map_eq_zero μs _
    (fun j _ => kSandwich_copair_inr_of_inl αs βs K L j ρ c c'), C.add_zero]

/-- ... and the same on the right block diagonal. -/
theorem copair_apply_blkDiagR {κ μ α β γ : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (κs : List κ) (μs : List μ)
    (K : κ → Mat γ α) (L : μ → Mat γ β) (ρ : Mat β β) :
    chanApply (sumAs αs βs) (κs.map Sum.inl ++ μs.map Sum.inr) (copairOps K L) (blkDiagR ρ)
      = chanApply βs μs L ρ := by
  funext c c'
  simp only [chanApply, msuml_apply, list_map_map, List.map_append, sumL_append]
  rw [sumL_map_eq_zero κs _
    (fun i _ => kSandwich_copair_inl_of_inr αs βs K L i ρ c c'), C.zero_add]
  rw [sumL_map_congr (fun j _ => kSandwich_copair_inr αs βs K L j ρ c c')]

/-- **`copair_comp_injL`** — the coproduct's universal property, left arm:
`[f g] ∘ ι₁ = f`, as an equality of actions. -/
theorem copair_comp_injL {κ μ α β γ : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
    (K : κ → Mat γ α) (L : μ → Mat γ β)
    (hndα : αs.Nodup) (hcα : ∀ a, a ∈ αs) (ρ : Mat α α) :
    chanApply αs (kronElems [()] (κs.map Sum.inl ++ μs.map Sum.inr))
      (compOps (sumAs αs βs) (injLOps α β) (copairOps K L)) ρ
      = chanApply αs κs K ρ := by
  rw [cpm_comp αs (sumAs αs βs) γs [()] (κs.map Sum.inl ++ μs.map Sum.inr)
    (injLOps α β) (copairOps K L) ρ]
  rw [injL_apply αs hndα hcα ρ, copair_apply_blkDiag αs βs κs μs K L ρ]

/-- **`copair_comp_injR`** — the coproduct's universal property, right arm:
`[f g] ∘ ι₂ = g`. -/
theorem copair_comp_injR {κ μ α β γ : Type} [DecidableEq α] [DecidableEq β]
    (αs : List α) (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
    (K : κ → Mat γ α) (L : μ → Mat γ β)
    (hndβ : βs.Nodup) (hcβ : ∀ b, b ∈ βs) (ρ : Mat β β) :
    chanApply βs (kronElems [()] (κs.map Sum.inl ++ μs.map Sum.inr))
      (compOps (sumAs αs βs) (injROps α β) (copairOps K L)) ρ
      = chanApply βs μs L ρ := by
  rw [cpm_comp βs (sumAs αs βs) γs [()] (κs.map Sum.inl ++ μs.map Sum.inr)
    (injROps α β) (copairOps K L) ρ]
  rw [injR_apply βs hndβ hcβ ρ, copair_apply_blkDiagR αs βs κs μs K L ρ]

/-! ## 5. U2 at concrete grain: `Bool ⊕ Bool`, and the NEGATIVE half

The anti-fiat half of U2: the general theorems above are RUN on the two-element
basis (`Bool`, never `Fin 2`: core `Rat`'s operations are irreducible, so a
proof by evaluation needs an index type core can `case` on — `Cpm/CPM.lean`'s
convention), and the projection is refused on the same data. -/

/-- `1 ≠ 0` in this lane's scalars — `Cpm/SO3.lean`'s `C_one_ne_zero` is not in
this file's import cone, so the one step is re-proved here rather than imported
from a module the colimits unit does not depend on. -/
theorem one_ne_zero_C : C.one ≠ C.zero := by
  intro h
  have h1 : (1 : Rat) = 0 := congrArg C.re h
  have h2 : (0 : Rat) < 1 := by rw [Rat.lt_iff]; decide
  rw [h1] at h2
  exact Rat.lt_irrefl h2

/-- **The concrete direct sum**: the dephasing channel ⊕ the dephasing channel
over `Bool ⊕ Bool` IS a channel — the general theorem run, not a re-proof. -/
theorem block_dephase_tp :
    IsTP (sumAs bitAs bitAs) (bitAs.map Sum.inl ++ bitAs.map Sum.inr)
      (blockOps dephaseOps dephaseOps) :=
  blockOps_tp bitAs bitAs bitAs bitAs dephaseOps dephaseOps
    bitAs_nodup bitAs_complete bitAs_nodup bitAs_complete dephase_tp dephase_tp

/-- **The concrete copair**: the mediating block map of the dephasing pair IS a
channel. -/
theorem copair_dephase_tp :
    IsTP bitAs (bitAs.map Sum.inl ++ bitAs.map Sum.inr)
      (copairOps dephaseOps dephaseOps) :=
  copair_tp bitAs bitAs bitAs bitAs bitAs dephaseOps dephaseOps
    bitAs_nodup bitAs_complete bitAs_nodup bitAs_complete dephase_tp dephase_tp

/-- **The coproduct's universal property, run**: `[f f] ∘ ι₁ = f` for the
dephasing pair, as an action equality on every matrix. -/
theorem copair_dephase_comp_injL (ρ : Mat Bool Bool) :
    chanApply bitAs (kronElems [()] (bitAs.map Sum.inl ++ bitAs.map Sum.inr))
      (compOps (sumAs bitAs bitAs) (injLOps Bool Bool) (copairOps dephaseOps dephaseOps)) ρ
      = chanApply bitAs bitAs dephaseOps ρ :=
  copair_comp_injL bitAs bitAs bitAs bitAs bitAs dephaseOps dephaseOps
    bitAs_nodup bitAs_complete ρ

/-- **The projection** `π₁ : Bool ⊕ Bool → Bool` — the map that keeps the first
block and drops the second, as a Kraus list. It is CP (one Kraus op) and it is
NOT a channel: the second block of the TP sum is zero where the identity has a
one. -/
def projOps (α β : Type) [DecidableEq α] : Unit → Mat α (α ⊕ β) :=
  fun _ a p => match p with
    | Sum.inl a' => if a' = a then C.one else C.zero
    | Sum.inr _ => C.zero

/-- **CPM has finite COPRODUCTS, not products**: the projection is not
trace-preserving, so the coproduct's dual does not exist in CPM. The mechanism
is not `1 + 1 ≠ 1` (`Cpm/CPM.lean`'s `prepare_not_tp`) but the plainer one:
the second block of the TP sum is `0` while the identity's entry is `1`. -/
theorem proj_not_tp : ¬ IsTP bitAs [()] (projOps Bool Bool) := by
  intro h
  simp only [IsTP] at h
  have hentry : tpSum bitAs [()] (projOps Bool Bool) (Sum.inr true) (Sum.inr true)
      = matId (Bool ⊕ Bool) (Sum.inr true) (Sum.inr true) :=
    congrFun (congrFun h (Sum.inr true)) (Sum.inr true)
  have hzero : tpSum bitAs [()] (projOps Bool Bool) (Sum.inr true) (Sum.inr true)
      = C.zero := by
    simp [tpSum, bitAs, projOps, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
      C.conj_zero, C.zero_mul, C.add_zero]
  have hone : matId (Bool ⊕ Bool) (Sum.inr true) (Sum.inr true) = C.one := by
    simp [matId]
  rw [hzero, hone] at hentry
  exact one_ne_zero_C hentry.symm

/-- **`cpm_coproducts_not_products`** — U2's claim as one compiled statement:
CPM has the finite coproduct of two channels (the block sum, its injections, and
the mediating copair with both UP equations), and it does NOT have the product
(the projection is refused). "CPM has finite coproducts, not products." -/
theorem cpm_coproducts_not_products :
    IsTP (sumAs bitAs bitAs) (bitAs.map Sum.inl ++ bitAs.map Sum.inr)
        (blockOps dephaseOps dephaseOps)
      ∧ IsTP (sumAs bitAs bitAs) [()] (injLOps Bool Bool)
      ∧ IsTP (sumAs bitAs bitAs) [()] (injROps Bool Bool)
      ∧ IsTP bitAs (bitAs.map Sum.inl ++ bitAs.map Sum.inr)
          (copairOps dephaseOps dephaseOps)
      ∧ (∀ ρ : Mat Bool Bool,
          chanApply bitAs (kronElems [()] (bitAs.map Sum.inl ++ bitAs.map Sum.inr))
            (compOps (sumAs bitAs bitAs) (injLOps Bool Bool)
              (copairOps dephaseOps dephaseOps)) ρ
            = chanApply bitAs bitAs dephaseOps ρ)
      ∧ (∀ ρ : Mat Bool Bool,
          chanApply bitAs (kronElems [()] (bitAs.map Sum.inl ++ bitAs.map Sum.inr))
            (compOps (sumAs bitAs bitAs) (injROps Bool Bool)
              (copairOps dephaseOps dephaseOps)) ρ
            = chanApply bitAs bitAs dephaseOps ρ)
      ∧ ¬ IsTP bitAs [()] (projOps Bool Bool) :=
  ⟨block_dephase_tp,
   injL_tp bitAs bitAs bitAs_nodup bitAs_complete,
   injR_tp bitAs bitAs bitAs_nodup bitAs_complete,
   copair_dephase_tp,
   copair_dephase_comp_injL,
   (fun ρ => copair_comp_injR bitAs bitAs bitAs bitAs bitAs dephaseOps dephaseOps
      bitAs_nodup bitAs_complete ρ),
   proj_not_tp⟩
