/-
  Cpm/Classical.lean — THE DUPLICABLE (classical) SECTOR: the basis-chosen copy,
  its discard, and the Kronecker pair's TP projections.

  THE HONEST CLAIM. A bare space has no copy. The copy this file builds is a
  MEASURE-AND-PREPARE along a CHOSEN BASIS `β`. The two indices it spends are not
  the same index, and each theorem below drops exactly one of them:
  `copy_no_measure_not_tp` drops the INPUT index (keeping the basis index) and
  leaves `2 · ones` in ℚ rather than the identity, so the INPUT index is what the
  measurement costs; and for the COPY the basis index is not what makes it TP,
  because the single-Kraus isometry `Σ_c |c,c⟩⟨c|` is TP as well — TP alone does
  not single out measure-and-prepare, what the copy adds is the MEASUREMENT. The
  BASIS index IS load-bearing for the DISCARD: `discard_one_kraus_not_tp` shows
  that a discard written as ONE Kraus (the covector `Σ_c ⟨c|`) is not
  trace-preserving — the discard is the partial trace, whose Kraus index IS the
  basis. With that index the sector
  closes: `copy_tp` (copying is a channel), `discard_is_trace_out` (the classical
  discard IS the lane's `trace_out`, whose TP half is `trace_out_tp` and whose
  delicate clause is `trace_out_dagger_eq_prepare_unit` — the discard's half of
  wall 2, paper §1.2), and `marginal1_tp` / `marginal2_tp` (the Kronecker
  pair `A ⊗ B` with the product basis has TP projections) AGAINST the in-tree
  `proj_not_tp` (`Cpm/Colimit.lean`), which refuses the DIRECT SUM's projection.
  The same word "projection" carries opposite verdicts because `A ⊗ B` is the
  Kronecker pair with the product basis and `A ⊕ B` is the block sum;
  `classical_pair_has_tp_projections` states both verdicts in one conjunction.

  So over CLASSICAL objects the Kronecker pair's two projections are TP CHANNELS
  — `marginal1_tp` / `marginal2_tp`, the classical-structure reading of the
  duplicable knower. The product's UNIVERSAL PROPERTY on that sub-sector — the
  triangle laws, `pair_tp`, `tpSum_kron` and the `IsClassical` closure — is §6,
  at the classical (dephasing-invariant) grain; §6's header states exactly which
  general case it does NOT reach and why (the marginal's naturality proof gap,
  plus the dephasing restriction the copy forces). Over QUANTUM objects the
  sector has none: `copy_ne_tensor_square`
  shows the copy is NOT the tensor diagonal (the state coherent in the basis
  copies to something other than `ρ ↦ ρ ⊗ ρ`), which is the no-cloning content at
  this grain (physical-iso/paper.md:175,182) and why the comonoid is
  basis-dependent rather than the tensor's diagonal. W1 closes for the DUPLICABLE
  sector.

  WHAT IS PROVED AT WHICH GRAIN. The definitions are for an arbitrary index type
  with decidable equality; the CHANNEL verdicts are computed at `Bool` with the
  explicit basis `bitAs = [true, false]`, the lane's anti-fiat grain (core `Rat`
  is irreducible, so only a case-splittable index type is evaluable — MEASURED
  since stage 1). The arbitrary-basis lift of `copy_tp` / `marginal_tp` is priced
  as a separate unit (PLAN.md W1 leg B, unit B3) and is NOT claimed here.

  WHAT IS NOT CLAIMED. "CPM is cartesian" and "CPM has finite products" are BOTH
  FALSE and proved so in-tree (`cpm_coproducts_not_products`,
  `Cpm/Colimit.lean`): the TP projections built here exist only on the sub-sector
  of objects that CARRY a basis, they are projections in the MARGINAL sense, and
  the product's universal property on that sub-sector is the DIAGONAL case on
  dephasing-invariant states (§6), not a property of CPM's morphisms. The
  comonoid's co-counit law holds only UP TO DEPHASING
  (`copy_counit_up_to_dephase_left/right`), and `counit_fails_off_classical`
  exhibits a state where it is not the identity — which is the measured reason
  the classical sector must be restricted to the dephasing-invariant channels.
  Nor is a Frobenius algebra claimed: coassociativity and the multiplication are
  NOT in this file.
-/
import Cpm.Colimit

set_option linter.unusedSimpArgs false

/-! ## 1. The copy: measure-and-prepare along the chosen basis -/

/-- **The classical copy** `Δ_β` along the chosen basis: one Kraus op per basis
element, `K_c[p,a] = δ_{p.1 c} · δ_{p.2 c} · δ_{a c}` — a measurement of the
input `a` in the basis, followed by the preparation `|c,c⟩`. Both indices are
load-bearing: the BASIS index `c` is what makes it a channel (`copy_tp`), and the
INPUT index `a` is what makes the measurement (`copy_no_measure_not_tp`). -/
def copyOps {α : Type} [DecidableEq α] : α → Mat (α × α) α :=
  fun c p a => C.mul (if p.1 = c then C.one else C.zero)
                  (C.mul (if p.2 = c then C.one else C.zero) (if a = c then C.one else C.zero))

/-- **Copying is a channel** on the two-element basis: `Σ_c |c⟩⟨c| = I` on the
source: the comonoid's CO-MULTIPLICATION is a channel. -/
theorem copy_tp : IsTP bit4As bitAs (copyOps (α := Bool)) := by
  simp only [IsTP]
  funext a a'
  cases a <;> cases a' <;>
    simp [tpSum, copyOps, bit4As, bitAs, kronElems, sumL, List.map_cons, List.map_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.mul_zero,
      C.add_zero, C.zero_add, matId]

/-- **The copy with the MEASUREMENT dropped is NOT a channel**: keep the basis
index but make the Kraus op blind to the input, `K_c[p,_] = δ_{p.1 c}δ_{p.2 c}`.
Its TP matrix is `2 · ones` in ℚ — one `p` per `c`, two basis elements — so the
diagonal entry is `1 + 1` where the identity has `1` (and the off-diagonal entries
are `1 + 1` where it has `0`). Measure-and-prepare spends exactly the input index
this candidate omits. -/
theorem copy_no_measure_not_tp :
    ¬ IsTP bit4As bitAs
        (fun (c : Bool) (p : Bool × Bool) (_ : Bool) =>
          C.mul (if p.1 = c then C.one else C.zero) (if p.2 = c then C.one else C.zero)) := by
  intro h
  simp only [IsTP] at h
  have hentry := congrFun (congrFun h true) true
  revert hentry
  simp [tpSum, bit4As, bitAs, kronElems, sumL, List.map_cons, List.map_nil,
    C.conj_one, C.conj_zero, C.mul_one, C.mul_zero,
    C.add_zero, C.zero_add, matId]
  exact one_add_one_ne_one

/-! ## 2. The discard: the partial trace, not one Kraus -/

/-- **The classical discard IS the lane's `trace_out`**: `ε_β = Tr` is the partial
trace at `α = Unit`, and it is TP in exactly its basis-indexed form. Proved by
APPLYING the in-tree `trace_out_tp`, not by re-proving it: this is the discard's
half of wall 2 (paper §1.2, whose other half is `trace_out_dagger_eq_prepare_unit`). -/
theorem discard_is_trace_out : IsTP [()] bitAs (traceOutOps Unit Bool) :=
  trace_out_tp [()] bitAs (by decide) (by intro a; cases a; simp)
    bitAs_nodup bitAs_complete

/-- **The discard written as ONE Kraus is NOT a channel**: the covector with all
ones, `⟨Ω| = Σ_c ⟨c|`, has TP matrix the rank-one `|Ω⟩⟨Ω|`, whose entry
`(true, false)` is `1` where the identity has `0`. This is the habit this file
refutes — "the discard is the trace, one Kraus" is FALSE; the basis index is what
the trace costs (`discard_is_trace_out` pays it). -/
theorem discard_one_kraus_not_tp :
    ¬ IsTP [()] [()] (fun (_ : Unit) (_ : Unit) (_ : Bool) => C.one) := by
  intro h
  simp only [IsTP] at h
  have hentry := congrFun (congrFun h true) false
  revert hentry
  simp [tpSum, sumL, List.map_cons, List.map_nil, C.conj_one, C.mul_one,
    C.add_zero, matId]
  exact one_ne_zero_C

/-! ## 3. The marginals: the Kronecker pair's TP projections -/

/-- **The classical pair's first projection is a channel**: on `A ⊗ B` with the
product basis, `π₁` is the partial trace `Tr₂` and `trace_out_tp` proves it TP.
This is the sentence `proj_not_tp` (`Cpm/Colimit.lean`) denies for the DIRECT
SUM: the object is the Kronecker pair, not the block sum. -/
theorem marginal1_tp : IsTP bitAs bitAs (traceOutOps Bool Bool) :=
  trace_out_tp bitAs bitAs bitAs_nodup bitAs_complete bitAs_nodup bitAs_complete

/-- The SECOND projection of the Kronecker pair: `Tr₁`, the sibling of
`traceOutOps` with the source factor order swapped (`c` indexes the factor traced
out, `b` the factor kept). -/
def marginal2Ops {α γ : Type} [DecidableEq α] [DecidableEq γ] : α → Mat γ (α × γ) :=
  fun c b p => C.mul (if p.1 = c then C.one else C.zero) (if p.2 = b then C.one else C.zero)

/-- **The classical pair's second projection is a channel** — at `Bool`, by
computation: `Σ_c Σ_b |c,b⟩⟨c,b|` is the identity on the product basis. (The
arbitrary-basis lift is PLAN.md's optional unit B3, not claimed here.) -/
theorem marginal2_tp : IsTP bitAs bitAs (marginal2Ops (α := Bool) (γ := Bool)) := by
  simp only [IsTP]
  funext p p'
  obtain ⟨p1, p2⟩ := p
  obtain ⟨p1', p2'⟩ := p'
  cases p1 <;> cases p2 <;> cases p1' <;> cases p2' <;>
    simp [tpSum, marginal2Ops, bitAs, sumL, List.map_cons, List.map_nil,
      C.conj_one, C.conj_zero, C.mul_one, C.mul_zero, C.zero_mul,
      C.add_zero, C.zero_add, matId]

/-- **The classical pair has TP projections; the coproduct does not** — the two
verdicts in ONE statement, the negative cited from `Cpm/Colimit.lean` rather than
re-proved. `A ⊗ B` (Kronecker pair, product basis) has TP projections — its two
marginals ARE the projections; the product's universal property at the classical
grain is §6 below, and it is the triangle law on the dephasing-invariant sector. `A ⊕ B` (block sum) is a coproduct, and its projection is not
trace-preserving. -/
theorem classical_pair_has_tp_projections :
    IsTP bitAs bitAs (traceOutOps Bool Bool)
      ∧ IsTP bitAs bitAs (marginal2Ops (α := Bool) (γ := Bool))
      ∧ ¬ IsTP bitAs [()] (projOps Bool Bool) :=
  ⟨marginal1_tp, marginal2_tp, proj_not_tp⟩

/-! ## 4. No-cloning at this grain: the copy is not the tensor diagonal -/

/-- The all-ones matrix `|+⟩⟨+|` — the state COHERENT in the `Bool` basis (the
maximally mixed state read in the wrong basis). -/
def coherentOnes : Mat Bool Bool := fun _ _ => C.one

/-- **The copy is NOT the tensor diagonal**: `Δ(ones) ≠ ones ⊗ ones`. The entry
`((true,false),(true,false))` is `0` on the copy side — a measure-and-prepare
never emits an off-diagonal pair — and `1` on the tensor-square side. This is the
no-cloning content at this grain (physical-iso/paper.md:175,182: duplication
exists only along classical structures) and the reason the comonoid is
basis-dependent rather than the tensor's diagonal. -/
theorem copy_ne_tensor_square :
    chanApply bitAs bitAs (copyOps (α := Bool)) coherentOnes
      ≠ kron coherentOnes coherentOnes := by
  intro h
  have h1 := congrFun (congrFun h (true, false)) (true, false)
  revert h1
  simp [chanApply, kSandwich, coherentOnes, kron, copyOps, bitAs, msuml,
    mcomp, dagger, sumL, List.map_cons, List.map_nil,
    sumL_cons, C.conj_zero, C.mul_one, C.one_mul, C.mul_zero,
    C.zero_mul, C.add_zero]
  exact fun h => one_ne_zero_C h.symm

/-! ## 5. The comonoid's co-counit: UP TO DEPHASING, not on all of CPM

The co-counit law `(id ⊗ ε) ∘ Δ = id` is a CHANNEL law only on the classical
sector. On an arbitrary state it composes to the dephasing channel
`ρ ↦ diag ρ` — measured below in both legs — and `counit_fails_off_classical`
exhibits a state where that is not the identity. This is the measured reason the
classical sector must be restricted (PLAN.md W1 leg B, falsifier (ii)): the
triangle/counit laws fail for the morphisms of all of CPM. -/

/-- **Co-counit, first leg, up to dephasing**: tracing the second output of the
copy is the dephasing channel — `Tr₂ ∘ Δ = dephase`, not the identity. -/
theorem copy_counit_up_to_dephase_left (ρ : Mat Bool Bool) :
    chanApply bit4As bitAs (traceOutOps Bool Bool)
        (chanApply bitAs bitAs (copyOps (α := Bool)) ρ)
      = chanApply bitAs bitAs dephaseOps ρ := by
  funext a a'
  cases a <;> cases a' <;>
    simp [chanApply, kSandwich, copyOps, traceOutOps, dephaseOps, msuml, mcomp, dagger, sumL,
      bitAs, bit4As, kronElems, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, sumL_cons, C.conj_one, C.conj_zero, C.mul_one,
      C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]

/-- **Co-counit, second leg, up to dephasing**: tracing the FIRST output is the
same dephasing channel — `Tr₁ ∘ Δ = dephase`. -/
theorem copy_counit_up_to_dephase_right (ρ : Mat Bool Bool) :
    chanApply bit4As bitAs (marginal2Ops (α := Bool) (γ := Bool))
        (chanApply bitAs bitAs (copyOps (α := Bool)) ρ)
      = chanApply bitAs bitAs dephaseOps ρ := by
  funext a a'
  cases a <;> cases a' <;>
    simp [chanApply, kSandwich, copyOps, marginal2Ops, dephaseOps, msuml, mcomp, dagger, sumL,
      bitAs, bit4As, kronElems, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, sumL_cons, C.conj_one, C.conj_zero, C.mul_one,
      C.one_mul, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]

/-- The off-diagonal state `|0⟩⟨1|` — a matrix that is NOT dephasing-invariant. -/
def offDiag : Mat Bool Bool := fun a a' => if a = true ∧ a' = false then C.one else C.zero

/-- **The co-counit law FAILS off the classical sector**: on the off-diagonal state
`|0⟩⟨1|`, discarding one output of the copy gives the zero matrix where the state
has a one. So the comonoid laws are not laws of all of CPM's morphisms, which is
why the classical sector is the dephasing-invariant SUBSECTOR and not the whole
category. -/
theorem counit_fails_off_classical :
    chanApply bit4As bitAs (traceOutOps Bool Bool)
        (chanApply bitAs bitAs (copyOps (α := Bool)) offDiag)
      ≠ offDiag := by
  intro h
  have h1 := congrFun (congrFun h true) false
  revert h1
  simp [chanApply, kSandwich, copyOps, traceOutOps, offDiag, msuml, mcomp, dagger, sumL,
    bitAs, bit4As, kronElems, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, sumL_cons, C.conj_zero, C.mul_one, C.mul_zero, C.zero_mul, C.add_zero]
  exact fun h => one_ne_zero_C h.symm

/-! ## 6. The product's universal property at the classical grain (W1/B2)

Section 5 ended with the measured reason the sector must be restricted: the
comonoid's co-counit law holds only UP TO DEPHASING. This section supplies the
half §5 reserved — the product's UNIVERSAL PROPERTY on that restricted sector —
and it is the one place in the lane where the Kronecker product's TP algebra is
needed, so it is proved first:

* **`tpSum_kron`** — the TP sum distributes over the Kronecker product:
  `Σₚ (K⊗L)ₚ†(K⊗L)ₚ = (Σᵢ Kᵢ†Kᵢ) ⊗ (Σⱼ Lⱼ†Lⱼ)`. This is the crux the plan priced
  at 80–150 lines and it is ~25: one entry-level rearrangement (`conj_mul_entry`,
  the scalar AC step) plus TWO applications of the stage-1 factorization lemma
  `sumL_map_kronElems`. MEASURED: spiked in /tmp before it was written here.
* **`pair_tp`** — the PAIR MAP `f ⊗ g : A ⊗ C → B ⊗ D` of two channels IS a
  channel. This is the product's universal property's cost, and `pair_tp` is
  `tpSum_kron` read through `matId_kron`.
* **the two TRIANGLE LAWS** (`pair_triangle_left` / `pair_triangle_right`) — the
  product's UP at its DIAGONAL: `π₁ ∘ Δ = id` and `π₂ ∘ Δ = id`, on the
  dephasing-invariant sector. They are the landed `copy_counit_up_to_dephase_*`
  composed with the measured fact that dephasing FIXES a dephasing-invariant
  state (`dephase_fixes_diagonal`). Off the sector the same composite is not the
  identity, which is §5's `counit_fails_off_classical` — that refutation is what
  makes the hypothesis load-bearing rather than decorative.
* **`IsClassical`** — the sector AS A SUBCATEGORY: the channels that commute with
  the dephasing are closed under identity and composition (`isClassical_comp`).
* **closure under `⊗`** — the classical OBJECT's structure is closed under the
  Kronecker product: both the dephasing (`pairDephase_tp`) and the copy
  (`pairCopy_tp`) of the pair object are channels, each by `pair_tp` applied to
  itself.

WHAT THIS DOES **NOT** CLAIM, and the reason is measured rather than stylistic.
The general universal property — `π₁ ∘ ⟨f,g⟩ = f` for ARBITRARY classical `f, g`
— is NOT here: its one missing step, the marginal's naturality
`Tr₂ ∘ (f ⊗ g) = f ∘ Tr₂`, is not yet a theorem in this file. The hypothesis that
naturality actually needs is the partner's TRACE-PRESERVATION, not its
unitality — MEASURED by the independent probe `notes/probes/marginal.py` (which
first reproduces `copy_counit_up_to_dephase_left`, so a disagreement is the
claim's): the identity HOLDS for a partner that is TP and NOT unital — the basis
copy's own profile — and FAILS for a partner that is unital and NOT TP. The
basis copy's non-unitality is real and landed (`copy_not_unital` below, at the
pair entry `((true,false),(true,false))`, where its `KK†` sum is `0` and `matId`
has `1`), but it is not what blocks the general triangle; the unital arithmetic
`Σ_c L(c,c₁)·conj(L(c,c₁')) = δ` is simply the wrong side of `L`. What the copy
DOES force is the dephasing restriction: its co-counit law is `Tr₂ ∘ Δ = dephase`
(`copy_counit_up_to_dephase_left`), not the identity, and `counit_fails_off_classical`
is the measured refutation off the sector. The provable triangle is the DIAGONAL
one, on dephasing-invariant states, which is what is proved. Nor is
`pair_tp` a claim about the DIRECT SUM: `pair_coproduct_not_tp` below refuses
`copy ⊗ projOps` — the object is the Kronecker pair, and `proj_not_tp`
(`Cpm/Colimit.lean`) is why.

Everything below is at the `Bool` witness for the CHANNEL verdicts (the lane's
anti-fiat grain) while the definitions are general; `tpSum_kron`, `matId_kron`,
`pair_tp` and `IsClassical` are general in the index types. -/

/-! ### 6.1 The crux: the TP sum distributes over the Kronecker product -/

/-- The scalar rearrangement one `tpSum` entry of a Kronecker product needs:
`conj (x·y)·(x'·y') = (conj x·x')·(conj y·y')`. `C` is commutative, so this is
associativity and commutation only — no `ring` tactic (the lane has none). -/
theorem conj_mul_entry {x y x' y' : C} :
    C.mul (C.conj (C.mul x y)) (C.mul x' y')
      = C.mul (C.mul (C.conj x) x') (C.mul (C.conj y) y') := by
  rw [C.conj_mul]
  simp only [C.mul_assoc, C.mul_comm, C.mul_left_comm]

/-- **THE CRUX — the TP sum distributes over the Kronecker product**:
`Σₚ (K⊗L)ₚ†(K⊗L)ₚ = (Σᵢ Kᵢ†Kᵢ) ⊗ (Σⱼ Lⱼ†Lⱼ)`. One entry-level AC step plus two
applications of the stage-1 factorization `sumL_map_kronElems`: the Kronecker
product is entrywise a product, so its TP sum is a product of TP sums. This is
what makes the PAIRING of two channels a channel (`pair_tp`). -/
theorem tpSum_kron {κ μ α β γ δ : Type}
    (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
    (K : κ → Mat β α) (L : μ → Mat γ δ) :
    tpSum (kronElems βs γs) (kronElems κs μs) (fun p => kron (K p.1) (L p.2))
      = kron (tpSum βs κs K) (tpSum γs μs L) := by
  funext p q
  obtain ⟨a, d⟩ := p
  obtain ⟨a', d'⟩ := q
  simp only [tpSum, kron]
  have hinner : ∀ r : κ × μ,
      sumL ((kronElems βs γs).map (fun s =>
        C.mul (C.conj (C.mul (K r.1 s.1 a) (L r.2 s.2 d)))
               (C.mul (K r.1 s.1 a') (L r.2 s.2 d'))))
      = C.mul (sumL (βs.map (fun b => C.mul (C.conj (K r.1 b a)) (K r.1 b a'))))
              (sumL (γs.map (fun c => C.mul (C.conj (L r.2 c d)) (L r.2 c d')))) := by
    intro r
    rw [sumL_map_congr (l := kronElems βs γs)
      (f := fun s => C.mul (C.conj (C.mul (K r.1 s.1 a) (L r.2 s.2 d)))
        (C.mul (K r.1 s.1 a') (L r.2 s.2 d')))
      (g := fun s => C.mul (C.mul (C.conj (K r.1 s.1 a)) (K r.1 s.1 a'))
        (C.mul (C.conj (L r.2 s.2 d)) (L r.2 s.2 d')))
      (fun s _ => conj_mul_entry)]
    exact sumL_map_kronElems βs γs
      (fun b => C.mul (C.conj (K r.1 b a)) (K r.1 b a'))
      (fun c => C.mul (C.conj (L r.2 c d)) (L r.2 c d'))
  rw [sumL_map_congr (l := kronElems κs μs) (fun r _ => hinner r)]
  exact sumL_map_kronElems κs μs
    (fun i => sumL (βs.map (fun b => C.mul (C.conj (K i b a)) (K i b a'))))
    (fun j => sumL (γs.map (fun c => C.mul (C.conj (L j c d)) (L j c d'))))

/-- The identity matrix on a product index IS the tensor of the two identities —
the other half of `pair_tp` (`matId_kron_apply` read as a matrix equation). -/
theorem matId_kron {α γ : Type} [DecidableEq α] [DecidableEq γ] :
    matId (α × γ) = kron (matId α) (matId γ) := by
  funext p q
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := q
  exact matId_kron_apply a a' c c'

/-! ### 6.2 The product's cost: the pair map is a channel -/

/-- **The PAIR MAP is a channel**: if `f : A → B` and `g : C → D` are TP then so is
`f ⊗ g : A ⊗ C → B ⊗ D`, by `tpSum_kron` + `matId_kron`. This is what the
product's universal property costs, and it is stated for GENERAL index types —
the `Bool` grain is only where the CHANNEL instances are computed. -/
theorem pair_tp {κ μ α β γ δ : Type} [DecidableEq α] [DecidableEq δ]
    (βs : List β) (γs : List γ) (κs : List κ) (μs : List μ)
    (K : κ → Mat β α) (L : μ → Mat γ δ)
    (hK : IsTP βs κs K) (hL : IsTP γs μs L) :
    IsTP (kronElems βs γs) (kronElems κs μs) (fun p => kron (K p.1) (L p.2)) := by
  simp only [IsTP] at hK hL ⊢
  rw [tpSum_kron, hK, hL, matId_kron]

/-- **The pairing is TP only for the KRONECKER pair**: pair the copy with the
DIRECT SUM's projection (`projOps`, whose refusal is `proj_not_tp`,
`Cpm/Colimit.lean`) and the Kronecker list is not a channel — its TP entry at
`((true, Sum.inr true), (true, Sum.inr true))` is `C.zero` where `matId` has
`C.one`. So `pair_tp` is a statement about `A ⊗ B` and not about "products" in
general: the classical restriction is load-bearing. -/
theorem pair_coproduct_not_tp :
    ¬ IsTP (kronElems bit4As bitAs) (kronElems bitAs [()])
        (fun p : Bool × Unit => kron (copyOps p.1) (projOps Bool Bool p.2)) := by
  intro h
  simp only [IsTP] at h
  have hentry := congrFun (congrFun h (true, Sum.inr true)) (true, Sum.inr true)
  have hzero : tpSum (kronElems bit4As bitAs) (kronElems bitAs [()])
      (fun p : Bool × Unit => kron (copyOps p.1) (projOps Bool Bool p.2))
      (true, Sum.inr true) (true, Sum.inr true) = C.zero := by
    simp [tpSum, kronElems, bitAs, bit4As, kron, copyOps, projOps, sumL,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, sumL_cons, sumL_nil,
      C.conj_zero, C.mul_zero, C.zero_mul, C.add_zero, C.zero_add]
  have hone : matId (Bool × (Bool ⊕ Bool)) (true, Sum.inr true) (true, Sum.inr true)
      = C.one := by
    simp [matId]
  rw [hzero, hone] at hentry
  exact one_ne_zero_C hentry.symm

/-- **The basis copy is NOT unital** — a real, landed fact about the copy, and
NOT the reason the general triangle law is out of reach. Unitality asks
`Σᵢ Kᵢ Kᵢ† = I` on the target; for the copy the Kraus sum at the pair entry
`((true,false),(true,false))` is `C.zero`, while `matId` has `C.one` there (the
matrix `Σ_c |c,c⟩⟨c,c|` is rank-deficient on the pair). So the copy is TP
(`copy_tp`) and NOT unital; what the general triangle actually needs is the
partner's TRACE-PRESERVATION, which the copy has — MEASURED by
`notes/probes/marginal.py`, where the marginal's naturality HOLDS for a
TP-and-NOT-unital partner and FAILS for a unital-and-NOT-TP one (see this
section's header). What the copy DOES force is the dephasing restriction:
`Tr₂ ∘ Δ = dephase` (`copy_counit_up_to_dephase_left`), not the identity. At the
`Bool` witness (the lane's anti-fiat grain). -/
theorem copy_not_unital : ¬ Cpm.IsUnital bitAs bitAs (copyOps (α := Bool)) := by
  intro h
  simp only [Cpm.IsUnital] at h
  have hentry := congrFun (congrFun h (true, false)) (true, false)
  have hzero : msuml (bitAs.map (fun i =>
      mcomp bitAs (copyOps (α := Bool) i) (dagger (copyOps (α := Bool) i))))
      (true, false) (true, false) = C.zero := by
    simp [msuml, mcomp, bitAs, copyOps, dagger, sumL,
      C.conj_zero, C.mul_zero, C.zero_mul, C.add_zero]
  have hone : matId (Bool × Bool) (true, false) (true, false) = C.one := by
    simp [matId]
  rw [hzero, hone] at hentry
  exact one_ne_zero_C hentry.symm

/-- **THE PAIRING IS A CHANNEL**: `⟨f,g⟩ = (f ⊗ g) ∘ Δ`, the copy followed by
the pair map, is TP whenever `f` and `g` are — `tp_comp` of `copy_tp` and
`pair_tp`. This is the composite the product's universal property is built on
(the map OUT of the diagonal `A → B ⊗ D`), and it lands without the marginal's
naturality: it is a statement about the Kraus list, not about the triangles. -/
theorem pairing_tp {κ μ : Type} (κs : List κ) (μs : List μ)
    (f : κ → Mat Bool Bool) (g : μ → Mat Bool Bool)
    (hf : IsTP bitAs κs f) (hg : IsTP bitAs μs g) :
    IsTP bit4As (kronElems bitAs (kronElems κs μs))
      (compOps bit4As (copyOps (α := Bool)) (fun p : κ × μ => kron (f p.1) (g p.2))) :=
  tp_comp bitAs bit4As bit4As bitAs (kronElems κs μs) (copyOps (α := Bool))
    (fun p : κ × μ => kron (f p.1) (g p.2))
    bit4As_nodup bit4As_complete copy_tp
    (pair_tp bitAs bitAs κs μs f g hf hg)

/-! ### 6.3 The two triangle laws, on the dephasing-invariant sector -/

/-- A state is DEPHASING-INVARIANT when its off-diagonal entries vanish — the
`Bool` reading of "diagonal in the chosen basis". `dephase_fixes_diagonal` below
is the measured reason this is the right hypothesis: the dephasing channel fixes
exactly these. -/
def IsDephasingInvariant (ρ : Mat Bool Bool) : Prop :=
  ρ true false = C.zero ∧ ρ false true = C.zero

/-- **The dephasing channel FIXES a dephasing-invariant state**: `Ψ(ρ) = ρ` when
`ρ` is diagonal in the basis. (Verified unchanged by the channel on any state:
`dephase_idem`, `Cpm/Tower.lean`.) -/
theorem dephase_fixes_diagonal (ρ : Mat Bool Bool) (h : IsDephasingInvariant ρ) :
    chanApply bitAs bitAs dephaseOps ρ = ρ := by
  obtain ⟨h1, h2⟩ := h
  funext a a'
  cases a <;> cases a' <;> csimp <;> simp [h1, h2]

/-- **TRIANGLE LAW, left**: `π₁ ∘ Δ = id` at the classical grain. The landed
`Tr₂ ∘ Δ = dephase` (`copy_counit_up_to_dephase_left`) composed with
`dephase_fixes_diagonal`: on the dephasing-invariant sector the product's first
projection undoes the copy exactly. This is the special case `f = g = id` of the
product's universal property, which is the one the sector's own copy can carry
(see this section's header: the missing step is the marginal's naturality, whose
load-bearing hypothesis is the partner's TP and not its unitality, and what the
copy forces is the dephasing restriction). -/
theorem pair_triangle_left (ρ : Mat Bool Bool) (h : IsDephasingInvariant ρ) :
    chanApply bit4As bitAs (traceOutOps Bool Bool)
        (chanApply bitAs bitAs (copyOps (α := Bool)) ρ) = ρ := by
  rw [copy_counit_up_to_dephase_left, dephase_fixes_diagonal ρ h]

/-- **TRIANGLE LAW, right**: `π₂ ∘ Δ = id` at the classical grain — the sibling of
`pair_triangle_left` through the second marginal (`marginal2Ops`). -/
theorem pair_triangle_right (ρ : Mat Bool Bool) (h : IsDephasingInvariant ρ) :
    chanApply bit4As bitAs (marginal2Ops (α := Bool) (γ := Bool))
        (chanApply bitAs bitAs (copyOps (α := Bool)) ρ) = ρ := by
  rw [copy_counit_up_to_dephase_right, dephase_fixes_diagonal ρ h]

/-- **The triangle laws are laws of the SECTOR, not of CPM** — the diagonal
hypothesis is load-bearing, and the witness is §5's `|0⟩⟨1|`: the same composite
is not the state there. Stated as one conjunction so the pair cannot be read
without its restriction. -/
theorem triangles_hold_only_on_classical_grain :
    (∀ ρ : Mat Bool Bool, IsDephasingInvariant ρ →
        chanApply bit4As bitAs (traceOutOps Bool Bool)
            (chanApply bitAs bitAs (copyOps (α := Bool)) ρ) = ρ)
      ∧ (∀ ρ : Mat Bool Bool, IsDephasingInvariant ρ →
        chanApply bit4As bitAs (marginal2Ops (α := Bool) (γ := Bool))
            (chanApply bitAs bitAs (copyOps (α := Bool)) ρ) = ρ)
      ∧ (chanApply bit4As bitAs (traceOutOps Bool Bool)
            (chanApply bitAs bitAs (copyOps (α := Bool)) offDiag) ≠ offDiag) :=
  ⟨pair_triangle_left, pair_triangle_right, counit_fails_off_classical⟩

/-! ### 6.4 `IsClassical`: the sector is a subcategory -/

/-- A channel COMMUTES WITH THE DEPHASING when applying it commutes with
dephasing on both sides — read as an equality of ACTIONS (`ChanEq`), which is
the only equality the lane's Kraus lists support (two lists can present one map).
This is the morphism condition of the classical sector. -/
def IsClassical {κ : Type} (κs : List κ) (K : κ → Mat Bool Bool) : Prop :=
  ∀ ρ, chanApply bitAs κs K (chanApply bitAs bitAs dephaseOps ρ)
      = chanApply bitAs bitAs dephaseOps (chanApply bitAs κs K ρ)

/-- The dephasing is classical — `Ψ ∘ Ψ = Ψ` (`dephase_idem`), so the sector has
its own projection as a morphism. -/
theorem isClassical_dephase : IsClassical bitAs dephaseOps := by
  intro _
  rfl

/-- The identity is classical. -/
theorem isClassical_id : IsClassical [()] (idOps Bool) := by
  intro ρ
  rw [chanApply_idOps bitAs bitAs_nodup bitAs_complete,
    chanApply_idOps bitAs bitAs_nodup bitAs_complete]

/-- **The classical sector is CLOSED UNDER COMPOSITION** — it is a subcategory,
by `cpm_comp` and the two commuting hypotheses. -/
theorem isClassical_comp {κ μ : Type} (κs : List κ) (μs : List μ)
    (K : κ → Mat Bool Bool) (L : μ → Mat Bool Bool)
    (hK : IsClassical κs K) (hL : IsClassical μs L) :
    IsClassical (kronElems κs μs) (compOps bitAs K L) := by
  intro ρ
  rw [cpm_comp bitAs bitAs bitAs κs μs K L (chanApply bitAs bitAs dephaseOps ρ),
    cpm_comp bitAs bitAs bitAs κs μs K L ρ, hK ρ]
  exact hL (chanApply bitAs κs K ρ)

/-! ### 6.5 The classical objects are closed under `⊗`

The OBJECT's classical structure is a dephasing and a copy (a comonoid, §1 and
§5). Both are closed under the Kronecker product, each by `pair_tp` applied to
itself: the pair object carries the product basis, the product dephasing and the
product copy, and all three are CHANNELS. -/

/-- **The dephasing of the pair object is a channel**: `Ψ_{A⊗B} = Ψ_A ⊗ Ψ_B`. -/
theorem pairDephase_tp :
    IsTP bit4As bit4As (fun p : Bool × Bool => kron (dephaseOps p.1) (dephaseOps p.2)) :=
  pair_tp bitAs bitAs bitAs bitAs dephaseOps dephaseOps dephase_tp dephase_tp

/-- **The copy of the pair object is a channel**: `Δ_{A⊗B} = Δ_A ⊗ Δ_B`, on the
product basis (the target index is the nested `(A⊗A)⊗(B⊗B)`, which `kron_assoc`
identifies with `(A⊗B)⊗(A⊗B)`). -/
theorem pairCopy_tp :
    IsTP (kronElems bit4As bit4As) (kronElems bitAs bitAs)
      (fun p : Bool × Bool => kron (copyOps (α := Bool) p.1) (copyOps (α := Bool) p.2)) :=
  pair_tp bit4As bit4As bitAs bitAs (copyOps (α := Bool)) (copyOps (α := Bool)) copy_tp copy_tp
