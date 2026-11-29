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
  duplicable knower. That is the whole of the product claim: the product's
  UNIVERSAL PROPERTY on the classical subsector (the triangle laws, `pair_tp`,
  `tpSum_kron`, and the `IsClassical` closure) is unit B2 and is NOT claimed
  here. Over QUANTUM objects the sector has none: `copy_ne_tensor_square`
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
  of objects that CARRY a basis, and they are projections in the MARGINAL sense —
  the product's universal property on that sub-sector is B2, not in this file. The
  comonoid's co-counit law holds only UP TO DEPHASING
  (`copy_counit_up_to_dephase_left/right`), and `counit_fails_off_classical`
  exhibits a state where it is not the identity — which is the measured reason
  the classical sector must be restricted to the dephasing-invariant channels.
  Nor is a Frobenius algebra claimed: coassociativity and the multiplication are
  NOT in this file.
-/
import Cpm.Colimit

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
marginals ARE the projections; the product's universal property is B2 and is not
claimed here. `A ⊕ B` (block sum) is a coproduct, and its projection is not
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
