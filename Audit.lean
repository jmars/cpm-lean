/-
  Audit.lean — the axiom audit (run by scripts/cpm-check.sh, NOT part of the
  library build).

  Rules:
  - every public theorem of `Cpm/*.lean` appears here: a declaration the audit
    does not know about is a declaration the gate's axiom bans cannot see
    (gate rule 5 checks this mechanically, in both directions);
  - the allowlist is {propext, Quot.sound, Classical.choice}; `sorryAx` and
    `Lean.ofReduceBool` are banned outright (gate rule 4);
  - `Classical.choice` is ALLOWED but not free: PLAN.md §5 asked for
    {propext, Quot.sound} only, and that is unattainable over these scalars —
    MEASURED, every core `Rat` algebra lemma (`Rat.add_assoc`,
    `Rat.mul_comm`, `Rat.le_total`, ...) carries `Classical.choice`, so every
    theorem about ℚ[i] inherits it. The stage-1 report records this as a plan
    defect for the human; the gate prints how many theorems are choice-free
    so the claim stays inspectable.
-/
import Cpm

/-! ## Cpm/C.lean — the scalars ℂ over ℚ -/

#print axioms C.rat_neg_mul_neg
#print axioms C.rat_mul_left_comm
#print axioms C.ext
#print axioms C.add_comm
#print axioms C.add_assoc
#print axioms C.add_zero
#print axioms C.zero_add
#print axioms C.add_left_comm
#print axioms C.mul_comm
#print axioms C.mul_assoc
#print axioms C.mul_left_comm
#print axioms C.mul_one
#print axioms C.one_mul
#print axioms C.mul_zero
#print axioms C.zero_mul
#print axioms C.mul_add
#print axioms C.add_mul
#print axioms C.neg_add
#print axioms C.neg_neg
#print axioms C.neg_mul
#print axioms C.mul_neg
#print axioms C.neg_zero
#print axioms C.sub_eq_add_neg
#print axioms C.add_neg_cancel
#print axioms C.conj_conj
#print axioms C.conj_mul
#print axioms C.conj_add
#print axioms C.conj_neg
#print axioms C.conj_zero
#print axioms C.conj_one
#print axioms C.mul_self_nonneg
#print axioms C.normSq_nonneg
#print axioms C.conj_mul_self
#print axioms C.isNonneg_add
#print axioms C.isNonneg_zero

/-! ## Cpm/Mat.lean — matrices, sums, composition, tensor, trace -/
#print axioms sumL_nil
#print axioms sumL_cons
#print axioms sumL_append
#print axioms sumL_map_congr
#print axioms sumL_map_eq_zero
#print axioms sumL_map_add
#print axioms sumL_map_mul_left
#print axioms sumL_map_mul_right
#print axioms sumL_comm
#print axioms sumL_map_flatMap
#print axioms sumL_map_kronElems
#print axioms sumL_isNonneg
#print axioms sumL_isNonneg_map
#print axioms sumL_map_ite
#print axioms matId_mul_apply
#print axioms mul_matId_apply
#print axioms comp_assoc
#print axioms id_left
#print axioms id_right
#print axioms kron_assoc
#print axioms trace_kron

/-! ## Cpm/Dagger.lean — the dagger, Hermitian and PSD predicates -/
#print axioms conj_sumL
#print axioms sumL_map_conj
#print axioms dagger_dagger
#print axioms dagger_id
#print axioms dagger_comp
#print axioms dagger_kron
#print axioms trace_dagger
#print axioms hermitian_dagger
#print axioms psd_kron
#print axioms psd_trace_nonneg

/-! ## Cpm/Instance.lean — the concrete Fin-2 inhabitant -/
#print axioms fin2_nodup
#print axioms fin2_complete
#print axioms hadamard_00
#print axioms hadamard_11
#print axioms swap_00
#print axioms swap_01
#print axioms hadamard_dagger_dagger
#print axioms hadamard_swap_dagger_comp
#print axioms hadamard_id_left
#print axioms hadamard_swap_trace_kron
#print axioms identity_isPSD
#print axioms identity_trace_nonneg
