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

/-! ## Cpm/Kraus.lean — Kraus-primary channels, composition, TP closure -/
#print axioms msuml_apply
#print axioms list_map_map
#print axioms map_map_apply
#print axioms sumL_mul_sumL
#print axioms sumL_map_kronElems_flat
#print axioms msuml_map_kronElems
#print axioms msuml_map_congr
#print axioms mcomp_msuml
#print axioms msuml_mcomp
#print axioms mul_delta
#print axioms conj_delta
#print axioms isPSD_to_isSumSq
#print axioms isSumSq_add
#print axioms sandwich_matId_entry
#print axioms sandwich_matId
#print axioms mcomp_sandwich
#print axioms sandwich_assoc
#print axioms dagger_sandwich_assoc
#print axioms tpSum_eq_msuml
#print axioms msuml_comm
#print axioms msuml_pull
#print axioms cpm_comp
#print axioms chan_comp_assoc
#print axioms comp_id_left
#print axioms comp_id_right
#print axioms id_channel
#print axioms msuml_mcomp_const_left
#print axioms msuml_mcomp_const_right
#print axioms msuml_dagger_assoc
#print axioms msuml_map_dagger_assoc
#print axioms msuml_map_id_left
#print axioms tp_comp

/-! ## Cpm/Choi.lean — the Choi matrix, partial trace, effects -/
#print axioms kraus_choi_form
#print axioms conjMat_conjMat
#print axioms conjMat_matId
#print axioms partial_trace
#print axioms trace_preserving_iff
#print axioms neg_add_cancel
#print axioms sub_mul_sub
#print axioms matId_kron_apply
#print axioms msub_matId_kron
#print axioms isSumSq_kron
#print axioms isSumSq_matId
#print axioms effect_tensor

/-! ## Cpm/CPM.lean — channel dagger, trace_out / prepare(I), concrete channels -/
#print axioms chan_dagger_dagger
#print axioms chan_dagger_comp
#print axioms tpSum_dagger_eq
#print axioms chan_dagger_tp_iff_unital
#print axioms one_add_one_ne_one
#print axioms delta_flip
#print axioms trace_out_inner
#print axioms trace_out_tp
#print axioms trace_out_dagger_eq_prepare
#print axioms prepare_unital
#print axioms bit_nodup
#print axioms bit_complete
#print axioms bit_swap_tp
#print axioms bit_trace_out_tp
#print axioms prepare_not_tp
#print axioms trace_out_dagger_eq_prepare_unit
