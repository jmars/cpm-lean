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
#print axioms C.neg_add_cancel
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

/-! ## STAGE 3 — ω, presheaves, ▷, and wall 2 as a theorem pair

Every theorem of `Cpm/Omega.lean`, `Cpm/Presheaf.lean`, `Cpm/Shift.lean` and
`Cpm/Tower.lean`. The two that carry the stage's claim are
`dagger_shift_commutes` (the pointwise 8/8) and `guarded_dagger_contravariant`
(the transposed-orientation theorem — never the forward square by fiat), with
`wall2_tower` as the concrete pair. -/

/-! ## Cpm/Omega.lean — ω, the index category -/
#print axioms omega_id
#print axioms omega_comp
#print axioms omega_id_left
#print axioms omega_id_right
#print axioms omega_comp_assoc
#print axioms omega_tick
#print axioms omega_shift_le
#print axioms omega_shift_le_iff
#print axioms omega_shift_id
#print axioms omega_shift_comp
#print axioms omega_shift_functor
#print axioms omegaShift_injective

/-! ## Cpm/Presheaf.lean — presheaves on ω valued in CPM, natural transformations -/
#print axioms msuml_singleton
#print axioms chanApply_idOps

/-! ## Cpm/Shift.lean — ▷, shift_functor / shift_naturality, and WALL 2 as a theorem pair -/
#print axioms shift_isPresheaf
#print axioms shift_idNT
#print axioms shift_compNT
#print axioms shift_functor
#print axioms shift_naturality
#print axioms dagger_shift_commutes
#print axioms guarded_dagger_contravariant

/-! ## Cpm/Tower.lean — the concrete presheaf, its natural transformation, the discard tower -/
#print axioms bitAs_nodup
#print axioms bitAs_complete
#print axioms bit4As_nodup
#print axioms bit4As_complete
#print axioms dephase_tp
#print axioms idBitOps_tp
#print axioms dephase_dagger
#print axioms dephase_idem
#print axioms chanApply_idBitOps
#print axioms chanApply_idBitOps_comp
#print axioms towerRes_tp
#print axioms towerRes_self
#print axioms towerRes_off
#print axioms towerRes_id
#print axioms towerRes_comp
#print axioms towerP_isPresheaf
#print axioms towerNT_square
#print axioms towerNT_natural
#print axioms towerNT_shift_natural
#print axioms discardFam_tp
#print axioms discardFam_guarded
#print axioms discardFam_transposed
#print axioms discardFam_dagger_not_tp
#print axioms wall2_tower

/-! ## Cpm/Fixpoint.lean — stage 4: the ω-chain colimit in [ωᵒᵖ, CPM], the
guarded fixpoint's unique productive solution, serialization, and the concrete
dephasing chain -/
#print axioms chainRes_tp
#print axioms chainRes_self
#print axioms chainRes_off
#print axioms idStep_comp
#print axioms chainRes_comp
#print axioms omega_chain_colimit
#print axioms chainRes_law
#print axioms chainP_isPresheaf
#print axioms colim_unique_gap
#print axioms colim_unique
#print axioms guard_prefix_stabilizes
#print axioms guard_guess_independent
#print axioms guard_fixpoint
#print axioms guard_fixpoint_unique
#print axioms guarded_fixpoint_unique
#print axioms serialization_semantic
#print axioms dephaseChain_idem
#print axioms dephase_colim
#print axioms dephase_colim_agrees_tower
#print axioms dephase_colim_levels_constant
#print axioms dephase_stream_stabilizes
#print axioms dephase_fixpoint_is_fixpoint
#print axioms dephase_fixpoint_unique
#print axioms stream_stabilizes

/-! ## Cpm/SO3.lean — the sl2 core of the SO(3) rung (U1)

`open Cpm` so the audit names stay bare: gate rule 5 matches a line of the
form `#print axioms <name>` with no namespace prefix, and the theorems of
`Cpm/SO3.lean` are declared inside `namespace Cpm` (the names
`handoff-so3-plan` §5 fixes).
-/

open Cpm

#print axioms fin2_cases
#print axioms fin2_eq
#print axioms sl2_comm_ef
#print axioms sl2_comm_he
#print axioms sl2_comm_hf
#print axioms symL_dim
#print axioms symLpred_val
#print axioms symLsucc_val
#print axioms symLpred_succ
#print axioms symLsucc_pred
#print axioms symLsucc_val_int
#print axioms symLpred_val_int
#print axioms sl2E_act_apply
#print axioms sl2E_act_last
#print axioms sl2F_act_apply
#print axioms sl2F_act_first
#print axioms cpm_sub_mul
#print axioms cpm_zero_sub_mul
#print axioms cpm_sub_mul_zero
#print axioms cpm_add_mul
#print axioms cpm_neg_add_mul
#print axioms sl2_key
#print axioms sl2_key_ef
#print axioms sl2_key_ef_last
#print axioms sl2_key_ef_first
#print axioms sl2_key_he
#print axioms sl2_key_hf
#print axioms sl2_rep_comm_ef
#print axioms sl2_rep_comm_he
#print axioms sl2_rep_comm_hf

/-! ## Cpm/SO3.lean — the headline and its falsifier (U2 at `l = 3`, U3 for every `l`)

`sl2_irred` (every rung `SymL l` is irreducible under the full sl2) and
`so2_lines` (under the Cartan alone it splits into its weight lines), with the
`l = 3` instances `sl2_irred_7`/`so2_lines_7` the earlier state landed, plus the
vector-space, truncation and kill-step lemmas they rest on. Same `open Cpm` as
above, for rule 5's regex.
-/

#print axioms vsmul_one
#print axioms vsmul_mul
#print axioms ofRat_mul
#print axioms ofRat_one
#print axioms ofRat_zero
#print axioms vsmul_ofRat_inv
#print axioms C_one_ne_zero
#print axioms ofRat_ne_zero
#print axioms ofRat_mul_eq_zero
#print axioms ofRat_mul_ne_zero
#print axioms rat_sub_ne_zero
#print axioms normSq_ne_zero
#print axioms exists_coord_ne_zero
#print axioms mono_ne_zero
#print axioms trunc_zero
#print axioms trunc_succ
#print axioms trunc_mem
#print axioms trunc_full
#print axioms wL_distinct
#print axioms wL_sub_ne_zero
#print axioms sl2E_act_mono
#print axioms sl2F_act_mono
#print axioms sl2Raise_ne_zero
#print axioms natCast_ne_zero
#print axioms add_mul_C
#print axioms ofRat_add_neg
#print axioms hkill_coord
#print axioms hkill_self
#print axioms hkill_ne_zero
#print axioms hkill_eq_zero_coord
#print axioms hkill_mem
#print axioms mono_step_down
#print axioms mono_step_up
#print axioms mono_all
#print axioms sl2_spread
#print axioms sl2_irred
#print axioms sl2_irred_7
#print axioms other_ne
#print axioms so2_lines
#print axioms so2_lines_7
#print axioms so2_line_not_sl2

/-! ## Cpm/Colimit.lean — the ω-chain universal property and finite coproducts -/
#print axioms blockOps_tp
#print axioms blockOps_tp_inl
#print axioms blockOps_tp_inr
#print axioms block_dephase_tp
#print axioms cocone_factors
#print axioms cocone_triangle
#print axioms cocone_gap
#print axioms cocone_unique
#print axioms copair_apply_blkDiag
#print axioms copair_apply_blkDiagR
#print axioms copair_comp_injL
#print axioms copair_comp_injR
#print axioms copair_dephase_comp_injL
#print axioms copair_dephase_tp
#print axioms copair_tp
#print axioms copair_tp_inl
#print axioms copair_tp_inr
#print axioms cpm_coproducts_not_products
#print axioms dephase_colim_cocone_natural
#print axioms half_zero_left
#print axioms half_zero_right
#print axioms injL_apply
#print axioms injL_mcomp
#print axioms injL_mcomp_zero
#print axioms injL_tp
#print axioms injL_tp_sum_inl
#print axioms injR_apply
#print axioms injR_mcomp
#print axioms injR_mcomp_zero
#print axioms injR_tp
#print axioms injR_tp_sum_inr
#print axioms kSandwich_copair_inl
#print axioms kSandwich_copair_inl_of_inr
#print axioms kSandwich_copair_inr
#print axioms kSandwich_copair_inr_of_inl
#print axioms matId_inl
#print axioms matId_inr
#print axioms matId_mixed_l
#print axioms matId_mixed_r
#print axioms omega_chain_colimit_up
#print axioms one_ne_zero_C
#print axioms proj_not_tp
#print axioms sumAs_complete
#print axioms sumAs_nodup
#print axioms sumL_blkDiagR_inl
#print axioms sumL_blkDiagR_inr
#print axioms sumL_blkDiag_inl
#print axioms sumL_blkDiag_inr
#print axioms sumL_map_sumAs
#print axioms tpSum_zero_left
#print axioms tpSum_zero_right

/-! ## Cpm/Graded.lean — growing-space chains (U3) -/

#print axioms chanApply_singleton
#print axioms growBasis_complete
#print axioms growBasis_nodup
#print axioms growCast_val
#print axioms growChain_isLaw
#print axioms growContra_not_tp
#print axioms grow_dim
#print axioms grow_dim_strict
#print axioms grow_delta
#print axioms growRes_action
#print axioms growRes_comp
#print axioms growRes_self
#print axioms growRes_self_action
#print axioms growRes_tp
#print axioms growTick_tp
#print axioms grow_chain_colimit_grain
#print axioms grow_unbounded
#print axioms kSandwich_comp

/-! ## Cpm/GrowColim.lean — the levelwise colimit of a growing ω-chain (U4) -/

#print axioms growCoconeFactor_nat
#print axioms growCoconeLeg_stab
#print axioms growCocone_factors
#print axioms growCocone_unique
#print axioms growColimLeg_nat
#print axioms growColimLeg_self
#print axioms growColimLeg_tp
#print axioms growColim_dim
#print axioms growColim_isLaw
#print axioms growColim_not_contra
#print axioms growColim_obj
#print axioms growRes_zero_col
#print axioms growStage_isLaw
#print axioms grow_chain_colimit
#print axioms stgIdx_stab
#print axioms stgObj_stab
#print axioms stgStep_comp
#print axioms stgStep_tp

/-! ## Cpm/Exponential.lean — the linear arrow as the Choi hom-object (W1/A1) -/

#print axioms currying_not_tp
#print axioms currying_tp_matrix
#print axioms eval_computes
#print axioms eval_not_tp
#print axioms eval_not_tp_general
#print axioms eval_tp_entry
#print axioms homPoint_isSumSq
#print axioms idK_tp
#print axioms sumL_kronElems
#print axioms zero_ne_one_C

/-! ## Cpm/Classical.lean — the duplicable (classical) sector (W1 leg B) -/

#print axioms copy_tp
#print axioms copy_no_measure_not_tp
#print axioms discard_is_trace_out
#print axioms discard_one_kraus_not_tp
#print axioms marginal1_tp
#print axioms marginal2_tp
#print axioms classical_pair_has_tp_projections
#print axioms copy_ne_tensor_square
#print axioms copy_counit_up_to_dephase_left
#print axioms copy_counit_up_to_dephase_right
#print axioms counit_fails_off_classical

/-! ## Cpm/Classical.lean §6 — the product's universal property at the classical grain (W1/B2) -/

#print axioms conj_mul_entry
#print axioms tpSum_kron
#print axioms matId_kron
#print axioms pair_tp
#print axioms pair_coproduct_not_tp
#print axioms copy_not_unital
#print axioms pairing_tp
#print axioms dephase_fixes_diagonal
#print axioms pair_triangle_left
#print axioms pair_triangle_right
#print axioms triangles_hold_only_on_classical_grain
#print axioms isClassical_dephase
#print axioms isClassical_id
#print axioms isClassical_comp
#print axioms pairDephase_tp
#print axioms pairCopy_tp

/-! ## Cpm/Denote.lean — the data-only type→object record (W1/C1) -/

#print axioms basis_unit
#print axioms basis_content
#print axioms basis_knower
#print axioms basis_prod
#print axioms basis_hom
#print axioms denote_unit
#print axioms denote_tensor
#print axioms denote_arrow
#print axioms denote_knower_classical
#print axioms denote_knower_copy
#print axioms denote_content_not_classical
#print axioms denote_prod_copy_tp
#print axioms denote_guarded_stream
#print axioms denote_sound
#print axioms record_is_data_only
