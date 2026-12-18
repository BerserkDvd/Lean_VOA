/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.TypeACosetWAlgebra

/-!
Axiom audit for the identification of the diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` with the
Miura algebra `W_N` and with the Drinfeld–Sokolov reduction (audit probe; not part of
`lake build`).  Registered in `scripts/audit/run_axiom_audits.py` as the probe
`TypeACosetReduction`: every declaration below must depend on `propext`, `Classical.choice` and
`Quot.sound` only.
-/

-- The headlines: the coset is `W_N` and the Drinfeld–Sokolov reduction.
#print axioms VOA.DSSln.exists_cosetEquivW
#print axioms VOA.DSSln.exists_cosetEquivW_of_nonresonant
#print axioms VOA.DSSln.exists_cosetEquivW_of_re_pos
#print axioms VOA.DSSln.exists_cosetEquivW_of_arithmetic
#print axioms VOA.DSSln.exists_cosetEquivW_of_nonrational
#print axioms VOA.DSSln.exists_universalFactor_equivW
#print axioms VOA.DSSln.exists_cosetEquivDS
#print axioms VOA.DSSln.cosetEquivW
#print axioms VOA.DSSln.coe_cosetEquivW
#print axioms VOA.DSSln.cosetEquivW_vacuum
#print axioms VOA.DSSln.cosetEquivW_smul
#print axioms VOA.DSSln.cosetEquivW_grading
#print axioms VOA.DSSln.cosetEquivW_symm_grading
#print axioms VOA.DSSln.cosetEquivW_conformalVector
#print axioms VOA.DSSln.LowInjective
#print axioms VOA.DSSln.lowInjective_of_simple
#print axioms VOA.DSSln.lowInjective_of_complete
#print axioms VOA.DSSln.universalCoset_isSimple
#print axioms VOA.DSSln.lowResonances
#print axioms VOA.DSSln.lowResonances_finite
#print axioms VOA.DSSln.complete_of_notMem_lowResonances
#print axioms VOA.DSSln.complete_of_arithmetic
#print axioms VOA.DSSln.exceptionalLevels_finite
#print axioms VOA.DSSln.nonrational_shift
#print axioms VOA.DSSln.cosetW_injective
#print axioms VOA.DSSln.cosetW_mem_wSubmodule
#print axioms VOA.DSSln.exists_cosetW_eq_of_wSubmodule
#print axioms VOA.DSSln.wSubmodule_le_of_low
#print axioms VOA.DSSln.card_le_finrank_wSubmodule_inf
#print axioms VOA.DSSln.conformalVector_of_equiv

-- The map from the coset to the bosons.
#print axioms VOA.DSSln.cosetAlpha
#print axioms VOA.DSSln.cosetAlpha_rel
#print axioms VOA.DSSln.cosetAlpha_ne
#print axioms VOA.DSSln.cosetAlpha_inv
#print axioms VOA.DSSln.cosetVOA
#print axioms VOA.DSSln.cosetW
#print axioms VOA.DSSln.cosetW_vacuum
#print axioms VOA.DSSln.cosetW_smul
#print axioms VOA.DSSln.cosetW_mem_screeningKernel
#print axioms VOA.DSSln.cosetPhi
#print axioms VOA.DSSln.cosetPhi_vacuum
#print axioms VOA.DSSln.cosetPhi_mode
#print axioms VOA.DSSln.cosetPhi_mem_centred
#print axioms VOA.DSSln.cosetPhi_mem_screeningKernel
#print axioms VOA.DSSln.vop_cosetPhi
#print axioms VOA.DSSln.relOp_cosetPhi
#print axioms VOA.DSSln.cosetMiura
#print axioms VOA.DSSln.l1Cur
#print axioms VOA.DSSln.l1VOA
#print axioms VOA.DSSln.cosetData
#print axioms VOA.DSSln.cosetEmb
#print axioms VOA.DSSln.cosetEmb_Jhat
#print axioms VOA.DSSln.cosetEmb_closed
#print axioms VOA.DSSln.cosetEmb_mode
#print axioms VOA.DSSln.diagTen_cosetEmb
#print axioms VOA.DSSln.scrTen_cosetEmb

-- The level-one factor and the relative bosons.
#print axioms VOA.AffineGeneral.MatrixCurrent.relOp
#print axioms VOA.AffineGeneral.MatrixCurrent.relOp_mode
#print axioms VOA.AffineGeneral.MatrixCurrent.exists_relOp_of_killed
#print axioms VOA.AffineGeneral.MatrixCurrent.eq_zero_of_relOp
#print axioms VOA.AffineGeneral.MatrixCurrent.mem_gradingWN_of_relOp
#print axioms VOA.AffineGeneral.MatrixCurrent.dgOp_relOp_vac
#print axioms VOA.AffineGeneral.MatrixCurrent.scrJ_relOp
#print axioms VOA.AffineGeneral.MatrixCurrent.vop_eq_zero_of_scrTen
#print axioms VOA.AffineGeneral.MatrixCurrent.op_root_creOp
#print axioms VOA.AffineGeneral.MatrixCurrent.root_vac
#print axioms VOA.AffineGeneral.MatrixCurrent.fixed_of_lower
#print axioms VOA.AffineGeneral.MatrixCurrent.finrank_screeningKernel_one_le

-- The complex of a tensor product.
#print axioms VOA.DSSln.Data.tensorRight
#print axioms VOA.DSSln.Data.tensorRight_Q
#print axioms VOA.DSSln.Data.hypTen
#print axioms VOA.DSSln.Data.closed_decomp_ten
#print axioms VOA.DSSln.Data.exact_hatTen
#print axioms VOA.DSSln.Data.miuraTen_Q
#print axioms VOA.DSSln.Data.cohMiura
#print axioms VOA.DSSln.Data.cohMiura_eq
#print axioms VOA.DSSln.Data.cohMiura_exact
#print axioms VOA.DSSln.Data.cohMiura_mode
#print axioms VOA.DSSln.Data.cohMiura_mem_grading
#print axioms VOA.DSSln.Data.cohMiura_Jhat_diag
#print axioms VOA.DSSln.Data.lamTen_Q
#print axioms VOA.DSSln.Data.scrTen_cohMiura
#print axioms VOA.DSSln.scrTen
#print axioms VOA.DSSln.insertMid
#print axioms VOA.DSSln.insertMid_mode
#print axioms VOA.DSSln.Q_insertMid
#print axioms VOA.DSSln.Q_insertMid_eq_zero
#print axioms VOA.DSSln.Jhat_mode_insertMid
#print axioms VOA.KoszulSlots.ten_linearIndependent
#print axioms VOA.KoszulSlots.ten_span_eq_top
#print axioms VOA.KoszulSlots.sprod_ten_sub_mem

-- Vertex operators and the screening operators.
#print axioms VOA.HeisenbergN.linX
#print axioms VOA.HeisenbergN.gam
#print axioms VOA.HeisenbergN.gamZ
#print axioms VOA.HeisenbergN.shiftHom
#print axioms VOA.HeisenbergN.resMap
#print axioms VOA.HeisenbergN.vop
#print axioms VOA.HeisenbergN.vop_X_mul
#print axioms VOA.HeisenbergN.oscQ
#print axioms VOA.HeisenbergN.oscN_vop
#print axioms VOA.HeisenbergN.vop_nprod
#print axioms VOA.HeisenbergN.specializes_vop
#print axioms VOA.HeisenbergN.pairCharge
#print axioms VOA.HeisenbergN.screeningKernel
#print axioms VOA.HeisenbergN.exceptional
#print axioms VOA.HeisenbergN.exceptional_countable
#print axioms VOA.HeisenbergN.one_notMem_exceptional
#print axioms VOA.HeisenbergN.exceptionalAt
#print axioms VOA.HeisenbergN.exceptionalAt_finite
#print axioms VOA.HeisenbergN.exceptionalUpTo
#print axioms VOA.HeisenbergN.exceptionalUpTo_finite
#print axioms VOA.HeisenbergN.finite_finrank_screeningKernel_lt
#print axioms VOA.DSSln.scrCharge
#print axioms VOA.DSSln.scrCharge_eq_pairCharge
#print axioms VOA.DSSln.vop_wAlgebra_eq_zero
#print axioms VOA.DSSln.screeningKernel_eq_wSubmodule
#print axioms VOA.DSSln.finrank_screeningKernel_eq_card
#print axioms VOA.DSSln.Data.vop_miura_eq_zero
#print axioms VOA.DSSln.Data.lam_Q_one
#print axioms VOA.DSSln.Data.lam_Q_zero
#print axioms VOA.DSSln.Data.miura_mode
#print axioms VOA.DSSln.Data.scrInt_hatSpan
#print axioms VOA.Miura.wSubmodule

-- The condition on the level and the simplicity of the coset.
#print axioms VOA.AffineGeneral.MatrixCurrent.Nonresonant
#print axioms VOA.AffineGeneral.MatrixCurrent.nonresonant_of_re_pos
#print axioms VOA.AffineGeneral.MatrixCurrent.nonresonant_of_nonrational
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_of_projection_nonresonant
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.simple_coset_nonresonant
#print axioms VOA.AffineGeneral.MatrixCurrent.TraceFactor.universal_null_tests_nonresonant
