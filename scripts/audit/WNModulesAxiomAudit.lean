/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNTwoLabelCount
import VOA.Examples.WNTwoLabelIrreducible

/-!
Axiom audit for the modules of the Miura algebra `W_N` on free fields (audit probe; not
part of `lake build`).  Registered in `scripts/audit/run_axiom_audits.py` as the probe
`WNModules`: every declaration below must depend on `propext`, `Classical.choice` and
`Quot.sound` only.
-/

-- `VOA/Examples/EvenJacobi.lean`
#print axioms VOA.Sl2SemiInfinite.TranslationCovariant.even_jacobi_sum
#print axioms VOA.Sl2SemiInfinite.TranslationCovariant.skew_sum

-- `VOA/Examples/FockFamilies.lean`
#print axioms VOA.Miura.goodModes_word

-- `VOA/Examples/FockIntertwiner.lean`
#print axioms VOA.Miura.fockInt
#print axioms VOA.Miura.fockInt_one

-- `VOA/Examples/FockShift.lean`
#print axioms VOA.Miura.fock_add_mode

-- `VOA/Examples/LevelOneExtremal.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.exists_relOp_of_weight
#print axioms VOA.AffineGeneral.MatrixCurrent.relOp_fockCur

-- `VOA/Examples/LevelOneHighest.lean`
#print axioms VOA.DSSln.exists_degenerate_of_flowHighest
#print axioms VOA.DSSln.finrank_flowHighest_le
#print axioms VOA.HeisenbergN.vop_neg

-- `VOA/Examples/LiProducts.lean`
#print axioms VOA.LiOp.sum_divS_tw
#print axioms VOA.LiOp.tw_jacobi

-- `VOA/Examples/MiuraDuality.lean`
#print axioms VOA.HeisenbergN.scaleN
#print axioms VOA.Miura.coe_dualEquiv
#print axioms VOA.Miura.dualDegenerate
#print axioms VOA.Miura.dualDegenerateEquiv
#print axioms VOA.Miura.dualDegenerateModule
#print axioms VOA.Miura.dualDegenerateModule_irreducible
#print axioms VOA.Miura.dualEquiv
#print axioms VOA.Miura.dualEquiv_conformalVector
#print axioms VOA.Miura.dualEquiv_isVOAHom
#print axioms VOA.Miura.dualParam

-- `VOA/Examples/MiuraFock.lean`
#print axioms VOA.Miura.fock
#print axioms VOA.Miura.fock_currentStateN
#print axioms VOA.Miura.momState
#print axioms VOA.Miura.screening_intertwines

-- `VOA/Examples/WNCharacter.lean`
#print axioms VOA.Miura.finrank_degenerate_eq_character
#print axioms VOA.Miura.finrank_degenerate_zero
#print axioms VOA.Miura.genCount
#print axioms VOA.Miura.oscCount

-- `VOA/Examples/WNConformalWeight.lean`
#print axioms VOA.Miura.confWeight
#print axioms VOA.Miura.conformal_mode_one

-- `VOA/Examples/WNDegenerate.lean`
#print axioms VOA.Miura.degenerate
#print axioms VOA.Miura.degenerateModule
#print axioms VOA.Miura.degenerateModule_mode
#print axioms VOA.Miura.gen_top_mode
#print axioms VOA.Miura.momentum
#print axioms VOA.Miura.one_mem_degenerate
#print axioms VOA.Miura.sum_hwCoeff

-- `VOA/Examples/WNFusion.lean`
#print axioms VOA.Miura.exists_solution
#print axioms VOA.Miura.fusion_left
#print axioms VOA.Miura.fusion_right
#print axioms VOA.Miura.wInt
#print axioms VOA.Miura.wInt_centred

-- `VOA/Examples/WNGeneric.lean`
#print axioms VOA.Miura.exists_countable_irreducible

-- `VOA/Examples/WNHighestWeight.lean`
#print axioms VOA.Miura.hwChar
#print axioms VOA.Miura.hwChar_eq_iff
#print axioms VOA.Miura.hwChar_gen
#print axioms VOA.Miura.hwChar_mode_one

-- `VOA/Examples/WNLevelOne.lean`
#print axioms VOA.Miura.degenerate_zero_eq_bot
#print axioms VOA.Miura.exists_modes_degenerate_zero

-- `VOA/Examples/WNTwoLabelCount.lean`
#print axioms VOA.Miura.degenerateCount
#print axioms VOA.Miura.sum_degenerate_eq
#print axioms VOA.Miura.twoLabelCount
#print axioms VOA.Miura.twoLabelCount_comm

-- `VOA/Examples/WNTwoLabelGeneration.lean`
#print axioms VOA.Miura.conformal_mode_centred
#print axioms VOA.Miura.eq_fundamental_of_bound
#print axioms VOA.Miura.tInt_mem_of_bound

-- `VOA/Examples/WNTwoLabelIrreducible.lean`
#print axioms VOA.Miura.FundamentalBound
#print axioms VOA.Miura.one_mem_of_ne_bot
#print axioms VOA.Miura.twoLabelModule_irreducible

-- `VOA/Examples/WNTwoLabels.lean`
#print axioms VOA.Miura.scaleN_mem_twoLabel
#print axioms VOA.Miura.twoLabelModule
#print axioms VOA.Miura.twoLabelMomentum
#print axioms VOA.Miura.twoLabelSub
#print axioms VOA.Miura.twoLabelSub_zero_left
#print axioms VOA.Miura.twoLabelSub_zero_right
#print axioms VOA.WeakModule.Submodule'.generated

-- `VOA/Modules/ThreePoint.lean`
#print axioms VOA.WeakIntertwiner.block_left
#print axioms VOA.WeakIntertwiner.block_right
#print axioms VOA.WeakModule.C1Span
#print axioms VOA.WeakModule.C1Span.eq_zero
#print axioms VOA.WeakModule.C1Span.selection
#print axioms VOA.WeakModule.Rel
#print axioms VOA.WeakModule.binMode
#print axioms VOA.leftRule
#print axioms VOA.rightRule

-- `VOA/Modules/WeakIntertwiner.lean`
#print axioms VOA.WeakIntertwiner
#print axioms VOA.WeakIntertwiner.ofIntertwiningOperator
#print axioms VOA.WeakIntertwiner.span
#print axioms VOA.WeakIntertwiner.vecStab

-- `VOA/Representation/MatrixCharacter.lean`
#print axioms VOA.TypeAWeyl.Action.Irreducible.sum_character_fun

-- `VOA/Representation/MatrixWeylMultiplicity.lean`
#print axioms VOA.TypeAWeyl.Action.Stable.finrank_highest
#print axioms VOA.TypeAWeyl.Action.Stable.finrank_lowest

-- `VOA/Representation/MatrixWeylSymmetry.lean`
#print axioms VOA.TypeAWeyl.Action.Stable.finrank_space_perm
