/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnDegenerate
import VOA.Examples.DSSlnWeylDuality
import VOA.Examples.TypeACosetTwoLabelReduction
import VOA.Examples.TypeACosetWNModules
import VOA.Examples.WNDualCharacter

/-!
Axiom audit for the coset construction of the modules of `W_N` and its comparison with free fields and with the
Drinfeld–Sokolov reductions (audit probe; not
part of `lake build`).  Registered in `scripts/audit/run_axiom_audits.py` as the probe
`CosetModules`: every declaration below must depend on `propext`, `Classical.choice` and
`Quot.sound` only.
-/

-- `VOA/AffineGeneral/CurrentTwist.lean`
#print axioms VOA.AffineGeneral.simpleTwist
#print axioms VOA.AffineGeneral.vacuumTwist

-- `VOA/AffineGeneral/WeylPairing.lean`
#print axioms VOA.AffineGeneral.weylPairing
#print axioms VOA.AffineGeneral.weylPairing_contravariant
#print axioms VOA.AffineGeneral.weylPairing_injective

-- `VOA/Core/GradedComparison.lean`
#print axioms VOA.GradedCount.range_eq_of_degree

-- `VOA/Examples/ChevalleyDual.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.chevalleyDual
#print axioms VOA.AffineGeneral.MatrixCurrent.chevalleyDual_irreducible
#print axioms VOA.AffineGeneral.MatrixCurrent.exists_chevalleyDual_highest
#print axioms VOA.AffineGeneral.MatrixCurrent.exists_contravariant_form

-- `VOA/Examples/ChevalleyInvolution.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.chevalley

-- `VOA/Examples/DSSlnDegenerate.lean`
#print axioms VOA.DSSln.ShiftedReduction
#print axioms VOA.DSSln.shiftedReductionModule
#print axioms VOA.DSSln.shiftedReductionModule_irreducible_and_equiv
#print axioms VOA.DSSln.shiftedReductionModule_mode

-- `VOA/Examples/DSSlnDuality.lean`
#print axioms VOA.DSSln.exists_dsDualEquiv

-- `VOA/Examples/DSSlnInducedCoefficients.lean`
#print axioms VOA.DSSln.Data.Induced.exactTen
#print axioms VOA.DSSln.Data.Induced.exists_repTen
#print axioms VOA.DSSln.Data.Induced.tensorRight

-- `VOA/Examples/DSSlnInducedCoefficientsMiura.lean`
#print axioms VOA.DSSln.Data.Induced.Weights.closedMiura_mode
#print axioms VOA.DSSln.Data.Induced.Weights.exact_of_closedMiura
#print axioms VOA.DSSln.Data.Induced.closedMiura

-- `VOA/Examples/DSSlnTensorNatural.lean`
#print axioms VOA.DSSln.Data.cohMiura_map

-- `VOA/Examples/DSSlnTwoLabels.lean`
#print axioms VOA.DSSln.exists_miura_weylReduction
#print axioms VOA.DSSln.weylReductionModule_dual
#print axioms VOA.DSSln.weylReductionModule_twoLabel

-- `VOA/Examples/DSSlnWeylDuality.lean`
#print axioms VOA.DSSln.existsUnique_dual_state
#print axioms VOA.DSSln.exists_weylReduction_duality

-- `VOA/Examples/EmbeddedModule.lean`
#print axioms VOA.WeakModule.ofEmbedding

-- `VOA/Examples/GhostAugmentation.lean`
#print axioms VOA.ComplexFermion.exists_augmentation
#print axioms VOA.DSSln.mem_upperImage_of_exact

-- `VOA/Examples/LevelOneFlowPairing.lean`
#print axioms VOA.DSSln.l1Flow_contravariant
#print axioms VOA.DSSln.l1Pairing

-- `VOA/Examples/LevelOneFockAction.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.ext_fock_mode_fock

-- `VOA/Examples/LevelOneModuleAction.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.fock_mode_of_currents
#print axioms VOA.WeakModule.IntertwinedBy.creation

-- `VOA/Examples/MatrixHighestForm.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.IntegralGrading.eq_zero_of_highest
#print axioms VOA.AffineGeneral.MatrixCurrent.IntegralGrading.pairing_eq_zero

-- `VOA/Examples/MatrixSingularVectors.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.IntegralGrading.isCompl_singular
#print axioms VOA.AffineGeneral.MatrixCurrent.finrank_highest_eigenspace

-- `VOA/Examples/TensorCurrentPairing.lean`
#print axioms VOA.invariants_le_iSup
#print axioms VOA.map_twist_mem_invariants
#print axioms VOA.tenL1_mem_invariants
#print axioms VOA.tenPairing_annihilator_invariants
#print axioms VOA.tenPairing_tensor_op

-- `VOA/Examples/TypeACosetCoefficients.lean`
#print axioms VOA.DSSln.SecondFactor.emb_closed

-- `VOA/Examples/TypeACosetEnergy.lean`
#print axioms VOA.DSSln.cosetVector

-- `VOA/Examples/TypeACosetIrrational.lean`
#print axioms VOA.DSSln.CosetIsW
#print axioms VOA.DSSln.coset_isW
#print axioms VOA.DSSln.exists_cosetEquivDS_of_irrational
#print axioms VOA.DSSln.exists_cosetEquivW_of_irrational

-- `VOA/Examples/TypeACosetModules.lean`
#print axioms VOA.DSSln.SecondFactor.miura_map
#print axioms VOA.DSSln.baseFactor
#print axioms VOA.DSSln.modFactor

-- `VOA/Examples/TypeACosetTwoLabelDimension.lean`
#print axioms VOA.DSSln.range_weylPhi_of_pairing
#print axioms VOA.Miura.finrank_twoLabelSub

-- `VOA/Examples/TypeACosetTwoLabelImage.lean`
#print axioms VOA.DSSln.exists_weylPhiEquiv
#print axioms VOA.DSSln.range_weylPhi

-- `VOA/Examples/TypeACosetTwoLabelPieces.lean`
#print axioms VOA.DSSln.exists_weylPhi_one
#print axioms VOA.DSSln.twoLabelSub_le_range

-- `VOA/Examples/TypeACosetTwoLabelReduction.lean`
#print axioms VOA.DSSln.existsUnique_reduction_state
#print axioms VOA.DSSln.exists_multiplicity_equiv_weylReduction

-- `VOA/Examples/TypeACosetTwoLabels.lean`
#print axioms VOA.DSSln.CosetWeylMult
#print axioms VOA.DSSln.IsCosetWeylDecomposition
#print axioms VOA.DSSln.cosetTwoLabel
#print axioms VOA.DSSln.cosetWeylMultModule
#print axioms VOA.DSSln.cosetWeylMultModule_irreducible
#print axioms VOA.DSSln.cosetWeylMultModule_mode
#print axioms VOA.DSSln.exists_cosetWeylDecomposition
#print axioms VOA.DSSln.exists_irreducible_family
#print axioms VOA.DSSln.nonempty_cosetWeylEquiv

-- `VOA/Examples/TypeACosetWNModules.lean`
#print axioms VOA.DSSln.IsCosetDecomposition
#print axioms VOA.DSSln.cosetAct_tmul
#print axioms VOA.DSSln.cosetDiag
#print axioms VOA.DSSln.cosetModule
#print axioms VOA.DSSln.cosetMultModule
#print axioms VOA.DSSln.cosetMultModule_irreducible
#print axioms VOA.DSSln.exists_cosetDecomposition
#print axioms VOA.DSSln.nonempty_cosetMultEquiv

-- `VOA/Examples/TypeACosetWeylAction.lean`
#print axioms VOA.DSSln.SecondFactor.op_weylAct
#print axioms VOA.DSSln.SecondFactor.weylAct

-- `VOA/Examples/TypeACosetWeylComplex.lean`
#print axioms VOA.DSSln.SecondFactor.weylEmb_mem

-- `VOA/Examples/TypeACosetWeylCount.lean`
#print axioms VOA.DSSln.finrank_weylMultiplicity
#print axioms VOA.DSSln.isCompl_flowWeylDiag

-- `VOA/Examples/TypeACosetWeylEnergy.lean`
#print axioms VOA.DSSln.flowWeylDiag_grading
#print axioms VOA.DSSln.weylCosetAct_cosetVector

-- `VOA/Examples/TypeACosetWeylModule.lean`
#print axioms VOA.DSSln.cosetWeylAct
#print axioms VOA.DSSln.cosetWeylAct_tmul
#print axioms VOA.DSSln.cosetWeylModule
#print axioms VOA.DSSln.cosetWeylModule_mode

-- `VOA/Examples/TypeACosetWeylMultiplicity.lean`
#print axioms VOA.DSSln.weylImage_cosetAct
#print axioms VOA.DSSln.weylMultiplicity

-- `VOA/Examples/TypeACosetWeylPairing.lean`
#print axioms VOA.DSSln.eq_zero_of_weylFlowPairing
#print axioms VOA.DSSln.weylFlowPairing
#print axioms VOA.DSSln.weylFlowPairing_annihilator

-- `VOA/Examples/TypeACosetWeylPolynomial.lean`
#print axioms VOA.DSSln.mem_image_of_weylImage
#print axioms VOA.DSSln.weylPhi
#print axioms VOA.DSSln.weylPhi_cosetAct

-- `VOA/Examples/WNDualCharacter.lean`
#print axioms VOA.Miura.finrank_degenerate_eq_character_of_irrational
#print axioms VOA.Miura.finrank_dualDegenerate_eq_character

-- `VOA/Examples/WNJointKernel.lean`
#print axioms VOA.Miura.degenerateModule_irreducible_of_irrational
#print axioms VOA.Miura.dualDegenerateModule_irreducible_of_irrational
#print axioms VOA.Miura.twoLabelSub_eq_degenerate
#print axioms VOA.Miura.twoLabelSub_eq_dualDegenerate

-- `VOA/Examples/WNTwoLabelHighest.lean`
#print axioms VOA.Miura.finrank_highest_tensor_flow

-- `VOA/Modules/ContravariantPairing.lean`
#print axioms VOA.Contravariant
#print axioms VOA.OrdVModule.ofEnergy
#print axioms VOA.contravariant_of_generators

-- `VOA/Modules/ContravariantTensor.lean`
#print axioms VOA.tenPairing_act
#print axioms VOA.tenPairing_annihilator

-- `VOA/Modules/PairingDuality.lean`
#print axioms VOA.eq_zero_of_annihilates

-- `VOA/Representation/MatrixTensor.lean`
#print axioms VOA.TypeAWeyl.Action.Irreducible.finrank_highest_tensor
