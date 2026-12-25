/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedInjective
import VOA.Examples.DSSlnWeylCharacter
import VOA.Examples.WNTwoLabelProducts

/-!
Axiom audit for the Drinfeld–Sokolov reductions of the Weyl modules of affine `𝔰𝔩_N` with shifted characters (audit probe; not
part of `lake build`).  Registered in `scripts/audit/run_axiom_audits.py` as the probe
`WeylModuleReduction`: every declaration below must depend on `propext`, `Classical.choice` and
`Quot.sound` only.
-/

-- `VOA/Core/DepthFiltration.lean`
#print axioms VOA.DepthFiltration.exists_preimage

-- `VOA/Core/GradedFamilies.lean`
#print axioms VOA.GradedFamilies.linearIndependent

-- `VOA/Core/KoszulSlotsFiltered.lean`
#print axioms VOA.KoszulSlots.FilteredHyp.exact_of_ne_zero

-- `VOA/Core/KoszulSlotsShift.lean`
#print axioms VOA.KoszulSlots.shift_linearIndependent
#print axioms VOA.KoszulSlots.shift_span_eq_top

-- `VOA/Core/LetterMonomials.lean`
#print axioms VOA.LetterMonomials.exists_relabel
#print axioms VOA.LetterMonomials.sorted_prod

-- `VOA/Core/TensorHom.lean`
#print axioms VOA.TensorVA.rTensor_tenY

-- `VOA/Examples/DSSlnEnergy.lean`
#print axioms VOA.DSSln.Data.Stress.depth_zero_of_closed

-- `VOA/Examples/DSSlnGhostNumber.lean`
#print axioms VOA.DSSln.Data.hatCohEquiv

-- `VOA/Examples/DSSlnGhostOne.lean`
#print axioms VOA.DSSln.Data.Stress.closed_le
#print axioms VOA.DSSln.Data.Stress.exact_of_depth_ne
#print axioms VOA.DSSln.Data.Stress.exact_of_lam

-- `VOA/Examples/DSSlnHom.lean`
#print axioms VOA.DSSln.Data.Hom
#print axioms VOA.DSSln.Data.Hom.ι_Q

-- `VOA/Examples/DSSlnInduced.lean`
#print axioms VOA.DSSln.Data.Induced
#print axioms VOA.DSSln.Data.Induced.Q_mem_hatX
#print axioms VOA.DSSln.Data.Induced.mode_mem_hatX

-- `VOA/Examples/DSSlnInducedAction.lean`
#print axioms VOA.DSSln.Data.Induced.twAct
#print axioms VOA.DSSln.Data.Induced.twAct_zero

-- `VOA/Examples/DSSlnInducedCohomology.lean`
#print axioms VOA.DSSln.Data.Induced.CohX
#print axioms VOA.DSSln.Data.Induced.hatCohX

-- `VOA/Examples/DSSlnInducedGradings.lean`
#print axioms VOA.DSSln.Data.Induced.WeightBasis

-- `VOA/Examples/DSSlnInducedInjective.lean`
#print axioms VOA.DSSln.Data.Induced.eq_zero_of_miuraX

-- `VOA/Examples/DSSlnInducedMiura.lean`
#print axioms VOA.DSSln.Data.Induced.Weights.miuraX_mode
#print axioms VOA.DSSln.Data.Induced.Weights.miuraX_twMode

-- `VOA/Examples/DSSlnInducedModule.lean`
#print axioms VOA.DSSln.Data.Induced.Weights.irreducible_and_equiv

-- `VOA/Examples/DSSlnInducedSymbols.lean`
#print axioms VOA.DSSln.Data.Induced.symProp_of_mem

-- `VOA/Examples/DSSlnInducedTensor.lean`
#print axioms VOA.DSSln.Data.Induced.ofModule
#print axioms VOA.DSSln.Data.Induced.ofTensor

-- `VOA/Examples/DSSlnInducedVanishing.lean`
#print axioms VOA.DSSln.Data.Induced.Concentrated
#print axioms VOA.DSSln.Data.Induced.WeightBasis.character
#print axioms VOA.DSSln.Data.Induced.WeightBasis.concentrated
#print axioms VOA.DSSln.Data.Induced.WeightBasis.exists_closed_basis
#print axioms VOA.DSSln.Data.Induced.degX

-- `VOA/Examples/DSSlnReductionGeneration.lean`
#print axioms VOA.DSSln.Data.Induced.exists_generators

-- `VOA/Examples/DSSlnReductionImage.lean`
#print axioms VOA.DSSln.Data.Induced.Weights.exists_c1Span
#print axioms VOA.DSSln.Data.Induced.Weights.imageSub

-- `VOA/Examples/DSSlnReductionModule.lean`
#print axioms VOA.DSSln.Data.Induced.reductionModule
#print axioms VOA.DSSln.Data.Induced.reductionModule_mode
#print axioms VOA.DSSln.Data.coe_cohZeroEquivW
#print axioms VOA.DSSln.Data.cohZeroEquivW
#print axioms VOA.DSSln.Data.cohZeroToCoh_bijective

-- `VOA/Examples/DSSlnReductionProducts.lean`
#print axioms VOA.DSSln.Data.Induced.Qt_sum_tw
#print axioms VOA.LiOp.odd_tw

-- `VOA/Examples/DSSlnReductionSpan.lean`
#print axioms VOA.DSSln.Data.Induced.hatClosedX_le_products

-- `VOA/Examples/DSSlnScreeningLift.lean`
#print axioms VOA.DSSln.Data.Stress.exists_closed_of_degenerate
#print axioms VOA.DSSln.Data.Stress.exists_lift

-- `VOA/Examples/DSSlnShiftedCount.lean`
#print axioms VOA.DSSln.card_kerSlot
#print axioms VOA.Miura.finrank_degenerate_of_irrational
#print axioms VOA.Miura.screeningKernel_eq_wSubmodule_of_irrational

-- `VOA/Examples/DSSlnShiftedKernel.lean`
#print axioms VOA.DSSln.Data.exists_Pt
#print axioms VOA.DSSln.Data.exists_kernel_basis
#print axioms VOA.DSSln.Data.filteredHyp
#print axioms VOA.DSSln.Data.flowDeg
#print axioms VOA.DSSln.flowHt

-- `VOA/Examples/DSSlnShiftedLetters.lean`
#print axioms VOA.DSSln.Data.Pt_Jhat_mode

-- `VOA/Examples/DSSlnShiftedMonomials.lean`
#print axioms VOA.DSSln.Data.shState_li

-- `VOA/Examples/DSSlnStress.lean`
#print axioms VOA.DSSln.dsData_stress
#print axioms VOA.DSSln.reductionToW

-- `VOA/Examples/DSSlnTwisted.lean`
#print axioms VOA.DSSln.Data.Pt
#print axioms VOA.DSSln.Data.Qt
#print axioms VOA.DSSln.Data.Qt_b_mode_flow
#print axioms VOA.DSSln.Data.Qt_sq
#print axioms VOA.DSSln.Data.closed_decomp_t
#print axioms VOA.DSSln.Data.exact_hat_t

-- `VOA/Examples/DSSlnTwistedAction.lean`
#print axioms VOA.DSSln.Data.Hom.Qt_twMode
#print axioms VOA.DSSln.Data.Hom.twMode
#print axioms VOA.DSSln.Data.Hom.twMode_jacobi
#print axioms VOA.DSSln.Data.Hom.twMode_of_mem
#print axioms VOA.DSSln.Data.hcur

-- `VOA/Examples/DSSlnTwistedMiura.lean`
#print axioms VOA.DSSln.Data.Stress.eq_zero_of_miura
#print axioms VOA.DSSln.Data.miura_mem_degenerate

-- `VOA/Examples/DSSlnWeylCharacter.lean`
#print axioms VOA.DSSln.weylCx_concentrated
#print axioms VOA.DSSln.weylDegree
#print axioms VOA.DSSln.weylReduction_character
#print axioms VOA.DSSln.weylWeight

-- `VOA/Examples/DSSlnWeylComplex.lean`
#print axioms VOA.DSSln.weylInduced
#print axioms VOA.DSSln.weylInduced_space

-- `VOA/Examples/DSSlnWeylReduction.lean`
#print axioms VOA.DSSln.WeylReduction
#print axioms VOA.DSSln.card_closedDeg
#print axioms VOA.DSSln.weylAct
#print axioms VOA.DSSln.weylAct_zero
#print axioms VOA.DSSln.weylCx
#print axioms VOA.DSSln.weylReductionModule
#print axioms VOA.DSSln.weylReductionModule_mode
#print axioms VOA.DSSln.weylReductionModule_of
#print axioms VOA.DSSln.weylVector

-- `VOA/Examples/ModeActions.lean`
#print axioms VOA.ModeAction.Intertwined.neg_mode

-- `VOA/Examples/WNFundamental.lean`
#print axioms VOA.Miura.fundamentalBound
#print axioms VOA.Miura.one_mem_of_irrational
#print axioms VOA.Miura.twoLabelModule_irreducible_of_irrational

-- `VOA/Examples/WNTwoLabelProducts.lean`
#print axioms VOA.HeisenbergN.gam_add
#print axioms VOA.Miura.tInt_families_mem

-- `VOA/Representation/MatrixWeightBasis.lean`
#print axioms VOA.TypeAWeyl.Action.Irreducible.exists_weight_basis
