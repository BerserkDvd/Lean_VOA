/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.WeylTensor
import VOA.Examples.SpectralFlowSln
import VOA.Examples.WeylDecomposition

/-!
Axiom audit for the modules of affine vertex algebras: smooth modules, Weyl modules, spectral flow and complete
reducibility at irrational level (audit probe; not
part of `lake build`).  Registered in `scripts/audit/run_axiom_audits.py` as the probe
`AffineModules`: every declaration below must depend on `propext`, `Classical.choice` and
`Quot.sound` only.
-/

-- `VOA/AffineGeneral/CreationModes.lean`
#print axioms VOA.AffineGeneral.CreationModule
#print axioms VOA.AffineGeneral.CreationModule.exists_creation_map
#print axioms VOA.AffineGeneral.createMap
#print axioms VOA.AffineGeneral.createOn
#print axioms VOA.AffineGeneral.createOn_weyl_bijective
#print axioms VOA.AffineGeneral.exists_weyl_creation_map

-- `VOA/AffineGeneral/Representation.lean`
#print axioms VOA.AffineLie.vacuumEval

-- `VOA/AffineGeneral/SmoothEnergy.lean`
#print axioms VOA.AffineGeneral.SmoothModule.energy_primary
#print axioms VOA.AffineGeneral.weyl_energy
#print axioms VOA.AffineGeneral.weyl_irreducible_of_casimir

-- `VOA/AffineGeneral/SmoothModule.lean`
#print axioms VOA.AffineGeneral.SmoothModule
#print axioms VOA.AffineGeneral.SmoothModule.homs_toWeakModule
#print axioms VOA.AffineGeneral.SmoothModule.toWeakModule
#print axioms VOA.AffineGeneral.SmoothModule.toWeakModule_current
#print axioms VOA.AffineGeneral.smoothModuleEquiv
#print axioms VOA.AffineGeneral.vacuumHomEquiv

-- `VOA/AffineGeneral/SpectralFlow.lean`
#print axioms VOA.AffineGeneral.IsCoweight
#print axioms VOA.AffineGeneral.SmoothModule.flow
#print axioms VOA.AffineGeneral.SmoothModule.flow_op
#print axioms VOA.AffineGeneral.flowVacuumHomEquiv
#print axioms VOA.AffineGeneral.flowVacuumHomEquiv_apply
#print axioms VOA.AffineGeneral.flowVectors
#print axioms VOA.AffineGeneral.flow_energy
#print axioms VOA.AffineGeneral.toWeakModule_flow

-- `VOA/AffineGeneral/WeylModule.lean`
#print axioms VOA.AffineGeneral.IsBottomMap
#print axioms VOA.AffineGeneral.WeylModule
#print axioms VOA.AffineGeneral.evalRep
#print axioms VOA.AffineGeneral.weylEquiv
#print axioms VOA.AffineGeneral.weylEquiv_symm_single
#print axioms VOA.AffineGeneral.weylLift
#print axioms VOA.AffineGeneral.weylLift_bottom
#print axioms VOA.AffineGeneral.weylLift_op
#print axioms VOA.AffineGeneral.weylSmooth
#print axioms VOA.AffineGeneral.weylSmooth_op
#print axioms VOA.AffineGeneral.weylVacuumEquiv
#print axioms VOA.AffineGeneral.weylVacuumEquiv_op
#print axioms VOA.AffineGeneral.weyl_ext

-- `VOA/AffineGeneral/WeylTensor.lean`
#print axioms VOA.AffineGeneral.weylTensor_isCompl

-- `VOA/Core/FieldCommutator.lean`
#print axioms VOA.Fld.prod_commutator

-- `VOA/Core/GradedCount.lean`
#print axioms VOA.GradedCount.mem_of_sum_mem

-- `VOA/Examples/LevelOneFlow.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.exists_singlet_modes

-- `VOA/Examples/LevelOneModules.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.flowExt

-- `VOA/Examples/LiJacobi.lean`
#print axioms VOA.LiOp.chargeY_jacobi
#print axioms VOA.LiOp.flowY_jacobi

-- `VOA/Examples/LiOperators.lean`
#print axioms VOA.LiOp.B
#print axioms VOA.LiOp.E
#print axioms VOA.LiOp.E_mode
#print axioms VOA.LiOp.IsCurrent

-- `VOA/Examples/MatrixEnergyOperator.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.energy_highest_of_inclusion
#print axioms VOA.AffineGeneral.MatrixCurrent.grading_of_inclusion

-- `VOA/Examples/MatrixHighest.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.EnergyOp.kills
#print axioms VOA.AffineGeneral.MatrixCurrent.IntegralGrading
#print axioms VOA.AffineGeneral.MatrixCurrent.highest

-- `VOA/Examples/MatrixHighestVectors.lean`
#print axioms VOA.TypeAWeyl.Action.Irreducible.highest_unique
#print axioms VOA.TypeAWeyl.Action.exists_isHighest
#print axioms VOA.TypeAWeyl.Action.isHighest_of_cas

-- `VOA/Examples/MatrixIrreducible.lean`
#print axioms VOA.TypeAWeyl.Action.Irreducible.exists_integral
#print axioms VOA.TypeAWeyl.Action.IsHighest.exists_intertwiner

-- `VOA/Examples/MatrixWeightClasses.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.IntegralGrading.restrict
#print axioms VOA.AffineGeneral.MatrixCurrent.integral_weightClass

-- `VOA/Examples/ShiftedModule.lean`
#print axioms VOA.LiOp.exists_E_eq_zero
#print axioms VOA.WeakModule.IntegralCharges
#print axioms VOA.WeakModule.flow
#print axioms VOA.WeakModule.flowEnergy_mode
#print axioms VOA.WeakModule.flow_mode
#print axioms VOA.WeakModule.shift

-- `VOA/Examples/SpectralFlowSln.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.flow_vacuum_energy
#print axioms VOA.AffineGeneral.MatrixCurrent.isCoweight_cartanEl
#print axioms VOA.DSSln.exists_irreducible_rep

-- `VOA/Examples/WeylDecomposition.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.CompleteFamily
#print axioms VOA.AffineGeneral.MatrixCurrent.IntegralGrading.eq_top
#print axioms VOA.AffineGeneral.MatrixCurrent.evalFamily_bijective
#print axioms VOA.AffineGeneral.MatrixCurrent.weylDecomposition
#print axioms VOA.AffineGeneral.MatrixCurrent.weylDecomposition_bottom
#print axioms VOA.AffineGeneral.MatrixCurrent.weylDecomposition_commutant
#print axioms VOA.AffineGeneral.MatrixCurrent.weylDecomposition_op

-- `VOA/Examples/WeylModuleSln.lean`
#print axioms VOA.AffineGeneral.MatrixCurrent.IsHighestVector
#print axioms VOA.AffineGeneral.MatrixCurrent.irreducible_repAction
#print axioms VOA.AffineGeneral.MatrixCurrent.weylHomEquiv
#print axioms VOA.AffineGeneral.MatrixCurrent.weylHomEquiv_apply
#print axioms VOA.AffineGeneral.MatrixCurrent.weyl_irreducible

-- `VOA/Foundations/PBWTheorem/InducedBasis.lean`
#print axioms VOA.PBWTheorem.Ind
#print axioms VOA.PBWTheorem.indEquiv
#print axioms VOA.PBWTheorem.indEquiv_symm_single
#print axioms VOA.PBWTheorem.indLift
#print axioms VOA.PBWTheorem.indLift_bottom
#print axioms VOA.PBWTheorem.indLift_rep
#print axioms VOA.PBWTheorem.ind_ext

-- `VOA/Modules/IsotypicSum.lean`
#print axioms VOA.WeakModule.evalFamily_injective
#print axioms VOA.WeakModule.evalHoms_injective
#print axioms VOA.WeakModule.homs
#print axioms VOA.WeakModule.iSupIndep_range_evalHoms

-- `VOA/Modules/ModeDensity.lean`
#print axioms VOA.WeakModule.exists_modes_eq

-- `VOA/Modules/ModuleOfFields.lean`
#print axioms VOA.FieldData
#print axioms VOA.VertexOperatorAlgebra.GeneratedBy
#print axioms VOA.WeakModule.ofFields
#print axioms VOA.WeakModule.ofFields_mode

-- `VOA/Modules/SquareZero.lean`
#print axioms VOA.WeakModule.Graded.extension
#print axioms VOA.WeakModule.mode_skew

-- `VOA/Representation/InvariantModes.lean`
#print axioms VOA.TypeAWeyl.Action.IsLowest.exists_modes_eq
#print axioms VOA.TypeAWeyl.Action.exists_fixed_modes_eq

-- `VOA/Representation/MatrixLowest.lean`
#print axioms VOA.TypeAWeyl.Action.IsLowest.exists_intertwiner
