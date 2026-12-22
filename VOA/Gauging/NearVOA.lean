/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.SuperTranslationCovariance
import VOA.Core.SuperZeroModes
import VOA.Gauging.StressTensor

/-!
# Matter from a super near-VOA

Take a super near-VOA whose weights have nonnegative real part, with finitely many of them below
any bound. If it carries currents, it can be gauged, or tensored with other matter before gauging.
The translation operator is `L₋₁`, and the compatibility of parity and weight holds because the
conformal vector is even.

## Main definitions and results

* `Space.ofNearVOA`: the vertex superalgebra with the data used by the gauging construction.
* `StressTensor.ofNearVOA`: its conformal vector as a stress tensor.
* `StressTensor.nearVOA_ofNearVOA`: the super near-VOA is recovered from the stress tensor.
* `VertexOperatorAlgebra.positiveEnergy`: the condition on weights holds for vertex operator
  algebras.
-/

namespace VOA

open Module (End)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- In a super near-VOA the parity involution preserves weights. -/
theorem SuperNearVOA.parityCompatible (V : SuperNearVOA M) :
    TensorVA.ParityCompatible V.toSuperVertexAlgebra := fun h u hu => by
  obtain ⟨a, ha, b, hb, rfl⟩ := V.toSuperVertexAlgebra.toParityGrading.exists_parity_decomp u
  have h0 := V.parProj_mem_grading 0 hu
  have h1 := V.parProj_mem_grading 1 hu
  rw [map_add, V.parProj_of_mem ha, V.parProj_of_mem_ne one_ne_zero hb, add_zero] at h0
  rw [map_add, V.parProj_of_mem hb, V.parProj_of_mem_ne zero_ne_one ha, zero_add] at h1
  rw [map_add, (TensorVA.parGr V.toSuperVertexAlgebra).parityInvol_even ha,
    (TensorVA.parGr V.toSuperVertexAlgebra).parityInvol_odd hb]
  exact Submodule.add_mem _ h0 (Submodule.neg_mem _ h1)

/-- The weights of a vertex operator algebra are natural numbers. -/
theorem VertexOperatorAlgebra.positiveEnergy (V : VertexOperatorAlgebra M) :
    PositiveEnergy V.toSuper.grading :=
  .of_natSupported (DSMor.natSupported_toSuper V.toPreVertexAlgebra V.positivity)

namespace AffineGeneral.Gauging

variable (V : SuperNearVOA M) (pos : PositiveEnergy V.grading)

/-- A super near-VOA with nonnegative weights, finitely many below any bound, as matter. -/
def Space.ofNearVOA : Space M where
  va := V.toSuperVertexAlgebra
  cov :=
    { T := V.L (-1)
      vacuum_zero := (V.creation V.conformalVector).2 (-1 + 1) le_rfl
      covariant := V.L_comm_Ycoeffε }
  par := V.parityCompatible
  pos := pos

@[simp] theorem Space.ofNearVOA_va : (Space.ofNearVOA V pos).va = V.toSuperVertexAlgebra := rfl

/-- **The conformal vector of a super near-VOA is a stress tensor.** -/
def StressTensor.ofNearVOA : StressTensor (Space.ofNearVOA V pos) V.centralCharge where
  vector := V.conformalVector
  even := V.conformal_parity
  weight := V.conformal_mem
  zero _ := rfl
  one _ x hx := V.L0_grading x hx
  two := (V.L_conformalVector_of_pos one_pos).trans (ite_eq_right (by decide))
  three := (V.L_conformalVector_of_pos two_pos).trans (ite_eq_left rfl)

/-- The super near-VOA is recovered. -/
theorem StressTensor.nearVOA_ofNearVOA : (StressTensor.ofNearVOA V pos).nearVOA = V := rfl

end AffineGeneral.Gauging

end
end VOA
