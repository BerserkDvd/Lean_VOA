/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.ProjectedIterate
import VOA.Examples.DiagonalCurrentVOA
import VOA.Examples.HorizontalProjection
import VOA.Core.CurrentProjection

/-!
# Removing left creation modes from a projected product

Keep a right endomorphism as an extra argument. It records the ordered
product of right modes accumulated while removing the left modes.
The cutoff always uses the degree of the original invariant input.
-/

namespace VOA.AffineGeneral.VacuumCurrents
open Sl2CosetConcrete Sl2SemiInfinite DiagonalProjection VacuumMoments
open Module (End)
open scoped TensorProduct
noncomputable section

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (Z : VertexOperatorAlgebra V) (W : VertexOperatorAlgebra U) (hv : Z.vacuum ≠ 0)
  (x : V ⊗[ℂ] U) (b : U) (m : ℤ) (Q : End ℂ U)
local notation "P" => project (bra Z hv)
local notation "T" => Z.tensor W

/-- Project a product linear in the left component of the inserted state. -/
def sample : V →ₗ[ℂ] U where
  toFun y := P ((T).smul (y ⊗ₜ[ℂ] b) m (Q.lTensor V x))
  map_add' _ _ := by rw [TensorProduct.add_tmul, PreVertexAlgebra.smul_add_left, map_add]
  map_smul' _ _ := by rw [← TensorProduct.smul_tmul', PreVertexAlgebra.smul_smul_left,
    map_smul, RingHom.id_apply]

theorem sample_vacuum :
    sample Z W hv x b m Q Z.vacuum = W.smul b m (Q (P x)) := by
  have h : mode ((T).Y (Z.vacuum ⊗ₜ[ℂ] b)) m = (mode (W.Y b) m).lTensor V := by
    apply TensorProduct.ext'
    intro a c
    exact tenY_right_unit_even Z.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (DSMor.mem_parity_zero_toSuper W.toPreVertexAlgebra _) a c (-m - 1)
  change P (mode ((T).Y _) m (Q.lTensor V x)) = _
  rw [h, project_lTensor, project_lTensor]
  rfl

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {k l : ℂ}
  (A : VacuumCurrents κ k Z.vacuum) (B : VacuumCurrents κ l W.vacuum)
  (hr : Realized Z.toPreVertexAlgebra.toSuper A) (h1 : WeightOne Z A)

include hr in
theorem tensor_left_mode (a : 𝔤) (j : ℤ) :
    mode ((T).Y (A.op (-1) a Z.vacuum ⊗ₜ[ℂ] W.vacuum)) j = (A.op j a).rTensor U := by
  rw [← hr j a]
  apply TensorProduct.ext'
  intro y c
  exact tenY_left_unit Z.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    _ y c (-j - 1)

include hr h1 in
theorem sample_creation {d : ℕ} (hx : x ∈ (A.tensor B).invariants)
    (hd : x ∈ (T).grading d) (a : 𝔤) {j : ℤ} (hj : j < 0) (y : V) :
    sample Z W hv x b m Q (A.op j a y) =
      ∑ i ∈ Finset.range (d+1), ((-1:ℂ)^i * gBinom j i) •
        (((-1:ℂ)^j) • sample Z W hv x b (j+m-i) (Q ∘ₗ B.op i a) y) := by
  let c := A.op (-1) a Z.vacuum ⊗ₜ[ℂ] W.vacuum
  have hc : c ∈ (T).grading 1 := by
    change c ∈ (ambient Z W).grading ((1 : ℤ) : ℂ)
    rw [Int.cast_one]
    simpa only [add_zero] using! tmul_mem_tenGrading_add _ _ (h1 a)
      W.toPreVertexAlgebra.toSuper.vacuum_mem
  have act (i : ℤ) (u : V ⊗[ℂ] U) : (T).smul c i u = (A.op i a).rTensor U u :=
    DFunLike.congr_fun (tensor_left_mode Z W A hr a i) u
  have hp (i : ℤ) (hi : i < 0) (u : V ⊗[ℂ] U) : P ((T).smul c i u) = 0 := by
    have ha : A.op (-1) a Z.vacuum ∈ Z.grading 1 := by
      rw [← Z.toPreVertexAlgebra.gradingC_intCast, Int.cast_one]
      exact h1 a
    rw [act, ← hr i a]
    simpa only [LinearMap.lTensor_zero, add_zero, LinearMap.zero_apply] using!
      project_creation hv (by decide : (0:ℤ) < 1) ha hi (0 : End ℂ U) u
  have comm (i : ℕ) : (T).smul c i (Q.lTensor V x) = Q.lTensor V ((T).smul c i x) := by
    rw [act, act, ← LinearMap.comp_apply, ← LinearMap.comp_apply (Q.lTensor V),
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have high (i : ℕ) (hi : d < i) : (T).smul c i (Q.lTensor V x) = 0 := by
    have h := (T).grading_mode _ hc _ hd (i:ℤ)
    rw [(T).positivity _ (by omega), Submodule.mem_bot] at h
    rw [comm, PreVertexAlgebra.smul_def, h, map_zero]
  have he : (T).smul c j (y ⊗ₜ[ℂ] b) = A.op j a y ⊗ₜ[ℂ] b := by
    rw [act, LinearMap.rTensor_tmul]
  change P ((T).smul _ m (Q.lTensor V x)) = _
  rw [← he, (T).projected_iterate _ _ _ _ _ _ hj d hp high]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : (A.op i a).rTensor U x + (B.op i a).lTensor V x = 0 :=
    hx i (by omega) a
  rw [comm, act, eq_neg_of_add_eq_zero_left hm, map_neg, ← LinearMap.lTensor_comp_apply,
    PreVertexAlgebra.smul_def, map_neg, map_neg, neg_smul, smul_neg ((-1:ℂ)^j), neg_neg]
  rfl

end
end VOA.AffineGeneral.VacuumCurrents
