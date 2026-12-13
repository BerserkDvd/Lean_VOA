/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.TensorVacuumProjection
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Stable subspaces of a tensor product with a simple VOA

Stability under the modes of a simple right factor lets us extract
every left coefficient and tensor it with any vector on the right.
The proof uses vacuum projection and algebraic duals. Neither the
multiplicity space nor its dual needs to be finite dimensional.
-/

namespace VOA.DiagonalProjection

open VacuumMoments
open scoped TensorProduct
noncomputable section

variable {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  (W : VertexOperatorAlgebra P) (S : Submodule ℂ (M ⊗[ℂ] P))
  (hr : ∀ b m z, z ∈ S → (W.Y b m).lTensor M z ∈ S)

/-- Multiplicity space obtained by testing against the right vacuum. -/
def vacuumFiber : Submodule ℂ M :=
  S.comap ((TensorProduct.mk ℂ M P).flip W.vacuum)

theorem vacuumFiber_ideal (V : VertexOperatorAlgebra M)
    (hl : ∀ a m z, z ∈ S → (V.Y a m).rTensor P z ∈ S) :
    V.IsIdeal (vacuumFiber W S) := by
  intro a x m hx
  change x ⊗ₜ[ℂ] W.vacuum ∈ S at hx
  have h := hl a (-m-1) _ hx
  rw [LinearMap.rTensor_tmul] at h
  exact h

include hr in
theorem vacuumFiber_tmul {x : M} (hx : x ∈ vacuumFiber W S) (y : P) :
    x ⊗ₜ[ℂ] y ∈ S := by
  change x ⊗ₜ[ℂ] W.vacuum ∈ S at hx
  have h := hr y 0 _ hx
  rwa [LinearMap.lTensor_tmul,show W.Y y 0 W.vacuum = y from (W.creation y).1] at h

include hr in
private theorem vacuumFiber_bra (hv : W.vacuum ≠ 0) {z : M ⊗[ℂ] P} (hz : z ∈ S) :
    project (bra W hv) (TensorProduct.comm ℂ M P z) ∈ vacuumFiber W S := by
  let T := S.comap (TensorProduct.comm ℂ P M).toLinearMap
  have h (t) (ht : t ∈ T) : (W.L 0).rTensor M t ∈ T := by
    change TensorProduct.comm ℂ P M ((W.L 0).rTensor M t) ∈ S
    have e (u : P ⊗[ℂ] M) : TensorProduct.comm ℂ P M ((W.L 0).rTensor M u) =
        (W.L 0).lTensor M (TensorProduct.comm ℂ P M u) := by
      induction u with
      | add _ _ ha hb => simp only [map_add,ha,hb]
      | tmul _ _ => simp
    rw [e]
    change TensorProduct.comm ℂ P M t ∈ S at ht
    exact hr W.conformalVector (-2) (TensorProduct.comm ℂ P M t) ht
  have ht : TensorProduct.comm ℂ M P z ∈ T := by
    change TensorProduct.comm ℂ P M (TensorProduct.comm ℂ M P z) ∈ S
    simpa using hz
  have h' := vacuum_tmul_project_mem W hv T h ht
  change TensorProduct.comm ℂ P M (W.vacuum ⊗ₜ[ℂ] _) ∈ S at h'
  rw [TensorProduct.comm_tmul] at h'
  exact h'

include hr in
/-- All coefficients of all vectors in a stable subspace lie in the
vacuum fiber when the right factor is simple. -/
theorem vacuumFiber_project (hs : W.IsSimple) {z : M ⊗[ℂ] P} (hz : z ∈ S)
    (f : P →ₗ[ℂ] ℂ) :
    project f (TensorProduct.comm ℂ M P z) ∈ vacuumFiber W S := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  have pair (g : P →ₗ[ℂ] ℂ) (t : M ⊗[ℂ] P) :
      l (project g (TensorProduct.comm ℂ M P t)) = g (project l t) := by
    induction t with
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul _ _ => simp [project_tmul,mul_comm]
  have hj : W.IsIdeal (S.map (project l)) := by
    rintro a _ m ⟨t,ht,rfl⟩
    refine ⟨_,hr a (-m-1) t ht,?_⟩
    change _ = W.Y a (-m-1) (project l t)
    clear ht
    induction t with
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul _ _ => simp [project_tmul]
  have he : S.map (project l) = ⊥ := by
    apply (hs.2 _ hj).resolve_right
    intro e
    have h : W.vacuum ∈ S.map (project l) := by rw [e]; trivial
    obtain ⟨t,ht,et⟩ := h
    have h0 := (Submodule.mem_dualAnnihilator l).mp hl _
      (vacuumFiber_bra W S hr hs.vacuum_ne_zero ht)
    rw [pair,et,bra_vacuum] at h0
    exact one_ne_zero h0
  have h : project l z ∈ S.map (project l) := ⟨z,hz,rfl⟩
  rw [he,Submodule.mem_bot] at h
  rw [pair,h,map_zero]

include hr in
theorem tensor_ker_le {U : Type*} [AddCommGroup U] [Module ℂ U]
    (p : M →ₗ[ℂ] U) (hp : Function.Surjective p) (hk : LinearMap.ker p ≤ vacuumFiber W S) :
    LinearMap.ker (p.rTensor P) ≤ S := by
  rw [(rTensor_exact P p.exact_subtype_ker_map hp).linearMap_ker_eq]
  rintro _ ⟨t,rfl⟩
  induction t with
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | tmul x y =>
    rw [LinearMap.rTensor_tmul]
    exact vacuumFiber_tmul W S hr (hk x.property) y

end
end VOA.DiagonalProjection
