/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TensorGradeProjection
import VOA.Examples.TensorCurrentSymbols

/-!
# The horizontal Casimir of a diagonal invariant

For a tensor of first weight d killed by the positive currents on the left
and the diagonal zero modes, every contraction on the left is an eigenvector
or zero. The eigenvalue is twice the shifted first level times d.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite DiagonalProjection
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} (D : LieData κ ι)

section Primary

variable (U : SuperVertexAlgebra M) (H : TranslationCovariant U)
  (he : ∀ a, a ∈ U.parity 0) (C : VacuumCurrents κ k U.vacuum)
  (hr : Realized U C) {u : M} (hu : ∀ n : ℤ, 0 < n → ∀ a, C.op n a u = 0)

include H he hr

theorem quadratic_primary_pair (a b : 𝔤)
    (ha : ∀ n : ℤ, 0 < n → C.op n a u = 0)
    (hb : ∀ n : ℤ, 0 < n → C.op n b u = 0) :
    mode (U.Y (C.op (-1) a (C.op (-1) b U.vacuum))) 1 u =
      C.op 0 b (C.op 0 a u) := by
  let J := fun x => C.op (-1) x U.vacuum
  have h : mode (U.Y (mode (U.Y (J a)) (-1) (J b))) 1 u =
      ∑ᶠ m : ℤ, if 0 ≤ m then C.op (-m-1) a (C.op (m+1) b u)
        else C.op (m+1) b (C.op (-m-1) a u) := by
    rw [H.normal_product_mode (he (J a)) (he (J b))]
    apply finsum_congr
    intro m
    rw [normalOrderedε_apply, koszul_zero_left, ← hr (-m-1) a, ← hr (m+1) b]
    split <;> simp only [one_smul, Module.End.mul_apply, J, mode_apply,
      show -(-m-1)-1 = m by omega, show -(m+1)-1 = -1-1-m by omega]
  unfold J at h
  rw [hr (-1) a] at h
  rw [h, finsum_eq_single _ (-1)]
  · norm_num
  intro m hm
  split
  · rw [hb _ (by omega), map_zero]
  · rw [ha _ (by omega), map_zero]

include hu

theorem quadratic_primary (a b : 𝔤) :
    mode (U.Y (C.op (-1) a (C.op (-1) b U.vacuum))) 1 u =
      C.op 0 b (C.op 0 a u) := by
  exact quadratic_primary_pair U H he C hr a b (fun n hn => hu n hn a) (fun n hn => hu n hn b)

theorem sugawara_primary :
    mode (U.Y (sugawara D C)) 1 u =
      (2 * (k + D.h))⁻¹ • ∑ i, C.op 0 (D.dual i) (C.op 0 (D.basis i) u) := by
  let f : M →ₗ[ℂ] M :=
    { toFun := fun x => mode (U.Y x) 1 u
      map_add' := by intros; rw [map_add, mode_add, LinearMap.add_apply]
      map_smul' := by intros; rw [map_smul, mode_smul, LinearMap.smul_apply]; rfl }
  change f (sugawara D C) = _
  rw [sugawara, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => quadratic_primary U H he C hr hu _ _

end Primary

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : VacuumCurrents κ k V.vacuum) (B : VacuumCurrents κ l W.vacuum)

/-- The zero-mode Casimir on the second factor. -/
def horizontalCasimir {w : N} (X : VacuumCurrents κ l w) : End ℂ N :=
  ∑ i, X.op 0 (D.basis i) * X.op 0 (D.dual i)

private theorem left_energy (hω : V.conformalVector = sugawara D A)
    {d e : ℂ} {z : M ⊗[ℂ] N}
    (hz : z ∈ TensorVA.tenSub (V.toPreVertexAlgebra.toSuper.grading d)
      (W.toPreVertexAlgebra.toSuper.grading e)) :
    mode ((ambient V W).Y (sugawara D (A.left W.vacuum))) 1 z = d • z := by
  have h : V.conformalVector ⊗ₜ[ℂ] W.vacuum = sugawara D (A.left W.vacuum) := by
    rw [hω]
    simp only [sugawara, ← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
    rfl
  rw [← h]
  refine TensorVA.tenSub_induction
    (motive := fun t => mode ((ambient V W).Y (V.conformalVector ⊗ₜ[ℂ] W.vacuum)) 1 t =
      d • t) ?_ ?_ ?_ ?_ hz
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy, smul_add]
  · intro c x hx
    rw [map_smul, hx, smul_comm]
  · intro x hx y _
    have h' : mode ((ambient V W).Y (V.conformalVector ⊗ₜ[ℂ] W.vacuum)) 1 (x ⊗ₜ[ℂ] y) =
        mode (V.Y V.conformalVector) 1 x ⊗ₜ[ℂ] y :=
      tenY_left_unit V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper _ x y (-1 - 1)
    rw [h', voa_L0_complex_grading V d x hx, ← TensorProduct.smul_tmul']

/-- The two zero modes reverse order when moved across a diagonal invariant.
The second factor only needs an action of the currents. -/
theorem primary_project_casimir (hk : k + D.h ≠ 0)
    (hr : Realized V.toPreVertexAlgebra.toSuper A)
    (hω : V.conformalVector = sugawara D A)
    {d e : ℂ} {z : M ⊗[ℂ] N}
    (hz : z ∈ TensorVA.tenSub (V.toPreVertexAlgebra.toSuper.grading d)
      (W.toPreVertexAlgebra.toSuper.grading e))
    (hp : ∀ n : ℤ, 0 < n → ∀ a, (A.left W.vacuum).op n a z = 0)
    (h0 : ∀ a, (A.left W.vacuum).op 0 a z = -(B.right V.vacuum).op 0 a z)
    (f : M →ₗ[ℂ] ℂ) :
    horizontalCasimir D B (project f z) = (2 * (k + D.h) * d) • project f z := by
  have h := sugawara_primary D (ambient V W) (ambient_translation V W) (ambient_even V W)
    (A.left W.vacuum) (left_realized k V W A hr) hp
  erw [left_energy D V W A hω hz] at h
  have eq := congrArg (fun t => (2 * (k + D.h)) • t) h.symm
  rw [smul_inv_smul₀ (mul_ne_zero two_ne_zero hk), ← mul_smul] at eq
  have move (a b : 𝔤) :
      project f ((A.left W.vacuum).op 0 b ((A.left W.vacuum).op 0 a z)) =
        B.op 0 a (B.op 0 b (project f z)) := by
    rw [h0, map_neg, ← tensor_commutes A B, h0, map_neg, map_neg, map_neg, neg_neg]
    exact (project_lTensor f (B.op 0 a) _).trans
      (congrArg (B.op 0 a) (project_lTensor f (B.op 0 b) z))
  have h' := congrArg (project f) eq
  rw [map_sum, map_smul] at h'
  simp only [horizontalCasimir, LinearMap.sum_apply, Module.End.mul_apply, ← move]
  exact h'

end
end VOA.AffineGeneral.VacuumCurrents
