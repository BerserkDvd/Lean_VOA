/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CubicPrimary
import VOA.Examples.Sl2CosetConcreteTensorConformal
import VOA.Examples.Sl2CosetConcreteSimple

/-!
# Conformal covariance for affine tensor products
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} {v : M} {w : N} (D : LieData κ ι)

variable (A : VacuumCurrents κ k v) (B : VacuumCurrents κ l w)
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)

/-- The ambient even tensor vertex algebra. -/
abbrev ambient : SuperVertexAlgebra (M ⊗[ℂ] N) :=
  TensorVA.tensorSVA V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    (voaParityCompatible V) (voaParityCompatible W) (voaTensorGradingHyp V W)

theorem ambient_even (x : M ⊗[ℂ] N) : x ∈ (ambient V W).parity 0 := by
  induction x with
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul a b =>
    exact TensorVA.tmul_mem_tenParity _ _ (DSMor.mem_parity_zero_toSuper _ _)
      (DSMor.mem_parity_zero_toSuper _ _)

def ambient_translation : TranslationCovariant (ambient V W) :=
  translationCovariant_tensorSVA (voaTranslation V) (voaTranslation W)
    (voaParityCompatible V) (voaParityCompatible W) (voaTensorGradingHyp V W)

def ambientL (n : ℤ) : End ℂ (M ⊗[ℂ] N) :=
  (V.L n).rTensor N + (W.L n).lTensor M

theorem ambientL_vacuum (n : ℤ) (hn : 0 ≤ n) :
    ambientL V W n (V.vacuum ⊗ₜ[ℂ] W.vacuum) = 0 := by
  have e : V.L n V.vacuum = 0 := (V.creation _).2 (n + 1) (by omega)
  have f : W.L n W.vacuum = 0 := (W.creation _).2 (n + 1) (by omega)
  simp [ambientL, e, f]

theorem covariant_left {n : ℤ} (ha : A.Covariant (V.L n) n) :
    (A.left w).Covariant (ambientL V W n) n := by
  intro a u
  induction u with
  | tmul x y =>
    change V.L n (A.op (-1) a x) ⊗ₜ[ℂ] y + A.op (-1) a x ⊗ₜ[ℂ] W.L n y =
      (A.op (-1) a).rTensor N (V.L n x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] W.L n y) +
        A.op (n + -1) a x ⊗ₜ[ℂ] y
    rw [ha a x, TensorProduct.add_tmul, map_add, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem covariant_right {n : ℤ} (hb : B.Covariant (W.L n) n) :
    (B.right v).Covariant (ambientL V W n) n := by
  intro a u
  induction u with
  | tmul x y =>
    change V.L n x ⊗ₜ[ℂ] B.op (-1) a y + x ⊗ₜ[ℂ] W.L n (B.op (-1) a y) =
      (B.op (-1) a).lTensor M (V.L n x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] W.L n y) +
        x ⊗ₜ[ℂ] B.op (n + -1) a y
    rw [hb a y, TensorProduct.tmul_add, map_add, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, add_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

variable [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0)

theorem universal_covariant (n : ℤ) :
    (universal D k).Covariant ((affineVOA D k hk).L n) n := by
  intro a u
  have point (i : ι) := Lcomm_J_apply D k hk n i (-1) u
  simp only [neg_neg, Int.cast_one, one_smul] at point
  rw [← D.reconstruct a]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (point i)

theorem simple_covariant (n : ℤ) :
    (simple D k hk).Covariant ((simpleVOA D k hk).L n) n := by
  have proj (u : Vacuum D k) : (simpleVOA D k hk).L n (simpleProjection D k hk u) =
      simpleProjection D k hk ((affineVOA D k hk).L n u) :=
    SimpleQuot.maxQuotientVOA_mkQ_smul (affineVOA D k hk) _ _ _
  intro a u
  obtain ⟨u,rfl⟩ := (maxIdeal D k hk).mkQ_surjective u
  change (simpleVOA D k hk).L n
    (modes _ _ (-1) a (simpleProjection D k hk u)) = _
  rw [simple_modes, proj, universal_covariant D k hk n a u, map_add]
  change _ = modes _ _ (-1) a ((simpleVOA D k hk).L n (simpleProjection D k hk u)) +
    modes _ _ (n + -1) a (simpleProjection D k hk u)
  rw [proj, simple_modes, simple_modes]

end
end VOA.AffineGeneral.VacuumCurrents
