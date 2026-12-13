/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalSugawara

/-!
# The Sugawara difference is a diagonal current invariant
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

open InvariantCubic
variable (A : VacuumCurrents κ k v)

local notation "F" => A.op (-1)
local notation "b" => LieData.basis D
local notation "d" => LieData.dual D

theorem zero_sugawara (x : 𝔤) : A.op 0 x (sugawara D A) = 0 := by
  have e : ∑ i, F ⁅x, b i⁆ (F (d i) v) = -∑ i, F (b i) (F ⁅x, d i⁆ v) := by
    have exp (i : ι) :
        F ⁅x, b i⁆ (F (d i) v) =
          ∑ j, κ ⁅x, b i⁆ (d j) • F (b j) (F (d i) v) := by
      conv_lhs => rw [← D.reconstruct ⁅x, b i⁆]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        D.form_dual_coordinates]
    simp_rw [exp]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun a => F (b j) (F a v)) (dual_ad D x (d j))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h
    rw [h, ← lie_skew (d j) x, map_neg, LinearMap.neg_apply, map_neg]
  simp only [sugawara, map_smul, map_sum, zero_create, A.vacuum 0 le_rfl,
    map_zero, zero_add, Finset.sum_add_distrib, e, add_neg_cancel, smul_zero]

theorem one_sugawara (hk : k + D.h ≠ 0) (x : 𝔤) :
    A.op 1 x (sugawara D A) = F x v := by
  have e : ∑ i, ⁅⁅x, b i⁆, d i⁆ = (2 * D.h) • x := by
    rw [← D.casimir, dual_exchange D (fun a c => ⁅a, ⁅c, x⁆⁆)]
    · apply Finset.sum_congr rfl
      intro i _
      rw [← lie_skew (d i) ⁅b i, x⁆, ← lie_skew x (b i), neg_lie]
    · intro c; constructor <;> intros <;> simp
    · intro a; constructor <;> intros <;> simp
  have hc := congrArg (fun u => F u v) e
  have hl := congrArg (fun u => F u v) (dual_sum D x)
  have hr := congrArg (fun u => F u v) (D.reconstruct x)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at hc hl hr
  have hr' : ∑ i, κ x (d i) • F (b i) v = F x v := by
    simp only [D.form_dual_coordinates]
    exact hr
  simp only [sugawara, map_sum, map_smul, one_create, A.vacuum 1 (by decide),
    A.vacuum 0 le_rfl, zero_create, map_zero, zero_add, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, hc, hl, hr']
  rw [show k • F x v + (2 : ℂ) • D.h • F x v + k • F x v =
    (2 * (k + D.h)) • F x v by module]
  exact inv_smul_smul₀ (mul_ne_zero (by norm_num) hk) _


theorem universal_sugawara [FiniteDimensional ℂ 𝔤] (k : ℂ) :
    omegaA D k = sugawara D (universal D k) := by
  rw [omegaA_creation_form, sugawara]
  refine congrArg ((2 * (k + D.h))⁻¹ • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [show d i = _ from D.dualGenerator_expand i]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

theorem simple_sugawara [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0) :
    (simpleVOA D k hk).conformalVector = sugawara D (simple D k hk) := by
  change simpleProjection D k hk (omegaA D k) =
    (2 * (k + D.h))⁻¹ • ∑ i, modes (simpleVOA D k hk) (simpleCurrentState D k hk)
      (-1) (b i) (modes _ (simpleCurrentState D k hk) (-1) (d i)
        (simpleProjection D k hk (vacuumA D k)))
  rw [universal_sugawara, sugawara, map_smul, map_sum]
  simp only [simple_modes]

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (X : VacuumCurrents κ k V.vacuum) (Y : VacuumCurrents κ l W.vacuum)

/-- The difference of stress tensors belongs to the current commutant. -/
theorem cosetOmega_mem (hd : D.h ≠ 0)
    (hk : k + D.h ≠ 0) (hl : l + D.h ≠ 0) (hkl : k + l + D.h ≠ 0)
    (hx : V.conformalVector = sugawara D X) (hy : W.conformalVector = sugawara D Y) :
    cosetOmega D V W X Y ∈ (X.tensor Y).invariants := by
  rw [mem_iff _ D hd, cosetOmega, tensorConformal, hx, hy]
  constructor <;> intro x
  · simp only [map_sub, map_add, tensor_tmul, zero_sugawara, X.vacuum 0 le_rfl,
      Y.vacuum 0 le_rfl, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, sub_zero]
  · rw [map_sub, map_add, tensor_tmul, tensor_tmul, one_sugawara D X hk,
      one_sugawara D Y hl, one_sugawara D _ hkl, tensor_tmul]
    simp only [X.vacuum 1 (by decide), Y.vacuum 1 (by decide), TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, add_zero, zero_add, sub_self]

end
end VOA.AffineGeneral.VacuumCurrents
