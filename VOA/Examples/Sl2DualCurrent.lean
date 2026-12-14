/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2Transgression
import VOA.Examples.Sl2CosetConcreteConformal

/-! # The normalized current difference and the conformal boundary -/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete AffineVOA
open scoped TensorProduct
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {V : SuperVertexAlgebra M} {W : SuperVertexAlgebra N} {k l : ℂ}
  (A : TranslatedAffineSl2Action V k) (B : TranslatedAffineSl2Action W l)
  (hv : TensorVA.ParityCompatible V) (hw : TensorVA.ParityCompatible W)
  (ht : TensorVA.TensorGradingHyp V W) (hl : k + l = -4)

def difference (a : Fin 3) : M ⊗[ℂ] N :=
  A.current a ⊗ₜ[ℂ] W.vacuum - V.vacuum ⊗ₜ[ℂ] B.current a

local notation "T" => TensorVA.tensorSVA V W hv hw ht
local notation "D" => tensorTranslatedAffineActionAt A B hv hw ht (-4) hl
local notation "J" => TranslatedAffineSl2Action.toAffineSl2Action D

theorem difference_mode (a b : Fin 3) (m : ℤ) :
    mode ((T).Y ((J).current a)) m (difference A B b) =
      (mode (V.Y (A.current a)) m (A.current b)) ⊗ₜ[ℂ] W.vacuum +
      A.current b ⊗ₜ[ℂ] mode (W.Y (B.current a)) m W.vacuum -
      (mode (V.Y (A.current a)) m V.vacuum ⊗ₜ[ℂ] B.current b +
      V.vacuum ⊗ₜ[ℂ] mode (W.Y (B.current a)) m (B.current b)) := by
  unfold difference
  rw [map_sub]
  exact congrArg₂ (· - ·) (tensorCurrentMode_tmul A.toAffineSl2Action B.toAffineSl2Action
    a m _ _) (tensorCurrentMode_tmul A.toAffineSl2Action B.toAffineSl2Action a m _ _)

theorem difference_zero (a b : Fin 3) :
    mode ((T).Y ((J).current a)) 0 (difference A B b) =
      ∑ c, fabc a b c • difference A B c := by
  rw [difference_mode, A.current_product_zero, B.current_product_zero,
    (V.creation _).2 0 le_rfl, (W.creation _).2 0 le_rfl]
  simp only [zero_add, add_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, difference,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub, Finset.sum_sub_distrib]

theorem difference_one (a b : Fin 3) :
    mode ((T).Y ((J).current a)) 1 (difference A B b) =
      ((k-l) * kappa a b) • (T).vacuum := by
  rw [difference_mode, A.current_product_one, B.current_product_one,
    (V.creation _).2 1 (by decide), (W.creation _).2 1 (by decide),
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← sub_smul, ← sub_mul]
  rfl

theorem difference_high (a b : Fin 3) (n : ℤ) (hn : 2 ≤ n) :
    mode ((T).Y ((J).current a)) n (difference A B b) = 0 := by
  rw [difference_mode, A.current_product_high a b n hn, B.current_product_high a b n hn,
    (V.creation _).2 n (by omega), (W.creation _).2 n (by omega)]
  simp

private theorem invariant {X : Type*} [AddCommGroup X] [Module ℂ X] (v : Fin 3 → X)
    (a b : Fin 3) :
    (∑ t, kappaInv b t • ∑ c, fabc a t c • v c) =
      -∑ j, fabc a j b • ∑ t, kappaInv j t • v t := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_three, fabc, kappaInv, smul_add, smul_smul]

/-- k-l = 2(k+2). This normalization gives the unit double pole. -/
def normalized (hk : k + 2 ≠ 0) : DualCurrent J where
  P b := (2 * (k+2))⁻¹ • ∑ t, kappaInv b t • difference A B t
  wt b := by
    apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    apply Submodule.sub_mem
    · simpa only [add_zero] using!
        tmul_mem_tenGrading_add V W (A.current_weight t) W.vacuum_mem
    · simpa only [zero_add] using!
        tmul_mem_tenGrading_add V W V.vacuum_mem (B.current_weight t)
  even b := by
    apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    apply Submodule.sub_mem
    · exact TensorVA.tmul_mem_tenParity V W (A.current_even t) W.vacuum_parity
    · exact TensorVA.tmul_mem_tenParity V W V.vacuum_parity (B.current_even t)
  simple a b := by
    simp only [map_smul, map_sum, difference_zero]
    rw [invariant, smul_neg, Finset.smul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => smul_comm _ _ _)
  double a b := by
    have hk' : k-l = 2*(k+2) := by linear_combination -hl
    have e (t : Fin 3) :
        kappaInv b t • (((k-l) * kappa a t) • (T).vacuum) =
          (kappa a t * kappaInv t b) • ((k-l) • (T).vacuum) := by
      rw [kappaInv_symm b, smul_smul, smul_smul]
      congr 1; ring
    simp only [map_smul, map_sum, difference_one, e]
    rw [← Finset.sum_smul, kappaInv_kappa, hk']
    split
    · rw [one_smul, inv_smul_smul₀ (mul_ne_zero two_ne_zero hk)]
    · rw [zero_smul, smul_zero]
  high a b n hn := by
    simp only [map_smul, map_sum, difference_high A B hv hw ht hl a _ n hn, smul_zero,
      Finset.sum_const_zero]

/-- The mixed products cancel by symmetry of the inverse form. -/
theorem normalized_quad (hk : k + 2 ≠ 0) :
    (normalized A B hv hw ht hl hk).quad =
    sugawaraState A.toAffineSl2Action ⊗ₜ[ℂ] W.vacuum +
      V.vacuum ⊗ₜ[ℂ] sugawaraState B.toAffineSl2Action := by
  have e : (2*(l+2))⁻¹ = -(2*(k+2))⁻¹ := by
    rw [show 2*(l+2) = -(2*(k+2)) by linear_combination 2*hl, inv_neg]
  have mix : (∑ a, ∑ b, kappaInv a b • (A.current b ⊗ₜ[ℂ] B.current a)) =
      ∑ a, ∑ b, kappaInv a b • (A.current a ⊗ₜ[ℂ] B.current b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [kappaInv_symm]
  unfold DualCurrent.quad
  change (∑ a, mode ((T).Y ((J).current a)) (-1)
    ((2*(k+2))⁻¹ • ∑ b, kappaInv a b • difference A B b)) = _
  simp only [map_smul, map_sum, difference_mode, (V.creation _).1, (W.creation _).1,
    smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [mix]
  simp only [sugawaraState, quadraticState, e, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  module

end
end VOA.RelativeEnergy
