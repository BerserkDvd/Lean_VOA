/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CosetStressModes
import VOA.Examples.HorizontalProjection

/-!
# The quadratic creation operator on horizontal states

The two lowest positive Virasoro modes of the quadratic creation
operator can be computed before taking any simple quotient.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite InvariantCubic
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} {v : M} {w : N} (D : LieData κ ι)

variable (A : VacuumCurrents κ k v)
local notation "F" => A.op (-1)
local notation "b" => LieData.basis D
local notation "d" => LieData.dual D

def creationSquare : End ℂ M := ∑ i, F (b i) * F (d i)

theorem creationSquare_apply (x : M) :
    creationSquare D A x = ∑ i, F (b i) (F (d i) x) := by
  simp only [creationSquare,LinearMap.sum_apply,Module.End.mul_apply]

theorem creationSquare_vacuum (hk : k + D.h ≠ 0) :
    creationSquare D A v = (2 * (k + D.h)) • sugawara D A := by
  rw [creationSquare_apply,sugawara,smul_inv_smul₀ (mul_ne_zero (by norm_num) hk)]

theorem creationSquare_zero (a : 𝔤) (x : M) :
    A.op 0 a (creationSquare D A x) = creationSquare D A (A.op 0 a x) := by
  have e : ∑ i, F ⁅a, b i⁆ (F (d i) x) = -∑ i, F (b i) (F ⁅a, d i⁆ x) := by
    have exp (i : ι) : F ⁅a, b i⁆ (F (d i) x) =
        ∑ j, κ ⁅a, b i⁆ (d j) • F (b j) (F (d i) x) := by
      conv_lhs => rw [← D.reconstruct ⁅a, b i⁆]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        D.form_dual_coordinates]
    simp_rw [exp]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun u => F (b j) (F u x)) (dual_ad D a (d j))
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] at h
    rw [h, ← lie_skew (d j) a, map_neg, LinearMap.neg_apply, map_neg]
  simp only [creationSquare_apply,map_sum,zero_create,map_add,Finset.sum_add_distrib,e]
  abel

variable {P : End ℂ M} {x : M}

theorem creationSquare_first (hc : A.Covariant P 1) (hz : ∀ a, A.op 0 a x = 0) :
    P (creationSquare D A x) = creationSquare D A (P x) := by
  have e : ∑ i, ⁅b i, d i⁆ = 0 := by
    have h := dual_exchange D (fun a c => ⁅a, c⁆)
      (by intros; constructor <;> intros <;> simp)
      (by intros; constructor <;> intros <;> simp)
    have h2 : (2 : ℂ) • ∑ i, ⁅b i, d i⁆ = 0 := by
      rw [two_smul]
      conv_lhs => lhs; rw [h]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← lie_skew (b i), add_neg_cancel]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h := congrArg (fun u => F u x) e
  simp only [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at h
  unfold Covariant at hc
  simp only [creationSquare_apply,map_sum,hc,add_neg_cancel,zero_create,hz,map_zero,
    zero_add,add_zero,Finset.sum_add_distrib,h]

theorem creationSquare_second (hc : A.Covariant P 2) (hz : ∀ a, A.op 0 a x = 0)
    (ho : ∀ a, A.op 1 a x = F a v) :
    P (creationSquare D A x) = creationSquare D A (P x) +
      (2 : ℂ) • creationSquare D A v + (Fintype.card ι * k) • x := by
  have e : ∑ i, F (d i) (F (b i) v) = ∑ i, F (b i) (F (d i) v) :=
    (dual_exchange D (fun a c => F a (F c v))
      (by intros; constructor <;> intros <;> simp)
      (by intros; constructor <;> intros <;> simp)).symm
  unfold Covariant at hc
  simp only [creationSquare_apply,map_sum,hc,show (2 : ℤ) + -1 = 1 by decide,
    one_create,hz,ho,map_add,add_zero,D.pair,ite_true,mul_one,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,e,two_smul, mul_smul]
  abel

end
end VOA.AffineGeneral.VacuumCurrents
