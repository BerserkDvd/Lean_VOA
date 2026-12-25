/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNDegenerate

/-!
# The conformal weight of the highest weight vector of a Fock module of `W_N`

On the highest weight vector `1` of the Fock module of momentum `p` of `N` bosons at level
`κ = α + 1`, the operator `L₀` of the algebra `W_N` is the scalar

  `h(p) = (1/(2κ)) (∑_a p_a² − (∑_a p_a)²/N) + (α/κ) ∑_a ((N − 1)/2 − a) p_a`

(`Miura.confWeight`, `conformal_mode_one`).  For the momentum `p = κν` of the degenerate module
`T_ν` and `∑_a ν_a = s` this is `(κ/2)(∑_a ν_a² − s²/N) + α ∑_a ((N − 1)/2 − a) ν_a`
(`confWeight_momentum`).

The conformal vector of `W_N` is a combination of `U_1₍₋₁₎U_1`, `∂U_1` and `U_2`; the coefficients
of the generating function of the highest weight give the scalars by which `U_1` and `U_2` act
(`hwCoeff_pred`, `hwCoeff_pred_pred`).

## Main declarations

* `Miura.hwCoeff_self`, `hwCoeff_pred`, `hwCoeff_pred_pred`.
* `Miura.confWeight`, **`conformal_mode_one`**, `confWeight_momentum`.
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

variable (α : ℂ) (hα : α + 1 ≠ 0)

/-! ## §1  The first coefficients of the generating function -/

theorem hwCoeff_self (π : ℕ → ℂ) : ∀ L : ℕ, hwCoeff α π L L = 1
  | 0 => by rw [hwCoeff, ite_eq_left rfl]
  | L + 1 => by
    rw [hwCoeff, ite_eq_right (Nat.succ_ne_zero L), Nat.add_sub_cancel, hwCoeff_self π L,
      hwCoeff_eq_zero α π L _ (Nat.lt_succ_self L), mul_zero, add_zero]

theorem hwCoeff_pred (π : ℕ → ℂ) : ∀ L : ℕ, hwCoeff α π (L + 1) L = ∑ a ∈ range (L + 1), π a
  | 0 => by
    rw [hwCoeff, ite_eq_left rfl, hwCoeff_self, Finset.sum_range_one]
    push_cast
    ring
  | L + 1 => by
    rw [hwCoeff, ite_eq_right (Nat.succ_ne_zero L), Nat.add_sub_cancel, hwCoeff_pred π L,
      hwCoeff_self, Finset.sum_range_succ _ (L + 1)]
    push_cast
    ring

theorem hwCoeff_pred_pred (π : ℕ → ℂ) : ∀ L : ℕ, hwCoeff α π (L + 2) L =
    ((∑ a ∈ range (L + 2), π a) ^ 2 - ∑ a ∈ range (L + 2), π a ^ 2) / 2 -
      α * ∑ a ∈ range (L + 2), ((L : ℂ) + 1 - a) * π a
  | 0 => by
    rw [hwCoeff, ite_eq_left rfl, hwCoeff_pred]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  | L + 1 => by
    rw [hwCoeff, ite_eq_right (Nat.succ_ne_zero L), Nat.add_sub_cancel, hwCoeff_pred_pred π L,
      hwCoeff_pred, Finset.sum_range_succ _ (L + 2), Finset.sum_range_succ
        (fun a => π a ^ 2) (L + 2),
      Finset.sum_range_succ (fun a => (((L + 1 : ℕ) : ℂ) + 1 - a) * π a) (L + 2)]
    have h : ∑ a ∈ range (L + 2), (((L + 1 : ℕ) : ℂ) + 1 - a) * π a =
        ∑ a ∈ range (L + 2), ((L : ℂ) + 1 - a) * π a + ∑ a ∈ range (L + 2), π a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [h]
    push_cast
    ring

/-! ## §2  The conformal weight -/

/-- **The conformal weight of the Fock module** of momentum `p` of `W_N`. -/
def confWeight {N : ℕ} (p : Fin N → ℂ) : ℂ :=
  1 / (2 * (α + 1)) * (∑ a, p a ^ 2 - (∑ a, p a) ^ 2 / N) +
    α / (α + 1) * ∑ a : Fin N, (((N : ℂ) - 1) / 2 - ((a : ℕ) : ℂ)) * p a

/-- The conformal weight at the momentum `(α + 1) ν`. -/
theorem confWeight_momentum {N : ℕ} (hα : α + 1 ≠ 0) (ν : Fin N → ℤ) :
    confWeight α (momentum α ν) =
      (α + 1) / 2 * (∑ a, (ν a : ℂ) ^ 2 - (∑ a, (ν a : ℂ)) ^ 2 / N) +
        α * ∑ a : Fin N, (((N : ℂ) - 1) / 2 - ((a : ℕ) : ℂ)) * ν a := by
  have h1 : ∑ a, momentum α ν a ^ 2 = (α + 1) ^ 2 * ∑ a, (ν a : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [momentum, mul_pow]
  have h2 : ∑ a, momentum α ν a = (α + 1) * ∑ a, (ν a : ℂ) := by
    rw [Finset.mul_sum]
    rfl
  have h3 : ∑ a : Fin N, (((N : ℂ) - 1) / 2 - ((a : ℕ) : ℂ)) * momentum α ν a =
      (α + 1) * ∑ a : Fin N, (((N : ℂ) - 1) / 2 - ((a : ℕ) : ℂ)) * ν a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [momentum]; ring
  rw [confWeight, h1, h2, h3]
  field_simp

theorem sum_range_extend {N : ℕ} (f : ℕ → ℂ → ℂ) (p : Fin N → ℂ) :
    ∑ a ∈ range N, f a (if h : a < N then p ⟨a, h⟩ else 0) = ∑ a : Fin N, f a (p a) := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => f a (if h : a < N then p ⟨a, h⟩ else 0)) N]
  exact Finset.sum_congr rfl fun a _ => by rw [dite_eq_left a.isLt]

/-- **`L₀` of `W_N` on the highest weight vector of a Fock module.** -/
theorem conformal_mode_one (n : ℕ) (p : Fin (n + 2) → ℂ) :
    mode ((fock α hα p).YM
      (((wAlgebra α hα (n + 2) (by omega)).conformalVector : (subalgebra α hα (n + 2)).carrier) :
        FockN (n + 2))) 1 1 = confWeight α p • 1 := by
  set A := fock α hα p with hA
  set u := gen α (n + 2) 1 with hu
  set s := ∑ a, p a with hs
  -- the modes of the first two generators
  have h1 := gen_top_mode α hα p (r := 1) (by omega)
  have h2 := (gen_top_mode α hα p (r := 2) (by omega)).2
  have e1 : hwCoeff α (fun a => if h : a < n + 2 then p ⟨a, h⟩ else 0) (n + 2) (n + 2 - 1) = s := by
    rw [show n + 2 - 1 = n + 1 by omega, hwCoeff_pred, sum_range_extend (fun _ x => x)]
  have e2 : hwCoeff α (fun a => if h : a < n + 2 then p ⟨a, h⟩ else 0) (n + 2) (n + 2 - 2) =
      (s ^ 2 - ∑ a, p a ^ 2) / 2 - α * ∑ a : Fin (n + 2), ((n : ℂ) + 1 - ((a : ℕ) : ℂ)) * p a := by
    rw [show n + 2 - 2 = n by omega, hwCoeff_pred_pred, sum_range_extend (fun _ x => x),
      sum_range_extend (fun _ x => x ^ 2), sum_range_extend (fun a x => ((n : ℂ) + 1 - a) * x)]
  rw [e1] at h1
  rw [e2, show (((2 : ℕ) : ℤ) - 1) = 1 by norm_num] at h2
  have hz : ∀ i : ℕ, 1 ≤ i → mode (A.YM u) i 1 = 0 := fun i hi => h1.1 i (by omega)
  have h0 : mode (A.YM u) 0 1 = s • 1 := by
    have h := h1.2
    rwa [show (((1 : ℕ) : ℤ) - 1) = 0 by norm_num] at h
  -- the normal ordered square and the translate of the first generator
  have h3 : mode (A.YM ((ambient α hα (n + 2)).smul u (-1) u)) 1 1 = (s ^ 2) • 1 := by
    have h := A.product_mode_of_bound u u 1 (-1) 1 1
      (fun i hi => by
        have := hz (i + 1) (by omega)
        rwa [show (((i + 1 : ℕ) : ℤ)) = 1 + i by push_cast; ring] at this)
      (fun i hi => hz i hi)
    have h10 : negOnePow (-1) = -1 := by
      rw [show (-1 : ℤ) = 0 - 1 by ring, negOnePow_pred, show negOnePow 0 = 1 by simp [negOnePow]]
    have h11 := hz 1 le_rfl
    rw [Nat.cast_one] at h11
    change mode (A.YM (mode ((ambient α hα (n + 2)).Y u) (-1) u)) 1 1 = _
    rw [h, Finset.sum_range_one, pow_zero, Nat.cast_zero, cbz_zero, one_mul, one_smul,
      add_zero, h11,
      map_zero, zero_sub, h10, neg_one_smul, neg_neg, h0, map_smul, show (-1 : ℤ) + 1 - 0 = 0 by
        norm_num, h0, smul_smul, sq]
  have h4 : mode (A.YM ((ambient α hα (n + 2)).toPreVertexAlgebra.T u)) 1 1 = (-s) • 1 := by
    rw [VertexOperatorAlgebra.T_eq_Lneg1]
    have h := act_T_covariance A u 1 1
    rw [act_def, act_def, show (1 : ℤ) - 1 = 0 by norm_num, h0] at h
    rw [h, smul_smul]
    push_cast
    congr 1
    ring
  -- the conformal vector
  have h5 : (((wAlgebra α hα (n + 2) (by omega)).conformalVector :
      (subalgebra α hα (n + 2)).carrier) : FockN (n + 2)) =
      (1 / (2 * (α + 1))) • (ambient α hα (n + 2)).smul u (-1) u +
        (α * (((n + 2 : ℕ) : ℂ) - 1) / (2 * (α + 1))) •
          (ambient α hα (n + 2)).toPreVertexAlgebra.T u - (1 / (α + 1)) • gen α (n + 2) 2 -
        (1 / (2 * (((n + 2 : ℕ) : ℂ) * (α + 1)))) • (ambient α hα (n + 2)).smul u (-1) u := by
    rw [wAlgebra_conformalVector, ← conformalVector_eq α hα (n + 2)]
    rfl
  rw [h5]
  simp only [map_add, map_sub, map_smul, mode_add, mode_sub, mode_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  rw [h2, h3, h4]
  simp only [smul_smul, ← add_smul, ← sub_smul]
  congr 1
  have h6 : ∑ a : Fin (n + 2), ((n : ℂ) + 1 - ((a : ℕ) : ℂ)) * p a =
      ∑ a : Fin (n + 2), ((((n + 2 : ℕ) : ℂ) - 1) / 2 - ((a : ℕ) : ℂ)) * p a +
        (((n : ℂ) + 1) / 2) * s := by
    rw [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  have hN : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [confWeight, h6]
  push_cast
  field_simp
  ring

end

end VOA.Miura
