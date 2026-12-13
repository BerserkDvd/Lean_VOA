/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Commutative.WeylRadial

/-!
# Alternating trace of the matrix Casimir

In the determinant expansion, the weight selected by σ is ρ − σρ.
The Euler derivatives of the determinant contribute the missing
cross term in the square of this weight.
-/

namespace VOA.TypeAWeyl
open MvPolynomial Finset Equiv
noncomputable section

variable {n : ℕ}
local notation "I" => Fin n
local notation "P" => MvPolynomial (Fin n) ℂ
local notation "D" => MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ
local notation "Wt" => Fin n → ℤ

def weight (σ : Perm (Fin n)) : Wt := fun i => (i.val : ℤ) - (σ i).val

def exponent (σ : Perm (Fin n)) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (σ i).val

theorem disc_expansion :
    disc n = ∑ σ : Perm (Fin n), monomial (exponent σ) ((Perm.sign σ : ℤ) : ℂ) := by
  rw [disc, ← Matrix.det_transpose, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  have h : (∏ i, X i ^ (σ i).val : P) = monomial (exponent σ) 1 := by
    rw [← prod_X_pow_eq_monomial]
    exact (Finsupp.prod_fintype (exponent σ) (fun i k => (X i : P)^k) (by simp)).symm
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, h]
  rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℂ]
  simp [smul_monomial]

def alt (a : Wt → ℂ) : ℂ :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) * a (weight σ)

theorem pair_disc (a : Wt → ℂ) : pair a (disc n) = alt a := by
  rw [disc_expansion, map_sum]
  simp only [pair_monomial]
  rfl

theorem radial_disc (b : I → Wt → ℂ) :
    radial (fun i => pair (b i)) (disc n) 1 =
      ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) *
        ∑ i, ((σ i).val : ℂ) * b i (weight σ) := by
  simp only [radial, disc_expansion, mul_one, map_sum, mul_sum, X_mul_pderiv_monomial,
    map_nsmul, pair_monomial]
  simp only [nsmul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
  change ((σ i).val : ℂ) * (((Perm.sign σ : ℤ) : ℂ) * b i (weight σ)) = _
  ring

theorem weight_sum (σ : Perm (Fin n)) : ∑ i, weight σ i = 0 := by
  simp only [weight, sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i => (i.val : ℤ)), sub_self]

theorem weight_square (σ : Perm (Fin n)) :
    ∑ i, ((weight σ i : ℂ)^2 + 2 * (σ i).val * (weight σ i : ℂ)) = 0 := by
  have h (i : I) : (weight σ i : ℂ)^2 + 2 * (σ i).val * (weight σ i : ℂ) =
      (i.val : ℂ)^2 - ((σ i).val : ℂ)^2 := by
    simp only [weight, Int.cast_sub, Int.cast_natCast]
    ring
  simp only [h, sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i => (i.val : ℂ)^2), sub_self]

theorem alt_sum {L : Type*} [Fintype L] (a : L → Wt → ℂ) :
    (∑ i, alt (a i)) = alt (fun w => ∑ i, a i w) := by
  unfold alt
  rw [sum_comm]
  simp only [mul_sum]

/-- The alternating trace of the Casimir multiplied by any commuting
endomorphism vanishes. Here t is its trace on each weight, and a records
its traces after insertion of the products of opposite matrix units. -/
theorem trace_zero (a : I → I → Wt → ℂ) (t : Wt → ℂ)
    (diag : ∀ i w, a i i w = (w i : ℂ) ^ 2 * t w)
    (step : ∀ i j w, a i j w - a i j (w + root i j) =
      (w i : ℂ) * t w - (w j : ℂ) * t w) :
    alt (fun w => ∑ i, ∑ j, a i j w) = 0 := by
  let b (i : I) (w : Wt) := (w i : ℂ) * t w
  have hb : (∑ i, alt (b i)) = 0 := by
    rw [alt_sum, alt]
    apply sum_eq_zero
    intro σ _
    simp only [b, ← sum_mul, ← Int.cast_sum, weight_sum, Int.cast_zero, zero_mul, mul_zero]
  have h := radial_identity a b step
  simp only [pair_disc, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, ← Finset.smul_sum, hb, smul_zero, add_zero] at h
  rw [show alt (fun w => ∑ i, ∑ j, a i j w) = ∑ i, ∑ j, alt (a i j)
    from by simp_rw [alt_sum], h, radial_disc, alt_sum]
  unfold alt
  rw [mul_sum, ← sum_add_distrib]
  apply sum_eq_zero
  intro σ _
  simp only [b, diag, mul_sum, ← sum_add_distrib]
  convert (congrArg (fun x : ℂ => (((Perm.sign σ : ℤ) : ℂ) * x) * t (weight σ))
    (weight_square σ)) using 1
  · simp only [mul_sum, sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  · simp

theorem alt_origin (c : ℂ) :
    alt (fun w : Wt => if w = 0 then c else 0) = c := by
  rw [alt, sum_eq_single (1 : Perm (Fin n))]
  · have h : weight (1 : Perm (Fin n)) = 0 := by ext; simp [weight]
    simp [h]
  · intro σ _ h
    have hn : weight σ ≠ 0 := by
      intro e
      apply h
      ext i
      have hi := congrFun e i
      simp only [weight, Pi.zero_apply, sub_eq_zero] at hi
      exact_mod_cast hi.symm
    simp [hn]
  · simp

end
end VOA.TypeAWeyl
