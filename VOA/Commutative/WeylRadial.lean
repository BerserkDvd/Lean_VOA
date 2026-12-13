/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Radial part of the type A quadratic Casimir

Pair the Vandermonde polynomial with a weight multiplicity function.
The trace identity for a single pair of opposite root operators becomes
the Leibniz rule for the corresponding linear factor.
-/

namespace VOA.TypeAWeyl
open MvPolynomial Finset Equiv
noncomputable section

variable {n : ℕ}
local notation "I" => Fin n
local notation "P" => MvPolynomial (Fin n) ℂ
local notation "D" => MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ
local notation "Wt" => Fin n → ℤ

/-- The root that shifts one unit of weight from j to i. -/
def root (i j : I) : Wt := Pi.single i 1 - Pi.single j 1

def shift (u : I →₀ ℕ) : Wt := fun i => (i.val : ℤ) - u i

def pair (a : Wt → ℂ) : D :=
  (basisMonomials I ℂ).constr ℂ (fun u => a (shift u))

theorem pair_monomial (a : Wt → ℂ) (u : I →₀ ℕ) (c : ℂ) :
    pair a (monomial u c) = c * a (shift u) := by
  have h : monomial u c = c • (basisMonomials I ℂ u) := by
    change monomial u c = c • monomial u 1
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, pair, Module.Basis.constr_basis, smul_eq_mul]

theorem pair_step (i j : I) (a b c : Wt → ℂ)
    (h : ∀ w, a w - a (w + root i j) = b w - c w) (q : P) :
    pair a ((X i - X j) * q) = pair b (X i * q) - pair c (X i * q) := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, mul_add, map_add, map_add, map_add, hp, hq]
    ring
  | monomial u d =>
    have e : shift (u + Finsupp.single i 1) + root i j = shift (u + Finsupp.single j 1) := by
      funext k
      simp only [Pi.add_apply, shift, Finsupp.add_apply, Finsupp.single_apply,
        root, Pi.sub_apply, Pi.single_apply, Int.natCast_add]
      by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj, eq_comm] <;> ring
    rw [sub_mul, map_sub, mul_comm (X i), mul_comm (X j)]
    have hx (l : I) : monomial u d * X l = monomial (u + Finsupp.single l 1) d := by
      rw [monomial_add_single, pow_one]
    simp only [hx, pair_monomial]
    rw [← mul_sub, ← mul_sub, ← e, h]

def radial (b : I → D) (p q : P) : ℂ := ∑ i, b i (X i * pderiv i p * q)

theorem radial_line (b : I → D) (i j : I) (q : P) :
    radial b (X j - X i) q = b j (X j * q) - b i (X i * q) := by
  simp only [radial, map_sub, pderiv_X, Pi.single_apply, mul_sub, sub_mul, sum_sub_distrib]
  simp [ite_mul, apply_ite]

/-- The derivative identity is multiplicative in the polynomial argument. -/
theorem radial_prod {L : Type*} (b : I → D) (x : L → P) (f : L → D)
    (s : Finset L) (h : ∀ a ∈ s, ∀ q, f a (x a * q) = 2 * radial b (x a) q)
    (q : P) : (∑ a ∈ s, f a) ((∏ a ∈ s, x a) * q) =
      2 * radial b (∏ a ∈ s, x a) q := by
  classical
  induction s using Finset.induction_on generalizing q with
  | empty => simp [radial]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, LinearMap.add_apply, mul_assoc,
      h a (mem_insert_self ..), mul_left_comm (x a) _ q,
      ih (fun t ht => h t (mem_insert_of_mem ht))]
    simp only [radial, Derivation.leibniz, smul_eq_mul, mul_add, map_add,
      sum_add_distrib, mul_assoc, mul_left_comm, mul_comm]
    ring

theorem sum_pairs {A : Type*} [AddCommMonoid A] (f : I → I → A) :
    ∑ i, ∑ j, f i j = (∑ i, ∑ j ∈ Ioi i, (f i j + f j i)) + ∑ i, f i i := by
  have e (i : I) : Ioi i = univ.filter (i < ·) := by ext; simp
  simp only [e, sum_add_distrib, sum_filter]
  rw [sum_comm (f := fun i j => if i < j then f j i else 0), ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : f i i = ∑ j, if i = j then f i j else 0 := by simp
  conv_rhs => rhs; rw [h]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · subst j; simp
  · simp [h, h.ne', h.not_gt]

def disc (n : ℕ) : MvPolynomial (Fin n) ℂ := (Matrix.vandermonde X).det

/-- Pairing the trace recurrence against the Vandermonde polynomial. -/
theorem radial_identity (a : I → I → Wt → ℂ) (b : I → Wt → ℂ)
    (h : ∀ i j w, a i j w - a i j (w + root i j) = b i w - b j w) :
    (∑ i, ∑ j, (pair (a i j) (disc n) + pair (b i) (disc n))) =
      2 * radial (fun i => pair (b i)) (disc n) 1 +
        ∑ i, (pair (a i i) (disc n) + pair (b i) (disc n)) := by
  rw [sum_pairs]
  congr 1
  let f (p : Σ _ : I, I) : D :=
    pair (a p.1 p.2) + pair (b p.1) + (pair (a p.2 p.1) + pair (b p.2))
  have eq (i j : I) (q : P) : f ⟨i,j⟩ ((X j - X i) * q) =
      2 * radial (fun i => pair (b i)) (X j - X i) q := by
    have e := pair_step i j _ _ _ (h i j) q
    rw [← neg_sub (X j : P) (X i), neg_mul, map_neg] at e
    simp only [f, LinearMap.add_apply, radial_line]
    rw [pair_step j i _ _ _ (h j i) q, neg_eq_iff_eq_neg.mp e]
    simp only [sub_mul, map_sub]
    ring
  have r := radial_prod (fun i => pair (b i)) (fun p : Σ _ : I, I => X p.2 - X p.1)
    f (univ.sigma Ioi) (fun p _ => eq p.1 p.2) 1
  rw [prod_sigma, ← Matrix.det_vandermonde, mul_one, sum_sigma] at r
  simpa only [f, disc, LinearMap.sum_apply, LinearMap.add_apply] using r

end
end VOA.TypeAWeyl
