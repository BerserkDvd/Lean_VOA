/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Polynomials with vanishing partial derivatives, and a chain rule

Two facts on polynomials over `ℂ`: a polynomial whose partial derivatives in some variables
vanish does not involve these variables (`mem_supported_of_pderiv_eq_zero`), and the chain rule
for a substitution on whose images a derivation is constant (`derivation_aeval_of_const`).  They
are used to identify commutants of Heisenberg currents in Fock spaces.
-/

namespace VOA.PartialDerivatives

open scoped BigOperators
open MvPolynomial

/-- A polynomial whose partial derivatives in the variables outside `s` vanish involves the
variables of `s` only. -/
theorem mem_supported_of_pderiv_eq_zero {σ : Type*} {s : Set σ} {p : MvPolynomial σ ℂ}
    (h : ∀ i, i ∉ s → pderiv i p = 0) : p ∈ supported ℂ s := by
  classical
  rw [mem_supported]
  intro i hi
  by_contra his
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp (Finset.mem_coe.mp hi)
  have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hid
  have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
    ext j
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj
      omega
    · omega
  have h1 := congrArg (fun q : MvPolynomial σ ℂ => q.coeff (d - Finsupp.single i 1)) (h i his)
  rw [coeff_pderiv, e] at h1
  rcases mul_eq_zero.mp (h1.trans (by simp)) with h2 | h2
  · exact (mem_support_iff.mp hd) h2
  · exact (Nat.cast_add_one_ne_zero _) h2

/-- **The chain rule for a substitution in which a derivation is constant on the images of
the variables**: if `D (f i)` is the constant `c i` for `i` in a finite set `s` and zero
otherwise, then `D (p ∘ f) = ∑_{i ∈ s} c i (∂ᵢ p) ∘ f`. -/
theorem derivation_aeval_of_const {σ τ : Type*} [DecidableEq σ]
    (D : Derivation ℂ (MvPolynomial τ ℂ) (MvPolynomial τ ℂ)) (f : σ → MvPolynomial τ ℂ)
    (s : Finset σ) (c : σ → ℂ)
    (h : ∀ i, D (f i) = if i ∈ s then MvPolynomial.C (c i) else 0) (p : MvPolynomial σ ℂ) :
    D (aeval f p) = ∑ i ∈ s, c i • aeval f (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : aeval f (MvPolynomial.C a) = algebraMap ℂ (MvPolynomial τ ℂ) a := aeval_C f a
    rw [hC, Derivation.map_algebraMap]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [pderiv_C, map_zero, smul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, smul_add]
  | mul_X p i hp =>
    have hterm : ∀ j ∈ s, c j • aeval f (pderiv j (p * X i))
        = (if j = i then c j • aeval f p else 0) + f i * (c j • aeval f (pderiv j p)) := by
      intro j _
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X, Pi.single_apply]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, ite_eq_left rfl, map_one, mul_one, smul_add, mul_smul_comm]
      · rw [ite_eq_right (fun h => hji h.symm), ite_eq_right hji, map_zero, mul_zero,
          zero_add, zero_add, mul_smul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, h i, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, Finset.sum_ite_eq' s i, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum]
    by_cases his : i ∈ s
    · rw [ite_eq_left his, ite_eq_left his, smul_eq_C_mul, mul_comm]
    · rw [ite_eq_right his, ite_eq_right his, mul_zero]

end VOA.PartialDerivatives
