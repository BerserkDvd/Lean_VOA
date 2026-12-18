/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic

/-!
# Products of the operators `t + ξ + α∂`

Let `R` be a commutative algebra with a derivation `∂`.  On the polynomials in `t` with
coefficients in `R` the operator `t + ξ + α∂`, for `ξ` in `R`, multiplies by `t + ξ` and adds
`α` times the derivative of the coefficients.  On the sequence of the coefficients of the
powers of `t` it is `tstep`, and `tseq ξ L` is the sequence of the coefficients of

  `(t + ξ_{L−1} + α∂) ⋯ (t + ξ_0 + α∂) 1`.

The Miura operator of free bosons and the column determinant of Arakawa and Molev, modulo the
currents below the diagonal, are of this form.

The main statement compares the product for the `ξ_a + η` with the product for the `ξ_a`:
since `t + ξ_a + η + α∂ = 𝔰 + ξ_a` with `𝔰 = t + η + α∂`, and the `ξ_a` have with `𝔰` the
commutators they have with `t + α∂`, the first product is the second with the powers of `t`
replaced by the powers of `𝔰` applied to `1` (`tseq_add`).  For the bosons this separates the
mean of the bosons from the traceless part.

## Main declarations

* `MiuraStep.tstep`, `tseq`, `tseq_eq_zero_of_lt`.
* `MiuraStep.tseq_add` — **the product for the shifted elements.**
-/

namespace VOA.MiuraStep

variable {R : Type*} [CommRing R] [Algebra ℂ R] (d : Derivation ℂ R R) (α : ℂ)

/-- The operator `t + ξ + α∂` on the coefficients of the powers of `t`. -/
def tstep (ξ : R) (c : ℕ → R) (j : ℕ) : R :=
  (if j = 0 then 0 else c (j - 1)) + ξ * c j + α • d (c j)

/-- The coefficients of the powers of `t` in `(t + ξ_{L−1} + α∂) ⋯ (t + ξ_0 + α∂) 1`. -/
def tseq (ξ : ℕ → R) : ℕ → ℕ → R
  | 0 => fun j => if j = 0 then 1 else 0
  | L + 1 => tstep d α (ξ L) (tseq ξ L)

theorem tseq_zero (ξ : ℕ → R) (j : ℕ) : tseq d α ξ 0 j = if j = 0 then 1 else 0 := rfl

theorem tseq_succ (ξ : ℕ → R) (L j : ℕ) :
    tseq d α ξ (L + 1) j = tstep d α (ξ L) (tseq d α ξ L) j := rfl

/-- The product of `L` operators has degree `L` in `t`. -/
theorem tseq_eq_zero_of_lt (ξ : ℕ → R) : ∀ L j : ℕ, L < j → tseq d α ξ L j = 0 := by
  intro L
  induction L with
  | zero =>
    intro j hj
    rw [tseq_zero, ite_eq_right (by omega)]
  | succ L ih =>
    intro j hj
    rw [tseq_succ, tstep, ite_eq_right (by omega), ih (j - 1) (by omega), ih j (by omega),
      mul_zero, map_zero, smul_zero, add_zero, add_zero]

/-- The leading coefficient is one. -/
theorem tseq_self (ξ : ℕ → R) : ∀ L : ℕ, tseq d α ξ L L = 1 := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [tseq_succ, tstep, ite_eq_right (Nat.succ_ne_zero L), Nat.add_sub_cancel, ih,
      tseq_eq_zero_of_lt d α ξ L (L + 1) (Nat.lt_succ_self L), mul_zero, map_zero, smul_zero,
      add_zero, add_zero]

theorem step_aux (ξ η c q q' : R) :
    c * q' + (ξ + η) * (c * q) + α • d (c * q) =
      c * (q' + η * q + α • d q) + (ξ * c + α • d c) * q := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
    Algebra.smul_def]
  ring

/-- **The product for the elements shifted by `η`**: the product for the unshifted elements
with the powers of `t` replaced by the powers of `t + η + α∂` applied to `1`. -/
theorem tseq_add (ξ : ℕ → R) (η : R) (L j : ℕ) :
    tseq d α (fun a => ξ a + η) L j =
      ∑ i ∈ Finset.range (L + 1), tseq d α ξ L i * tseq d α (fun _ => η) i j := by
  induction L generalizing j with
  | zero =>
    rw [Finset.sum_range_one, tseq_zero, tseq_zero, tseq_zero, ite_eq_left rfl, one_mul]
  | succ L ih =>
    have hlast : tseq d α ξ L (L + 1) = 0 :=
      tseq_eq_zero_of_lt d α ξ L (L + 1) (Nat.lt_succ_self L)
    have h1 : ∀ i, tseq d α ξ (L + 1) i * tseq d α (fun _ => η) i j =
        (if i = 0 then 0 else tseq d α ξ L (i - 1)) * tseq d α (fun _ => η) i j +
          (ξ L * tseq d α ξ L i + α • d (tseq d α ξ L i)) * tseq d α (fun _ => η) i j := by
      intro i
      rw [tseq_succ, tstep]
      ring
    have hR : ∑ i ∈ Finset.range (L + 1 + 1),
        tseq d α ξ (L + 1) i * tseq d α (fun _ => η) i j =
        ∑ i ∈ Finset.range (L + 1), (tseq d α ξ L i * tseq d α (fun _ => η) (i + 1) j +
          (ξ L * tseq d α ξ L i + α • d (tseq d α ξ L i)) * tseq d α (fun _ => η) i j) := by
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun i => (if i = 0 then 0 else tseq d α ξ L (i - 1)) *
          tseq d α (fun _ => η) i j),
        Finset.sum_range_succ (fun i => (ξ L * tseq d α ξ L i + α • d (tseq d α ξ L i)) *
          tseq d α (fun _ => η) i j) (L + 1),
        hlast, ite_eq_left rfl, zero_mul, add_zero, mul_zero, map_zero, smul_zero, add_zero,
        zero_mul, add_zero, Finset.sum_add_distrib]
      rfl
    rw [hR, tseq_succ, tstep]
    simp only [ih]
    rw [map_sum, Finset.smul_sum, Finset.mul_sum]
    rcases j with _ | j
    · rw [ite_eq_left rfl, zero_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tseq_succ, tstep, ite_eq_left rfl]
      have h := step_aux d α (ξ L) η (tseq d α ξ L i) (tseq d α (fun _ => η) i 0) 0
      rw [mul_zero, zero_add] at h
      exact h
    · rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tseq_succ (ξ := fun _ => η), tstep, ite_eq_right (Nat.succ_ne_zero j),
        Nat.add_sub_cancel]
      exact step_aux d α (ξ L) η (tseq d α ξ L i) (tseq d α (fun _ => η) i (j + 1))
        (tseq d α (fun _ => η) i j)

end VOA.MiuraStep
