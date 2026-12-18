/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.HeisenbergNFock

/-!
# Vertex operators on the polynomials of free bosons

For `N` free bosons at level `κ`, a vector of charges `q : Fin N → ℂ` and `β` with `κ β = 1`,
the vertex operator of charge `q` is the series `V(z) = ∑ⱼ V₍ⱼ₎ z^{−j−1}` of operators between
two Fock modules with

  `[φ_a(n), V(z)] = q_a zⁿ V(z)`,   `κ ∂V(z) = :(q·φ)(z) V(z):`.

Identifying both Fock modules with the polynomials `FockN N`, which keeps the commutators with
the modes `n ≠ 0` (`oscN_vop`), its generating series is

  `V(z) P = exp(β ∑_{n ≥ 0} (q·x_n) z^{n+1}/(n+1)) · P(x_{n,a} − q_a z^{−n−1})`,

with `q·x_n = ∑_a q_a X (n, a)`.  This file defines them without series: `gam q β m` is the
coefficient of `z^m` of the exponential, defined by its recursion, `shiftHom q` is the
substitution, with values in the polynomials in `w = z⁻¹`, and `vop q β j` pairs the two.

The zero mode `vop q β 0` for the charge `e_j − e_{j+1}` is a screening operator of the Miura
algebra of the bosons at level `κ`.

## Main declarations

* `HeisenbergN.linX`, `gam`, `gamZ`, `gamZ_rec`, `pderiv_gamZ` — the exponential.
* `HeisenbergN.shiftHom`, `resMap`, `vop` — **the modes of the vertex operator.**
* `HeisenbergN.vop_C`, `vop_one`, `vop_one_of_nonneg` — on the vacuum.
* `HeisenbergN.vop_X_mul`, `vop_linX_mul`, `pderiv_vop`, `oscN_vop` — **the commutators with the
  bosons.**
* `HeisenbergN.vop_nprod` — **the normally ordered product of `q·φ` and `V` is `κ ∂V`.**
-/

namespace VOA.HeisenbergN

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {N : ℕ}

/-! ## §1  The exponential -/

/-- The creation polynomial of the boson with coefficients `q`, at depth `n`. -/
def linX (q : Fin N → ℂ) (n : ℕ) : FockN N := ∑ a, q a • X (n, a)

theorem pderiv_linX (q : Fin N → ℂ) (n m : ℕ) (a : Fin N) :
    pderiv (n, a) (linX q m) = if m = n then MvPolynomial.C (q a) else 0 := by
  rw [linX, map_sum]
  simp only [Derivation.map_smul, pderiv_X, Pi.single_apply]
  by_cases h : m = n
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · rw [ite_eq_left rfl, smul_eq_C_mul, mul_one]
    · intro b _ hb
      rw [ite_eq_right (fun hh => hb (Prod.mk.inj hh).2), smul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right (fun hh => h (Prod.mk.inj hh).1), smul_zero]

/-- The coefficient of `z^m` in `exp(β ∑_{n ≥ 0} (q·x_n) z^{n+1}/(n+1))`, by the recursion
`(m + 1) γ_{m+1} = β ∑_{n ≤ m} (q·x_n) γ_{m−n}`. -/
def gam (q : Fin N → ℂ) (β : ℂ) : ℕ → FockN N
  | 0 => 1
  | m + 1 => (((m : ℂ) + 1)⁻¹ * β) •
      ∑ n ∈ Finset.range (m + 1), linX q n * gam q β (m - n)
termination_by m => m
decreasing_by omega

@[simp] theorem gam_zero (q : Fin N → ℂ) (β : ℂ) : gam q β 0 = 1 := by
  rw [gam]

theorem gam_succ (q : Fin N → ℂ) (β : ℂ) (m : ℕ) :
    ((m : ℂ) + 1) • gam q β (m + 1) =
      β • ∑ n ∈ Finset.range (m + 1), linX q n * gam q β (m - n) := by
  have h : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  rw [gam, smul_smul, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The coefficients of the exponential, extended by zero to the negative integers. -/
def gamZ (q : Fin N → ℂ) (β : ℂ) (i : ℤ) : FockN N := if 0 ≤ i then gam q β i.toNat else 0

theorem gamZ_of_neg (q : Fin N → ℂ) (β : ℂ) {i : ℤ} (hi : i < 0) : gamZ q β i = 0 := by
  rw [gamZ, ite_eq_right (by omega)]

theorem gamZ_natCast (q : Fin N → ℂ) (β : ℂ) (m : ℕ) : gamZ q β (m : ℤ) = gam q β m := by
  rw [gamZ, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]

@[simp] theorem gamZ_zero (q : Fin N → ℂ) (β : ℂ) : gamZ q β 0 = 1 := by
  rw [gamZ, ite_eq_left le_rfl, Int.toNat_zero, gam_zero]

/-- **The recursion of the exponential**, for an index in `ℤ` and a sum over any range that
contains the nonzero terms. -/
theorem gamZ_rec (q : Fin N → ℂ) (β : ℂ) (i : ℤ) (B : ℕ) (hB : i ≤ B) :
    (i : ℂ) • gamZ q β i = β • ∑ r ∈ Finset.range B, linX q r * gamZ q β (i - 1 - r) := by
  rcases le_or_gt i 0 with hi | hi
  · have h0 : (i : ℂ) • gamZ q β i = 0 := by
      rcases eq_or_lt_of_le hi with h | h
      · rw [h, Int.cast_zero, zero_smul]
      · rw [gamZ_of_neg q β h, smul_zero]
    rw [h0, Finset.sum_eq_zero, smul_zero]
    intro r _
    rw [gamZ_of_neg q β (by omega), mul_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = (m : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
    have hmB : m + 1 ≤ B := by omega
    have e1 : gamZ q β ((m : ℤ) + 1) = gam q β (m + 1) := by
      rw [← gamZ_natCast]
      rfl
    rw [e1, Int.cast_add, Int.cast_natCast, Int.cast_one, gam_succ]
    congr 1
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hmB)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      rw [show (m : ℤ) + 1 - 1 - (r : ℤ) = ((m - r : ℕ) : ℤ) by omega, gamZ_natCast]
    · intro r _ hr
      rw [Finset.mem_range, not_lt] at hr
      rw [gamZ_of_neg q β (by omega), mul_zero]

/-- **The derivatives of the coefficients of the exponential.** -/
theorem pderiv_gamZ (q : Fin N → ℂ) (β : ℂ) (n : ℕ) (a : Fin N) (i : ℤ) :
    pderiv (n, a) (gamZ q β i) = (β * q a / ((n : ℂ) + 1)) • gamZ q β (i - n - 1) := by
  induction h : i.toNat using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rcases le_or_gt i 0 with hi | hi
    · rw [gamZ_of_neg q β (show i - n - 1 < 0 by omega), smul_zero]
      rcases eq_or_lt_of_le hi with h0 | h0
      · rw [h0, gamZ_zero, show (1 : FockN N) = MvPolynomial.C 1 from rfl, pderiv_C]
      · rw [gamZ_of_neg q β h0, map_zero]
    · have hn1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      have hi0 : (i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hrec := gamZ_rec q β i i.toNat (by omega)
      have hd := congrArg (pderiv (n, a)) hrec
      rw [Derivation.map_smul, Derivation.map_smul, map_sum] at hd
      have hterm : ∀ r ∈ Finset.range i.toNat,
          pderiv (n, a) (linX q r * gamZ q β (i - 1 - r)) =
            (if r = n then MvPolynomial.C (q a) * gamZ q β (i - 1 - r) else 0) +
              (β * q a / ((n : ℂ) + 1)) • (linX q r * gamZ q β (i - n - 1 - 1 - r)) := by
        intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [Derivation.leibniz, pderiv_linX,
          ih (i - 1 - r).toNat (by omega) (i - 1 - r) rfl, smul_eq_mul, smul_eq_mul,
          show i - 1 - r - n - 1 = i - n - 1 - 1 - r by ring]
        by_cases hrn : r = n
        · rw [ite_eq_left hrn, ite_eq_left hrn]
          rw [mul_smul_comm]
          ring
        · rw [ite_eq_right hrn, ite_eq_right hrn, mul_zero, zero_add, mul_smul_comm]
          ring
      have hsum1 : (∑ r ∈ Finset.range i.toNat,
          if r = n then MvPolynomial.C (q a) * gamZ q β (i - 1 - r) else 0) =
            q a • gamZ q β (i - n - 1) := by
        by_cases hni : n < i.toNat
        · rw [Finset.sum_ite_eq' (Finset.range i.toNat) n,
            ite_eq_left (Finset.mem_range.mpr hni), show i - 1 - (n : ℤ) = i - n - 1 by ring,
            C_mul']
        · rw [gamZ_of_neg q β (show i - n - 1 < 0 by omega), smul_zero]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr' := Finset.mem_range.mp hr
          rw [ite_eq_right (by omega)]
      have hrec2 := gamZ_rec q β (i - n - 1) i.toNat (by omega)
      have hcn : β * q a = β * q a / ((n : ℂ) + 1) * ((n : ℂ) + 1) := by
        field_simp
      have key : (i : ℂ) • pderiv (n, a) (gamZ q β i) =
          (i : ℂ) • ((β * q a / ((n : ℂ) + 1)) • gamZ q β (i - n - 1)) := by
        rw [hd, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hsum1,
          smul_add, smul_comm β (β * q a / ((n : ℂ) + 1)), ← hrec2, smul_smul, smul_smul,
          smul_smul, ← add_smul]
        congr 1
        rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_one]
        linear_combination hcn
      exact smul_right_injective _ hi0 key

/-! ## §2  The modes of the vertex operator -/

/-- The substitution `X (n, a) ↦ X (n, a) − q_a w^{n+1}`, with values in the polynomials in
`w`. -/
def shiftHom (q : Fin N → ℂ) : FockN N →ₐ[ℂ] Polynomial (FockN N) :=
  MvPolynomial.aeval fun x : ℕ × Fin N =>
    Polynomial.C (X x) - Polynomial.C (MvPolynomial.C (q x.2)) * Polynomial.X ^ (x.1 + 1)

theorem shiftHom_X (q : Fin N → ℂ) (x : ℕ × Fin N) :
    shiftHom q (X x) =
      Polynomial.C (X x) - Polynomial.C (MvPolynomial.C (q x.2)) * Polynomial.X ^ (x.1 + 1) := by
  rw [shiftHom, aeval_X]

/-- The pairing of a polynomial in `w` with the exponential, at the mode `j`: the coefficient
of `w^d` is multiplied by the coefficient of `z^{d−j−1}`. -/
def resMap (q : Fin N → ℂ) (β : ℂ) (j : ℤ) : Polynomial (FockN N) →ₗ[ℂ] FockN N :=
  Polynomial.lsum fun d => LinearMap.mulLeft ℂ (gamZ q β ((d : ℤ) - j - 1))

theorem resMap_monomial (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (d : ℕ) (c : FockN N) :
    resMap q β j (Polynomial.monomial d c) = gamZ q β ((d : ℤ) - j - 1) * c := by
  rw [resMap, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · rfl
  · rw [map_zero]

theorem resMap_C_mul (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (x : FockN N) (P : Polynomial (FockN N)) :
    resMap q β j (Polynomial.C x * P) = x * resMap q β j P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ, mul_add]
  | monomial d c =>
    rw [Polynomial.C_mul_monomial, resMap_monomial, resMap_monomial]
    ring

theorem resMap_X_pow_mul (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (k : ℕ) (P : Polynomial (FockN N)) :
    resMap q β j (Polynomial.X ^ k * P) = resMap q β (j - k) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ]
  | monomial d c =>
    rw [Polynomial.X_pow_mul_monomial, resMap_monomial, resMap_monomial]
    congr 2
    push_cast
    ring

/-- **The mode `j` of the vertex operator** of charge `q`, at the parameter `β`. -/
def vop (q : Fin N → ℂ) (β : ℂ) (j : ℤ) : Module.End ℂ (FockN N) :=
  resMap q β j ∘ₗ (shiftHom q).toLinearMap

theorem vop_apply (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (p : FockN N) :
    vop q β j p = resMap q β j (shiftHom q p) := rfl

/-- The vertex operator on a constant. -/
theorem vop_C (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (c : ℂ) :
    vop q β j (MvPolynomial.C c) = c • gamZ q β (-j - 1) := by
  have h : shiftHom q (MvPolynomial.C c) = Polynomial.monomial 0 (MvPolynomial.C c) := by
    rw [show (MvPolynomial.C c : FockN N) = algebraMap ℂ (FockN N) c from rfl, AlgHom.commutes]
    rfl
  rw [vop_apply, h, resMap_monomial, Nat.cast_zero, zero_sub, smul_eq_C_mul, mul_comm]

/-- **The vertex operator on the vacuum.** -/
theorem vop_one (q : Fin N → ℂ) (β : ℂ) (j : ℤ) : vop q β j 1 = gamZ q β (-j - 1) := by
  rw [show (1 : FockN N) = MvPolynomial.C 1 from rfl, vop_C, one_smul]

/-- The nonnegative modes kill the vacuum. -/
theorem vop_one_of_nonneg (q : Fin N → ℂ) (β : ℂ) {j : ℤ} (hj : 0 ≤ j) : vop q β j 1 = 0 := by
  rw [vop_one, gamZ_of_neg q β (by omega)]

/-- The creation modes on the vacuum give the coefficients of the exponential. -/
theorem vop_one_neg (q : Fin N → ℂ) (β : ℂ) (m : ℕ) :
    vop q β (-(m : ℤ) - 1) 1 = gam q β m := by
  rw [vop_one, show -(-(m : ℤ) - 1) - 1 = (m : ℤ) by ring, gamZ_natCast]

/-! ## §3  The commutators with the bosons -/

/-- **The commutator with a creation mode**:
`V₍ⱼ₎ (X (n, a) p) = X (n, a) V₍ⱼ₎ p − q_a V₍ⱼ₋ₙ₋₁₎ p`. -/
theorem vop_X_mul (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (n : ℕ) (a : Fin N) (p : FockN N) :
    vop q β j (X (n, a) * p) = X (n, a) * vop q β j p - q a • vop q β (j - n - 1) p := by
  rw [vop_apply, map_mul, shiftHom_X, sub_mul, map_sub, resMap_C_mul, mul_assoc, resMap_C_mul,
    resMap_X_pow_mul, vop_apply, vop_apply, smul_eq_C_mul,
    show j - ((n + 1 : ℕ) : ℤ) = j - n - 1 by omega]

/-- The commutator with the creation polynomial of the boson with coefficients `θ`. -/
theorem vop_linX_mul (q θ : Fin N → ℂ) (β : ℂ) (j : ℤ) (n : ℕ) (p : FockN N) :
    vop q β j (linX θ n * p) =
      linX θ n * vop q β j p - (∑ a, θ a * q a) • vop q β (j - n - 1) p := by
  simp only [linX, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, vop_X_mul, smul_sub,
    Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]

/-- **The derivative of the vertex operator.** -/
theorem pderiv_vop (q : Fin N → ℂ) (β : ℂ) (n : ℕ) (a : Fin N) (j : ℤ) (p : FockN N) :
    pderiv (n, a) (vop q β j p) =
      vop q β j (pderiv (n, a) p) + (β * q a / ((n : ℂ) + 1)) • vop q β (j + n + 1) p := by
  induction p using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [vop_C, Derivation.map_smul, pderiv_gamZ, pderiv_C, map_zero, zero_add, vop_C,
      smul_comm, show -j - 1 - (n : ℤ) - 1 = -(j + n + 1) - 1 by ring]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]; abel
  | mul_X p x ih =>
    obtain ⟨n', a'⟩ := x
    have hX : ∀ y : FockN N, vop q β j (pderiv (n, a) (X (n', a')) * y) =
        pderiv (n, a) (X (n', a')) * vop q β j y := by
      intro y
      rw [pderiv_X, Pi.single_apply]
      by_cases hx : (n', a') = (n, a)
      · rw [ite_eq_left hx, one_mul, one_mul]
      · rw [ite_eq_right hx, zero_mul, map_zero, zero_mul]
    have e1 : pderiv (n, a) (X (n', a') * p) =
        X (n', a') * pderiv (n, a) p + pderiv (n, a) (X (n', a')) * p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm p]
    have e2 : pderiv (n, a) (X (n', a') * vop q β j p) =
        X (n', a') * pderiv (n, a) (vop q β j p) +
          pderiv (n, a) (X (n', a')) * vop q β j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (vop q β j p)]
    rw [mul_comm p, vop_X_mul, map_sub, e2, Derivation.map_smul, ih, ih, e1, map_add, vop_X_mul,
      hX, vop_X_mul, show j + (n : ℤ) + 1 - n' - 1 = j - n' - 1 + n + 1 by ring]
    simp only [smul_sub, mul_add, smul_add, mul_smul_comm, smul_smul]
    module

/-- **The commutators with the modes of the bosons**: for `m ≠ 0`,
`φ_a(m) V₍ⱼ₎ = V₍ⱼ₎ φ_a(m) + q_a V₍ⱼ₊ₘ₎`, when `κ β = 1`. -/
theorem oscN_vop {κ β : ℂ} (hκ : κ * β = 1) (q : Fin N → ℂ) (a : Fin N) {m : ℤ} (hm : m ≠ 0)
    (j : ℤ) (p : FockN N) :
    oscN N κ a m (vop q β j p) = vop q β j (oscN N κ a m p) + q a • vop q β (j + m) p := by
  rcases lt_or_gt_of_ne hm with h | h
  · rw [oscN_apply_neg N κ a h, oscN_apply_neg N κ a h, vop_X_mul,
      show j - ((-m - 1).toNat : ℤ) - 1 = j + m by omega]
    abel
  · have hc : (((m - 1).toNat : ℕ) : ℂ) + 1 = (m : ℂ) := by
      have : (((m - 1).toNat : ℕ) : ℤ) + 1 = m := by omega
      exact_mod_cast this
    have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hsc : (m : ℂ) * κ * (β * q a / (m : ℂ)) = q a := by
      field_simp
      linear_combination (q a) * hκ
    rw [oscN_apply_pos N κ a h, oscN_apply_pos N κ a h, pderiv_vop, hc,
      show j + (((m - 1).toNat : ℕ) : ℤ) + 1 = j + m by omega, map_smul, map_smul, smul_add,
      smul_add]
    congr 1
    rw [smul_smul, smul_smul, hsc]

/-! ## §4  The translation -/

/-- The boson with coefficients `q`: its modes. -/
def oscQ (κ : ℂ) (q : Fin N → ℂ) (m : ℤ) : Module.End ℂ (FockN N) := ∑ a, q a • oscN N κ a m

theorem oscQ_neg (κ : ℂ) (q : Fin N → ℂ) (r : ℕ) (p : FockN N) :
    oscQ κ q (-1 - r) p = linX q r * p := by
  simp only [oscQ, linX, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [oscN_apply_neg N κ a (by omega), show (-(-1 - (r : ℤ)) - 1).toNat = r by omega]

theorem oscQ_C (κ : ℂ) (q : Fin N → ℂ) {m : ℤ} (hm : 0 ≤ m) (c : ℂ) :
    oscQ κ q m (MvPolynomial.C c) = 0 := by
  simp only [oscQ, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases eq_or_lt_of_le hm with h | h
  · rw [← h, oscN_zero, LinearMap.zero_apply, smul_zero]
  · rw [oscN_apply_pos N κ a h, pderiv_C, smul_zero, smul_zero, smul_zero]

/-- The commutator of a nonnegative mode of the boson `q` with a creation variable. -/
theorem oscQ_X_mul (κ : ℂ) (q : Fin N → ℂ) (r : ℕ) (n : ℕ) (a : Fin N) (p : FockN N) :
    oscQ κ q r (X (n, a) * p) =
      X (n, a) * oscQ κ q r p + if r = n + 1 then (((n : ℂ) + 1) * κ * q a) • p else 0 := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    simp only [oscQ, Nat.cast_zero, oscN_zero, LinearMap.zero_apply, smul_zero,
      Finset.sum_const_zero, mul_zero]
    rw [ite_eq_right (by omega), add_zero]
  · have hr : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hpos
    simp only [oscQ, LinearMap.sum_apply, LinearMap.smul_apply]
    have hterm : ∀ b : Fin N, q b • oscN N κ b (r : ℤ) (X (n, a) * p) =
        X (n, a) * (q b • oscN N κ b (r : ℤ) p) +
          if (r = n + 1 ∧ b = a) then (((n : ℂ) + 1) * κ * q a) • p else 0 := by
      intro b
      have e : ((r : ℤ) - 1).toNat = r - 1 := by omega
      rw [oscN_apply_pos N κ b hr, oscN_apply_pos N κ b hr, e]
      simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, Int.cast_natCast]
      by_cases hc : r = n + 1 ∧ b = a
      · obtain ⟨h1, h2⟩ := hc
        subst h1 h2
        simp only [Nat.add_sub_cancel, and_self, ↓reduceIte, mul_one, mul_smul_comm, smul_add,
          smul_smul]
        push_cast
        module
      · have hne : ¬ ((n, a) = (r - 1, b)) := by
          rintro hh
          have h1 := (Prod.mk.inj hh).1
          have h2 := (Prod.mk.inj hh).2
          exact hc ⟨by omega, h2.symm⟩
        rw [ite_eq_right hc, ite_eq_right hne, mul_zero, add_zero, add_zero]
        simp only [mul_smul_comm]
    rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hrn : r = n + 1
    · rw [ite_eq_left hrn]
      simp only [hrn, true_and]
      rw [Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
    · rw [ite_eq_right hrn]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (fun hh => hrn hh.1)]

/-- **The normally ordered product of the boson `q·φ` with the vertex operator is `κ` times
its derivative**: for `κ β = 1` and sums over ranges that contain the nonzero terms,

  `∑_r (q·φ)(−1−r) V₍ⱼ₊ᵣ₎ p + ∑_r V₍ⱼ₋₁₋ᵣ₎ (q·φ)(r) p = −κ j V₍ⱼ₋₁₎ p`. -/
theorem vop_nprod {κ β : ℂ} (hκ : κ * β = 1) (q : Fin N → ℂ) (p : FockN N) :
    ∃ B : ℕ, ∀ (j : ℤ) (K L : ℕ), B + j.natAbs ≤ K → B ≤ L →
      ∑ r ∈ Finset.range K, oscQ κ q (-1 - r) (vop q β (j + r) p)
        + ∑ r ∈ Finset.range L, vop q β (j - 1 - r) (oscQ κ q r p)
        = (-(κ * j)) • vop q β (j - 1) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun j K L hK _ => ?_⟩
    have h2 : ∑ r ∈ Finset.range L, vop q β (j - 1 - r) (oscQ κ q r (MvPolynomial.C c)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        rw [oscQ_C κ q (Int.natCast_nonneg r), map_zero]
    have h1 : ∑ r ∈ Finset.range K, oscQ κ q (-1 - r) (vop q β (j + r) (MvPolynomial.C c)) =
        c • ∑ r ∈ Finset.range K, linX q r * gamZ q β (-j - 1 - r) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [oscQ_neg, vop_C, mul_smul_comm, show -(j + (r : ℤ)) - 1 = -j - 1 - r by ring]
    have hrec := gamZ_rec q β (-j) K (by omega)
    have hrec' : ∑ r ∈ Finset.range K, linX q r * gamZ q β (-j - 1 - r) =
        (κ * ((-j : ℤ) : ℂ)) • gamZ q β (-j) := by
      rw [mul_smul, hrec, smul_smul, hκ, one_smul]
    rw [h1, h2, add_zero, hrec', vop_C, show -(j - 1) - 1 = -j by ring, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨B₁, hB₁⟩ := h₁
    obtain ⟨B₂, hB₂⟩ := h₂
    refine ⟨max B₁ B₂, fun j K L hK hL => ?_⟩
    have e₁ := hB₁ j K L (by omega) (by omega)
    have e₂ := hB₂ j K L (by omega) (by omega)
    simp only [map_add, Finset.sum_add_distrib, smul_add]
    rw [← e₁, ← e₂]
    abel
  | mul_X p x ih =>
    obtain ⟨n, a⟩ := x
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + n + 2, fun j K L hK hL => ?_⟩
    have e₁ := hB j K L (by omega) (by omega)
    have e₂ := hB (j - n - 1) K L (by omega) (by omega)
    rw [mul_comm p (X (n, a))]
    have hs1 : ∑ r ∈ Finset.range K, oscQ κ q (-1 - r) (vop q β (j + r) (X (n, a) * p)) =
        X (n, a) * ∑ r ∈ Finset.range K, oscQ κ q (-1 - r) (vop q β (j + r) p)
          - q a • ∑ r ∈ Finset.range K,
              oscQ κ q (-1 - r) (vop q β (j - n - 1 + r) p) := by
      rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [vop_X_mul, map_sub, map_smul,
        show j + (r : ℤ) - n - 1 = j - n - 1 + r by ring]
      simp only [oscQ_neg]
      ring
    have hs2 : ∑ r ∈ Finset.range L, vop q β (j - 1 - r) (oscQ κ q r (X (n, a) * p)) =
        X (n, a) * ∑ r ∈ Finset.range L, vop q β (j - 1 - r) (oscQ κ q r p)
          - q a • ∑ r ∈ Finset.range L, vop q β (j - n - 1 - 1 - r) (oscQ κ q r p)
          + (((n : ℂ) + 1) * κ * q a) • vop q β (j - n - 1 - 1) p := by
      have hterm : ∀ r ∈ Finset.range L,
          vop q β (j - 1 - r) (oscQ κ q r (X (n, a) * p)) =
            (X (n, a) * vop q β (j - 1 - r) (oscQ κ q r p)
              - q a • vop q β (j - n - 1 - 1 - r) (oscQ κ q r p))
            + if r = n + 1 then (((n : ℂ) + 1) * κ * q a) • vop q β (j - n - 1 - 1) p
              else 0 := by
        intro r _
        rw [oscQ_X_mul, map_add, vop_X_mul,
          show j - 1 - (r : ℤ) - n - 1 = j - n - 1 - 1 - r by ring]
        congr 1
        by_cases hr : r = n + 1
        · subst hr
          rw [ite_eq_left rfl, ite_eq_left rfl, map_smul,
            show j - 1 - ((n + 1 : ℕ) : ℤ) = j - n - 1 - 1 by omega]
        · rw [ite_eq_right hr, ite_eq_right hr, map_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.smul_sum, Finset.sum_ite_eq' (Finset.range L) (n + 1),
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [hs1, hs2, vop_X_mul, show j - 1 - (n : ℤ) - 1 = j - n - 1 - 1 by ring]
    have e₁' : ∑ r ∈ Finset.range K, oscQ κ q (-1 - r) (vop q β (j + r) p) =
        (-(κ * j)) • vop q β (j - 1) p -
          ∑ r ∈ Finset.range L, vop q β (j - 1 - r) (oscQ κ q r p) :=
      eq_sub_of_add_eq e₁
    have e₂' : ∑ r ∈ Finset.range K, oscQ κ q (-1 - r) (vop q β (j - n - 1 + r) p) =
        (-(κ * ((j - n - 1 : ℤ) : ℂ))) • vop q β (j - n - 1 - 1) p -
          ∑ r ∈ Finset.range L, vop q β (j - n - 1 - 1 - r) (oscQ κ q r p) :=
      eq_sub_of_add_eq e₂
    rw [e₁', e₂']
    simp only [smul_sub, mul_sub, smul_smul, mul_smul_comm, Int.cast_sub, Int.cast_natCast,
      Int.cast_one]
    module

end

end VOA.HeisenbergN
