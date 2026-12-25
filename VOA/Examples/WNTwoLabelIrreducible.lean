/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNTwoLabelGeneration

/-!
# The modules of `W_N` with two labels are irreducible at an irrational level

Let `N = n + 2`, let the level `κ = α + 1` of the bosons be irrational, and let `ν`, `μ` be dominant
weights. Suppose that every fundamental module `T_{0,ω_r}` of the second family, `1 ≤ r ≤ N − 1`, is
spanned by at most `C(N, r)` vectors modulo the products `u₍₋ₖ₎b` with the states `u` of `W_N` of
positive weight (`Miura.FundamentalBound`).

**Theorem.**  Every nonzero submodule of the polynomials without the sum of the bosons in the Fock
module of momentum `κν − μ` contains the vector `1` (`Miura.one_mem_of_ne_bot`).  In particular the
module `T_{ν,μ}` with two labels, which `1` generates, is irreducible
(`Miura.twoLabelModule_irreducible`).

**Proof.**  Take a counterexample, for all dominant `μ`, with a homogeneous vector `s` of the lowest
degree `d`, and let `P` be the submodule that `s` generates.

* The products `b₍ₖ₎P` with `b ∈ T_{0,ω}` span a submodule of the Fock module with the labels
  `ν, μ + ω`.  It does not contain `1` (`Miura.one_notMem_span`): otherwise the constant term of
  `b(1)x` would be a three-point function for a vector `x ∈ P` of a positive degree `d'`, and by the
  selection rule `h(κν − μ) + d' = h(κν − μ − ω + e_S)` for a set `S` of indices.  At an irrational
  level this implies `|μ + ω − e_S + ρ| = |μ + ρ|`, so `e_S = ω` and `d' = 0`.
* The highest mode of the vertex operator of charge `−ω` that does not vanish on `s` gives the
  leading coefficient of the polynomial `s(x_{k,a} + ω_a w^{k+1})` in `w`
  (`HeisenbergN.vop_natDegree`).  Its degree is less than `d` unless this polynomial is constant in
  `w`, so by the choice of `d` it is.  If this holds for all fundamental weights, `s` is a constant
  (`Miura.eq_C_of_shift`).

## Main declarations

* `HeisenbergN.dirD`, `HeisenbergN.shiftHom_coeff_rec`, `HeisenbergN.dirD_eq_zero`,
  `HeisenbergN.vop_natDegree`.
* `Miura.FundamentalBound`, `Miura.ct_product_eq_zero`, `Miura.one_notMem_span`.
* `Miura.eq_C_of_shift`, `Miura.one_mem_generated`, **`Miura.one_mem_of_ne_bot`**,
  **`Miura.twoLabelModule_irreducible`**.
-/

/-! ## §1  Polynomials that do not change under a shift -/

namespace VOA.HeisenbergN

open MvPolynomial
open Finset (range)

noncomputable section

variable {N : ℕ} (q : Fin N → ℂ)

/-- The derivative in the direction of a charge, for the creation modes of one depth. -/
def dirD (n : ℕ) (P : FockN N) : FockN N := ∑ a, q a • pderiv (n, a) P

theorem dirD_mul_X (n m : ℕ) (a : Fin N) (P : FockN N) :
    dirD q n (P * X (m, a)) = dirD q n P * X (m, a) + if n = m then q a • P else 0 := by
  simp only [dirD, Finset.sum_mul, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_add,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_assoc, mul_comm]
  · by_cases h : n = m
    · subst h
      rw [ite_eq_left rfl, Finset.sum_eq_single a (fun b _ hb => by
        rw [Pi.single_eq_of_ne (by simpa using fun h => hb h.symm)]
        simp) (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, mul_one]
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun b _ => by
        rw [Pi.single_eq_of_ne (by simpa using fun h' => absurd h'.symm h)]
        simp

/-- The coefficients of the shifted polynomial, for a product with a creation variable. -/
theorem shiftHom_coeff_mul_X (D m : ℕ) (a : Fin N) (P : FockN N) :
    (shiftHom q (P * X (m, a))).coeff D = (shiftHom q P).coeff D * X (m, a) -
      if m + 1 ≤ D then q a • (shiftHom q P).coeff (D - (m + 1)) else 0 := by
  rw [map_mul, shiftHom_X, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, ← mul_assoc,
    Polynomial.coeff_mul_X_pow']
  congr 1
  split_ifs
  · rw [Polynomial.coeff_mul_C, smul_eq_C_mul, mul_comm]
  · rfl

/-- The constant coefficient of the shifted polynomial is the polynomial. -/
theorem shiftHom_coeff_zero (P : FockN N) : (shiftHom q P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P i hP => rw [shiftHom_coeff_mul_X, hP, ite_eq_right (by omega), sub_zero]

/-- **The recursion of the coefficients of the shifted polynomial**:
`D c_D(P) = −∑_{n < D} (n + 1) c_{D−n−1}(∂_n P)`, with the derivatives `∂_n` in the direction of the
charge. -/
theorem shiftHom_coeff_rec (P : FockN N) : ∀ D : ℕ, (D : ℂ) • (shiftHom q P).coeff D +
    ∑ n ∈ range D, ((n : ℂ) + 1) • (shiftHom q (dirD q n P)).coeff (D - n - 1) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro D
    have h1 : ∀ n, dirD q n (MvPolynomial.C c : FockN N) = 0 := fun n => by
      simp only [dirD, pderiv_C, smul_zero, Finset.sum_const_zero]
    rw [Finset.sum_eq_zero fun n _ => by rw [h1, map_zero, Polynomial.coeff_zero, smul_zero],
      add_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.coeff_C]
    split_ifs with h
    · rw [h, Nat.cast_zero, zero_smul]
    · rw [smul_zero]
  | add P Q hP hQ =>
    intro D
    have h1 : ∀ n, dirD q n (P + Q) = dirD q n P + dirD q n Q := fun n => by
      simp only [dirD, map_add, smul_add, Finset.sum_add_distrib]
    simp only [h1, map_add, Polynomial.coeff_add, smul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm, hP, hQ, add_zero]
  | mul_X P i hP =>
    obtain ⟨m, a⟩ := i
    intro D
    have h1 : ∀ n, (shiftHom q (dirD q n (P * X (m, a)))).coeff (D - n - 1) =
        (shiftHom q (dirD q n P)).coeff (D - n - 1) * X (m, a) -
          (if m + 1 ≤ D - n - 1 then
            q a • (shiftHom q (dirD q n P)).coeff (D - n - 1 - (m + 1)) else 0) +
          if n = m then q a • (shiftHom q P).coeff (D - n - 1) else 0 := fun n => by
      rw [dirD_mul_X, map_add, Polynomial.coeff_add, shiftHom_coeff_mul_X]
      congr 1
      split_ifs
      · rw [map_smul, Polynomial.coeff_smul]
      · rw [map_zero, Polynomial.coeff_zero]
    simp only [h1, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      shiftHom_coeff_mul_X]
    have h2 := congrArg (· * (X (m, a) : FockN N)) (hP D)
    simp only [add_mul, zero_mul, Finset.sum_mul, smul_mul_assoc] at h2
    by_cases hD : m + 1 ≤ D
    · -- the terms with the shifted index
      have h3 : ∑ n ∈ range D, ((n : ℂ) + 1) • (if m + 1 ≤ D - n - 1 then
          q a • (shiftHom q (dirD q n P)).coeff (D - n - 1 - (m + 1)) else 0) =
          q a • ∑ n ∈ range (D - (m + 1)), ((n : ℂ) + 1) •
            (shiftHom q (dirD q n P)).coeff (D - (m + 1) - n - 1) := by
        rw [Finset.smul_sum]
        symm
        refine Eq.trans (Finset.sum_congr rfl fun n hn => ?_) (Finset.sum_subset
          (Finset.range_mono (Nat.sub_le D (m + 1))) fun n _ hn => ?_)
        · have hn' := Finset.mem_range.mp hn
          rw [ite_eq_left (by omega), smul_comm, show D - (m + 1) - n - 1 = D - n - 1 - (m + 1) by
            omega]
        · have hn' := Finset.mem_range.not.mp hn
          rw [ite_eq_right (by omega), smul_zero]
      have h4 : ∑ n ∈ range D, ((n : ℂ) + 1) •
          (if n = m then q a • (shiftHom q P).coeff (D - n - 1) else 0) =
          ((m : ℂ) + 1) • q a • (shiftHom q P).coeff (D - (m + 1)) := by
        rw [Finset.sum_eq_single m (fun n _ hn => by rw [ite_eq_right hn, smul_zero])
          (fun hm => absurd (Finset.mem_range.mpr (by omega)) hm), ite_eq_left rfl,
          Nat.sub_sub]
      have h5 := hP (D - (m + 1))
      rw [h3, h4, ite_eq_left hD, eq_neg_of_add_eq_zero_right h5]
      push_cast [Nat.cast_sub hD]
      rw [eq_neg_of_add_eq_zero_right h2]
      module
    · have h3 : ∀ n, ¬ (m + 1 ≤ D - n - 1) := fun n => by omega
      have h4 : ∑ n ∈ range D, ((n : ℂ) + 1) •
          (if n = m then q a • (shiftHom q P).coeff (D - n - 1) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have hn' := Finset.mem_range.mp hn
          rw [ite_eq_right (by omega), smul_zero]
      simp only [h3, ite_false, smul_zero, Finset.sum_const_zero, sub_zero]
      rw [h4, ite_eq_right hD, smul_zero, sub_zero, add_zero]
      exact h2

/-- **A polynomial that does not change under the shifts along a charge** is killed by the
derivatives in the direction of the charge. -/
theorem dirD_eq_zero {P : FockN N} (h : (shiftHom q P).natDegree = 0) (n : ℕ) :
    dirD q n P = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h1 := shiftHom_coeff_rec q P (n + 1)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, zero_add,
    Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
      rw [ih m (Finset.mem_range.mp hm), map_zero, Polynomial.coeff_zero, smul_zero], zero_add,
    show n + 1 - n - 1 = 0 by omega, shiftHom_coeff_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem shiftHom_ne_zero {P : FockN N} (h : P ≠ 0) : shiftHom q P ≠ 0 := fun h0 => h (by
  rw [← shiftHom_coeff_zero q P, h0, Polynomial.coeff_zero])

/-- **The highest mode of the vertex operator** that does not vanish on a polynomial gives the
leading coefficient of the shifted polynomial. -/
theorem vop_natDegree (β : ℂ) (P : FockN N) :
    vop q β (((shiftHom q P).natDegree : ℤ) - 1) P = (shiftHom q P).leadingCoeff := by
  rw [vop_apply, resMap, Polynomial.lsum_apply, Polynomial.sum_over_range _ fun n => map_zero _,
    Finset.sum_range_succ, Finset.sum_eq_zero fun n hn => ?_, zero_add]
  · change gamZ q β _ * _ = _
    rw [show
      (((shiftHom q P).natDegree : ℤ) - (((shiftHom q P).natDegree : ℤ) - 1) - 1) = 0 by ring,
      gamZ_zero, one_mul]
    rfl
  · change gamZ q β _ * _ = _
    have hn' := Finset.mem_range.mp hn
    rw [gamZ_of_neg _ _ (by omega), zero_mul]

end

end VOA.HeisenbergN

/-! ## §2  The constant term of the products -/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

variable {α : ℂ} {hα : α + 1 ≠ 0} {n : ℕ}

variable (α hα n) in
/-- **The bound for a fundamental module of the second family**: the module `T_{0,ω_r}` is spanned
by at most `C(N, r)` vectors modulo the products `u₍₋ₖ₎b` with the states `u` of `W_N` of positive
weight. -/
def FundamentalBound (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (g : ℤ → Submodule ℂ (twoLabelSub α hα n 0 (fund m)).carrier)
    (v : J → (twoLabelSub α hα n 0 (fund m)).carrier),
    (twoLabelSub α hα n 0 (fund m)).toWeakModule.C1Span Set.univ g v ∧
      Nat.card J ≤ (n + 2).choose m

variable (α) in
theorem twoLabelMomentum_sub_ind (ν μ ω : Fin (n + 2) → ℤ) (S : Finset (Fin (n + 2))) :
    (fun a => twoLabelMomentum α ν (μ + ω) a + ind S a) = twoLabelMomentum α ν (μ + ω - ind S) := by
  funext a
  simp only [twoLabelMomentum, Pi.add_apply, Pi.sub_apply]
  push_cast
  ring

section Step

variable (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν μ : Fin (n + 2) → ℤ}
  (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
  (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) {m : ℕ} (hm : m ≤ n + 2)
  (hB : FundamentalBound α hα n m) {P : Submodule' (wFock α hα n (twoLabelMomentum α ν μ))}
  (hP : ∀ y ∈ P.carrier, ∀ l, sumDerivN (n + 2) l y = 0) (h1 : (1 : FockN (n + 2)) ∉ P.carrier)

include hκ hν hμ hm hB hP h1

/-- **The products with a homogeneous vector of a submodule that does not contain** `1` have no
constant term. -/
theorem ct_product_eq_zero (D : ℕ) : ∀ x ∈ P.carrier, x ∈ gradingZN (n + 2) (D : ℤ) →
    ∀ b ∈ (twoLabelSub α hα n 0 (fund m)).carrier, ∀ k : ℤ,
      ct (n + 2) ((tInt α hα n ν μ (fund m)).act b k x) = 0 := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro x hx hxD b hb k
  refine twoLabel_induction (hα := hα) 0 (fund m)
    (P := fun b => ct (n + 2) ((tInt α hα n ν μ (fund m)).act b k x) = 0) ?_ ?_ ?_ hb
  · simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply]
  · intro y z hy hz
    rw [map_add, Pi.add_apply, LinearMap.add_apply, map_add, hy, hz, add_zero]
  intro e b hb hbe
  by_contra h0
  obtain ⟨J, hJ, g, v, hC, hcard⟩ := hB
  -- the vector has positive degree
  have hD : D ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hxD
    have h2 := eq_ct_smul hxD
    by_cases h3 : ct (n + 2) x = 0
    · rw [h3, zero_smul] at h2
      rw [h2, map_zero, map_zero] at h0
      exact h0 rfl
    · refine h1 ((P.carrier.smul_mem_iff h3).mp ?_)
      rwa [← h2]
  obtain ⟨S, hS, hS'⟩ := fusion_left_functional (fund_momentum α m)
    (one_mem_twoLabelSub α hα n 0 (fund m)) hC hcard hm (r := twoLabelMomentum α ν (μ + fund m))
    (fun S S' hS hS' h => by
      rw [twoLabelMomentum_sub_ind, twoLabelMomentum_sub_ind] at h
      exact ind_injective (sub_right_injective (label_eq_of_hwChar hκ hν (by
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_sub_distrib, sum_ind, hS, hS']) h)))
    (tInt α hα n ν μ (fund m))
    (fun b => tInt_fin (hα := hα) ν μ (fund m) (D := 0) (fun d hd y hy => ct_of_mem hd hy) hxD b)
    (fun s _ u hu j hj b' hb' k' => by
      have h2 := wFock_mode_mem (twoLabelMomentum α ν μ) hu hxD j
      rcases lt_or_ge ((s : ℤ) + D - j - 1) 0 with h3 | h3
      · rw [gradingZN_of_neg h3, Submodule.mem_bot] at h2
        rw [h2, map_zero, map_zero]
      · refine ih ((s : ℤ) + D - j - 1).toNat (by omega) _ (P.act_mem u j hx) ?_ b' hb' k'
        rwa [Int.toNat_of_nonneg h3])
    (c := confWeight α (twoLabelMomentum α ν μ) + (D : ℤ))
    (fun b' _ k' => by
      rw [conformal_mode_centred _ hxD (hP x hx), map_smul, map_smul, smul_eq_mul]) hb h0
    fun k' hk' => ct_of_mem (d := e + D - k' - 1) (fun h2 => by
      have h3 := tInt_mem (hα := hα) ν μ (fund m) hbe hxD k
      refine h0 (ct_of_mem (d := e + D - k - 1) (by omega) h3)) (tInt_mem ν μ (fund m) hbe hxD k')
  -- the set is that of the first indices
  rw [twoLabelMomentum_sub_ind] at hS'
  have h2 : ∑ a, (fund m a - ind S a) = 0 := by
    rw [Finset.sum_sub_distrib, sum_fund m hm, sum_ind, hS, sub_self]
  have hsum : ∑ a, μ a = ∑ a, (μ + fund m - ind S : Fin (n + 2) → ℤ) a := by
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind,
      hS, sum_fund m hm, add_sub_cancel_right]
  have hq := quadratic_eq hα hκ hsum hS'.symm
  have h3 := sum_mul_fund_sub_ind (fun a b hab => lt_of_dominant hμ hab) hm hS
  have h4 : ∑ a, (2 * μ a + (n + 1 - 2 * a.val)) * (fund m a - ind S a) +
      ∑ a, (fund m a - ind S a) ^ 2 = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hq
    rw [← Finset.sum_add_distrib, ← neg_eq_zero, ← Finset.sum_neg_distrib, ← hq]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have h5 : 0 ≤ ∑ a, (fund m a - ind S a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h6 := h3.2 (by linarith [h3.1])
  rw [show ind S = fund m from funext h6, add_sub_cancel_right] at hS'
  have h7 : ((D : ℤ) : ℂ) = 0 := by linear_combination -hS'
  exact hD (by exact_mod_cast h7)

/-- **The span of the products with a submodule that does not contain** `1` does not contain `1`. -/
theorem one_notMem_span (hgr : P.carrier ≤ ⨆ d : ℤ, P.carrier ⊓ gradingZN (n + 2) d) :
    (1 : FockN (n + 2)) ∉
      ((tInt α hα n ν μ (fund m)).span (twoLabelSub α hα n 0 (fund m)) P).carrier := by
  intro h2
  have h3 : ((tInt α hα n ν μ (fund m)).span (twoLabelSub α hα n 0 (fund m)) P).carrier ≤
      LinearMap.ker (ct (n + 2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, x, hx, k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Submodule.iSup_induction _
      (motive := fun x => ct (n + 2) ((tInt α hα n ν μ (fund m)).act b k x) = 0) (hgr hx)
      (fun d y hy => ?_) (by rw [map_zero, map_zero]) fun y z hy hz => by
        rw [map_add, map_add, hy, hz, add_zero]
    rcases lt_or_ge d 0 with hd | hd
    · have h4 : y ∈ gradingZN (n + 2) d := hy.2
      rw [gradingZN_of_neg hd, Submodule.mem_bot] at h4
      rw [h4, map_zero, map_zero]
    · refine ct_product_eq_zero hκ hν hμ hm hB hP h1 d.toNat y hy.1 ?_ b hb k
      rw [Int.toNat_of_nonneg hd]
      exact hy.2
  have h4 := h3 h2
  rw [LinearMap.mem_ker, ct_one] at h4
  exact one_ne_zero h4

end Step

/-! ## §3  Irreducibility -/

theorem fund_dominant (m : ℕ) (a b : Fin (n + 2)) (h : b.val = a.val + 1) :
    fund m b ≤ fund m a := by
  simp only [fund]
  split_ifs <;> omega

/-- **A polynomial without the sum of the bosons that does not change under the shifts along the
fundamental weights** is a constant. -/
theorem eq_C_of_shift {s : FockN (n + 2)} (hc : ∀ l, sumDerivN (n + 2) l s = 0)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 →
      (shiftHom (cen (twoLabelMomentum α 0 (fund (n := n) m))) s).natDegree = 0) :
    s = MvPolynomial.C (s.coeff 0) := by
  -- the derivatives along the fundamental weights
  have h1 : ∀ m : ℕ, m ≤ n + 2 → ∀ k : ℕ,
      ∑ a : Fin (n + 2), (fund m a : ℂ) • pderiv (k, a) s = 0 := by
    intro m hm k
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact Finset.sum_eq_zero fun a _ => by simp [fund]
    rcases hm.eq_or_lt with rfl | hm'
    · have h2 := hc k
      rw [sumDerivN_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun a _ => by simp [fund, a.isLt]
    · have h2 := dirD_eq_zero _ (h m hm0 (by omega)) k
      have h3 := hc k
      rw [sumDerivN_apply] at h3
      have h4 : dirD (cen (twoLabelMomentum α 0 (fund m))) k s =
          -∑ a : Fin (n + 2), (fund m a : ℂ) • pderiv (k, a) s -
            ((∑ b, twoLabelMomentum α 0 (fund (n := n) m) b) / ((n + 2 : ℕ) : ℂ)) •
              ∑ a : Fin (n + 2), pderiv (k, a) s := by
        rw [dirD, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h5 : twoLabelMomentum α 0 (fund m) a = -(fund m a : ℂ) := by
          simp [twoLabelMomentum, momentum]
        rw [cen, h5]
        module
      rw [h4, h3, smul_zero, sub_zero, neg_eq_zero] at h2
      exact h2
  refine eq_C_of_pderiv fun i => ?_
  obtain ⟨k, a⟩ := i
  have h2 := congrArg₂ (· - ·) (h1 (a.val + 1) a.isLt k) (h1 a.val a.isLt.le k)
  simp only [← Finset.sum_sub_distrib, ← sub_smul, sub_zero] at h2
  rw [Finset.sum_eq_single a (fun b _ hb => by
    have h3 : b.val ≠ a.val := fun h => hb (Fin.ext h)
    rw [show (fund (a.val + 1) b : ℂ) - fund a.val b = 0 by
      simp only [fund]
      split_ifs <;> first | omega | norm_num, zero_smul])
    (fun h => absurd (Finset.mem_univ a) h)] at h2
  simpa [fund] using h2

section Main

variable (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν : Fin (n + 2) → ℤ}
  (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
  (hB : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → FundamentalBound α hα n m)

include hκ hν hB

/-- **Every homogeneous polynomial without the sum of the bosons generates the vector** `1`, in a
Fock module of momentum `κν − μ` for dominant `ν`, `μ` at an irrational level, if the fundamental
modules of the second family satisfy the bound. -/
theorem one_mem_generated (d : ℕ) : ∀ {μ : Fin (n + 2) → ℤ},
    (∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) → ∀ {s : FockN (n + 2)},
      s ∈ gradingZN (n + 2) (d : ℤ) → (∀ l, sumDerivN (n + 2) l s = 0) → s ≠ 0 →
        (1 : FockN (n + 2)) ∈
          (Submodule'.generated (wFock α hα n (twoLabelMomentum α ν μ)) s).carrier := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro μ hμ s hs hc h0
  by_contra h1
  set P := Submodule'.generated (wFock α hα n (twoLabelMomentum α ν μ)) s with hP
  have hPc : ∀ y ∈ P.carrier, ∀ l, sumDerivN (n + 2) l y = 0 := fun y hy =>
    mem_centred.mp (Submodule'.generated_le (centredSub α hα n (twoLabelMomentum α ν μ))
      (mem_centred.mpr hc) hy)
  have hsP : s ∈ P.carrier := Submodule'.mem_generated _ s
  -- the shifts along the fundamental weights do not change the vector
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 →
      (shiftHom (cen (twoLabelMomentum α 0 (fund (n := n) m))) s).natDegree = 0 := by
    intro m hm1 hm
    by_contra hD
    set F := shiftHom (cen (twoLabelMomentum α 0 (fund (n := n) m))) s with hF
    have h2 : (tInt α hα n ν μ (fund m)).act 1 ((F.natDegree : ℤ) - 1) s = F.leadingCoeff := by
      rw [tInt_one, hF, vop_natDegree]
    have h3 : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (shiftHom_ne_zero _ h0)
    have h4 := tInt_mem (hα := hα) ν μ (fund m) one_mem_gradingZN hs ((F.natDegree : ℤ) - 1)
    rw [h2, show (0 : ℤ) + d - ((F.natDegree : ℤ) - 1) - 1 = d - F.natDegree by ring] at h4
    have h5 : F.natDegree ≤ d := by
      by_contra h6
      rw [gradingZN_of_neg (by omega), Submodule.mem_bot] at h4
      exact h3 h4
    have h6 : ∀ l, sumDerivN (n + 2) l F.leadingCoeff = 0 := fun l => by
      rw [← h2]
      exact tInt_centred ν μ (fund m) (fun l => (sumDerivN (n + 2) l).map_one_eq_zero) hc _ l
    have h7 := ih (d - F.natDegree) (by omega) (μ := μ + fund m) (fun a b hab => by
      have h8 := hμ a b hab
      have h9 := fund_dominant (n := n) m a b hab
      simp only [Pi.add_apply]
      omega) (by rwa [Nat.cast_sub h5]) h6 h3
    refine one_notMem_span hκ hν hμ (by omega) (hB m hm1 hm) hPc h1
      (generated_le_iSup (twoLabelMomentum α ν μ) hs) (Submodule'.generated_le _ ?_ h7)
    rw [← h2]
    exact WeakIntertwiner.act_mem_span _ (one_mem_twoLabelSub α hα n 0 (fund m)) hsP _
  -- so it is a constant
  have h2 := eq_C_of_shift hc key
  have h3 : s.coeff 0 ≠ 0 := fun h => h0 (by rw [h2, h, map_zero])
  refine h1 ((P.carrier.smul_mem_iff h3).mp ?_)
  rwa [smul_eq_C_mul, mul_one, ← h2]

/-- **Every nonzero submodule of the polynomials without the sum of the bosons contains the vector**
`1`: in a Fock module of momentum `κν − μ` for dominant `ν`, `μ` at an irrational level, if the
fundamental modules of the second family satisfy the bound. -/
theorem one_mem_of_ne_bot {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a)
    (P : Submodule' (wFock α hα n (twoLabelMomentum α ν μ)))
    (hP : ∀ y ∈ P.carrier, ∀ l, sumDerivN (n + 2) l y = 0) (hne : P.carrier ≠ ⊥) :
    (1 : FockN (n + 2)) ∈ P.carrier := by
  obtain ⟨y, hy, hy0⟩ := P.carrier.exists_mem_ne_zero_of_ne_bot hne
  -- the homogeneous components lie in the submodule
  have h1 : ∀ d : ℤ, piHom (ambient α hα (n + 2)) d y ∈ P.carrier := fun d =>
    piHom_mem_of_L0_stable (fun x hx => by
      have h2 := P.act_mem (wN α hα n).conformalVector 1 hx
      rw [WeakModule.act_def, conformal_mode_eq _ (hP x hx)] at h2
      exact (P.carrier.add_mem_iff_left (P.carrier.smul_mem _ hx)).mp h2) d hy
  obtain ⟨d, hd⟩ : ∃ d : ℤ, piHom (ambient α hα (n + 2)) d y ≠ 0 := by
    by_contra h2
    push Not at h2
    refine hy0 ?_
    have h3 : DirectSum.decompose (ambient α hα (n + 2)).grading y = 0 := by
      refine DFinsupp.ext fun d => Subtype.ext ?_
      exact h2 d
    rw [← DirectSum.decompose_zero] at h3
    exact (DirectSum.decompose (ambient α hα (n + 2)).grading).injective h3
  have h2 : piHom (ambient α hα (n + 2)) d y ∈ gradingZN (n + 2) d :=
    piHom_mem (ambient α hα (n + 2)) d y
  have h3 : 0 ≤ d := by
    by_contra h4
    rw [gradingZN_of_neg (by omega), Submodule.mem_bot] at h2
    exact hd h2
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h3
  exact Submodule'.generated_le P (h1 d)
    (one_mem_generated hκ hν hB d hμ h2 (hP _ (h1 d)) hd)

/-- **The modules of `W_N` with two dominant labels are irreducible** at an irrational level, if the
fundamental modules of the second family satisfy the bound. -/
theorem twoLabelModule_irreducible {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) :
    (twoLabelModule α hα n ν μ).IsIrreducible := by
  refine ⟨⟨⟨⟨1, one_mem_twoLabelSub α hα n ν μ⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩,
    fun S => ?_⟩
  let P : Submodule' (wFock α hα n (twoLabelMomentum α ν μ)) :=
    { carrier := S.carrier.map (twoLabelSub α hα n ν μ).carrier.subtype
      act_mem := fun u k y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨_, S.act_mem u k hx, rfl⟩ }
  by_cases h : P.carrier = ⊥
  · refine Or.inl ((Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext ?_)
    have h1 : (x : FockN (n + 2)) ∈ P.carrier := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    exact h1
  · refine Or.inr (eq_top_iff.mpr fun x _ => ?_)
    have h1 := one_mem_of_ne_bot hκ hν hB hμ P (by
      rintro _ ⟨x, _, rfl⟩
      exact twoLabel_centred ν μ x.2) h
    obtain ⟨y, hy, hxy⟩ := Submodule'.generated_le P h1 x.2
    exact (Subtype.ext hxy : y = x) ▸ hy

end Main

end

end VOA.Miura
