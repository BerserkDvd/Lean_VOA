/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.SmoothEnergy
import VOA.Examples.WNFusion
import VOA.Examples.WNTwoLabels

/-!
# Fusion of the modules of `W_N` with two labels with the fundamental modules

Let `N = n + 2` and let the level `κ = α + 1` of the bosons be irrational.  Let `ω = ω_r` be a
fundamental weight, and let `R` be a submodule of the Fock module of momentum `−ω` that contains the
vector `1`, consists of polynomials without the sum of the bosons, is spanned by homogeneous
vectors, and is spanned modulo the products `u₍₋ₖ₎b`, with the states `u` of `W_N` of positive
weight, by at most `C(N, r)` vectors.

**Theorem** (`Miura.tInt_mem_of_bound`).  For dominant weights `ν`, `μ` the products of the vectors
of `R` with the vectors of the module `T_{ν,μ}` lie in `T_{ν,μ+ω}`.

It is enough to take the vector `1` of `T_{ν,μ}`.  If some `b₍ₖ₎1` does not lie in `T_{ν,μ+ω}`, take
the lowest degree `D > 0` where this happens and a functional that vanishes on `T_{ν,μ+ω}` in this
degree.  The selection rule (`Miura.fusion_right_functional`) gives a set `S` of `r` indices with
`h(κν − μ − ω) + D = h(κν − μ − e_S)`.  At an irrational level the quadratic parts agree
(`Miura.quadratic_eq`): `|μ + ω + ρ| = |μ + e_S + ρ|`.  Since the entries of `μ + ρ` are strictly
decreasing, this implies `e_S = ω` (`Miura.sum_mul_fund_sub_ind`) and `D = 0`.

For `ν = μ = 0` the products `b₍₋₁₎1 = b` show that `R` is the module `T_{0,ω}` that `1` generates
(`Miura.eq_fundamental_of_bound`).

## Main declarations

* `Miura.conformal_mode_eq`, `Miura.conformal_mode_centred` — `L₀` on the polynomials without the
  sum of the bosons.
* `Miura.label_eq_of_hwChar`, `Miura.confWeight_sub`, `Miura.quadratic_eq` — weights at an
  irrational level.
* `Miura.generated_le_iSup`, `Miura.graded_induction`, `Miura.twoLabel_centred`.
* `Miura.tInt`, **`Miura.tInt_mem_of_bound`**, **`Miura.eq_fundamental_of_bound`**.
-/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)
open Finset (range)

noncomputable section

variable {α : ℂ} {hα : α + 1 ≠ 0} {n : ℕ}

/-! ## §1  The energy on the polynomials without the sum of the bosons -/

/-- The energy operator of the bosons on a Fock module is the degree up to a constant. -/
theorem exists_fock_energy (p : Fin (n + 2) → ℂ) : ∃ C : ℂ, ∀ y : FockN (n + 2),
    mode ((fock α hα p).YM (ambient α hα (n + 2)).conformalVector) 1 y =
      (ambient α hα (n + 2)).L 0 y + C • y := by
  -- the commutators with the creation modes
  have hX : ∀ (B : WeakModule (ambient α hα (n + 2)) (FockN (n + 2))) (k : ℕ) (a : Fin (n + 2))
      (y : FockN (n + 2)), (∀ y, mode (B.YM (X (0, a))) (-(k : ℤ) - 1) y = X (k, a) * y) →
        B.energy (X (k, a) * y) = X (k, a) * B.energy y + ((k : ℂ) + 1) • (X (k, a) * y) := by
    intro B k a y hB
    have h1 : (X (0, a) : FockN (n + 2)) ∈ (ambient α hα (n + 2)).grading 1 := by
      have h2 := X_mem_gradingZN (N := n + 2) 0 a
      rwa [Nat.cast_zero, zero_add] at h2
    have h2 := B.energy_mode h1 (-(k : ℤ) - 1) y
    rw [hB, hB] at h2
    rw [h2]
    push_cast
    module
  have hosc : ∀ (k : ℕ) (a : Fin (n + 2)) (y : FockN (n + 2)),
      mode ((fock α hα p).YM (X (0, a))) (-(k : ℤ) - 1) y = X (k, a) * y := fun k a y => by
    rw [fock_X, fockOsc_of_ne α p a (by omega), oscN_neg_eq_mulXN]
  have hosc' : ∀ (k : ℕ) (a : Fin (n + 2)) (y : FockN (n + 2)),
      mode ((adjointWeakModule (ambient α hα (n + 2))).YM (X (0, a))) (-(k : ℤ) - 1) y =
        X (k, a) * y := fun k a y => by
    change mode ((ambient α hα (n + 2)).Y (X (0, a))) (-(k : ℤ) - 1) y = _
    rw [ambient_mode_X, oscN_neg_eq_mulXN]
  -- on the vector `1`
  have h1 : (fock α hα p).energy (1 : FockN (n + 2)) ∈ gradingZN (n + 2) 0 := by
    have h2 := fock_mode_mem α hα p (k := 2) ((ambient α hα (n + 2)).conformal_mem)
      (one_mem_gradingZN (N := n + 2)) 1
    rwa [show (2 : ℤ) + 0 - 1 - 1 = 0 by norm_num] at h2
  have h2 : (ambient α hα (n + 2)).L 0 (1 : FockN (n + 2)) = 0 := by
    rw [(ambient α hα (n + 2)).L_zero_grading _ (one_mem_gradingZN (N := n + 2)), Int.cast_zero,
      zero_smul]
  refine ⟨ct (n + 2) ((fock α hα p).energy 1), fun y => ?_⟩
  change (fock α hα p).energy y = _
  induction y using MvPolynomial.induction_on with
  | C c =>
    rw [← mul_one (MvPolynomial.C c), ← smul_eq_C_mul, map_smul, map_smul, h2, smul_zero, zero_add,
      eq_ct_smul h1, map_smul, ct_one, smul_eq_mul, mul_one, smul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, smul_add]
    abel
  | mul_X x i hx =>
    obtain ⟨k, a⟩ := i
    have h3 := hX (adjointWeakModule (ambient α hα (n + 2))) k a x (hosc' k a)
    change (ambient α hα (n + 2)).L 0 (X (k, a) * x) =
      X (k, a) * (ambient α hα (n + 2)).L 0 x + _ at h3
    rw [mul_comm x, hX (fock α hα p) k a x (hosc k a), hx, h3, mul_add, mul_smul_comm]
    abel

/-- The normally ordered square of the sum of the bosons on a polynomial that does not contain
it. -/
theorem sum_square_mode (p : Fin (n + 2) → ℂ) {x : FockN (n + 2)}
    (hx : ∀ l, sumDerivN (n + 2) l x = 0) :
    mode ((fock α hα p).YM ((ambient α hα (n + 2)).smul (gen α (n + 2) 1) (-1) (gen α (n + 2) 1)))
      1 x = ((∑ a, p a) ^ 2) • x := by
  have hu : gen α (n + 2) 1 = currentStateN (n + 2) fun _ => 1 := by
    rw [gen_one]
    simp only [currentStateN, one_smul]
  have h1 : ∀ i : ℕ, mode ((fock α hα p).YM (gen α (n + 2) 1)) i x =
      if i = 0 then (∑ a, p a) • x else 0 :=
    fun i => by rw [hu, fock_currentStateN, fockCur_sum_eq p hx]
  have hz : ∀ i : ℕ, 1 ≤ i → mode ((fock α hα p).YM (gen α (n + 2) 1)) i x = 0 := fun i hi => by
    rw [h1, ite_eq_right (by omega)]
  have h0 : mode ((fock α hα p).YM (gen α (n + 2) 1)) 0 x = (∑ a, p a) • x := by
    have h := h1 0
    rwa [Nat.cast_zero, ite_eq_left rfl] at h
  have h := (fock α hα p).product_mode_of_bound (gen α (n + 2) 1) (gen α (n + 2) 1) x (-1) 1 1
    (fun i hi => by
      have := hz (i + 1) (by omega)
      rwa [show (((i + 1 : ℕ) : ℤ)) = 1 + i by push_cast; ring] at this)
    (fun i hi => hz i hi)
  have h10 : negOnePow (-1) = -1 := by
    rw [show (-1 : ℤ) = 0 - 1 by ring, negOnePow_pred, show negOnePow 0 = 1 by simp [negOnePow]]
  have h11 := hz 1 le_rfl
  rw [Nat.cast_one] at h11
  change mode ((fock α hα p).YM (mode ((ambient α hα (n + 2)).Y (gen α (n + 2) 1)) (-1)
    (gen α (n + 2) 1))) 1 x = _
  rw [h, Finset.sum_range_one, pow_zero, Nat.cast_zero, cbz_zero, one_mul, one_smul, add_zero, h11,
    map_zero, zero_sub, h10, neg_one_smul, neg_neg, h0, map_smul, show (-1 : ℤ) + 1 - 0 = 0 by
      norm_num, h0, smul_smul, sq]

/-- **`L₀` of `W_N` on the polynomials without the sum of the bosons** in a Fock module is that of
the bosons plus the conformal weight. -/
theorem conformal_mode_eq (p : Fin (n + 2) → ℂ) {x : FockN (n + 2)}
    (hx : ∀ l, sumDerivN (n + 2) l x = 0) :
    mode ((wFock α hα n p).YM (wN α hα n).conformalVector) 1 x =
      (ambient α hα (n + 2)).L 0 x + confWeight α p • x := by
  obtain ⟨C, hC⟩ := exists_fock_energy (hα := hα) p
  have h1 : ∀ x : FockN (n + 2), (∀ l, sumDerivN (n + 2) l x = 0) →
      mode ((wFock α hα n p).YM (wN α hα n).conformalVector) 1 x =
        (ambient α hα (n + 2)).L 0 x + (C - 1 / (2 * (((n + 2 : ℕ) : ℂ) * (α + 1))) *
          (∑ a, p a) ^ 2) • x := by
    intro x hx
    rw [wFock_mode']
    have h2 : wPoly α hα n (wN α hα n).conformalVector = _ := coe_wAlgebra_conformalVector α hα n
    rw [h2, map_sub, map_smul, mode_sub, mode_smul, LinearMap.sub_apply, LinearMap.smul_apply, hC,
      sum_square_mode p hx]
    module
  have h2 := conformal_mode_one α hα n p
  have h3 := h1 1 fun l => (sumDerivN (n + 2) l).map_one_eq_zero
  rw [(ambient α hα (n + 2)).L_zero_grading _ (one_mem_gradingZN (N := n + 2)), Int.cast_zero,
    zero_smul, zero_add] at h3
  have h4 := congrArg (ct (n + 2)) (h3.symm.trans h2)
  rw [map_smul, map_smul, ct_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h4
  rw [h1 x hx, h4]

/-- On the homogeneous polynomials without the sum of the bosons `L₀` is the degree plus the
conformal weight. -/
theorem conformal_mode_centred (p : Fin (n + 2) → ℂ) {d : ℤ} {y : FockN (n + 2)}
    (hy : y ∈ gradingZN (n + 2) d) (hc : ∀ l, sumDerivN (n + 2) l y = 0) :
    mode ((wFock α hα n p).YM (wN α hα n).conformalVector) 1 y = (confWeight α p + d) • y := by
  rw [conformal_mode_eq p hc, (ambient α hα (n + 2)).L_zero_grading _ hy]
  module

/-! ## §2  Weights at an irrational level -/

omit hα in
/-- An integral multiple of an irrational number is an integer only if both are zero. -/
theorem eq_zero_of_irrational {κ : ℂ} (hκ : ∀ x : ℚ, κ ≠ x) {a b : ℤ} (h : κ * a = b) :
    a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    rw [ha, Int.cast_zero, mul_zero] at h
    exact_mod_cast h.symm
  · refine absurd ?_ (hκ ((b : ℚ) / a))
    have ha' : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
    push_cast
    rw [eq_div_iff ha', h]

/-- A weight that decreases from each index to the next is decreasing. -/
theorem le_of_step {ν : Fin (n + 2) → ℤ} (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    {a b : Fin (n + 2)} (hab : a ≤ b) : ν b ≤ ν a := by
  obtain ⟨b, hb⟩ := b
  have hab' : a.val ≤ b := hab
  induction b, hab' using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab' ih =>
    exact (hν ⟨b, by omega⟩ ⟨b + 1, hb⟩ rfl).trans (ih (by omega) hab')

/-- **At an irrational level the highest weight determines the second label.** -/
theorem label_eq_of_hwChar (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν μ μ' : Fin (n + 2) → ℤ}
    (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) (hsum : ∑ a, μ a = ∑ a, μ' a)
    (h : ∀ s : ℕ, 1 ≤ s → ∀ u ∈ (wN α hα n).grading s,
      hwChar α hα n (twoLabelMomentum α ν μ) u = hwChar α hα n (twoLabelMomentum α ν μ') u) :
    μ = μ' := by
  have hs : ∑ a, twoLabelMomentum α ν μ a = ∑ a, twoLabelMomentum α ν μ' a := by
    simp only [twoLabelMomentum, Finset.sum_sub_distrib]
    rw [show ∑ a, (μ a : ℂ) = ∑ a, (μ' a : ℂ) by exact_mod_cast hsum]
  funext a
  obtain ⟨σ, hσ⟩ := exists_dot_of_hwChar h hs
  obtain ⟨b, hb⟩ : ∃ b : Fin (n + 2), twoLabelMomentum α ν μ' a - (a.val : ℂ) * α =
      twoLabelMomentum α ν μ b - (b.val : ℂ) * α := ⟨σ a, by rw [hσ, dot]; ring⟩
  simp only [twoLabelMomentum, momentum] at hb
  have h1 : (α + 1) * ((ν a - a.val - (ν b - b.val) : ℤ) : ℂ) =
      ((μ' a - a.val - (μ b - b.val) : ℤ) : ℂ) := by
    push_cast
    linear_combination hb
  obtain ⟨h2, h3⟩ := eq_zero_of_irrational hκ h1
  have h4 : a = b := by
    rcases lt_trichotomy a b with h5 | h5 | h5
    · have h6 := le_of_step hν h5.le
      have h7 : a.val < b.val := h5
      omega
    · exact h5
    · have h6 := le_of_step hν h5.le
      have h7 : b.val < a.val := h5
      omega
  subst h4
  omega

/-- The difference of the conformal weights for two second labels with the same sum. -/
theorem confWeight_sub (hα : α + 1 ≠ 0) (ν μ μ' : Fin (n + 2) → ℤ) (hsum : ∑ a, μ a = ∑ a, μ' a) :
    2 * (confWeight α (twoLabelMomentum α ν μ) - confWeight α (twoLabelMomentum α ν μ')) *
        (α + 1) =
      ((∑ a, (μ a ^ 2 + (n + 1 - 2 * a.val) * μ a) -
        ∑ a, (μ' a ^ 2 + (n + 1 - 2 * a.val) * μ' a) : ℤ) : ℂ) -
      (α + 1) * ((∑ a, (2 * ν a + (n + 1 - 2 * a.val)) * (μ a - μ' a) : ℤ) : ℂ) := by
  have hs : ∑ a, twoLabelMomentum α ν μ a = ∑ a, twoLabelMomentum α ν μ' a := by
    simp only [twoLabelMomentum, Finset.sum_sub_distrib]
    rw [show ∑ a, (μ a : ℂ) = ∑ a, (μ' a : ℂ) by exact_mod_cast hsum]
  rw [confWeight, confWeight, hs]
  push_cast
  rw [← sub_eq_zero]
  have h1 : ∀ (A B C D S : ℂ), 2 * (1 / (2 * (α + 1)) * (A - S) + α / (α + 1) * B -
      (1 / (2 * (α + 1)) * (C - S) + α / (α + 1) * D)) * (α + 1) = (A - C) + 2 * α * (B - D) := by
    intro A B C D S
    field_simp
    ring
  rw [h1]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [twoLabelMomentum, momentum]
  ring

/-- **At an irrational level the conformal weights for two second labels** differ by an integer only
if the quadratic forms agree. -/
theorem quadratic_eq (hα : α + 1 ≠ 0) (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν μ μ' : Fin (n + 2) → ℤ}
    (hsum : ∑ a, μ a = ∑ a, μ' a) {d : ℤ} (h : confWeight α (twoLabelMomentum α ν μ) + d =
      confWeight α (twoLabelMomentum α ν μ')) :
    ∑ a, (μ a ^ 2 + (n + 1 - 2 * a.val) * μ a) = ∑ a, (μ' a ^ 2 + (n + 1 - 2 * a.val) * μ' a) := by
  have h1 := confWeight_sub hα ν μ μ' hsum
  rw [show confWeight α (twoLabelMomentum α ν μ) - confWeight α (twoLabelMomentum α ν μ') =
    -(d : ℂ) by linear_combination h] at h1
  have h2 := (eq_zero_of_irrational hκ (a := ∑ a, (2 * ν a + (n + 1 - 2 * a.val)) * (μ a - μ' a) -
      2 * d) (b := ∑ a, (μ a ^ 2 + (n + 1 - 2 * a.val) * μ a) -
        ∑ a, (μ' a ^ 2 + (n + 1 - 2 * a.val) * μ' a)) (by
    push_cast at h1 ⊢
    linear_combination h1)).2
  omega

theorem sum_fund (m : ℕ) (hm : m ≤ n + 2) : ∑ a : Fin (n + 2), fund m a = m := by
  simp only [fund, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rw [Fin.card_filter_val_lt, min_eq_right hm]

theorem sum_ind (S : Finset (Fin (n + 2))) : ∑ a, ind S a = S.card := by
  simp [ind]

/-- **The first `r` indices give the largest sum** of a strictly decreasing sequence over `r`
indices. -/
theorem sum_mul_fund_sub_ind {x : Fin (n + 2) → ℤ} (hx : ∀ a b : Fin (n + 2), a < b → x b < x a)
    {m : ℕ} (hm : m ≤ n + 2) {S : Finset (Fin (n + 2))} (hS : S.card = m) :
    0 ≤ ∑ a, x a * (fund m a - ind S a) ∧
      (∑ a, x a * (fund m a - ind S a) = 0 → ∀ a, ind S a = fund m a) := by
  have h0 : ∑ a, (fund m a - ind S a) = 0 := by
    rw [Finset.sum_sub_distrib, sum_fund m hm, sum_ind, hS, sub_self]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h1 : S = ∅ := Finset.card_eq_zero.mp hS
    subst h1
    simp [fund, ind]
  set c := x ⟨m - 1, by omega⟩ with hc
  have h1 : ∑ a, x a * (fund m a - ind S a) = ∑ a, (x a - c) * (fund m a - ind S a) := by
    simp only [sub_mul _ c, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib (f := fund m), h0, mul_zero, sub_zero]
  have h2 : ∀ a : Fin (n + 2), 0 ≤ (x a - c) * (fund m a - ind S a) := by
    intro a
    by_cases ha : a.val < m
    · have h3 : c ≤ x a := by
        rcases (Nat.le_sub_one_of_lt ha).eq_or_lt with h4 | h4
        · rw [hc, show a = ⟨m - 1, by omega⟩ from Fin.ext h4]
        · exact (hx a ⟨m - 1, by omega⟩ h4).le
      refine mul_nonneg (by omega) ?_
      rw [fund, ite_eq_left ha, ind]
      split_ifs <;> norm_num
    · have h3 : x a < c := hx ⟨m - 1, by omega⟩ a (by
        change m - 1 < a.val
        omega)
      refine mul_nonneg_of_nonpos_of_nonpos (by omega) ?_
      rw [fund, ite_eq_right ha, ind]
      split_ifs <;> norm_num
  refine ⟨h1 ▸ Finset.sum_nonneg fun a _ => h2 a, fun h3 => ?_⟩
  rw [h1, Finset.sum_eq_zero_iff_of_nonneg fun a _ => h2 a] at h3
  -- outside the first indices the indicator is zero
  have h4 : ∀ a : Fin (n + 2), 0 ≤ fund m a - ind S a := by
    intro a
    by_cases ha : a.val < m
    · rw [fund, ite_eq_left ha, ind]
      split_ifs <;> norm_num
    · have h5 : x a < c := hx ⟨m - 1, by omega⟩ a (by
        change m - 1 < a.val
        omega)
      rw [(mul_eq_zero.mp (h3 a (Finset.mem_univ _))).resolve_left (by omega)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => h4 a] at h0
  exact fun a => (sub_eq_zero.mp (h0 a (Finset.mem_univ _))).symm

/-! ## §3  Homogeneous components -/

/-- **A submodule generated by a homogeneous vector is spanned by homogeneous vectors.** -/
theorem generated_le_iSup (p : Fin (n + 2) → ℂ) {x : FockN (n + 2)} {e : ℤ}
    (hx : x ∈ gradingZN (n + 2) e) : (Submodule'.generated (wFock α hα n p) x).carrier ≤
      ⨆ d : ℤ, (Submodule'.generated (wFock α hα n p) x).carrier ⊓ gradingZN (n + 2) d := by
  let T := Submodule'.generated (wFock α hα n p) x
  have hact : ∀ (u : WState α hα n) (k : ℤ), ∀ y ∈ ⨆ d : ℤ, T.carrier ⊓ gradingZN (n + 2) d,
      mode ((wFock α hα n p).YM u) k y ∈ ⨆ d : ℤ, T.carrier ⊓ gradingZN (n + 2) d := by
    intro u k y hy
    have hu : u ∈ ⨆ d, (wN α hα n).grading d := by
      rw [(wN α hα n).isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    induction hu using Submodule.iSup_induction' with
    | mem s u hu =>
      induction hy using Submodule.iSup_induction' with
      | mem d y hy =>
        exact Submodule.mem_iSup_of_mem _ ⟨T.act_mem u k hy.1, wFock_mode_mem p hu hy.2 k⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | zero => rw [map_zero, mode_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [map_add, mode_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hu hv
  let T' : Submodule' (wFock α hα n p) :=
    { carrier := ⨆ d : ℤ, T.carrier ⊓ gradingZN (n + 2) d
      act_mem := fun u k y hy => hact u k y hy }
  exact Submodule'.generated_le T'
    (Submodule.mem_iSup_of_mem e ⟨Submodule'.mem_generated _ x, hx⟩)

/-- An additive property of the vectors of a subspace that is spanned by homogeneous vectors may be
checked on these. -/
theorem graded_induction {R : Submodule ℂ (FockN (n + 2))}
    (hR : R ≤ ⨆ d : ℤ, R ⊓ gradingZN (n + 2) d) {P : FockN (n + 2) → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hP : ∀ d : ℤ, ∀ y ∈ R, y ∈ gradingZN (n + 2) d → P y) {y : FockN (n + 2)} (hy : y ∈ R) :
    P y :=
  Submodule.iSup_induction _ (motive := P) (hR hy) (fun d y hy => hP d y hy.1 hy.2) h0 hadd

/-- The modules with two labels are spanned by homogeneous vectors. -/
theorem twoLabelSub_le_iSup (ν μ : Fin (n + 2) → ℤ) : (twoLabelSub α hα n ν μ).carrier ≤
    ⨆ d : ℤ, (twoLabelSub α hα n ν μ).carrier ⊓ gradingZN (n + 2) d :=
  generated_le_iSup (hα := hα) (twoLabelMomentum α ν μ) one_mem_gradingZN

/-- An additive property of the vectors of a module with two labels may be checked on the
homogeneous vectors. -/
theorem twoLabel_induction (ν μ : Fin (n + 2) → ℤ) {P : FockN (n + 2) → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hP : ∀ d : ℤ, ∀ y ∈ (twoLabelSub α hα n ν μ).carrier, y ∈ gradingZN (n + 2) d → P y)
    {y : FockN (n + 2)} (hy : y ∈ (twoLabelSub α hα n ν μ).carrier) : P y :=
  graded_induction (twoLabelSub_le_iSup (hα := hα) ν μ) h0 hadd hP hy

variable (α hα n) in
/-- The polynomials without the sum of the bosons, as a submodule. -/
def centredSub (p : Fin (n + 2) → ℂ) : Submodule' (wFock α hα n p) where
  carrier := centred (n + 2)
  act_mem u k x hx := by
    rw [mem_centred] at hx ⊢
    intro l
    refine (sumDerivN_intertwines α hα n p l (wPoly_mem u) k x).trans ?_
    rw [hx, map_zero]

/-- **The vectors of a module with two labels** do not contain the sum of the bosons. -/
theorem twoLabel_centred (ν μ : Fin (n + 2) → ℤ) {y : FockN (n + 2)}
    (hy : y ∈ (twoLabelSub α hα n ν μ).carrier) (l : ℕ) : sumDerivN (n + 2) l y = 0 := by
  have h1 := Submodule'.generated_le (centredSub α hα n (twoLabelMomentum α ν μ))
    (x := 1) (mem_centred.mpr fun l => (sumDerivN (n + 2) l).map_one_eq_zero) hy
  exact mem_centred.mp h1 l

/-- A functional that separates a homogeneous vector from a subspace and sees only one degree. -/
theorem exists_functional {T : Submodule ℂ (FockN (n + 2))} {D : ℤ} {y₀ : FockN (n + 2)}
    (hy₀ : y₀ ∈ gradingZN (n + 2) D) (h : y₀ ∉ T) : ∃ π : FockN (n + 2) →ₗ[ℂ] ℂ, π y₀ ≠ 0 ∧
      (∀ y ∈ T, y ∈ gradingZN (n + 2) D → π y = 0) ∧
      ∀ d : ℤ, d ≠ D → ∀ y ∈ gradingZN (n + 2) d, π y = 0 := by
  obtain ⟨φ, hφ, hT⟩ := T.exists_le_ker_of_notMem h
  let W := ambient 0 zero_add_one_ne (n + 2)
  refine ⟨φ ∘ₗ piHom W D, ?_, fun y hy hd => ?_, fun d hd y hy => ?_⟩
  · rwa [LinearMap.comp_apply, piHom_of_mem W hy₀]
  · rw [LinearMap.comp_apply, piHom_of_mem W hd]
    exact hT hy
  · rw [LinearMap.comp_apply, piHom_of_mem_ne W hd hy, map_zero]

/-! ## §4  Generation -/

variable (α) in
theorem twoLabelMomentum_add (ν μ ω : Fin (n + 2) → ℤ) : ∃ c : ℂ, ∀ a,
    twoLabelMomentum α ν (μ + ω) a = twoLabelMomentum α ν μ a + twoLabelMomentum α 0 ω a + c :=
  ⟨0, fun a => by
    simp only [twoLabelMomentum, momentum, Pi.add_apply, Pi.zero_apply]
    push_cast
    ring⟩

variable (α) in
theorem fund_momentum (m : ℕ) : ∃ c : ℂ, ∀ a : Fin (n + 2),
    twoLabelMomentum α 0 (fund m) a = c - fund m a :=
  ⟨0, fun a => by simp [twoLabelMomentum, momentum]⟩

variable (α hα n) in
/-- **The intertwining operators for the second label**: the vectors of the Fock module with the
labels `0, ω` act from the Fock module with the labels `ν, μ` to that with the labels `ν, μ + ω`. -/
def tInt (ν μ ω : Fin (n + 2) → ℤ) : WeakIntertwiner (wFock α hα n (twoLabelMomentum α 0 ω))
    (wFock α hα n (twoLabelMomentum α ν μ)) (wFock α hα n (twoLabelMomentum α ν (μ + ω))) :=
  wInt (twoLabelMomentum_add α ν μ ω)

section Int

variable (ν μ ω : Fin (n + 2) → ℤ)

theorem tInt_mem {b x : FockN (n + 2)} {e d : ℤ} (hb : b ∈ gradingZN (n + 2) e)
    (hx : x ∈ gradingZN (n + 2) d) (k : ℤ) :
    (tInt α hα n ν μ ω).act b k x ∈ gradingZN (n + 2) (e + d - k - 1) := wInt_mem _ hb hx k

theorem tInt_centred {b x : FockN (n + 2)} (hb : ∀ l, sumDerivN (n + 2) l b = 0)
    (hx : ∀ l, sumDerivN (n + 2) l x = 0) (k : ℤ) (l : ℕ) :
    sumDerivN (n + 2) l ((tInt α hα n ν μ ω).act b k x) = 0 := wInt_centred _ hb hx k l

theorem tInt_one (k : ℤ) : (tInt α hα n ν μ ω).act 1 k =
    vop (cen (twoLabelMomentum α 0 ω)) (α + 1)⁻¹ k := wInt_one _ k

/-- A functional that sees only one degree has a three-point function with every homogeneous
vector. -/
theorem tInt_fin {π : FockN (n + 2) →ₗ[ℂ] ℂ} {D : ℤ}
    (hπ : ∀ d : ℤ, d ≠ D → ∀ y ∈ gradingZN (n + 2) d, π y = 0) {x : FockN (n + 2)} {d : ℤ}
    (hx : x ∈ gradingZN (n + 2) d) (b : FockN (n + 2)) :
    (Function.support fun k : ℤ => π ((tInt α hα n ν μ ω).act b k x)).Finite :=
  WeakIntertwiner.finite_support (tInt α hα n ν μ ω) π x (gradingZN_iSup_eq_top _)
    (fun e y hy => ⟨e + d - 1 - D, fun k hk => hπ (e + d - k - 1) (by omega) _
      (tInt_mem ν μ ω hy hx k)⟩) b

end Int

variable (α) in
theorem twoLabelMomentum_ind (ν μ : Fin (n + 2) → ℤ) (S : Finset (Fin (n + 2))) :
    (fun a => twoLabelMomentum α ν μ a - ind S a) = twoLabelMomentum α ν (μ + ind S) := by
  funext a
  simp only [twoLabelMomentum, Pi.add_apply]
  push_cast
  ring

theorem ind_injective {S S' : Finset (Fin (n + 2))} (h : ind S = ind S') : S = S' := by
  ext a
  have h1 := congrFun h a
  simp only [ind] at h1
  by_cases h2 : a ∈ S <;> by_cases h3 : a ∈ S' <;> simp_all

theorem fund_sq (m : ℕ) (a : Fin (n + 2)) : fund m a ^ 2 = fund m a := by
  rw [fund]
  split_ifs <;> norm_num

theorem ind_sq (S : Finset (Fin (n + 2))) (a : Fin (n + 2)) : ind S a ^ 2 = ind S a := by
  rw [ind]
  split_ifs <;> norm_num

/-- The sequence `2μ_a + N − 1 − 2a` of a dominant weight is strictly decreasing. -/
theorem lt_of_dominant {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) {a b : Fin (n + 2)} (hab : a < b) :
    2 * μ b + (n + 1 - 2 * b.val) < 2 * μ a + (n + 1 - 2 * a.val) := by
  have h1 := le_of_step hμ hab.le
  have h2 : a.val < b.val := hab
  omega

section Generation

variable (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν μ : Fin (n + 2) → ℤ}
  (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
  (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) {m : ℕ} (hm : m ≤ n + 2)
  {R : Submodule' (wFock α hα n (twoLabelMomentum α 0 (fund m)))}
  (hRg : R.carrier ≤ ⨆ d : ℤ, R.carrier ⊓ gradingZN (n + 2) d)

include hRg in
omit hκ in
/-- The first step of the induction: if the products of degree less than `D` lie in the module with
the sum of the labels, a functional that vanishes on this module in the degree `D` and sees no other
degree kills the vectors obtained with raising modes. -/
theorem raising_eq_zero {D : ℤ} (ih : ∀ (e k : ℤ) (b : FockN (n + 2)),
      b ∈ R.carrier → b ∈ gradingZN (n + 2) e → e - k - 1 < D →
        (tInt α hα n ν μ (fund m)).act b k 1 ∈ (twoLabelSub α hα n ν (μ + fund m)).carrier)
    {π : FockN (n + 2) →ₗ[ℂ] ℂ} (hπT : ∀ y ∈ (twoLabelSub α hα n ν (μ + fund m)).carrier,
      y ∈ gradingZN (n + 2) D → π y = 0)
    (hπd : ∀ d : ℤ, d ≠ D → ∀ y ∈ gradingZN (n + 2) d, π y = 0) {s : ℕ} {u : WState α hα n}
    (hu : u ∈ (wN α hα n).grading s) {j : ℤ} (hj : j < s - 1) {b : FockN (n + 2)}
    (hb : b ∈ R.carrier) (k : ℤ) :
    π (mode ((wFock α hα n (twoLabelMomentum α ν (μ + fund m))).YM u) j
      ((tInt α hα n ν μ (fund m)).act b k 1)) = 0 := by
  refine graded_induction hRg (P := fun b => π (mode ((wFock α hα n
    (twoLabelMomentum α ν (μ + fund m))).YM u) j ((tInt α hα n ν μ (fund m)).act b k 1)) = 0)
      ?_ ?_ ?_ hb
  · simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply]
  · intro x y hx hy
    rw [map_add, Pi.add_apply, LinearMap.add_apply, map_add, map_add, hx, hy, add_zero]
  · intro d y hy hyd
    have h1 := tInt_mem (hα := hα) ν μ (fund m) hyd one_mem_gradingZN k
    have h2 := wFock_mode_mem (twoLabelMomentum α ν (μ + fund m)) hu h1 j
    by_cases h3 : (s : ℤ) + (d + 0 - k - 1) - j - 1 = D
    · exact hπT _ ((twoLabelSub α hα n ν (μ + fund m)).act_mem u j
        (ih d k y hy hyd (by omega))) (h3 ▸ h2)
    · exact hπd _ h3 _ h2

variable (h1R : (1 : FockN (n + 2)) ∈ R.carrier) (hRc : ∀ y ∈ R.carrier, ∀ l,
  sumDerivN (n + 2) l y = 0)
  {J : Type*} [Finite J] {g : ℤ → Submodule ℂ R.carrier} {v : J → R.carrier}
  (hC : R.toWeakModule.C1Span Set.univ g v) (hcard : Nat.card J ≤ (n + 2).choose m)

include hκ hν hμ hm hRg h1R hRc hC hcard

/-- **The products with the vector** `1` lie in the module with the sum of the labels. -/
theorem act_one_mem (D : ℕ) : ∀ (e k : ℤ) (b : FockN (n + 2)),
    b ∈ R.carrier → b ∈ gradingZN (n + 2) e → e - k - 1 < D →
      (tInt α hα n ν μ (fund m)).act b k 1 ∈ (twoLabelSub α hα n ν (μ + fund m)).carrier := by
  induction D with
  | zero =>
    intro e k b _ hbe hD
    have h1 := tInt_mem (hα := hα) ν μ (fund m) hbe one_mem_gradingZN k
    rw [gradingZN_of_neg (by omega), Submodule.mem_bot] at h1
    rw [h1]
    exact Submodule.zero_mem _
  | succ D ih =>
  intro e k b hb hbe hD
  rcases lt_or_eq_of_le (show e - k - 1 ≤ D by omega) with hD' | hD'
  · exact ih e k b hb hbe hD'
  have hy : (tInt α hα n ν μ (fund m)).act b k 1 ∈ gradingZN (n + 2) (D : ℤ) := by
    have h1 := tInt_mem (hα := hα) ν μ (fund m) hbe one_mem_gradingZN k
    rwa [show e + 0 - k - 1 = D by omega] at h1
  by_contra hne
  -- in degree zero there is nothing to prove
  have hD0 : D ≠ 0 := by
    rintro rfl
    refine hne ?_
    rw [Nat.cast_zero] at hy
    rw [eq_ct_smul hy]
    exact Submodule.smul_mem _ _ (one_mem_twoLabelSub α hα n ν (μ + fund m))
  obtain ⟨π, hπ0, hπT, hπd⟩ := exists_functional hy hne
  -- the weight at infinity
  have hc : ∀ b ∈ R.carrier, ∀ k : ℤ,
      π (mode ((wFock α hα n (twoLabelMomentum α ν (μ + fund m))).YM (wN α hα n).conformalVector) 1
        ((tInt α hα n ν μ (fund m)).act b k 1)) =
      (confWeight α (twoLabelMomentum α ν (μ + fund m)) + (D : ℤ)) *
        π ((tInt α hα n ν μ (fund m)).act b k 1) := by
    intro b hb k
    refine graded_induction hRg (P := fun b => π (mode ((wFock α hα n
      (twoLabelMomentum α ν (μ + fund m))).YM (wN α hα n).conformalVector) 1
        ((tInt α hα n ν μ (fund m)).act b k 1)) =
      (confWeight α (twoLabelMomentum α ν (μ + fund m)) + (D : ℤ)) *
        π ((tInt α hα n ν μ (fund m)).act b k 1)) ?_ ?_ ?_ hb
    · simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply, mul_zero]
    · intro x y hx hy
      rw [map_add, Pi.add_apply, LinearMap.add_apply, map_add, map_add, hx, hy, map_add, mul_add]
    · intro d y hy hyd
      have h1 := tInt_mem (hα := hα) ν μ (fund m) hyd one_mem_gradingZN k
      rw [conformal_mode_centred _ h1 (tInt_centred ν μ (fund m) (hRc y hy)
        (fun l => (sumDerivN (n + 2) l).map_one_eq_zero) k), map_smul, smul_eq_mul]
      by_cases h2 : d + 0 - k - 1 = D
      · rw [h2]
      · rw [hπd _ h2 _ h1, mul_zero, mul_zero]
  -- the selection rule
  obtain ⟨S, hS, hS'⟩ := fusion_right_functional (fund_momentum α m) h1R hC hcard hm
    (p := twoLabelMomentum α ν μ)
    (fun S S' hS hS' h => by
      rw [twoLabelMomentum_ind, twoLabelMomentum_ind] at h
      exact ind_injective (add_left_cancel (label_eq_of_hwChar hκ hν (by
        simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ind, hS, hS']) h)))
    (tInt α hα n ν μ (fund m)) (fun b => tInt_fin (hα := hα) ν μ (fund m) hπd one_mem_gradingZN b)
    (fun s _ u hu j hj b hb k => raising_eq_zero hRg ih hπT hπd hu hj hb k) hc hb hπ0
    fun k' hk' => hπd (e + 0 - k' - 1) (by omega) _
      (tInt_mem (hα := hα) ν μ (fund m) hbe one_mem_gradingZN k')
  -- the set is that of the first indices
  rw [twoLabelMomentum_ind] at hS'
  have h0 : ∑ a, (fund m a - ind S a) = 0 := by
    rw [Finset.sum_sub_distrib, sum_fund m hm, sum_ind, hS, sub_self]
  have hsum : ∑ a, (μ + fund m : Fin (n + 2) → ℤ) a = ∑ a, (μ + ind S : Fin (n + 2) → ℤ) a := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_ind, hS, sum_fund m hm]
  have hq := quadratic_eq hα hκ hsum hS'.symm
  have h1 := (sum_mul_fund_sub_ind (fun a b hab => lt_of_dominant hμ hab) hm hS).2 (by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hq
    refine Eq.trans ?_ ((congrArg₂ (· - ·) hq h0).trans (sub_zero _))
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply]
    linear_combination ind_sq S a - fund_sq m a)
  rw [show ind S = fund m from funext h1] at hS'
  have h2 : ((D : ℤ) : ℂ) = 0 := by linear_combination -hS'
  exact hD0 (by exact_mod_cast h2)

/-- **The module with two labels contains the products** of a submodule with the bound with the
module whose second label is smaller by this fundamental weight. -/
theorem tInt_mem_of_bound {b x : FockN (n + 2)} (hb : b ∈ R.carrier)
    (hx : x ∈ (twoLabelSub α hα n ν μ).carrier) (k : ℤ) :
    (tInt α hα n ν μ (fund m)).act b k x ∈ (twoLabelSub α hα n ν (μ + fund m)).carrier := by
  refine Submodule'.generated_le ((tInt α hα n ν μ (fund m)).rightStab R
    (twoLabelSub α hα n ν (μ + fund m))) (fun b hb k => ?_) hx b hb k
  refine graded_induction hRg (P := fun b =>
    (tInt α hα n ν μ (fund m)).act b k 1 ∈ (twoLabelSub α hα n ν (μ + fund m)).carrier) ?_ ?_ ?_ hb
  · simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add, Pi.add_apply, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  · exact fun d y hy hyd => act_one_mem hκ hν hμ hm hRg h1R hRc hC hcard (d - k).toNat d k y hy hyd
      (by omega)

end Generation

section Fundamental

variable (hκ : ∀ x : ℚ, α + 1 ≠ x) {m : ℕ} (hm : m ≤ n + 2)

/-- The operator of index `−1` of a vector on the vector `1` for the first two labels zero. -/
theorem tInt_neg_one (ω : Fin (n + 2) → ℤ) (b : FockN (n + 2)) :
    (tInt α hα n 0 0 ω).act b (-1) 1 = b := by
  have h0 : extCur α (twoLabelMomentum α (0 : Fin (n + 2) → ℤ) 0) = 0 := by
    have h1 : momState α (twoLabelMomentum α (0 : Fin (n + 2) → ℤ) 0) = 0 := by
      simp [momState, currentStateN, twoLabelMomentum, momentum]
    rw [extCur, h1]
    rfl
  change (LiOp.tw (fockExt α hα (cen (twoLabelMomentum α 0 ω)))
    (extCur α (twoLabelMomentum α (0 : Fin (n + 2) → ℤ) 0)) (-1) (0, b) (1, 0)).2 = b
  rw [LiOp.tw_of_primary (fun m => by rw [h0, map_zero, mode_zero, LinearMap.zero_apply])]
  exact congrArg Prod.snd ((fockExt α hα (cen (twoLabelMomentum α 0 ω))).creation (0, b)).1

include hκ hm in
/-- **A submodule with the bound is the fundamental module.**  Let a submodule of the Fock module of
momentum `−ω_r` contain the vector `1`, consist of polynomials without the sum of the bosons and be
spanned by homogeneous vectors, and let it be spanned by at most `C(N, r)` vectors modulo the
products `u₍₋ₖ₎b`.  At an irrational level it is the module `T_{0,ω_r}` that `1` generates. -/
theorem eq_fundamental_of_bound {R : Submodule' (wFock α hα n (twoLabelMomentum α 0 (fund m)))}
    (hRg : R.carrier ≤ ⨆ d : ℤ, R.carrier ⊓ gradingZN (n + 2) d)
    (h1R : (1 : FockN (n + 2)) ∈ R.carrier) (hRc : ∀ y ∈ R.carrier, ∀ l, sumDerivN (n + 2) l y = 0)
    {J : Type*} [Finite J] {g : ℤ → Submodule ℂ R.carrier} {v : J → R.carrier}
    (hC : R.toWeakModule.C1Span Set.univ g v) (hcard : Nat.card J ≤ (n + 2).choose m) :
    R = twoLabelSub α hα n 0 (fund m) := by
  have h1 : R.carrier ≤ (twoLabelSub α hα n 0 (fund m)).carrier := fun b hb => by
    have h2 := tInt_mem_of_bound hκ (ν := 0) (μ := 0) (fun _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl) hm hRg
      h1R hRc hC hcard hb (one_mem_twoLabelSub α hα n 0 0) (-1)
    rwa [tInt_neg_one, zero_add] at h2
  have h2 : R.carrier = (twoLabelSub α hα n 0 (fund m)).carrier :=
    le_antisymm h1 (Submodule'.generated_le R h1R)
  cases R
  cases h : twoLabelSub α hα n 0 (fund m)
  rw [h] at h2
  cases h2
  rfl

end Fundamental

end

end VOA.Miura
