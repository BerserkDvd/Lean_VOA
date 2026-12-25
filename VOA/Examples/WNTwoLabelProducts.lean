/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNFundamental

/-!
# Products of the modules of the two families of `W_N`

Let `N = n + 2` and let the level `κ = α + 1` of the bosons be irrational.  The vectors of the Fock
module of momentum `−μ` act by fields from the Fock module of momentum `κν` to that of momentum
`κν − μ` (`Examples.WNFusion`).

**Theorem** (`Miura.tInt_families_mem`).  For dominant weights `ν`, `μ` the products of the vectors
of the module `T_{0,μ}` of the second family with those of the module `T_{ν,0}` of the first family
lie in the module `T_{ν,μ}` with two labels.

By locality it is enough to consider the vectors `1`, which generate the two modules
(`WeakIntertwiner.act_mem_of_generators`).  The products of these are the coefficients of an
exponential, the vertex operator of charge `−μ` on the vector `1` (`Miura.gam_mem_twoLabelSub`).
For a fundamental weight `μ` this is a case of `Miura.tInt_mem_twoLabelSub`, and a dominant weight
is a sum of fundamental weights up to a constant.  For a sum of two charges the exponential is the
product of the two exponentials (`HeisenbergN.gam_add`), and the vertex operator of the first charge
on the second exponential is this product up to a factor `(1 − z₂/z₁)^c`, which can be inverted
(`HeisenbergN.gam_mul_gam_mem`).

## Main declarations

* `HeisenbergN.exists_shiftHom_gamZ`, `HeisenbergN.vop_gam`, `HeisenbergN.gam_mul_gam_mem`,
  **`HeisenbergN.gam_add`**.
* `WeakIntertwiner.act_mem_of_generators`.
* `Miura.exists_sub_fund`, `Miura.gam_mem_twoLabelSub`, **`Miura.tInt_families_mem`**.
-/

/-! ## §1  Vertex operators on the coefficients of an exponential -/

namespace VOA.HeisenbergN

open MvPolynomial
open Finset (range)

noncomputable section

variable {N : ℕ} (q q' : Fin N → ℂ) (β : ℂ)

/-- The derivative of the coefficients of the exponential in the direction of a charge. -/
theorem dirD_gamZ (m : ℕ) (i : ℤ) : dirD q m (gamZ q' β i) =
    (β * (∑ a, q a * q' a) / ((m : ℂ) + 1)) • gamZ q' β (i - m - 1) := by
  rw [dirD]
  simp only [pderiv_gamZ, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **The shift of the coefficients of an exponential**: the coefficients of the shifted polynomial
are multiples of the lower coefficients. -/
theorem exists_shiftHom_gamZ : ∃ c : ℕ → ℂ, c 0 = 1 ∧ ∀ (D : ℕ) (i : ℤ),
    (shiftHom q (gamZ q' β i)).coeff D = c D • gamZ q' β (i - D) := by
  have h : ∀ D : ℕ, ∃ c : ℂ, (D = 0 → c = 1) ∧ ∀ i : ℤ,
      (shiftHom q (gamZ q' β i)).coeff D = c • gamZ q' β (i - D) := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · refine ⟨1, fun _ => rfl, fun i => ?_⟩
      rw [shiftHom_coeff_zero, one_smul, Nat.cast_zero, sub_zero]
    · choose! c hc using ih
      have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      refine ⟨-((D : ℂ)⁻¹ * ∑ m ∈ range D, β * (∑ a, q a * q' a) * c (D - m - 1)), fun h0 =>
        absurd h0 hD.ne', fun i => ?_⟩
      have h1 := shiftHom_coeff_rec q (gamZ q' β i) D
      have h2 : ∀ m ∈ range D, ((m : ℂ) + 1) • (shiftHom q (dirD q m (gamZ q' β i))).coeff
          (D - m - 1) = (β * (∑ a, q a * q' a) * c (D - m - 1)) • gamZ q' β (i - D) := by
        intro m hm
        have hm' := Finset.mem_range.mp hm
        have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        rw [dirD_gamZ, map_smul, Polynomial.coeff_smul, (hc (D - m - 1) (by omega)).2, smul_smul,
          smul_smul, show i - m - 1 - ((D - m - 1 : ℕ) : ℤ) = i - D by omega]
        congr 1
        field_simp
      rw [Finset.sum_congr rfl h2, ← Finset.sum_smul] at h1
      have h3 : (D : ℂ) • (shiftHom q (gamZ q' β i)).coeff D =
          -((∑ m ∈ range D, β * (∑ a, q a * q' a) * c (D - m - 1)) • gamZ q' β (i - D)) :=
        eq_neg_of_add_eq_zero_left h1
      rw [neg_smul, mul_smul, ← smul_neg, ← h3, smul_smul, inv_mul_cancel₀ hD', one_smul]
  choose c hc using h
  exact ⟨c, (hc 0).1 rfl, fun D => (hc D).2⟩

/-- **The vertex operator on the coefficients of an exponential.** -/
theorem vop_gam {c : ℕ → ℂ} (hc : ∀ (D : ℕ) (i : ℤ),
    (shiftHom q (gamZ q' β i)).coeff D = c D • gamZ q' β (i - D)) (n : ℤ) (j : ℕ) :
    vop q β n (gam q' β j) =
      ∑ D ∈ range (j + 1), c D • (gamZ q β (D - n - 1) * gamZ q' β (j - D)) := by
  rw [← gamZ_natCast, vop_apply, resMap, Polynomial.lsum_apply]
  rw [Polynomial.sum_over_range' _ (fun n => map_zero _)
    (max ((shiftHom q (gamZ q' β j)).natDegree + 1)
    (j + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
  have h1 : ∀ D : ℕ, (LinearMap.mulLeft ℂ (gamZ q β ((D : ℤ) - n - 1)))
      ((shiftHom q (gamZ q' β j)).coeff D) =
        c D • (gamZ q β (D - n - 1) * gamZ q' β (j - D)) := fun D => by
    rw [hc, LinearMap.mulLeft_apply, mul_smul_comm]
  simp only [h1]
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun D _ hD => ?_
  have hD' := Finset.mem_range.not.mp hD
  rw [gamZ_of_neg q' β (show (j : ℤ) - D < 0 by omega), mul_zero, smul_zero]

/-- **The coefficients of the product of two exponentials** lie in a subspace that contains the
values of the vertex operator on the coefficients of one of them. -/
theorem gam_mul_gam_mem {T : Submodule ℂ (FockN N)}
    (h : ∀ (n : ℤ) (j : ℕ), vop q β n (gam q' β j) ∈ T) (j : ℕ) : ∀ i : ℕ,
      gam q β i * gam q' β j ∈ T := by
  obtain ⟨c, hc0, hc⟩ := exists_shiftHom_gamZ q q' β
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i
  have h1 := h (-(i : ℤ) - 1) j
  rw [vop_gam q q' β hc, Finset.sum_range_succ', hc0, one_smul, Nat.cast_zero, sub_zero,
    show (0 : ℤ) - (-(i : ℤ) - 1) - 1 = i by ring, gamZ_natCast, gamZ_natCast] at h1
  refine (Submodule.add_mem_iff_right _ (Submodule.sum_mem _ fun D hD => ?_)).mp h1
  have hD' := Finset.mem_range.mp hD
  refine Submodule.smul_mem _ _ ?_
  have h2 := ih (j - (D + 1)) (by omega) (D + 1 + i)
  rwa [← gamZ_natCast, ← gamZ_natCast q', show ((D + 1 + i : ℕ) : ℤ) =
    ((D + 1 : ℕ) : ℤ) - (-(i : ℤ) - 1) - 1 by push_cast; ring,
    show ((j - (D + 1) : ℕ) : ℤ) = (j : ℤ) - ((D + 1 : ℕ) : ℤ) by omega] at h2

/-- The generating series of the coefficients of the exponential. -/
def gamS : PowerSeries (FockN N) := PowerSeries.mk (gam q β)

/-- The differential equation of the exponential. -/
theorem derivative_gamS : PowerSeries.derivative (gamS q β) =
    PowerSeries.C (MvPolynomial.C β) * PowerSeries.mk (linX q) * gamS q β := by
  ext1 m
  have h1 := gam_succ q β m
  rw [PowerSeries.coeff_derivative, gamS, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  rw [← MvPolynomial.smul_eq_C_mul, ← h1, MvPolynomial.smul_eq_C_mul, map_add, map_natCast, map_one,
    mul_comm]

/-- **The exponential of a sum of charges** is the product of the exponentials. -/
theorem gam_add (k : ℕ) : gam (q + q') β k =
    ∑ i ∈ range (k + 1), gam q β i * gam q' β (k - i) := by
  have hL : (PowerSeries.mk (linX (q + q')) : PowerSeries (FockN N)) =
      PowerSeries.mk (linX q) + PowerSeries.mk (linX q') := by
    ext1 m
    simp only [map_add, PowerSeries.coeff_mk, linX, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hF : PowerSeries.derivative (gamS q β * gamS q' β) =
      PowerSeries.C (MvPolynomial.C β) * PowerSeries.mk (linX (q + q')) *
        (gamS q β * gamS q' β) := by
    rw [Derivation.leibniz, derivative_gamS, derivative_gamS, hL, smul_eq_mul, smul_eq_mul]
    ring
  have hG := derivative_gamS (q + q') β
  have h0 : ∀ k : ℕ, PowerSeries.coeff k (gamS (q + q') β) =
      PowerSeries.coeff k (gamS q β * gamS q' β) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases k with _ | k
    · simp [gamS, PowerSeries.coeff_mul]
    · have h1 := congrArg (PowerSeries.coeff k) hF
      have h2 := congrArg (PowerSeries.coeff k) hG
      rw [PowerSeries.coeff_derivative] at h1 h2
      have h3 : PowerSeries.coeff (k + 1) (gamS (q + q') β) * ((k : FockN N) + 1) =
          PowerSeries.coeff (k + 1) (gamS q β * gamS q' β) * ((k : FockN N) + 1) := by
        rw [h1, h2, PowerSeries.coeff_mul k _ (gamS (q + q') β),
          PowerSeries.coeff_mul k _ (gamS q β * gamS q' β)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ih p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k) h3
  have h1 := h0 k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  simpa only [gamS, PowerSeries.coeff_mk] using h1

/-- The exponential of a sum of charges lies in a subspace that contains the values of the vertex
operator of one charge on the exponential of the other. -/
theorem gam_add_mem {T : Submodule ℂ (FockN N)}
    (h : ∀ (n : ℤ) (j : ℕ), vop q β n (gam q' β j) ∈ T) (k : ℕ) : gam (q + q') β k ∈ T := by
  rw [gam_add]
  exact Submodule.sum_mem _ fun i _ => gam_mul_gam_mem q q' β h _ _

end

end VOA.HeisenbergN

/-! ## §2  Generators -/

namespace VOA

/-- **Generators are enough**: if the modes of a vector `b₀` on a vector `x₀` lie in a submodule,
then this holds for all vectors of the submodules `S`, `T` that `b₀` and `x₀` generate. -/
theorem WeakIntertwiner.act_mem_of_generators {𝒱 ℬ M N : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    [AddCommGroup ℬ] [Module ℂ ℬ] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {W : VertexOperatorAlgebra 𝒱} {P : WeakModule W ℬ} {A : WeakModule W M} {B : WeakModule W N}
    (Φ : WeakIntertwiner P A B) {b₀ : ℬ} {x₀ : M} {R : WeakModule.Submodule' B}
    (h : ∀ n : ℤ, Φ.act b₀ n x₀ ∈ R.carrier) {S : WeakModule.Submodule' P}
    (hS : ∀ S' : WeakModule.Submodule' P, b₀ ∈ S'.carrier → S.carrier ≤ S'.carrier)
    {T : WeakModule.Submodule' A}
    (hT : ∀ T' : WeakModule.Submodule' A, x₀ ∈ T'.carrier → T.carrier ≤ T'.carrier) {b : ℬ}
    (hb : b ∈ S.carrier) {x : M} (hx : x ∈ T.carrier) (n : ℤ) : Φ.act b n x ∈ R.carrier :=
  hS (Φ.leftStab T R) (fun _ hy k => hT (Φ.vecStab b₀ R) h hy k) hb x hx n

end VOA

/-! ## §3  The products -/

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)

noncomputable section

variable {n : ℕ} {α : ℂ} {hα : α + 1 ≠ 0}

theorem cen_add (p q : Fin (n + 2) → ℂ) : cen (p + q) = cen p + cen q := by
  funext a
  simp only [cen, Pi.add_apply, Finset.sum_add_distrib]
  ring

variable (α) in
theorem twoLabelMomentum_zero_add (μ ω : Fin (n + 2) → ℤ) :
    twoLabelMomentum α 0 (μ + ω) = twoLabelMomentum α 0 μ + twoLabelMomentum α 0 ω := by
  funext a
  simp only [twoLabelMomentum, momentum, Pi.add_apply, Pi.zero_apply]
  push_cast
  ring

theorem gam_zero_charge {N : ℕ} (β : ℂ) (k : ℕ) : gam (0 : Fin N → ℂ) β (k + 1) = 0 := by
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  refine (smul_eq_zero.mp ?_).resolve_left hne
  rw [gam_succ]
  simp [linX]

/-- **A dominant weight that is not constant** is the sum of a dominant weight and a fundamental
weight. -/
theorem exists_sub_fund {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a)
      (hne : ∃ a, μ a ≠ μ (Fin.last (n + 1))) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 1 ∧
      ∀ a b : Fin (n + 2), b.val = a.val + 1 →
        (μ - fund m : Fin (n + 2) → ℤ) b ≤ (μ - fund m : Fin (n + 2) → ℤ) a := by
  classical
  have h0 : ∃ i : ℕ, ∃ h : i < n + 2, μ ⟨i, h⟩ < μ 0 := by
    obtain ⟨a, ha⟩ := hne
    refine ⟨n + 1, by omega, ?_⟩
    have h1 : μ (Fin.last (n + 1)) ≤ μ a := le_of_step hμ (Fin.le_last a)
    have h2 : μ a ≤ μ 0 := le_of_step hμ (Fin.zero_le a)
    exact lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm ha)) h2
  obtain ⟨hm, hlt⟩ := Nat.find_spec h0
  have hmin : ∀ i, i < Nat.find h0 → ∀ h : i < n + 2, μ ⟨i, h⟩ = μ 0 := fun i hi h =>
    le_antisymm (le_of_step hμ (Fin.zero_le _)) (not_lt.mp fun h1 => Nat.find_min h0 hi ⟨h, h1⟩)
  refine ⟨Nat.find h0, Nat.one_le_iff_ne_zero.mpr fun h1 => ?_, by omega, fun a b hab => ?_⟩
  · have h2 : (⟨Nat.find h0, hm⟩ : Fin (n + 2)) = 0 := Fin.ext h1
    rw [h2] at hlt
    exact lt_irrefl _ hlt
  · have h1 := hμ a b hab
    simp only [Pi.sub_apply, fund]
    by_cases hb : b.val < Nat.find h0
    · rw [ite_eq_left hb, ite_eq_left (by omega)]
      omega
    · by_cases ha : a.val < Nat.find h0
      · rw [ite_eq_right hb, ite_eq_left ha, sub_zero]
        have h2 := hmin a.val ha a.isLt
        have h3 : b = ⟨Nat.find h0, hm⟩ := Fin.ext (by change b.val = Nat.find h0; omega)
        rw [h3]
        change μ a = μ 0 at h2
        omega
      · rw [ite_eq_right hb, ite_eq_right ha]
        omega

section Products

variable (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν : Fin (n + 2) → ℤ}
  (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)

include hκ hν

/-- **The exponentials of the second label**: the coefficients of the vertex operator of charge `−μ`
on the vector `1` lie in the module with the labels `ν`, `μ`. -/
theorem gam_mem_twoLabelSub (s : ℕ) : ∀ {μ : Fin (n + 2) → ℤ},
    (∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) →
      ∑ a, (μ a - μ (Fin.last (n + 1))) = s → ∀ k : ℕ,
        gam (cen (twoLabelMomentum α 0 μ)) (α + 1)⁻¹ k ∈ (twoLabelSub α hα n ν μ).carrier := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro μ hμ hs k
  by_cases hne : ∃ a, μ a ≠ μ (Fin.last (n + 1))
  · obtain ⟨m, hm1, hm, hμ'⟩ := exists_sub_fund hμ hne
    have hs' : ∑ a, ((μ - fund m : Fin (n + 2) → ℤ) a - (μ - fund m : Fin (n + 2) → ℤ)
        (Fin.last (n + 1))) = ((s - m : ℕ) : ℤ) ∧ m ≤ s := by
      have h1 : fund (n := n) m (Fin.last (n + 1)) = 0 := by
        rw [fund, ite_eq_right (by simpa using hm)]
      have h2 : ∑ a, ((μ - fund m : Fin (n + 2) → ℤ) a - (μ - fund m : Fin (n + 2) → ℤ)
          (Fin.last (n + 1))) = (s : ℤ) - m := by
        rw [← hs, ← sum_fund m (by omega : m ≤ n + 2), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.sub_apply, h1]
        ring
      have h3 : 0 ≤ ∑ a, ((μ - fund m : Fin (n + 2) → ℤ) a - (μ - fund m : Fin (n + 2) → ℤ)
          (Fin.last (n + 1))) := Finset.sum_nonneg fun a _ =>
        sub_nonneg.mpr (le_of_step hμ' (Fin.le_last a))
      have h4 : m ≤ s := by omega
      exact ⟨by rw [h2, Nat.cast_sub h4], h4⟩
    have h1 := ih (s - m) (by omega) hμ' hs'.1
    have h2 := gam_add_mem (cen (twoLabelMomentum α 0 (fund m)))
      (cen (twoLabelMomentum α 0 (μ - fund m))) (α + 1)⁻¹
      (T := (twoLabelSub α hα n ν (μ - fund m + fund m)).carrier) (fun j i => by
        have h3 := tInt_mem_twoLabelSub (hα := hα) hκ hν hμ' hm1 hm
          (one_mem_twoLabelSub α hα n 0 (fund m)) (h1 i) j
        rwa [tInt_one] at h3) k
    rw [← cen_add, ← twoLabelMomentum_zero_add, add_comm (fund m), sub_add_cancel] at h2
    exact h2
  · push Not at hne
    have h1 : cen (twoLabelMomentum α 0 μ) = 0 := by
      funext a
      have h2 : ∀ b, twoLabelMomentum α 0 μ b = -(μ (Fin.last (n + 1)) : ℂ) := fun b => by
        simp [twoLabelMomentum, momentum, hne b]
      have h3 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      simp only [cen, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Pi.zero_apply]
      field_simp
      ring
    rw [h1]
    rcases k with _ | k
    · rw [gam_zero]
      exact one_mem_twoLabelSub α hα n ν μ
    · rw [gam_zero_charge]
      exact Submodule.zero_mem _

/-- The operators of the vector `1` for the second label `μ` on the vector `1`. -/
theorem tInt_one_one_mem {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) (j : ℤ) :
    (tInt α hα n ν 0 μ).act 1 j 1 ∈ (twoLabelSub α hα n ν (0 + μ)).carrier := by
  rw [tInt_one, vop_one]
  rcases lt_or_ge (-j - 1) 0 with h | h
  · rw [gamZ_of_neg _ _ h]
    exact Submodule.zero_mem _
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h
    rw [hi, gamZ_natCast, zero_add]
    have h2 : 0 ≤ ∑ a, (μ a - μ (Fin.last (n + 1))) := Finset.sum_nonneg fun a _ =>
      sub_nonneg.mpr (le_of_step hμ (Fin.le_last a))
    exact gam_mem_twoLabelSub hκ hν (∑ a, (μ a - μ (Fin.last (n + 1)))).toNat hμ
      (Int.toNat_of_nonneg h2).symm i

/-- **The products of the modules of the two families**: at an irrational level the products of the
vectors of `T_{0,μ}` with the vectors of `T_{ν,0}` lie in `T_{ν,μ}`. -/
theorem tInt_families_mem {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a) {b x : FockN (n + 2)}
    (hb : b ∈ (twoLabelSub α hα n 0 μ).carrier)
    (hx : x ∈ (twoLabelSub α hα n ν 0).carrier) (k : ℤ) :
    (tInt α hα n ν 0 μ).act b k x ∈ (twoLabelSub α hα n ν μ).carrier := by
  have h2 : (tInt α hα n ν 0 μ).act b k x ∈ (twoLabelSub α hα n ν (0 + μ)).carrier :=
    WeakIntertwiner.act_mem_of_generators (R := twoLabelSub α hα n ν (0 + μ))
      (S := twoLabelSub α hα n 0 μ) (T := twoLabelSub α hα n ν 0) (tInt α hα n ν 0 μ)
      (tInt_one_one_mem hκ hν hμ) (fun S' h => Submodule'.generated_le S' h)
      (fun T' h => Submodule'.generated_le T' h) hb hx k
  exact (congrArg (fun m => (twoLabelSub α hα n ν m).carrier) (zero_add μ)).le h2

end Products

end

end VOA.Miura
