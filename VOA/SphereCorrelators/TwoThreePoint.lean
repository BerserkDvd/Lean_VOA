/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.InvariantFormFHL2
import VOA.SphereCorrelators.ConformalWard
import VOA.SphereCorrelators.OperatorProduct

/-!
# Two- and three-point functions

The Ward identities of `L₋₁`, `L₀` and `L₁` determine the two- and three-point functions of
quasi-primary states up to constants.  For quasi-primary states of weights `h₀`, `h₁`, `h₂`

  `⟨v₀(z₀) v₁(z₁)⟩ = δ(h₀, h₁) C₀₁ (z₀ - z₁)^(-2h₀)`,
  `⟨v₀(z₀) v₁(z₁) v₂(z₂)⟩ = C₀₁₂ (z₀ - z₁)^(-a) (z₀ - z₂)^(-b) (z₁ - z₂)^(-c)`

with `a = h₀ + h₁ - h₂`, `b = h₀ + h₂ - h₁` and `c = h₁ + h₂ - h₀`.  The constants are vacuum
expectation values of products: `C₀₁ = ω(v₀₍₂ₕ₋₁₎ v₁)` with `h = h₀`, and `C₀₁₂` is the constant
`C` of the two-point function of the product `v₀₍ₐ₋₁₎ v₁`, which has weight `h₂`, with `v₂`.  The
weights are complex numbers; the functions vanish unless all exponents are integers.

## Main declarations

* `sphereCorr_two_homog` — the two-point function of homogeneous states.
* `sphereCorr_two_quasiPrimary_of_ne` — **quasi-primary states of different weights are
  orthogonal.**
* `sphereCorr_two_conformalVector` — `⟨T(z₀) T(z₁)⟩ = (c / 2) (z₀ - z₁)⁻⁴`.
* `sphereCorr_two_ofVOA` — for a vertex operator algebra with `L₁ 𝒱₁ = 0` the constant `C₀₁` is
  `(-1) ^ h` times the canonical invariant bilinear form.
* `sphereCorr_three_quasiPrimary` — **the three-point function of quasi-primary states**, for
  integers `a`, `b`, `c`; by `exists_int_of_sphereCorr_three_ne_zero` it vanishes otherwise.
* `sphereCorr_three_current`, `sphereCorr_three_conformalVector` — the three-point functions of
  quasi-primary states of weight one and of the conformal vector.

## References

* A. Belavin, A. Polyakov, A. Zamolodchikov, *Infinite conformal symmetry in two-dimensional
  quantum field theory*, Nucl. Phys. B241 (1984).
* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
  modules*, Mem. Amer. Math. Soc. 494 (1993), Section 5.
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱}

/-! ## Two-point functions -/

/-- The two-point function of homogeneous states of weights `h₁` and `h₂` with
`h₁ + h₂ = k + 1`, for a functional that vanishes on the states of nonzero weight.  If `h₁ + h₂` is
not an integer, the function vanishes by `exists_int_of_sphereCorr_ne_zero`. -/
theorem sphereCorr_two_homog (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ u ∈ V.grading h, ω u = 0) {h₁ h₂ : ℂ} {u v : 𝒱}
    (hu : u ∈ V.grading h₁) (hv : v ∈ V.grading h₂) {k : ℤ} (hk : h₁ + h₂ = k + 1) :
    sphereCorr ω 2 ![u, v] = ω (V.smul u k v) • zDiff 2 0 1 ^ (-(k + 1)) := by
  have hne (m : ℤ) (hm : m ≠ k) : ω (V.smul u m v) = 0 := by
    refine hω _ (fun h => hm ?_) _ (V.smul_mem_grading hu hv m)
    have h' : (m : ℂ) = k := by linear_combination hk - h
    exact_mod_cast h'
  rw [sphereCorr_two]
  change (ω u * ω v) • (1 : MvRat 2) + ∑ᶠ m : ℕ, ω (V.smul u (m : ℤ) v) • zPole 2 0 1 m = _
  rw [← ω.map_smul_neg_one]
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [finsum_eq_zero_of_forall_eq_zero fun m : ℕ => by rw [hne m (by omega), zero_smul],
      add_zero]
    rcases eq_or_ne k (-1) with rfl | hk1
    · rw [neg_add_cancel, neg_zero, zpow_zero]
    · rw [hne (-1) hk1.symm, zero_smul, ω.map_smul_le_neg_two u v (by omega), zero_smul]
  · lift k to ℕ using hk0
    rw [hne (-1) (by omega), zero_smul, zero_add,
      finsum_eq_single _ k fun m hm => by rw [hne m (by exact_mod_cast hm), zero_smul], zPole,
      inv_pow, zpow_neg]
    norm_cast

/-- **The two-point function of the conformal vector** is `(c / 2) (z₀ - z₁)⁻⁴`. -/
theorem sphereCorr_two_conformalVector (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ u ∈ V.grading h, ω u = 0) :
    sphereCorr ω 2 ![V.conformalVector, V.conformalVector] =
      (V.centralCharge / 2) • zDiff 2 0 1 ^ (-4 : ℤ) := by
  have h : V.smul V.conformalVector 3 V.conformalVector = (V.centralCharge / 2) • V.vacuum :=
    (V.L_conformalVector_of_pos (m := 2) (by norm_num)).trans (ite_eq_left rfl)
  rw [sphereCorr_two_homog ω hω V.conformal_mem V.conformal_mem (k := 3) (by norm_num), h,
    map_smul, ω.apply_vacuum, smul_eq_mul, mul_one]
  rfl

/-- **Quasi-primary states of different weights are orthogonal**: their two-point function
vanishes. -/
theorem sphereCorr_two_quasiPrimary_of_ne (ω : MobiusVacuumFunctional V) {h₁ h₂ : ℂ}
    (hne : h₁ ≠ h₂) {u v : 𝒱} (hu : u ∈ V.grading h₁) (hv : v ∈ V.grading h₂)
    (hu₁ : V.L 1 u = 0) (hv₁ : V.L 1 v = 0) :
    sphereCorr ω.toVacuumFunctional 2 ![u, v] = 0 := by
  have hw : ∀ i, ![u, v] i ∈ V.grading (![h₁, h₂] i) := Fin.forall_fin_two.mpr ⟨hu, hv⟩
  -- the Ward identities of `L₋₁`, `L₀` and `L₁`
  have e₁ := sphereCorr_sum_pderiv ω.toVacuumFunctional ![u, v]
  have e₂ := sphereCorr_dilation_homog ω.toVacuumFunctional ω.map_of_mem_ne hw
  have e₃ := sphereCorr_specialConformal_quasiPrimary ω hw (Fin.forall_fin_two.mpr ⟨hu₁, hv₁⟩)
  simp only [Fin.sum_univ_two, Algebra.smul_def, map_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_ofNat] at e₁ e₂ e₃
  have h : algebraMap ℂ (MvRat 2) (h₁ - h₂) * zDiff 2 0 1 *
      sphereCorr ω.toVacuumFunctional 2 ![u, v] = 0 := by
    rw [zDiff, map_sub]
    linear_combination e₃ - (zVar 2 0 + zVar 2 1) * e₂ + zVar 2 0 * zVar 2 1 * e₁
  refine (mul_eq_zero.mp h).resolve_left (mul_ne_zero ?_ (zDiff_ne_zero (by decide)))
  rw [map_ne_zero]
  exact sub_ne_zero.mpr hne

/-- For a vertex operator algebra with `𝒱₀ = ℂ 𝟙` and `L₁ 𝒱₁ = 0`, the two-point functions of
quasi-primary states are given by **the canonical invariant bilinear form**. -/
theorem sphereCorr_two_ofVOA (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (hqp : ∀ v, v ∈ W.grading 1 → W.L 1 v = 0) {p : ℤ} {u v : 𝒱} (hu : u ∈ W.grading p)
    (hv : v ∈ W.grading p) (hu₁ : W.L 1 u = 0) :
    sphereCorr (VacuumFunctional.ofVOA W hne) 2 ![u, v] =
      ((-1 : ℂ) ^ p * (canonicalInvariantForm hne hqp).form u v) • zDiff 2 0 1 ^ (-(2 * p)) := by
  have hgr {x : 𝒱} (hx : x ∈ W.grading p) :
      x ∈ W.toSuper.toSuperNearVOA.grading (p : ℂ) := by
    change x ∈ W.toPreVertexAlgebra.gradingC p
    rwa [PreVertexAlgebra.gradingC_intCast]
  have hform : (canonicalInvariantForm hne hqp).form u v =
      (-1 : ℂ) ^ p * vacCoord W hne (W.smul u (2 * p - 1) v) := by
    rw [canonicalInvariantForm, canFormFHL_form_apply, canBilin_homog W hne hu, neg_neg, adjPair,
      Finset.sum_eq_single 0 (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr
        (Nat.succ_pos _)) h), pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, Nat.cast_zero, sub_zero, smul_eq_mul]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ, Module.End.mul_apply, hu₁, map_zero, PreVertexAlgebra.smul_zero_left, map_zero,
      smul_zero]
  refine (sphereCorr_two_homog _ (VacuumFunctional.ofVOA_of_mem_ne W hne)
    (hgr hu) (hgr hv) (k := 2 * p - 1) (by push_cast; ring)).trans ?_
  rw [hform, ← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul, sub_add_cancel]
  rfl

/-! ## Three-point functions -/

/-- The solution of the Ward identities for three quasi-primary states, in a field that contains the
positions `x`, `y`, `z`. -/
private theorem ward_three {K : Type*} [Field K] {x y z S D₀ D₁ D₂ h₀ h₁ h₂ : K} (hxy : x - y ≠ 0)
    (hxz : x - z ≠ 0) (hyz : y - z ≠ 0) (e₁ : D₀ + D₁ + D₂ = 0)
    (e₂ : x * D₀ + h₀ * S + (y * D₁ + h₁ * S) + (z * D₂ + h₂ * S) = 0)
    (e₃ : x ^ 2 * D₀ + 2 * h₀ * (x * S) + (y ^ 2 * D₁ + 2 * h₁ * (y * S)) +
      (z ^ 2 * D₂ + 2 * h₂ * (z * S)) = 0) :
    D₀ + S * ((h₀ + h₁ - h₂) * (x - y)⁻¹ + (h₀ + h₂ - h₁) * (x - z)⁻¹) = 0 ∧
      D₁ + S * (-(h₀ + h₁ - h₂) * (x - y)⁻¹ + (h₁ + h₂ - h₀) * (y - z)⁻¹) = 0 ∧
      D₂ + S * (-(h₀ + h₂ - h₁) * (x - z)⁻¹ - (h₁ + h₂ - h₀) * (y - z)⁻¹) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination e₃ - (y + z) * e₂ + y * z * e₁
  · field_simp
    linear_combination -(e₃ - (x + z) * e₂ + x * z * e₁)
  · field_simp
    linear_combination e₃ - (x + y) * e₂ + x * y * e₁

/-- The leading term of the three-point function at `z₀ = z₁`. -/
private theorem laurentSlot_three (a b c : ℤ) :
    (laurentSlot 2 0 (zDiff 3 0 1 ^ a * zDiff 3 0 2 ^ b * zDiff 3 1 2 ^ c)).coeff a =
      zDiff 2 0 1 ^ (b + c) := by
  have hd : zDiff 2 0 1 ≠ 0 := zDiff_ne_zero (by decide)
  have h01 : laurentSlot 2 0 (zDiff 3 0 1) = HahnSeries.single 1 1 := laurentSlot_zDiff_self 2 0
  have h02 : laurentSlot 2 0 (zDiff 3 0 2) =
      HahnSeries.C (zDiff 2 0 1) + HahnSeries.single 1 1 := laurentSlot_zDiff_other 2 0 1
  have h12 : laurentSlot 2 0 (zDiff 3 1 2) = HahnSeries.C (zDiff 2 0 1) := by
    rw [← laurentSlot_shift0 2 0, shift0_zDiff]
    rfl
  have hcoeff (r : ℤ) : (laurentSlot 2 0 (zDiff 3 0 2)).coeff r =
      (if r = 0 then zDiff 2 0 1 else 0) + if r = 1 then 1 else 0 := by
    rw [h02, HahnSeries.coeff_add, laurent_coeff_C, laurent_coeff_single]
  have hzero : (laurentSlot 2 0 (zDiff 3 0 2)).coeff 0 = zDiff 2 0 1 := by
    rw [hcoeff, ite_eq_left rfl, ite_eq_right zero_ne_one, add_zero]
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, h01, h12, ← RatFunc.single_zpow,
    ← map_zpow₀ HahnSeries.C, mul_assoc, laurent_coeff_single_one_mul, sub_self,
    laurent_coeff_mul_C, (laurent_coeff_zpow (fun r hr => ?_) (hzero ▸ hd) b).2, hzero,
    zpow_add₀ hd]
  rw [hcoeff, ite_eq_right hr.ne, ite_eq_right (by omega), add_zero]

/-- The derivatives of a product of a function with powers of the differences of three points. -/
private theorem pderivRat_mul_zpow (i : Fin 3) (S : MvRat 3) (a b c : ℤ) :
    pderivRat i (S * (zDiff 3 0 1 ^ a * zDiff 3 0 2 ^ b * zDiff 3 1 2 ^ c)) =
      (pderivRat i S + S * (a * (zDiff 3 0 1)⁻¹ * pderivRat i (zDiff 3 0 1) +
        b * (zDiff 3 0 2)⁻¹ * pderivRat i (zDiff 3 0 2) +
        c * (zDiff 3 1 2)⁻¹ * pderivRat i (zDiff 3 1 2))) *
      (zDiff 3 0 1 ^ a * zDiff 3 0 2 ^ b * zDiff 3 1 2 ^ c) := by
  have h (j k : Fin 3) (hjk : j ≠ k) (m : ℤ) : pderivRat i (zDiff 3 j k ^ m) =
      zDiff 3 j k ^ m * (m * (zDiff 3 j k)⁻¹ * pderivRat i (zDiff 3 j k)) := by
    rw [Derivation.leibniz_zpow, zpow_sub_one₀ (zDiff_ne_zero hjk), zsmul_eq_mul, smul_eq_mul]
    ring
  simp only [Derivation.leibniz, smul_eq_mul, h 0 1 (by decide), h 0 2 (by decide),
    h 1 2 (by decide)]
  ring

/-- The derivatives of the three-point function of quasi-primary states. -/
private theorem pderivRat_three (ω : MobiusVacuumFunctional V) {h : Fin 3 → ℂ} {v : Fin 3 → 𝒱}
    (hv : ∀ i, v i ∈ V.grading (h i)) (hv₁ : ∀ i, V.L 1 (v i) = 0) :
    let S := sphereCorr ω.toVacuumFunctional 3 v
    let a := algebraMap ℂ (MvRat 3) (h 0 + h 1 - h 2)
    let b := algebraMap ℂ (MvRat 3) (h 0 + h 2 - h 1)
    let c := algebraMap ℂ (MvRat 3) (h 1 + h 2 - h 0)
    pderivRat 0 S + S * (a * (zDiff 3 0 1)⁻¹ + b * (zDiff 3 0 2)⁻¹) = 0 ∧
      pderivRat 1 S + S * (-a * (zDiff 3 0 1)⁻¹ + c * (zDiff 3 1 2)⁻¹) = 0 ∧
      pderivRat 2 S + S * (-b * (zDiff 3 0 2)⁻¹ - c * (zDiff 3 1 2)⁻¹) = 0 := by
  have e₁ := sphereCorr_sum_pderiv ω.toVacuumFunctional v
  have e₂ := sphereCorr_dilation_homog ω.toVacuumFunctional ω.map_of_mem_ne hv
  have e₃ := sphereCorr_specialConformal_quasiPrimary ω hv hv₁
  simp only [Fin.sum_univ_three, Algebra.smul_def, map_mul, map_ofNat] at e₁ e₂ e₃
  simp only [map_add, map_sub]
  exact ward_three (zDiff_ne_zero (by decide)) (zDiff_ne_zero (by decide))
    (zDiff_ne_zero (by decide)) e₁ e₂ e₃

/-- If the logarithmic derivative of a function with respect to `z₀` has a simple pole at
`z₀ = z_{j+1}`, then its residue is the order of the function there, hence an integer. -/
private theorem exists_int_of_logDeriv {n : ℕ} (j : Fin n) {F G : MvRat (n + 1)} (hF : F ≠ 0)
    (hG : ∀ r < 0, (laurentSlot n j G).coeff r = 0) {a : ℂ}
    (h : pderivRat 0 F + F * (algebraMap ℂ _ a * (zDiff (n + 1) 0 j.succ)⁻¹ + G) = 0) :
    ∃ m : ℤ, a = m := by
  have hF' : laurentSlot n j F ≠ 0 := (map_ne_zero_iff _ (laurentSlot_injective n j)).mpr hF
  set f := laurentSlot n j F
  have hr : f.coeff f.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hF'
  have hp : laurentSlot n j (zDiff (n + 1) 0 j.succ)⁻¹ = HahnSeries.single (-1) 1 := by simp
  have hfG : (f * laurentSlot n j G).coeff (f.order - 1) = 0 :=
    laurent_mul_bddBelow (fun _ hr => HahnSeries.coeff_eq_zero_of_lt_order hr) hG _ (by omega)
  -- Compare the coefficients of `(z₀ - z_{j+1}) ^ (f.order - 1)`.
  have hcoeff := congrArg (fun x => (laurentSlot n j x).coeff (f.order - 1)) h
  simp only [map_add, map_mul, map_zero, HahnSeries.coeff_add, HahnSeries.coeff_zero, mul_add, hp,
    laurentSlot_pderivRat_zero, laurent_deriv_coeff, AlgHom.commutes, laurent_coeff_C_mul,
    laurent_algebraMap_complex_eq_C, mul_left_comm _ (HahnSeries.C _)] at hcoeff
  rw [hfG, add_zero, mul_comm _ (HahnSeries.single _ _), laurent_coeff_single_one_mul,
    sub_neg_eq_add, sub_add_cancel, ← Algebra.smul_def, ← add_smul] at hcoeff
  refine ⟨-f.order, ?_⟩
  have := (smul_eq_zero.mp hcoeff).resolve_right hr
  push_cast at this ⊢
  linear_combination this

/-- **The three-point function of quasi-primary states** of weights `h₀`, `h₁`, `h₂`, where
`a = h₀ + h₁ - h₂`, `b = h₀ + h₂ - h₁` and `c = h₁ + h₂ - h₀`. -/
theorem sphereCorr_three_quasiPrimary (ω : MobiusVacuumFunctional V) {h : Fin 3 → ℂ}
    {v : Fin 3 → 𝒱} (hv : ∀ i, v i ∈ V.grading (h i)) (hv₁ : ∀ i, V.L 1 (v i) = 0) {a b c : ℤ}
    (ha : h 0 + h 1 - h 2 = a) (hb : h 0 + h 2 - h 1 = b) (hc : h 1 + h 2 - h 0 = c) :
    sphereCorr ω.toVacuumFunctional 3 v =
      ω.toVacuumFunctional (V.smul (V.smul (v 0) (a - 1) (v 1)) (b + c - 1) (v 2)) •
        (zDiff 3 0 1 ^ (-a) * zDiff 3 0 2 ^ (-b) * zDiff 3 1 2 ^ (-c)) := by
  have h01 : zDiff 3 0 1 ≠ 0 := zDiff_ne_zero (by decide)
  have h02 : zDiff 3 0 2 ≠ 0 := zDiff_ne_zero (by decide)
  have h12 : zDiff 3 1 2 ≠ 0 := zDiff_ne_zero (by decide)
  -- By the Ward identities the product with the inverse powers has vanishing derivatives.
  have hD (i : Fin 3) : pderivRat i (sphereCorr ω.toVacuumFunctional 3 v *
      (zDiff 3 0 1 ^ a * zDiff 3 0 2 ^ b * zDiff 3 1 2 ^ c)) = 0 := by
    obtain ⟨d₀, d₁, d₂⟩ := pderivRat_three ω hv hv₁
    simp only [ha, hb, hc, map_intCast] at d₀ d₁ d₂
    rw [pderivRat_mul_zpow]
    refine mul_eq_zero_of_left ?_ _
    fin_cases i
    · refine Eq.trans ?_ d₀
      simp [zDiff]
    · refine Eq.trans ?_ d₁
      simp [zDiff]
    · refine Eq.trans ?_ d₂
      simp [zDiff, sub_eq_add_neg]
  obtain ⟨C, hC⟩ := exists_eq_algebraMap_of_pderivRat hD
  have hS : sphereCorr ω.toVacuumFunctional 3 v =
      C • (zDiff 3 0 1 ^ (-a) * zDiff 3 0 2 ^ (-b) * zDiff 3 1 2 ^ (-c)) := by
    rw [Algebra.smul_def, ← hC, zpow_neg, zpow_neg, zpow_neg, ← mul_inv, ← mul_inv,
      mul_inv_cancel_right₀]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h01) (zpow_ne_zero _ h02)) (zpow_ne_zero _ h12)
  -- The constant is found from the leading term of the expansion at `z₀ = z₁`.
  have h01' : zDiff 2 0 1 ≠ 0 := zDiff_ne_zero (by decide)
  have hprod := sphereCorr_two_homog ω.toVacuumFunctional
    ω.map_of_mem_ne (V.smul_mem_grading (hv 0) (hv 1) (a - 1)) (hv 2)
    (k := b + c - 1) (by push_cast; linear_combination ha + hb + hc)
  have hope := sphereCorr_laurentSlot_zero ω.toVacuumFunctional (v 0) (v 1) ![v 2] (a - 1)
  have hv' : v = Fin.cons (v 0) (Fin.cons (v 1) ![v 2]) := by
    funext i
    fin_cases i <;> rfl
  rw [← hv', hS, algHom_laurent_smul, HahnSeries.coeff_smul,
    show -(a - 1) - 1 = -a by ring, laurentSlot_three] at hope
  have h := hope.trans hprod
  rw [show -(b + c - 1 + 1) = -b + -c by ring] at h
  rw [hS, smul_left_injective ℂ (zpow_ne_zero _ h01') h]

/-- The three-point function of quasi-primary states vanishes unless the three exponents are
integers.  Together with `sphereCorr_three_quasiPrimary` this determines it in all cases. -/
theorem exists_int_of_sphereCorr_three_ne_zero (ω : MobiusVacuumFunctional V) {h : Fin 3 → ℂ}
    {v : Fin 3 → 𝒱} (hv : ∀ i, v i ∈ V.grading (h i)) (hv₁ : ∀ i, V.L 1 (v i) = 0)
    (hne : sphereCorr ω.toVacuumFunctional 3 v ≠ 0) :
    ∃ a b c : ℤ, h 0 + h 1 - h 2 = a ∧ h 0 + h 2 - h 1 = b ∧ h 1 + h 2 - h 0 = c := by
  have hd := (pderivRat_three ω hv hv₁).1
  have hreg {j k : Fin 2} (hjk : j ≠ k) (x : ℂ) : ∀ r < 0, (laurentSlot 2 j
      (algebraMap ℂ (MvRat 3) x * (zDiff 3 0 k.succ)⁻¹)).coeff r = 0 := fun r hr => by
    have := laurentSlot_zPole_other_neg hjk 0 hr
    rw [zPole, zero_add, pow_one] at this
    rw [← Algebra.smul_def, algHom_laurent_smul, HahnSeries.coeff_smul, this, smul_zero]
  obtain ⟨a, ha⟩ := exists_int_of_logDeriv 0 hne (hreg (k := 1) (by decide) _) hd
  rw [add_comm (algebraMap ℂ (MvRat 3) _ * _)] at hd
  obtain ⟨b, hb⟩ := exists_int_of_logDeriv 1 hne (hreg (k := 0) (by decide) _) hd
  obtain ⟨m, hm⟩ := exists_int_of_sphereCorr_ne_zero ω.toVacuumFunctional
    ω.map_of_mem_ne hv hne
  rw [Fin.sum_univ_three] at hm
  refine ⟨a, b, m - a - b, ha, hb, ?_⟩
  push_cast
  linear_combination hm - ha - hb

/-- **The three-point function of currents**: quasi-primary states of weight one. -/
theorem sphereCorr_three_current (ω : MobiusVacuumFunctional V) {a b c : 𝒱}
    (ha : a ∈ V.grading 1) (hb : b ∈ V.grading 1) (hc : c ∈ V.grading 1) (ha₁ : V.L 1 a = 0)
    (hb₁ : V.L 1 b = 0) (hc₁ : V.L 1 c = 0) :
    sphereCorr ω.toVacuumFunctional 3 ![a, b, c] =
      ω.toVacuumFunctional (V.smul (V.smul a 0 b) 1 c) •
        (zDiff 3 0 1 * zDiff 3 0 2 * zDiff 3 1 2)⁻¹ := by
  rw [sphereCorr_three_quasiPrimary ω (h := fun _ => 1) (a := 1) (b := 1) (c := 1)
    (by simp [Fin.forall_fin_succ, ha, hb, hc]) (by simp [Fin.forall_fin_succ, ha₁, hb₁, hc₁])
    (by norm_num) (by norm_num) (by norm_num), zpow_neg_one, zpow_neg_one, zpow_neg_one, mul_inv,
    mul_inv]
  rfl

/-- **The three-point function of the conformal vector** is
`c (z₀ - z₁)⁻² (z₀ - z₂)⁻² (z₁ - z₂)⁻²`. -/
theorem sphereCorr_three_conformalVector (ω : MobiusVacuumFunctional V) :
    sphereCorr ω.toVacuumFunctional 3 ![V.conformalVector, V.conformalVector, V.conformalVector] =
      V.centralCharge • (zDiff 3 0 1 * zDiff 3 0 2 * zDiff 3 1 2) ^ (-2 : ℤ) := by
  have h₁ : V.L 1 V.conformalVector = 0 :=
    (V.L_conformalVector_of_pos one_pos).trans (ite_eq_right (by norm_num))
  have h₂ : V.L 2 V.conformalVector = (V.centralCharge / 2) • V.vacuum :=
    (V.L_conformalVector_of_pos two_pos).trans (ite_eq_left rfl)
  have h₀ : V.L 0 V.conformalVector = (2 : ℂ) • V.conformalVector :=
    V.L0_eigenvalue V.conformal_mem
  rw [sphereCorr_three_quasiPrimary ω (h := fun _ => 2) (a := 2) (b := 2) (c := 2)
    (by simp [Fin.forall_fin_succ, V.conformal_mem]) (by simp [Fin.forall_fin_succ, h₁])
    (by norm_num) (by norm_num) (by norm_num), mul_zpow, mul_zpow]
  congr 1
  change ω.toVacuumFunctional (V.smul (V.L 0 V.conformalVector) 3 V.conformalVector) = _
  rw [h₀, V.smul_smul_left, map_smul, show V.smul V.conformalVector 3 V.conformalVector =
    V.L 2 V.conformalVector from rfl, h₂, map_smul, ω.apply_vacuum, smul_eq_mul, smul_eq_mul]
  ring

end VOA.SphereCorrelators
