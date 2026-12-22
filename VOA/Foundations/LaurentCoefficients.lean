/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.LinearCombination

/-!
# Coefficients of Laurent series

Formulas for the coefficients of Laurent series over a commutative ring, in the form in which they
are used for the expansions of rational functions.

## Main declarations

* `laurent_coeff_mul_eq_sum_Icc` — the coefficients of a product as sums over an interval.
* `laurent_coeff_zpow` — the constant term of an integer power.
* `laurent_deriv_mul` — the Leibniz rule for the formal derivative.
* `coeffDerivation D`, `mapLaurent φ` — a derivation `D`, and a homomorphism of `ℂ`-algebras `φ`,
  applied to every coefficient.
-/

open scoped BigOperators

namespace VOA

variable {R : Type*} [CommRing R]

/-! ## Constants and monomials -/

theorem laurent_coeff_C (r : R) (k : ℤ) :
    (HahnSeries.C r : LaurentSeries R).coeff k = if k = 0 then r else 0 := by
  simp [HahnSeries.C_apply, HahnSeries.coeff_single]

theorem laurent_coeff_single (a : ℤ) (r : R) (k : ℤ) :
    (HahnSeries.single a r : LaurentSeries R).coeff k = if k = a then r else 0 := by
  rw [HahnSeries.coeff_single]
  congr

theorem laurent_coeff_one (k : ℤ) :
    (1 : LaurentSeries R).coeff k = if k = 0 then (1 : R) else 0 :=
  laurent_coeff_C 1 k

theorem laurent_coeff_C_mul (r : R) (f : LaurentSeries R) (k : ℤ) :
    (HahnSeries.C r * f).coeff k = r * f.coeff k := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

theorem laurent_coeff_mul_C (f : LaurentSeries R) (r : R) (k : ℤ) :
    (f * HahnSeries.C r).coeff k = f.coeff k * r := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]

theorem laurent_coeff_single_one_mul (a : ℤ) (f : LaurentSeries R) (k : ℤ) :
    (HahnSeries.single a (1 : R) * f).coeff k = f.coeff (k - a) := by
  rw [HahnSeries.coeff_single_mul, one_mul]

theorem laurent_algebraMap_eq_C (r : R) :
    algebraMap R (LaurentSeries R) r = HahnSeries.C r :=
  PowerSeries.coe_C r

theorem laurent_algebraMap_complex_eq_C [Algebra ℂ R] (c : ℂ) :
    algebraMap ℂ (LaurentSeries R) c = HahnSeries.C (algebraMap ℂ R c) := by
  change HahnSeries.ofPowerSeries ℤ R (algebraMap ℂ (PowerSeries R) c) = _
  rw [PowerSeries.algebraMap_apply, PowerSeries.coe_C]

/-- The constant Laurent series, as a homomorphism of `ℂ`-algebras. -/
noncomputable def laurentC [Algebra ℂ R] : R →ₐ[ℂ] LaurentSeries R where
  toRingHom := HahnSeries.C
  commutes' c := (laurent_algebraMap_complex_eq_C c).symm

@[simp]
theorem laurentC_apply [Algebra ℂ R] (r : R) : laurentC r = HahnSeries.C r := rfl

/-- The coefficients are `ℂ`-linear along a homomorphism of `ℂ`-algebras.  (The scalar
multiplication of Laurent series by coefficients and the one of the algebra structure are not
definitionally equal.) -/
theorem algHom_laurent_smul {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℂ R]
    (f : A →ₐ[ℂ] LaurentSeries R) (c : ℂ) (x : A) :
    f (c • x) = c • f x := by
  rw [Algebra.smul_def, map_mul, f.commutes, laurent_algebraMap_complex_eq_C]
  ext r
  rw [laurent_coeff_C_mul, HahnSeries.coeff_smul, Algebra.smul_def]

/-! ## Products -/

/-- If the coefficients of `x` vanish below `A` and those of `y` below `B`, then a coefficient of
`x * y` is a sum over an interval. -/
theorem laurent_coeff_mul_eq_sum_Icc {x y : LaurentSeries R} {A B : ℤ}
    (hx : ∀ r < A, x.coeff r = 0) (hy : ∀ r < B, y.coeff r = 0) (c : ℤ) :
    (x * y).coeff c = ∑ k ∈ Finset.Icc A (c - B), x.coeff k * y.coeff (c - k) := by
  have hinj : Function.Injective fun k : ℤ => (k, c - k) := fun _ _ h => (Prod.mk.inj h).1
  refine Eq.trans ?_ (Finset.sum_map (Finset.Icc A (c - B)) ⟨_, hinj⟩
    fun p => x.coeff p.1 * y.coeff p.2)
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_subset (fun p hp => ?_) fun p hp hp' => ?_
  · obtain ⟨hx0, hy0, hsum⟩ := Finset.mem_antidiagonal.mp hp
    have h1 : A ≤ p.1 := not_lt.mp fun h => hx0 (hx p.1 h)
    have h2 : B ≤ p.2 := not_lt.mp fun h => hy0 (hy p.2 h)
    exact Finset.mem_map.mpr ⟨p.1, Finset.mem_Icc.mpr ⟨h1, by omega⟩,
      Prod.ext rfl (by simp only [Function.Embedding.coeFn_mk]; omega)⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hp
    by_contra hne
    exact hp' (Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by simp⟩)

theorem laurent_mul_bddBelow {x y : LaurentSeries R} {A B : ℤ}
    (hx : ∀ r < A, x.coeff r = 0) (hy : ∀ r < B, y.coeff r = 0) :
    ∀ r < A + B, (x * y).coeff r = 0 := by
  intro r hr
  rw [laurent_coeff_mul_eq_sum_Icc hx hy r, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- The constant term of a product of two series without negative powers. -/
theorem laurent_coeff_mul_zero {x y : LaurentSeries R}
    (hx : ∀ r < 0, x.coeff r = 0) (hy : ∀ r < 0, y.coeff r = 0) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [laurent_coeff_mul_eq_sum_Icc hx hy, sub_zero, Finset.Icc_self, Finset.sum_singleton,
    sub_zero]

theorem laurent_exists_bddBelow (x : LaurentSeries R) : ∃ A : ℤ, ∀ r < A, x.coeff r = 0 :=
  ⟨x.order, fun _ hr => HahnSeries.coeff_eq_zero_of_lt_order hr⟩

/-- The inverse of a Laurent series without negative powers and with a constant term `a ≠ 0` has no
negative powers, and its constant term is `a⁻¹`. -/
theorem laurent_coeff_inv {K : Type*} [Field K] {x : LaurentSeries K}
    (hx : ∀ r < 0, x.coeff r = 0) (h0 : x.coeff 0 ≠ 0) :
    (∀ r < 0, x⁻¹.coeff r = 0) ∧ x⁻¹.coeff 0 = (x.coeff 0)⁻¹ := by
  have hne : x ≠ 0 := fun h => h0 (by rw [h, HahnSeries.coeff_zero])
  have hord : x.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) (not_lt.mp fun hlt => ?_)
    exact hne (HahnSeries.coeff_order_eq_zero.mp (hx _ hlt))
  have hord' : x⁻¹.order = 0 := by
    have h := HahnSeries.order_mul hne (inv_ne_zero hne)
    rwa [mul_inv_cancel₀ hne, HahnSeries.order_one, hord, zero_add, eq_comm] at h
  have hneg : ∀ r < 0, x⁻¹.coeff r = 0 := fun r hr =>
    HahnSeries.coeff_eq_zero_of_lt_order (hord' ▸ hr)
  refine ⟨hneg, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← laurent_coeff_mul_zero hx hneg, mul_inv_cancel₀ hne, laurent_coeff_one, ite_eq_left rfl]

/-- The integer powers of a Laurent series without negative powers and with a constant term `a ≠ 0`
have no negative powers, and the constant term of the `m`-th power is `a ^ m`. -/
theorem laurent_coeff_zpow {K : Type*} [Field K] {x : LaurentSeries K}
    (hx : ∀ r < 0, x.coeff r = 0) (h0 : x.coeff 0 ≠ 0) (m : ℤ) :
    (∀ r < 0, (x ^ m).coeff r = 0) ∧ (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  have hpow (y : LaurentSeries K) (hy : ∀ r < 0, y.coeff r = 0) (k : ℕ) :
      (∀ r < 0, (y ^ k).coeff r = 0) ∧ (y ^ k).coeff 0 = y.coeff 0 ^ k := by
    induction k with
    | zero =>
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [pow_zero, laurent_coeff_one, ite_eq_right hr.ne]
      · rw [pow_zero, laurent_coeff_one, ite_eq_left rfl, pow_zero]
    | succ k ih =>
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [pow_succ]
        exact laurent_mul_bddBelow ih.1 hy r (by omega)
      · rw [pow_succ, laurent_coeff_mul_zero ih.1 hy, ih.2, pow_succ]
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa only [zpow_natCast] using hpow x hx k
  · obtain ⟨hneg, hz⟩ := laurent_coeff_inv hx h0
    rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, zpow_natCast, zpow_natCast, ← hz]
    exact hpow _ hneg k

/-! ## The formal derivative -/

theorem laurent_deriv_coeff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : LaurentSeries V) (r : ℤ) :
    (LaurentSeries.derivative ℂ f).coeff r = ((r : ℂ) + 1) • f.coeff (r + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    Nat.cast_one, ← Int.cast_smul_eq_zsmul ℂ (r + 1)]
  push_cast
  rfl

theorem laurent_deriv_single {V : Type*} [AddCommGroup V] [Module ℂ V] (k : ℤ) (x : V) :
    LaurentSeries.derivative ℂ (HahnSeries.single k x) =
      HahnSeries.single (k - 1) ((k : ℂ) • x) := by
  ext r
  rw [laurent_deriv_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  rcases eq_or_ne r (k - 1) with rfl | hr
  · rw [ite_eq_left (sub_add_cancel k 1), ite_eq_left rfl]
    push_cast
    rw [sub_add_cancel]
  · rw [ite_eq_right (by omega), ite_eq_right hr, smul_zero]

theorem laurent_deriv_C [Algebra ℂ R] (r : R) :
    LaurentSeries.derivative ℂ (HahnSeries.C r : LaurentSeries R) = 0 := by
  rw [HahnSeries.C_apply, laurent_deriv_single, Int.cast_zero, zero_smul, HahnSeries.single_eq_zero]

/-- The Leibniz rule for the formal derivative of Laurent series. -/
theorem laurent_deriv_mul [Algebra ℂ R] (f g : LaurentSeries R) :
    LaurentSeries.derivative ℂ (f * g) =
      f * LaurentSeries.derivative ℂ g + g * LaurentSeries.derivative ℂ f := by
  obtain ⟨A, hA⟩ := laurent_exists_bddBelow f
  obtain ⟨B, hB⟩ := laurent_exists_bddBelow g
  have hAd : ∀ r < A - 1, (LaurentSeries.derivative ℂ f).coeff r = 0 := fun r hr => by
    rw [laurent_deriv_coeff, hA (r + 1) (by omega), smul_zero]
  have hBd : ∀ r < B - 1, (LaurentSeries.derivative ℂ g).coeff r = 0 := fun r hr => by
    rw [laurent_deriv_coeff, hB (r + 1) (by omega), smul_zero]
  ext c
  rw [mul_comm g, HahnSeries.coeff_add, laurent_deriv_coeff,
    laurent_coeff_mul_eq_sum_Icc hA hB (c + 1), laurent_coeff_mul_eq_sum_Icc hAd hB c,
    laurent_coeff_mul_eq_sum_Icc hA hBd c, show c - (B - 1) = c + 1 - B by ring]
  have hf : ∑ k ∈ Finset.Icc (A - 1) (c - B),
      (LaurentSeries.derivative ℂ f).coeff k * g.coeff (c - k) =
        ∑ k ∈ Finset.Icc A (c + 1 - B), ((k : ℂ) • f.coeff k) * g.coeff (c + 1 - k) := by
    refine Finset.sum_bij' (fun k _ => k + 1) (fun k _ => k - 1)
      (fun k hk => ?_) (fun k hk => ?_) (fun k _ => by ring) (fun k _ => by ring) fun k _ => ?_
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [laurent_deriv_coeff, show c + 1 - (k + 1) = c - k by ring]
      push_cast; rfl
  rw [hf, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [laurent_deriv_coeff, show c - k + 1 = c + 1 - k by ring, Algebra.smul_def, Algebra.smul_def,
    Algebra.smul_def]
  push_cast
  ring

/-! ## Coefficientwise derivations and homomorphisms -/

/-- A derivation of the coefficient ring, applied to every coefficient of a Laurent series. -/
noncomputable def coeffDerivation [Algebra ℂ R] (D : Derivation ℂ R R) :
    LaurentSeries R →+ LaurentSeries R where
  toFun x := x.map D
  map_zero' := HahnSeries.map_zero (D.toLinearMap.toAddMonoidHom : ZeroHom R R)
  map_add' _ _ := HahnSeries.map_add D.toLinearMap.toAddMonoidHom

@[simp]
theorem coeffDerivation_coeff [Algebra ℂ R] (D : Derivation ℂ R R) (x : LaurentSeries R) (k : ℤ) :
    (coeffDerivation D x).coeff k = D (x.coeff k) := rfl

theorem coeffDerivation_single [Algebra ℂ R] (D : Derivation ℂ R R) (k : ℤ) (r : R) :
    coeffDerivation D (HahnSeries.single k r) = HahnSeries.single k (D r) :=
  HahnSeries.map_single (D.toLinearMap.toAddMonoidHom : ZeroHom R R)

/-- The Leibniz rule for a derivation that is applied to every coefficient. -/
theorem coeffDerivation_mul [Algebra ℂ R] (D : Derivation ℂ R R) (f g : LaurentSeries R) :
    coeffDerivation D (f * g) = f * coeffDerivation D g + g * coeffDerivation D f := by
  have hD (x : LaurentSeries R) : (coeffDerivation D x).support ⊆ x.support :=
    Function.support_comp_subset (map_zero D) x.coeff
  ext k
  rw [mul_comm g, HahnSeries.coeff_add, coeffDerivation_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (hD g),
    HahnSeries.coeff_mul_left' f.isPWO_support (hD f), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (g.coeff _), coeffDerivation_coeff,
    coeffDerivation_coeff]

/-- The homomorphism of `ℂ`-algebras that applies `φ` to every coefficient of a Laurent series. -/
noncomputable def mapLaurent {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) : LaurentSeries R →ₐ[ℂ] LaurentSeries S where
  toFun x := x.map φ
  map_one' := HahnSeries.map_one (φ : R →*₀ S)
  map_mul' _ _ := HahnSeries.map_mul (φ : R →ₙ+* S)
  map_zero' := HahnSeries.map_zero (φ : ZeroHom R S)
  map_add' _ _ := HahnSeries.map_add (φ : R →+ S)
  commutes' c := by
    change (algebraMap ℂ (LaurentSeries R) c).map (φ : R →+* S) = algebraMap ℂ (LaurentSeries S) c
    rw [laurent_algebraMap_complex_eq_C, laurent_algebraMap_complex_eq_C, HahnSeries.map_C]
    exact congrArg _ (φ.commutes c)

@[simp]
theorem mapLaurent_coeff {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    (x : LaurentSeries R) (k : ℤ) : (mapLaurent φ x).coeff k = φ (x.coeff k) := rfl

@[simp]
theorem mapLaurent_C {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    (r : R) : mapLaurent φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r (φ : R →+* S)

@[simp]
theorem mapLaurent_single {S : Type*} [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    (k : ℤ) : mapLaurent φ (HahnSeries.single k 1) = HahnSeries.single k 1 :=
  (HahnSeries.map_single (φ : ZeroHom R S)).trans (congrArg _ (map_one φ))

end VOA
