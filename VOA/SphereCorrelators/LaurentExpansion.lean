/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Foundations.LaurentCoefficients
import VOA.SphereCorrelators.ConfigurationRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Laurent expansion where two points collide

A rational function of `z₀, …, z_n` can be expanded in powers of `w = z₀ - z_{j+1}`.  The
coefficients are rational functions of the other points `z₁, …, z_n`, which have the numbers
`0, …, n - 1` in `MvRat n`.

## Main declarations

* `laurentSlot n j` — the expansion, an injective homomorphism of `ℂ`-algebras from `MvRat (n + 1)`
  to the Laurent series in `w` over `MvRat n`; `slotCoeff n j r` is the coefficient of `w ^ r`, as a
  linear map.
* `laurentSlot_zPole_self`, `laurentSlot_zPole_other_coeff` — the expansions of the poles.
* `laurentSlot_pderivRat_zero` — the derivative with respect to `z₀` is the one with respect to `w`;
  `laurentSlot_pderivRat_succ` gives the derivatives with respect to the other points.
* `laurentSlot_sum_pderivRat_coeff`, `laurentSlot_euler_coeff` — the infinitesimal translations and
  dilations of all points act on the coefficients.
* `laurentSlot_permAct_tail` — compatibility with permutations of the points `z₁, …, z_n`.
* `laurentSlot_renameRat_one_coeff_zero`, `laurentSlot_renameRat_one_coeff_one` — **Taylor's
  formula**: the first two coefficients of `f(z₁ + w, z₂, …)`, for every rational function `f`.
-/

open scoped BigOperators

namespace VOA.SphereCorrelators

/-! ## The expansion at `z₀ = z_{j+1}` -/

/-- The substitution `z₀ ↦ zⱼ + w`, `z_{k+1} ↦ zₖ` for polynomials, with values in
`LaurentSeries (MvRat n)`. -/
noncomputable def laurentSlotPoly (n : ℕ) (j : Fin n) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] LaurentSeries (MvRat n) :=
  MvPolynomial.aeval
    (Fin.cons (HahnSeries.C (zVar n j) + HahnSeries.single (1 : ℤ) (1 : MvRat n))
      (fun k : Fin n => HahnSeries.C (zVar n k)))

/-- The value of a polynomial over `MvRat n` at `a + w`, in `LaurentSeries (MvRat n)`. -/
noncomputable def evalShiftPoly {n : ℕ} (a : MvRat n) :
    Polynomial (MvRat n) →ₐ[MvRat n] LaurentSeries (MvRat n) :=
  Polynomial.aeval (HahnSeries.C a + HahnSeries.single (1 : ℤ) (1 : MvRat n))

private theorem evalShiftPoly_eq_comp_single {n : ℕ} (a : MvRat n)
    (P : Polynomial (MvRat n)) :
    evalShiftPoly a P =
      Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : MvRat n))
        (P.comp (Polynomial.X + Polynomial.C a)) := by
  change Polynomial.aeval _ P = _
  rw [Polynomial.aeval_comp, Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C,
    laurent_algebraMap_eq_C, add_comm]

private theorem coeff_aeval_single_one {n : ℕ} (Q : Polynomial (MvRat n)) (r : ℤ) :
    (Polynomial.aeval (HahnSeries.single (1 : ℤ) (1 : MvRat n)) Q).coeff r =
      if 0 ≤ r then Q.coeff r.toNat else 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
      split_ifs <;> simp
  | monomial d c =>
      rw [Polynomial.aeval_monomial, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
        laurent_algebraMap_eq_C, laurent_coeff_C_mul, HahnSeries.coeff_single,
        Polynomial.coeff_monomial]
      by_cases hr : 0 ≤ r
      · rw [ite_eq_left hr]
        by_cases h : r = (d : ℤ)
        · subst h; simp
        · have h' : d ≠ r.toNat := fun hd => h (by omega)
          rw [ite_eq_right h, ite_eq_right h', mul_zero]
      · rw [ite_eq_right hr, ite_eq_right (by omega : r ≠ (d : ℤ)), mul_zero]

theorem evalShiftPoly_coeff {n : ℕ} (a : MvRat n) (P : Polynomial (MvRat n)) (r : ℤ) :
    (evalShiftPoly a P).coeff r =
      if 0 ≤ r then (P.comp (Polynomial.X + Polynomial.C a)).coeff r.toNat else 0 := by
  rw [evalShiftPoly_eq_comp_single, coeff_aeval_single_one]

private theorem laurentSlotPoly_eq_evalShiftPoly (n : ℕ) (j : Fin n)
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    laurentSlotPoly n j p =
      evalShiftPoly (zVar n j)
        ((MvPolynomial.finSuccEquiv ℂ n p).map (polyToRat n).toRingHom) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have hC : MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.C c) =
          Polynomial.C (MvPolynomial.C c) := by
        simp [MvPolynomial.finSuccEquiv_apply]
      rw [hC, Polynomial.map_C]
      change laurentSlotPoly n j (MvPolynomial.C c) =
        evalShiftPoly (zVar n j) (Polynomial.C (polyToRat n (MvPolynomial.C c)))
      rw [laurentSlotPoly, MvPolynomial.aeval_C, evalShiftPoly, Polynomial.aeval_C,
        laurent_algebraMap_complex_eq_C, laurent_algebraMap_eq_C]
      congr 1
  | add p q hp hq =>
      simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hp]
      refine congrArg (_ * ·) ?_
      cases i using Fin.cases with
      | zero =>
          simp [laurentSlotPoly, evalShiftPoly, MvPolynomial.finSuccEquiv_X_zero]
      | succ k =>
          have hX : MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X k.succ) =
              Polynomial.C (MvPolynomial.X k) := MvPolynomial.finSuccEquiv_X_succ
          rw [hX, Polynomial.map_C]
          change laurentSlotPoly n j (MvPolynomial.X k.succ) =
            evalShiftPoly (zVar n j) (Polynomial.C (polyToRat n (MvPolynomial.X k)))
          rw [laurentSlotPoly, MvPolynomial.aeval_X, Fin.cons_succ, evalShiftPoly,
            Polynomial.aeval_C, laurent_algebraMap_eq_C]
          rfl

theorem laurentSlotPoly_injective (n : ℕ) (j : Fin n) :
    Function.Injective (laurentSlotPoly n j) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [laurentSlotPoly_eq_evalShiftPoly] at hp
  set P : Polynomial (MvRat n) := (MvPolynomial.finSuccEquiv ℂ n p).map (polyToRat n).toRingHom
  have hQ0 : P.comp (Polynomial.X + Polynomial.C (zVar n j)) = 0 := by
    ext d
    have hcoeff := congrArg (fun f : LaurentSeries (MvRat n) => f.coeff (d : ℤ)) hp
    rw [evalShiftPoly_coeff, ite_eq_left (Nat.cast_nonneg d), Int.toNat_natCast,
      HahnSeries.coeff_zero] at hcoeff
    simpa using hcoeff
  have hP0 : P = 0 := by
    have hcomp : (P.comp (Polynomial.X + Polynomial.C (zVar n j))).comp
        (Polynomial.X - Polynomial.C (zVar n j)) = P := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X]
    rw [← hcomp, hQ0, Polynomial.zero_comp]
  have hmap : Function.Injective (Polynomial.map (polyToRat n).toRingHom) :=
    Polynomial.map_injective _ (polyToRat_injective n)
  have h0 : Polynomial.map (polyToRat n).toRingHom (0 : Polynomial (MvPolynomial (Fin n) ℂ)) = 0 :=
    Polynomial.map_zero _
  have hfin : MvPolynomial.finSuccEquiv ℂ n p = 0 := hmap (hP0.trans h0.symm)
  exact (MvPolynomial.finSuccEquiv ℂ n).injective (by simpa using hfin)

/-- **The expansion at `z₀ = z_{j+1}`** in powers of `w = z₀ - z_{j+1}`, as a homomorphism of
`ℂ`-algebras.  It is injective by `laurentSlot_injective`. -/
noncomputable def laurentSlot (n : ℕ) (j : Fin n) :
    MvRat (n + 1) →ₐ[ℂ] LaurentSeries (MvRat n) :=
  IsFractionRing.liftAlgHom (g := laurentSlotPoly n j) (laurentSlotPoly_injective n j)

theorem laurentSlot_poly (n : ℕ) (j : Fin n) (p : MvPolynomial (Fin (n + 1)) ℂ) :
    laurentSlot n j (polyToRat (n + 1) p) = laurentSlotPoly n j p :=
  IsLocalization.lift_eq _ p

theorem laurentSlot_injective (n : ℕ) (j : Fin n) : Function.Injective (laurentSlot n j) :=
  (laurentSlot n j).toRingHom.injective

@[simp]
theorem laurentSlot_zVar_zero (n : ℕ) (j : Fin n) :
    laurentSlot n j (zVar (n + 1) 0) = HahnSeries.C (zVar n j) + HahnSeries.single 1 1 := by
  change laurentSlot n j (polyToRat (n + 1) (MvPolynomial.X 0)) = _
  rw [laurentSlot_poly, laurentSlotPoly, MvPolynomial.aeval_X, Fin.cons_zero]

@[simp]
theorem laurentSlot_zVar_succ (n : ℕ) (j k : Fin n) :
    laurentSlot n j (zVar (n + 1) k.succ) = HahnSeries.C (zVar n k) := by
  change laurentSlot n j (polyToRat (n + 1) (MvPolynomial.X k.succ)) = _
  rw [laurentSlot_poly, laurentSlotPoly, MvPolynomial.aeval_X, Fin.cons_succ]

@[simp]
theorem laurentSlot_shift0 (n : ℕ) (j : Fin n) (f : MvRat n) :
    laurentSlot n j (shift0 n f) = HahnSeries.C f := by
  have h : (laurentSlot n j).comp (shift0 n) = laurentC := MvRat.algHom_ext fun k => by simp
  exact DFunLike.congr_fun h f

@[simp]
theorem laurentSlot_zDiff_self (n : ℕ) (j : Fin n) :
    laurentSlot n j (zDiff (n + 1) 0 j.succ) = HahnSeries.single 1 1 := by
  rw [zDiff, map_sub, laurentSlot_zVar_zero, laurentSlot_zVar_succ, add_sub_cancel_left]

@[simp]
theorem laurentSlot_zPole_self (n : ℕ) (j : Fin n) (m : ℕ) :
    laurentSlot n j (zPole (n + 1) 0 j.succ m) = HahnSeries.single (-(m : ℤ) - 1) 1 := by
  rw [zPole, map_pow, map_inv₀, laurentSlot_zDiff_self]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : MvRat n))⁻¹ = HahnSeries.single (-1) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  rw [hinv, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  exact congrArg (fun e => HahnSeries.single e (1 : MvRat n)) (by push_cast; ring)

theorem laurentSlot_zDiff_other (n : ℕ) (j k : Fin n) :
    laurentSlot n j (zDiff (n + 1) 0 k.succ) =
      HahnSeries.C (zDiff n j k) + HahnSeries.single 1 1 := by
  rw [zDiff, map_sub, laurentSlot_zVar_zero, laurentSlot_zVar_succ, zDiff, map_sub]
  ring

/-- The coefficient of `(z₀ - z_{j+1})^r` in the expansion at `z₀ = z_{j+1}`, as a linear map. -/
noncomputable def slotCoeff (n : ℕ) (j : Fin n) (r : ℤ) : MvRat (n + 1) →ₗ[ℂ] MvRat n where
  toFun f := (laurentSlot n j f).coeff r
  map_add' f g := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c f := by rw [algHom_laurent_smul, HahnSeries.coeff_smul, RingHom.id_apply]

theorem slotCoeff_apply (n : ℕ) (j : Fin n) (r : ℤ) (f : MvRat (n + 1)) :
    slotCoeff n j r f = (laurentSlot n j f).coeff r := rfl

/-! ## The derivatives -/

/-- The derivative with respect to `z₀` is the derivative with respect to `w = z₀ - z_{j+1}`. -/
theorem laurentSlot_pderivRat_zero (n : ℕ) (j : Fin n) (f : MvRat (n + 1)) :
    laurentSlot n j (pderivRat 0 f) = LaurentSeries.derivative ℂ (laurentSlot n j f) := by
  refine MvRat.map_derivation_eq (laurentSlot n j).toRingHom (pderivRat 0)
    (LaurentSeries.derivative ℂ).toAddMonoidHom laurent_deriv_mul (fun c => ?_) (fun i => ?_) f
  · change LaurentSeries.derivative ℂ (laurentSlot n j (algebraMap ℂ _ c)) = 0
    rw [AlgHom.commutes, laurent_algebraMap_complex_eq_C, laurent_deriv_C]
  · change laurentSlot n j (pderivRat 0 (zVar (n + 1) i)) =
      LaurentSeries.derivative ℂ (laurentSlot n j (zVar (n + 1) i))
    rw [pderivRat_zVar]
    cases i using Fin.cases with
    | zero =>
      rw [ite_eq_left rfl, map_one, laurentSlot_zVar_zero, map_add, laurent_deriv_C, zero_add,
        laurent_deriv_single, sub_self, Int.cast_one, one_smul]
      rfl
    | succ k =>
      rw [ite_eq_right (Fin.succ_ne_zero k), map_zero, laurentSlot_zVar_succ, laurent_deriv_C]

/-- The derivative with respect to `z_{k+1}` acts on the coefficients.  For `k = j` the derivative
with respect to `w = z₀ - z_{j+1}` is subtracted. -/
theorem laurentSlot_pderivRat_succ (n : ℕ) (j k : Fin n) (f : MvRat (n + 1)) :
    laurentSlot n j (pderivRat k.succ f) = coeffDerivation (pderivRat k) (laurentSlot n j f) -
      if k = j then LaurentSeries.derivative ℂ (laurentSlot n j f) else 0 := by
  let δ : LaurentSeries (MvRat n) →+ LaurentSeries (MvRat n) :=
    coeffDerivation (pderivRat k) - if k = j then (LaurentSeries.derivative ℂ).toAddMonoidHom else 0
  have hδ (x) : δ x = coeffDerivation (pderivRat k) x -
      if k = j then LaurentSeries.derivative ℂ x else 0 := by
    rw [AddMonoidHom.sub_apply]
    split_ifs <;> rfl
  have hC (g : MvRat n) : δ (HahnSeries.C g) = HahnSeries.C (pderivRat k g) := by
    rw [hδ, laurent_deriv_C, ite_self, sub_zero]
    exact coeffDerivation_single _ 0 g
  have hw : δ (HahnSeries.single 1 1) = -if k = j then 1 else 0 := by
    rw [hδ, coeffDerivation_single, Derivation.map_one_eq_zero, HahnSeries.single_eq_zero, zero_sub,
      laurent_deriv_single, sub_self, Int.cast_one, one_smul]
    rfl
  rw [← hδ]
  refine MvRat.map_derivation_eq (laurentSlot n j).toRingHom (pderivRat k.succ) δ (fun x y => ?_)
    (fun c => ?_) (fun i => ?_) f
  · rw [hδ, hδ, hδ, coeffDerivation_mul, laurent_deriv_mul]
    split_ifs <;> ring
  · change δ (laurentSlot n j (algebraMap ℂ _ c)) = 0
    rw [AlgHom.commutes, laurent_algebraMap_complex_eq_C, hC, Derivation.map_algebraMap, map_zero]
  · change laurentSlot n j (pderivRat k.succ (zVar (n + 1) i)) =
      δ (laurentSlot n j (zVar (n + 1) i))
    cases i using Fin.cases with
    | zero =>
      rw [pderivRat_zVar, ite_eq_right (Fin.succ_ne_zero k).symm, map_zero, laurentSlot_zVar_zero,
        map_add, hC, hw, pderivRat_zVar, apply_ite HahnSeries.C, map_one, map_zero,
        if_congr eq_comm rfl rfl, add_neg_cancel]
    | succ i =>
      rw [laurentSlot_zVar_succ, hC, pderivRat_zVar, pderivRat_zVar, apply_ite (laurentSlot n j),
        apply_ite HahnSeries.C, map_one, map_one, map_zero, map_zero]
      exact if_congr (Fin.succ_injective n).eq_iff rfl rfl

/-- The infinitesimal translation of all points acts on the coefficients. -/
theorem laurentSlot_sum_pderivRat_coeff (n : ℕ) (j : Fin n) (f : MvRat (n + 1)) (r : ℤ) :
    (laurentSlot n j (∑ i, pderivRat i f)).coeff r =
      ∑ i, pderivRat i ((laurentSlot n j f).coeff r) := by
  rw [Fin.sum_univ_succ, map_add, map_sum, laurentSlot_pderivRat_zero]
  simp only [laurentSlot_pderivRat_succ, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, add_sub_cancel, HahnSeries.coeff_sum, coeffDerivation_coeff]

/-- The infinitesimal dilation of all points acts on the coefficients, and it multiplies `w ^ r`
by `r`. -/
theorem laurentSlot_euler_coeff (n : ℕ) (j : Fin n) (f : MvRat (n + 1)) (r : ℤ) :
    (laurentSlot n j (∑ i, zVar (n + 1) i * pderivRat i f)).coeff r =
      ∑ i, zVar n i * pderivRat i ((laurentSlot n j f).coeff r) +
        (r : ℂ) • (laurentSlot n j f).coeff r := by
  have h : laurentSlot n j (∑ i, zVar (n + 1) i * pderivRat i f) =
      ∑ i, HahnSeries.C (zVar n i) * coeffDerivation (pderivRat i) (laurentSlot n j f) +
        HahnSeries.single 1 1 * LaurentSeries.derivative ℂ (laurentSlot n j f) := by
    rw [Fin.sum_univ_succ, map_add, map_sum, map_mul, laurentSlot_pderivRat_zero,
      laurentSlot_zVar_zero]
    simp only [map_mul, laurentSlot_zVar_succ, laurentSlot_pderivRat_succ, mul_sub, mul_ite,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [h, HahnSeries.coeff_add, HahnSeries.coeff_sum, laurent_coeff_single_one_mul,
    laurent_deriv_coeff, sub_add_cancel]
  push_cast
  rw [sub_add_cancel]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => laurent_coeff_C_mul _ _ _)

/-! ## The poles at the other points -/

private theorem laurentSlot_zPole_other_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    (∀ r < 0, (laurentSlot n j (zPole (n + 1) 0 k.succ 0)).coeff r = 0) ∧
      ∀ r : ℕ, (laurentSlot n j (zPole (n + 1) 0 k.succ 0)).coeff r =
        (-1 : ℂ) ^ r • zPole n j k r := by
  have hd := zDiff_ne_zero hjk
  have hcoeff (r : ℤ) : (laurentSlot n j (zDiff (n + 1) 0 k.succ)).coeff r =
      (if r = 0 then zDiff n j k else 0) + if r = 1 then 1 else 0 := by
    rw [laurentSlot_zDiff_other, HahnSeries.coeff_add, laurent_coeff_C, laurent_coeff_single]
  have hzero : (laurentSlot n j (zDiff (n + 1) 0 k.succ)).coeff 0 = zDiff n j k := by
    simp [hcoeff]
  obtain ⟨hneg, h0⟩ := laurent_coeff_inv (x := laurentSlot n j (zDiff (n + 1) 0 k.succ))
    (fun r hr => by rw [hcoeff, ite_eq_right hr.ne, ite_eq_right (by omega), add_zero])
    (hzero ▸ hd)
  rw [zPole, zero_add, pow_one, map_inv₀]
  refine ⟨hneg, fun r => ?_⟩
  induction r with
  | zero => rw [Nat.cast_zero, h0, hzero]; simp [zPole]
  | succ r ih =>
    -- The coefficient of `w ^ (r + 1)` in `((z_j - z_k) + w) · ((z_j - z_k) + w)⁻¹ = 1`.
    have h := congrArg (fun x : LaurentSeries (MvRat n) => x.coeff ((r : ℤ) + 1))
      (mul_inv_cancel₀ (a := laurentSlot n j (zDiff (n + 1) 0 k.succ))
        fun h => hd (by rw [← hzero, h, HahnSeries.coeff_zero]))
    nth_rw 1 [laurentSlot_zDiff_other] at h
    rw [add_mul, HahnSeries.coeff_add, laurent_coeff_C_mul, laurent_coeff_single_one_mul,
      laurent_coeff_one, ite_eq_right (by omega), add_sub_cancel_right, ih] at h
    rw [Nat.cast_succ]
    refine mul_left_cancel₀ hd ((eq_neg_of_add_eq_zero_left h).trans ?_)
    rw [mul_smul_comm, zPole, zPole, pow_succ' _ (r + 1), mul_inv_cancel_left₀ hd,
      pow_succ (-1 : ℂ), mul_neg_one, neg_smul]

private theorem zPole_succ_eq_smul_pderivRat {n : ℕ} (k : Fin n) (m : ℕ) :
    zPole (n + 1) 0 k.succ (m + 1) =
      (-((m + 1 : ℕ) : ℂ)⁻¹) • pderivRat 0 (zPole (n + 1) 0 k.succ m) := by
  rw [pderivRat_zPole_left (Fin.succ_ne_zero k).symm, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.succ_ne_zero), one_smul]

/-- A pole at another point has no negative powers of `z₀ - z_{j+1}`. -/
theorem laurentSlot_zPole_other_neg {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (m : ℕ) {r : ℤ}
    (hr : r < 0) : (laurentSlot n j (zPole (n + 1) 0 k.succ m)).coeff r = 0 := by
  induction m generalizing r with
  | zero => exact (laurentSlot_zPole_other_zero hjk).1 r hr
  | succ m ih =>
    rw [zPole_succ_eq_smul_pderivRat, algHom_laurent_smul, HahnSeries.coeff_smul,
      laurentSlot_pderivRat_zero, laurent_deriv_coeff]
    rcases (Int.add_one_le_iff.mpr hr).lt_or_eq with h | h
    · rw [ih h, smul_zero, smul_zero]
    · rw [show (r : ℂ) + 1 = 0 by exact_mod_cast h, zero_smul, smul_zero]

/-- **The expansion of a pole at another point**, a binomial series. -/
theorem laurentSlot_zPole_other_coeff {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (m r : ℕ) :
    (laurentSlot n j (zPole (n + 1) 0 k.succ m)).coeff r =
      ((-1) ^ r * ((m + r).choose r : ℂ)) • zPole n j k (m + r) := by
  induction m generalizing r with
  | zero => simpa using (laurentSlot_zPole_other_zero hjk).2 r
  | succ m ih =>
    have hbinom : ((m + 1 + r).choose (r + 1) : ℂ) * (r + 1) =
        ((m + 1 + r).choose r : ℂ) * (m + 1) := by
      have h := Nat.choose_succ_right_eq (m + 1 + r) r
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    rw [zPole_succ_eq_smul_pderivRat, algHom_laurent_smul, HahnSeries.coeff_smul,
      laurentSlot_pderivRat_zero, laurent_deriv_coeff, show (r : ℤ) + 1 = (r + 1 : ℕ) from rfl, ih,
      smul_smul, smul_smul, show m + (r + 1) = m + 1 + r by ring]
    congr 1
    push_cast
    field_simp
    linear_combination (-1 : ℂ) ^ r * hbinom

/-! ## Permutations of the other points -/

/-- The expansion at `z₀ = z_{j+1}` is compatible with permutations of the variables other than
`z₀`. -/
theorem laurentSlot_permAct_tail {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n)
    (f : MvRat (n + 1)) (r : ℤ) :
    (laurentSlot n (τ j) (permAct (Equiv.Perm.decomposeFin.symm (0, τ)) f)).coeff r =
      permAct τ ((laurentSlot n j f).coeff r) := by
  have hcomp : (laurentSlot n (τ j)).comp (permAct (Equiv.Perm.decomposeFin.symm (0, τ))) =
      (mapLaurent (permAct τ)).comp (laurentSlot n j) :=
    MvRat.algHom_ext fun i => by cases i using Fin.cases <;> simp [-HahnSeries.C_apply]
  exact congrArg (fun x : LaurentSeries (MvRat n) => x.coeff r) (DFunLike.congr_fun hcomp f)

/-! ## Taylor's formula -/

/-- The function `f(z₁ + w, z₂, …)` as a power series in `w`. -/
private noncomputable def taylor (n : ℕ) : MvRat (n + 1) →ₐ[ℂ] LaurentSeries (MvRat (n + 1)) :=
  (laurentSlot (n + 1) 0).comp (renameRat (Fin.succAboveEmb (1 : Fin (n + 2))))

private theorem taylor_zVar_zero (n : ℕ) : taylor n (zVar (n + 1) 0) =
    HahnSeries.C (zVar (n + 1) 0) + HahnSeries.single 1 1 := by
  rw [taylor, AlgHom.comp_apply, renameRat_zVar,
    show Fin.succAboveEmb (1 : Fin (n + 2)) 0 = 0 from rfl, laurentSlot_zVar_zero]

private theorem taylor_zVar_succ (n : ℕ) (k : Fin n) : taylor n (zVar (n + 1) k.succ) =
    HahnSeries.C (zVar (n + 1) k.succ) := by
  rw [taylor, AlgHom.comp_apply, renameRat_zVar,
    show Fin.succAboveEmb (1 : Fin (n + 2)) k.succ = k.succ.succ from rfl, laurentSlot_zVar_succ]

/-- The series `f(z₁ + w, z₂, …)` has no negative powers of `w`, and its constant term is `f`. -/
private theorem taylor_coeff {n : ℕ} (f : MvRat (n + 1)) :
    (∀ r < 0, (taylor n f).coeff r = 0) ∧ (taylor n f).coeff 0 = f := by
  let A : Subalgebra ℂ (MvRat (n + 1)) :=
    { carrier := {f | (∀ r < 0, (taylor n f).coeff r = 0) ∧ (taylor n f).coeff 0 = f}
      algebraMap_mem' := fun c => by
        refine ⟨fun r hr => ?_, ?_⟩ <;>
          rw [AlgHom.commutes, laurent_algebraMap_complex_eq_C, laurent_coeff_C]
        · exact ite_eq_right hr.ne
        · exact ite_eq_left rfl
      add_mem' := fun {f g} hf hg => by
        refine ⟨fun r hr => ?_, ?_⟩ <;> rw [map_add, HahnSeries.coeff_add]
        · rw [hf.1 r hr, hg.1 r hr, add_zero]
        · rw [hf.2, hg.2]
      mul_mem' := fun {f g} hf hg => by
        refine ⟨fun r hr => ?_, ?_⟩ <;> rw [map_mul]
        · exact laurent_mul_bddBelow hf.1 hg.1 r (by omega)
        · rw [laurent_coeff_mul_zero hf.1 hg.1, hf.2, hg.2] }
  refine MvRat.mem_of_inv_mem (A := A) (fun i => ?_) (fun f hf => ?_) f
  · cases i using Fin.cases with
    | zero =>
      refine ⟨fun r hr => ?_, ?_⟩ <;>
        rw [taylor_zVar_zero, HahnSeries.coeff_add, laurent_coeff_C, HahnSeries.coeff_single]
      · rw [ite_eq_right hr.ne, ite_eq_right (by omega), add_zero]
      · simp
    | succ k =>
      refine ⟨fun r hr => ?_, ?_⟩ <;> rw [taylor_zVar_succ, laurent_coeff_C]
      · exact ite_eq_right hr.ne
      · exact ite_eq_left rfl
  · rcases eq_or_ne f 0 with rfl | h0
    · rwa [inv_zero]
    obtain ⟨hneg, hzero⟩ := laurent_coeff_inv hf.1 (hf.2.symm ▸ h0)
    rw [← map_inv₀] at hneg hzero
    exact ⟨hneg, hzero.trans (congrArg _ hf.2)⟩

/-- **Taylor's formula**, negative powers: `f(z₁ + w, z₂, …)` has no negative powers of `w`. -/
theorem laurentSlot_renameRat_one_coeff_neg {n : ℕ} (f : MvRat (n + 1)) {r : ℤ} (hr : r < 0) :
    (laurentSlot (n + 1) 0 (renameRat (Fin.succAboveEmb 1) f)).coeff r = 0 :=
  (taylor_coeff f).1 r hr

/-- **Taylor's formula**, constant term: the constant term of `f(z₁ + w, z₂, …)` is `f`. -/
theorem laurentSlot_renameRat_one_coeff_zero {n : ℕ} (f : MvRat (n + 1)) :
    (laurentSlot (n + 1) 0 (renameRat (Fin.succAboveEmb 1) f)).coeff 0 = f :=
  (taylor_coeff f).2

/-- **Taylor's formula**, linear term: the coefficient of `w` in `f(z₁ + w, z₂, …)` is the partial
derivative of `f` with respect to its first variable. -/
theorem laurentSlot_renameRat_one_coeff_one {n : ℕ} (f : MvRat (n + 1)) :
    (laurentSlot (n + 1) 0 (renameRat (Fin.succAboveEmb 1) f)).coeff 1 = pderivRat 0 f := by
  have h := laurentSlot_renameRat_one_coeff_zero (pderivRat 0 f)
  rw [← pderivRat_renameRat_apply, show Fin.succAboveEmb (1 : Fin (n + 2)) 0 = 0 from rfl,
    laurentSlot_pderivRat_zero, laurent_deriv_coeff] at h
  simpa using h

end VOA.SphereCorrelators
