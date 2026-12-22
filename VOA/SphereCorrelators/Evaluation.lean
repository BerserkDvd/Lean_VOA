/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import VOA.SphereCorrelators.ConfigurationRing

/-!
# Values of rational functions

The elements of `ConfRing n` are functions on the configuration space of `n` distinct points of `ℂ`.
In particular a correlation function of `n` insertions has a value at every configuration.

## Main declarations

* `MvRat.eval z` — the value at the point `z ∈ ℂⁿ`, computed from the reduced fraction.
* `MvRat.eval_eq_div` — any fraction whose denominator does not vanish at `z` gives the same value.
* `ConfRing.eval z` — evaluation at a point with distinct coordinates, as a homomorphism of
  algebras.
-/

namespace VOA.SphereCorrelators

variable {n : ℕ}

/-- The value of a rational function at the point `z`: the quotient of the values of its reduced
numerator and denominator.  As for `RatFunc.eval`, it is `0` if the denominator vanishes at `z`. -/
noncomputable def MvRat.eval (z : Fin n → ℂ) (F : MvRat n) : ℂ :=
  MvPolynomial.eval z (IsFractionRing.num (MvPolynomial (Fin n) ℂ) F) /
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) F).1

/-- Any fraction whose denominator does not vanish at the point can be used to compute the value. -/
theorem MvRat.eval_eq_div {z : Fin n → ℂ} {F : MvRat n} {p q : MvPolynomial (Fin n) ℂ}
    (h : F * polyToRat n q = polyToRat n p) (hq : MvPolynomial.eval z q ≠ 0) :
    MvRat.eval z F = MvPolynomial.eval z p / MvPolynomial.eval z q := by
  let a := IsFractionRing.num (MvPolynomial (Fin n) ℂ) F
  let b := (IsFractionRing.den (MvPolynomial (Fin n) ℂ) F).1
  have hab : F * polyToRat n b = polyToRat n a := IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  have key : a * q = p * b := polyToRat_injective n <| by
    rw [map_mul, map_mul, ← h, ← hab]
    ring
  have hb : MvPolynomial.eval z b ≠ 0 := by
    obtain ⟨d, hd⟩ := (IsFractionRing.num_den_reduced (MvPolynomial (Fin n) ℂ)
      F).symm.dvd_of_dvd_mul_left ⟨p, key.trans (mul_comm _ _)⟩
    exact fun h0 => hq (by rw [hd, map_mul]; exact mul_eq_zero_of_left h0 _)
  refine (div_eq_div_iff hb hq).mpr ?_
  have := congrArg (MvPolynomial.eval z) key
  rwa [map_mul, map_mul] at this

/-- At a point with distinct coordinates, an element of `ConfRing n` is a fraction whose
denominator does not vanish. -/
theorem exists_fraction_of_mem_confRing {z : Fin n → ℂ} (hz : Function.Injective z) {F : MvRat n}
    (hF : F ∈ ConfRing n) : ∃ p q : MvPolynomial (Fin n) ℂ,
      F * polyToRat n q = polyToRat n p ∧ MvPolynomial.eval z q ≠ 0 := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact ⟨.X i, 1, by rw [map_one, mul_one, zVar], by simp⟩
    · refine ⟨1, .X i - .X j, ?_, by simpa [sub_eq_zero] using fun h => hij (hz h)⟩
      rw [map_sub, map_one]
      exact inv_mul_cancel₀ (zDiff_ne_zero hij)
  | algebraMap c => exact ⟨.C c, 1, by simp [polyToRat], by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨p, q, h, hq⟩ := hF
    obtain ⟨p', q', h', hq'⟩ := hG
    refine ⟨p * q' + p' * q, q * q', ?_, by rw [map_mul]; exact mul_ne_zero hq hq'⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring
  | mul F G _ _ hF hG =>
    obtain ⟨p, q, h, hq⟩ := hF
    obtain ⟨p', q', h', hq'⟩ := hG
    refine ⟨p * p', q * q', ?_, by rw [map_mul]; exact mul_ne_zero hq hq'⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring

theorem MvRat.eval_mul {z : Fin n → ℂ} (hz : Function.Injective z) {F G : MvRat n}
    (hF : F ∈ ConfRing n) (hG : G ∈ ConfRing n) :
    MvRat.eval z (F * G) = MvRat.eval z F * MvRat.eval z G := by
  obtain ⟨p, q, h, hq⟩ := exists_fraction_of_mem_confRing hz hF
  obtain ⟨p', q', h', hq'⟩ := exists_fraction_of_mem_confRing hz hG
  rw [MvRat.eval_eq_div h hq, MvRat.eval_eq_div h' hq',
    MvRat.eval_eq_div (p := p * p') (q := q * q') (by rw [map_mul, map_mul, ← h, ← h']; ring)
      (by rw [map_mul]; exact mul_ne_zero hq hq'), map_mul, map_mul, mul_div_mul_comm]

theorem MvRat.eval_add {z : Fin n → ℂ} (hz : Function.Injective z) {F G : MvRat n}
    (hF : F ∈ ConfRing n) (hG : G ∈ ConfRing n) :
    MvRat.eval z (F + G) = MvRat.eval z F + MvRat.eval z G := by
  obtain ⟨p, q, h, hq⟩ := exists_fraction_of_mem_confRing hz hF
  obtain ⟨p', q', h', hq'⟩ := exists_fraction_of_mem_confRing hz hG
  rw [MvRat.eval_eq_div h hq, MvRat.eval_eq_div h' hq',
    MvRat.eval_eq_div (p := p * q' + q * p') (q := q * q') (by
      rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)
      (by rw [map_mul]; exact mul_ne_zero hq hq'), map_mul, map_add, map_mul, map_mul,
    div_add_div _ _ hq hq']

@[simp] theorem MvRat.eval_algebraMap (z : Fin n → ℂ) (c : ℂ) :
    MvRat.eval z (algebraMap ℂ (MvRat n) c) = c := by
  simpa using MvRat.eval_eq_div (z := z) (F := algebraMap ℂ (MvRat n) c) (p := .C c) (q := 1)
    (by simp [polyToRat]) (by simp)

/-- **The elements of `ConfRing n` are functions on the space of `n` distinct points of `ℂ`**:
evaluation at such a configuration is a homomorphism of algebras. -/
noncomputable def ConfRing.eval (z : Fin n → ℂ) (hz : Function.Injective z) :
    ConfRing n →ₐ[ℂ] ℂ where
  toFun F := MvRat.eval z F
  map_one' := by simpa using MvRat.eval_algebraMap z 1
  map_zero' := by simpa using MvRat.eval_algebraMap z 0
  map_mul' F G := MvRat.eval_mul hz F.2 G.2
  map_add' F G := MvRat.eval_add hz F.2 G.2
  commutes' := MvRat.eval_algebraMap z

@[simp] theorem ConfRing.eval_apply {z : Fin n → ℂ} (hz : Function.Injective z) (F : ConfRing n) :
    ConfRing.eval z hz F = MvRat.eval z F := rfl

theorem MvRat.eval_smul {z : Fin n → ℂ} (hz : Function.Injective z) (c : ℂ) {F : MvRat n}
    (hF : F ∈ ConfRing n) : MvRat.eval z (c • F) = c * MvRat.eval z F := by
  rw [Algebra.smul_def, MvRat.eval_mul hz (Subalgebra.algebraMap_mem _ c) hF, MvRat.eval_algebraMap]

theorem MvRat.eval_sum {ι : Type*} (s : Finset ι) {z : Fin n → ℂ} (hz : Function.Injective z)
    {F : ι → MvRat n} (hF : ∀ i, F i ∈ ConfRing n) :
    MvRat.eval z (∑ i ∈ s, F i) = ∑ i ∈ s, MvRat.eval z (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvRat.eval_algebraMap z 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, MvRat.eval_add hz (hF i)
      (Subalgebra.sum_mem _ fun j _ => hF j), ih]

theorem MvRat.eval_zVar_pow (z : Fin n → ℂ) (i : Fin n) (a : ℕ) :
    MvRat.eval z (zVar n i ^ a) = z i ^ a := by
  simpa using MvRat.eval_eq_div (z := z) (F := zVar n i ^ a) (p := .X i ^ a) (q := 1)
    (by rw [map_one, mul_one, map_pow, zVar]) (by simp)

@[simp] theorem MvRat.eval_zVar (z : Fin n → ℂ) (i : Fin n) : MvRat.eval z (zVar n i) = z i := by
  simpa using MvRat.eval_zVar_pow z i 1

theorem MvRat.eval_zPole {z : Fin n → ℂ} {i j : Fin n} (h : z i ≠ z j) (m : ℕ) :
    MvRat.eval z (zPole n i j m) = (z i - z j)⁻¹ ^ (m + 1) := by
  have hij : i ≠ j := fun h' => h (h' ▸ rfl)
  have := MvRat.eval_eq_div (z := z) (F := zPole n i j m) (p := 1) (q := (.X i - .X j) ^ (m + 1))
    (by
      rw [map_pow, map_sub, map_one, zPole, ← mul_pow]
      exact (congrArg (· ^ (m + 1)) (inv_mul_cancel₀ (zDiff_ne_zero hij))).trans (one_pow _))
    (by simpa [sub_eq_zero] using h)
  simpa using this

/-- The value of a function that does not depend on `z₀`. -/
theorem MvRat.eval_shift0 {z : Fin (n + 1) → ℂ} (hz : Function.Injective (Fin.tail z)) {F : MvRat n}
    (hF : F ∈ ConfRing n) : MvRat.eval z (shift0 n F) = MvRat.eval (Fin.tail z) F := by
  obtain ⟨p, q, h, hq⟩ := exists_fraction_of_mem_confRing hz hF
  have hr (r : MvPolynomial (Fin n) ℂ) : MvPolynomial.eval z (MvPolynomial.rename Fin.succ r) =
      MvPolynomial.eval (Fin.tail z) r := MvPolynomial.eval_rename _ _ _
  rw [MvRat.eval_eq_div h hq, MvRat.eval_eq_div (p := MvPolynomial.rename Fin.succ p)
    (q := MvPolynomial.rename Fin.succ q) ?_ (by rwa [hr]), hr, hr]
  have := congrArg (shift0 n) h
  rwa [map_mul, shift0, renameRat_poly, renameRat_poly] at this

end VOA.SphereCorrelators
