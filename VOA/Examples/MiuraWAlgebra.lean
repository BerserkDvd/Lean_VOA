/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.MiuraGenerators
import VOA.Core.HeisenbergDenominator

/-!
# The stress tensor of the Miura algebra, and the algebra `W_L`

`Examples.MiuraGenerators` defines the Miura generators `W^(1), …, W^(L)` of `L` free bosons at
level `α + 1` and the vertex operator subalgebra `Miura.subalgebra` they generate, inside the
bosons with the background charge `Miura.lam`.  This file justifies that background charge and
splits off the Heisenberg current.

## The stress tensor

The conformal vector of the ambient bosons is a combination of `W^(1)` and `W^(2)`
(`conformalVector_eq`):

  `T = (W^(1)W^(1)) / (2(α+1)) + α(L−1) ∂W^(1) / (2(α+1)) − W^(2) / (α+1)`.

So the conformal vector, which every `VOASubalgebra` contains by definition, is already produced
by the generators: `Miura.subalgebra` is the smallest subspace that contains the vacuum and the
`W^(r)` and is closed under all products and under taking homogeneous components
(`subalgebra_le_restriction`).  Its central charge is (`ambient_centralCharge_eq`)

  `c = L (1 + α − (L² − 1) α²) / (α + 1)`.

## The Heisenberg current and `W_L`

`W^(1) = ∑ᵢ J^[i]` is a Heisenberg current of level `L(α+1)` (`gen_one_products`).  It is primary
for `T` (`gen_one_primary`) because the background charges sum to zero.  For `L ≥ 1` the
commutant of `W^(1)` in the Miura algebra is therefore a vertex operator algebra
(`Miura.wAlgebra`), with stress tensor `T − (W^(1)W^(1)) / (2L(α+1))` and central charge
(`wAlgebra_centralCharge`)

  `c − 1 = (L − 1) (1 − L(L+1) α² / (α+1))`.

This commutant is taken here as the *definition* of `W_L` in the free-field realization.

## What is not proved here

* That the `W^(r)` close under operator products, or that they strongly generate.
* That the Miura algebra is the tensor product of `W_L` and the Heisenberg algebra of `W^(1)`.
* Any comparison of `W_L` with Drinfeld–Sokolov reduction or with a coset of affine algebras.
  The comparison with the Drinfeld–Sokolov reduction of `𝔰𝔩_L` is `Examples.DSSlnWAlgebra`.

## References
* V. Fateev, S. Lukyanov, *The models of two-dimensional conformal quantum field theory with
  `Z_n` symmetry*, Int. J. Mod. Phys. A 3 (1988).
-/

namespace VOA

namespace Miura

open scoped BigOperators
open MvPolynomial
open HeisenbergN ModeCommutant

/-! ## §1  Sums over the background charge -/

private theorem sum_range_sub (c : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (c - (i : ℂ)) = n * c - n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_sub_sq (c : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (c - (i : ℂ)) ^ 2
      = n * c ^ 2 - c * (n * (n - 1)) + (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The background charges of the Miura stress tensor sum to zero. -/
theorem sum_lam (α : ℂ) (L : ℕ) : ∑ a : Fin L, lam α L a = 0 := by
  have h := Fin.sum_univ_eq_sum_range
    (fun i => α / (α + 1) * (((L : ℂ) - 1) / 2 - (i : ℂ))) L
  rw [show (∑ a : Fin L, lam α L a)
      = ∑ i ∈ Finset.range L, α / (α + 1) * (((L : ℂ) - 1) / 2 - (i : ℂ)) from h,
    ← Finset.mul_sum, sum_range_sub]
  ring

/-- The sum of the squares of the background charges:
`∑ᵢ λᵢ² = (α/(α+1))² · L(L²−1)/12`. -/
theorem sum_lam_sq (α : ℂ) (L : ℕ) :
    ∑ a : Fin L, lam α L a ^ 2 = (α / (α + 1)) ^ 2 * ((L : ℂ) * ((L : ℂ) ^ 2 - 1) / 12) := by
  have h := Fin.sum_univ_eq_sum_range
    (fun i => (α / (α + 1) * (((L : ℂ) - 1) / 2 - (i : ℂ))) ^ 2) L
  rw [show (∑ a : Fin L, lam α L a ^ 2)
      = ∑ i ∈ Finset.range L, (α / (α + 1) * (((L : ℂ) - 1) / 2 - (i : ℂ))) ^ 2 from h]
  simp only [mul_pow]
  rw [← Finset.mul_sum, sum_range_sub_sq]
  ring

/-- **The central charge of `W_L × Heisenberg`**: `c = L (1 + α − (L² − 1) α²) / (α + 1)`. -/
theorem ambient_centralCharge_eq (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) :
    (ambient α hα L).centralCharge
      = (L : ℂ) * (1 + α - ((L : ℂ) ^ 2 - 1) * α ^ 2) / (α + 1) := by
  rw [ambient_centralCharge, sum_lam_sq]
  field_simp
  ring

/-- The central charge of the Miura algebra. -/
theorem algebra_centralCharge_eq (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) :
    (algebra α hα L).centralCharge
      = (L : ℂ) * (1 + α - ((L : ℂ) ^ 2 - 1) * α ^ 2) / (α + 1) := by
  rw [algebra_centralCharge, ambient_centralCharge_eq]

/-! ## §2  `W^(1)` is a primary Heisenberg current -/

/-- `W^(1)` is the current with all coefficients equal to one. -/
theorem gen_one_eq_currentStateN (α : ℂ) (L : ℕ) :
    gen α L 1 = currentStateN L (fun _ => 1) := by
  rw [gen_one, currentStateN]
  exact Finset.sum_congr rfl fun a _ => (one_smul ℂ _).symm

/-- `W^(r)` has conformal weight `r` in the ambient vertex operator algebra. -/
theorem gen_mem_grading (α : ℂ) (hα : α + 1 ≠ 0) (L r : ℕ) :
    gen α L r ∈ (ambient α hα L).grading r :=
  mem_gradingZN_of_gradingWN (gen_mem_gradingWN α L r)

/-- **`W^(1)` is a Heisenberg current of level `L(α + 1)`**: its only singular self-product
is `W^(1)₍₁₎W^(1) = L(α+1)·𝟙`. -/
theorem gen_one_products (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    (ambient α hα L).smul (gen α L 1) i (gen α L 1)
      = if i = 1 then ((L : ℂ) * (α + 1)) • (ambient α hα L).vacuum else 0 := by
  have h := currentStateN_products L (α + 1) hα (lam α L) (fun _ => 1) (fun _ => 1) i hi
  have hs : (∑ _a : Fin L, (1 : ℂ) * 1) = (L : ℂ) := by simp
  rw [← gen_one_eq_currentStateN α L, hs, mul_comm (α + 1) (L : ℂ)] at h
  exact h

/-- **`W^(1)` is primary** for the Miura stress tensor: `L₁W^(1) = 0`, because the background
charges sum to zero. -/
theorem gen_one_primary (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) :
    (ambient α hα L).smul (ambient α hα L).conformalVector 2 (gen α L 1) = 0 := by
  have h := backgroundChargeVOA_L_one_currentStateN L (α + 1) hα (lam α L) (fun _ => 1)
  have hs : (∑ a : Fin L, lam α L a * 1) = 0 := by
    simp only [mul_one]
    exact sum_lam α L
  rw [← gen_one_eq_currentStateN α L, hs, mul_zero, mul_zero, zero_smul] at h
  exact h

/-! ## §3  The stress tensor in terms of `W^(1)` and `W^(2)` -/

/-- The square of a sum: the diagonal terms, and twice the terms with `a < b`. -/
private theorem sum_mul_sum_eq {R : Type*} [CommRing R] : ∀ (L : ℕ) (f : Fin L → R),
    (∑ a : Fin L, f a) * (∑ a : Fin L, f a)
      = ∑ a : Fin L, f a ^ 2
        + ((∑ a : Fin L, ∑ b : Fin L, if a < b then f a * f b else 0)
          + ∑ a : Fin L, ∑ b : Fin L, if a < b then f a * f b else 0)
  | 0, f => by simp
  | L + 1, f => by
    have ih := sum_mul_sum_eq L (fun a => f a.castSucc)
    beta_reduce at ih
    have hfalse : ∀ i : Fin L, ¬ (Fin.last L < i.castSucc) :=
      fun i => lt_asymm (Fin.castSucc_lt_last i)
    simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hfalse,
      lt_irrefl, ite_true, ite_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    linear_combination ih

/-- **The Miura stress tensor**: the conformal vector of
the bosons with background charge `lam α L` is

  `T = (W^(1)W^(1)) / (2(α+1)) + α(L−1) ∂W^(1) / (2(α+1)) − W^(2) / (α+1)`. -/
theorem conformalVector_eq (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) :
    (ambient α hα L).conformalVector
      = (1 / (2 * (α + 1))) • (ambient α hα L).smul (gen α L 1) (-1) (gen α L 1)
        + (α * ((L : ℂ) - 1) / (2 * (α + 1)))
            • (ambient α hα L).toPreVertexAlgebra.T (gen α L 1)
        - (1 / (α + 1)) • gen α L 2 := by
  have h11 : (ambient α hα L).smul (gen α L 1) (-1) (gen α L 1)
      = (∑ a : Fin L, (X (0, a) : FockN L)) * ∑ a : Fin L, (X (0, a) : FockN L) := by
    have h := currentStateN_smul_neg_one L (α + 1) hα (lam α L) (fun _ => 1) (gen α L 1)
    rw [← gen_one_eq_currentStateN α L] at h
    rw [show (ambient α hα L).smul (gen α L 1) (-1) (gen α L 1) = gen α L 1 * gen α L 1 from h,
      gen_one]
  have hT : (ambient α hα L).toPreVertexAlgebra.T (gen α L 1)
      = ∑ a : Fin L, (X (1, a) : FockN L) := by
    have h := T_currentStateN L (α + 1) hα (lam α L) (fun _ => 1)
    rw [← gen_one_eq_currentStateN α L] at h
    simp only [one_smul] at h
    exact h
  have hω : (ambient α hα L).conformalVector
      = (1 / (2 * (α + 1))) • (∑ a : Fin L, (X (0, a) : FockN L) ^ 2)
        - ∑ a : Fin L, lam α L a • (X (1, a) : FockN L) := omegaBgN_eq L (α + 1) (lam α L)
  have hlin : ∑ a : Fin L, lam α L a • (X (1, a) : FockN L)
      = (1 / (α + 1)) • (α • ∑ a : Fin L, ((L : ℂ) - 1 - ((a : ℕ) : ℂ)) • (X (1, a) : FockN L))
        - (α * ((L : ℂ) - 1) / (2 * (α + 1))) • ∑ a : Fin L, (X (1, a) : FockN L) := by
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp only [lam]
    field_simp
    ring
  rw [hω, h11, hT, gen_two, sum_mul_sum_eq, hlin]
  match_scalars <;> field_simp
  ring

/-- **The Miura algebra is generated by the `W^(r)` alone.**  A subspace that contains the
vacuum and every `W^(r)`, and is closed under all products and under taking homogeneous
components, contains the Miura algebra: the conformal vector, which a `VOASubalgebra` contains
by definition, is produced by `W^(1)` and `W^(2)`. -/
theorem subalgebra_le_restriction (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ)
    (A : GradedVARestriction (ambient α hα L)) (hA : ∀ r, gen α L r ∈ A.carrier) :
    (subalgebra α hα L).carrier ≤ A.carrier := by
  refine subalgebra_le α hα L ⟨A.carrier, A.vacuum_mem, ?_, A.smul_mem, A.graded⟩ hA
  rw [conformalVector_eq]
  exact A.carrier.sub_mem
    (A.carrier.add_mem (A.carrier.smul_mem _ (A.smul_mem _ (hA 1) _ _ (hA 1)))
      (A.carrier.smul_mem _ (A.smul_mem _ (hA 1) (-2) _ A.vacuum_mem)))
    (A.carrier.smul_mem _ (hA 2))

/-! ## §4  The generators inside the Miura algebra -/

/-- `W^(r)` as an element of the Miura algebra. -/
noncomputable def genS (α : ℂ) (hα : α + 1 ≠ 0) (L r : ℕ) : (subalgebra α hα L).carrier :=
  ⟨gen α L r, gen_mem_subalgebra α hα L r⟩

@[simp] theorem coe_genS (α : ℂ) (hα : α + 1 ≠ 0) (L r : ℕ) :
    ((genS α hα L r : (subalgebra α hα L).carrier) : FockN L) = gen α L r := rfl

/-- The products of the Miura algebra are those of the ambient free bosons. -/
theorem algebra_coe_smul (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (x : (subalgebra α hα L).carrier)
    (n : ℤ) (y : (subalgebra α hα L).carrier) :
    ((algebra α hα L).smul x n y : FockN L) = (ambient α hα L).smul x n y := rfl

/-- The stress tensor of the Miura algebra in terms of its generators. -/
theorem algebra_conformalVector_eq (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) :
    (algebra α hα L).conformalVector
      = (1 / (2 * (α + 1))) • (algebra α hα L).smul (genS α hα L 1) (-1) (genS α hα L 1)
        + (α * ((L : ℂ) - 1) / (2 * (α + 1)))
            • (algebra α hα L).toPreVertexAlgebra.T (genS α hα L 1)
        - (1 / (α + 1)) • genS α hα L 2 :=
  Subtype.ext (conformalVector_eq α hα L)

/-- `W^(1)` is a Heisenberg current of level `L(α + 1)` in the Miura algebra. -/
theorem genS_one_products (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    (algebra α hα L).smul (genS α hα L 1) i (genS α hα L 1)
      = if i = 1 then ((L : ℂ) * (α + 1)) • (algebra α hα L).vacuum else 0 := by
  apply Subtype.ext
  have h := gen_one_products α hα L i hi
  by_cases h1 : i = 1
  · rw [ite_eq_left h1] at h ⊢
    exact h
  · rw [ite_eq_right h1] at h ⊢
    exact h

/-- `W^(1)` has conformal weight one in the Miura algebra. -/
theorem genS_one_mem_grading (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) :
    genS α hα L 1 ∈ (algebra α hα L).grading 1 := by
  have h := gen_mem_grading α hα L 1
  rw [Nat.cast_one] at h
  exact h

/-- `W^(1)` is primary in the Miura algebra. -/
theorem genS_one_primary (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) :
    (algebra α hα L).smul (algebra α hα L).conformalVector 2 (genS α hα L 1) = 0 :=
  Subtype.ext (gen_one_primary α hα L)

/-! ## §5  The algebra `W_L` -/

/-- **The Heisenberg current `W^(1)` is a coset denominator** in the Miura algebra, for
`L ≥ 1`: its quadratic stress tensor `(W^(1)W^(1)) / (2L(α+1))` has central charge one, and
the rest of the Miura stress tensor commutes with `W^(1)`. -/
theorem denominator (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (hL : L ≠ 0) :
    Denominator (algebra α hα L) {genS α hα L 1}
      (heisenbergTensor (algebra α hα L) (genS α hα L 1) ((L : ℂ) * (α + 1))) 1 :=
  heisenbergDenominator (mul_ne_zero (Nat.cast_ne_zero.mpr hL) hα)
    (genS_one_products α hα L) (genS_one_mem_grading α hα L) (genS_one_primary α hα L)

/-- **The algebra `W_L`** in its free-field realization: the commutant of the Heisenberg current
`W^(1)` in the Miura algebra `W_L × Heisenberg`, for `L ≥ 1` bosons at level `α + 1 ≠ 0`.  Its
stress tensor is the Miura stress tensor minus `(W^(1)W^(1)) / (2L(α+1))`. -/
noncomputable def wAlgebra (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (hL : L ≠ 0) :
    VertexOperatorAlgebra (commutant (algebra α hα L) {genS α hα L 1}) :=
  (denominator α hα L hL).coset

/-- The stress tensor of `W_L`. -/
theorem wAlgebra_conformalVector (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (hL : L ≠ 0) :
    ((wAlgebra α hα L hL).conformalVector : (subalgebra α hα L).carrier)
      = (algebra α hα L).conformalVector
        - heisenbergTensor (algebra α hα L) (genS α hα L 1) ((L : ℂ) * (α + 1)) := rfl

/-- **The central charge of `W_L`**: `c = (L − 1) (1 − L(L+1) α² / (α+1))`. -/
theorem wAlgebra_centralCharge (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (hL : L ≠ 0) :
    (wAlgebra α hα L hL).centralCharge
      = ((L : ℂ) - 1) * (1 - (L : ℂ) * ((L : ℂ) + 1) * α ^ 2 / (α + 1)) := by
  rw [wAlgebra, Denominator.centralCharge, algebra_centralCharge_eq]
  field_simp
  ring

/-- The inclusion of `W_L` in the Miura algebra preserves the vacuum and all products. -/
theorem wAlgebra_isVOAHom (α : ℂ) (hα : α + 1 ≠ 0) (L : ℕ) (hL : L ≠ 0) :
    IsVOAHom (wAlgebra α hα L hL) (algebra α hα L)
      (commutant (algebra α hα L) {genS α hα L 1}).subtype :=
  (denominator α hα L hL).isVOAHom_subtype

end Miura

end VOA
