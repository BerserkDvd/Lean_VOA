/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.Borcherds

/-!
# Virasoro vectors from singular products

A state need not be the ambient conformal vector to generate a Virasoro
action. Jacobi turns its four singular products into all mode commutators.
-/

namespace VOA

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- Virasoro relations on the ambient space for a candidate stress tensor. -/
def IsVirasoroVector (W : VertexOperatorAlgebra 𝒱) (d : 𝒱) (c : ℂ) : Prop :=
  ∀ m n : ℤ,
    ⁅mode (W.Y d) (m + 1), mode (W.Y d) (n + 1)⁆ =
      ((m : ℂ) - n) • mode (W.Y d) (m + n + 1) +
        if m + n = 0 then (((m : ℂ) ^ 3 - m) / 12 * c) • (1 : Module.End ℂ 𝒱) else 0

/-- The Virasoro relations and creation fix the self-product at mode one. -/
theorem IsVirasoroVector.self_product {W : VertexOperatorAlgebra 𝒱} {d : 𝒱} {c : ℂ}
    (h : IsVirasoroVector W d c) : W.smul d 1 d = (2 : ℂ) • d := by
  have e := DFunLike.congr_fun (h 0 (-2)) W.vacuum
  have h₁ := (W.creation d).2 1 zero_le_one
  have h₂ := (W.creation d).1
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    zero_add, show (-2 : ℤ) + 1 = -1 by decide, h₁, h₂, map_zero,
    sub_zero, show (-2 : ℤ) ≠ 0 by decide, ite_false, add_zero] at e
  norm_num only [Int.cast_zero, Int.cast_neg, Int.cast_ofNat, zero_sub, neg_neg] at e
  exact e

/-- Evaluate the commutator from any finite set containing the nonzero
singular products. Indices outside the nonnegative range contribute zero. -/
theorem VertexOperatorAlgebra.commutator_of_support (W : VertexOperatorAlgebra 𝒱)
    (a b x : 𝒱) (m n : ℤ) (s : Finset ℤ)
    (hs : ∀ i : ℤ, 0 ≤ i → i ∉ s → W.smul a i b = 0) :
    W.smul a m (W.smul b n x) - W.smul b n (W.smul a m x) =
      ∑ i ∈ s, cbz m i • W.smul (W.smul a i b) (m + n - i) x := by
  have e := W.jacobi a b x 0 m n
  rw [finsum_eq_single _ (0 : ℤ)
    (fun i hi => by rw [cbz_zero_left, ite_eq_right hi, mul_zero, zero_smul])] at e
  simp only [cbz_zero_left, mul_one, one_smul, negOnePow,
    Even.zero, ite_true, zero_add, add_zero, sub_zero] at e
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  apply hi
  dsimp only
  by_cases hi' : i < 0
  · rw [cbz_apply_neg _ hi', zero_smul]
  · rw [hs i (le_of_not_gt hi') hn, PreVertexAlgebra.smul_zero_left, smul_zero]

/-- The singular part of the Virasoro OPE suffices at every central charge. -/
theorem IsVirasoroVector.of_products {W : VertexOperatorAlgebra 𝒱} {d : 𝒱} {c : ℂ}
    (h₀ : W.smul d 0 d = W.toPreVertexAlgebra.T d)
    (h₁ : W.smul d 1 d = (2 : ℂ) • d)
    (h₂ : W.smul d 2 d = 0)
    (h₃ : W.smul d 3 d = (c / 2) • W.vacuum)
    (hi : ∀ i : ℤ, 4 ≤ i → W.smul d i d = 0) : IsVirasoroVector W d c := by
  intro m n
  apply LinearMap.ext
  intro x
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply]
  change W.smul d (m + 1) (W.smul d (n + 1) x) -
    W.smul d (n + 1) (W.smul d (m + 1) x) = ((m : ℂ) - n) • W.smul d (m + n + 1) x + _
  rw [W.commutator_of_support d d x _ _ {0, 1, 3} (by
    intro i hi' h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    by_cases he : i = 2
    · exact he.symm ▸ h₂
    exact hi i (by omega))]
  have b₁ : cbz (m + 1) 1 = (m : ℂ) + 1 := by simp [cbz, gBinom]
  have b₃ : cbz (m + 1) 3 = ((m : ℂ) ^ 3 - m) / 6 := by
    rw [cbz_apply_nonneg _ (by decide), show (3 : ℤ).toNat = 3 from rfl,
      gBinom, show (3 : ℕ).factorial = 6 from rfl]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h₀, h₁, h₃, cbz_zero, b₁, b₃, one_smul, sub_zero, VertexOperatorAlgebra.smul_T_apply,
    PreVertexAlgebra.smul_smul_left, PreVertexAlgebra.smul_smul_left,
    PreVertexAlgebra.smul_vacuum_left, ← Int.cast_smul_eq_zsmul ℂ,
    show m + 1 + (n + 1) - 1 = m + n + 1 by ring]
  simp only [show m + 1 + (n + 1) - 3 = -1 ↔ m + n = 0 by omega]
  push_cast
  split_ifs <;> simp only [LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply] <;>
    module

end VOA
