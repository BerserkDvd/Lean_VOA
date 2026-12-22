/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Core.SuperBorcherds

/-!
# Skew-symmetry of the products of a super near-VOA

For parity-homogeneous `u`, `v` in a super near-VOA and every `ℓ : ℤ`,

  `u₍ℓ₎ v = ε(u, v) ∑_{j ≥ 0} (-1)^(ℓ + j + 1) / j! · (L₋₁)^j (v₍ℓ + j₎ u)`,

where `ε(u, v)` is the Koszul sign.  This is the super Jacobi identity `superJacobi` with the vacuum
in the third position.  There is no hypothesis on the algebra, unlike in `Core.SuperSkew`, which
reduces skew-symmetry to the locality of a candidate field.  In another notation the same formula is
`superSmul_eq_skew_Lpow` in `Modularity.SuperZhuCommutator`.

## Main declarations

* `SuperNearVOA.superSkew_mode` — **skew-symmetry**, for every mode.
* `SuperNearVOA.superSkew_mode_nat` — the same for a nonnegative mode.
* `SuperNearVOA.superSkew_finite_support` — the sum is finite.
-/

open scoped BigOperators

namespace VOA.SuperNearVOA

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- The sum in the skew-symmetry formula is finite. -/
theorem superSkew_finite_support (V : SuperNearVOA 𝒱) (u v : 𝒱) (ℓ : ℤ) :
    (Function.support fun j : ℕ => (negOnePow (ℓ + j + 1) * (j.factorial : ℂ)⁻¹) •
      (V.L (-1) ^ j) (V.smul v (ℓ + j) u)).Finite := by
  obtain ⟨N, hN⟩ := V.regularity v u
  refine (Set.finite_Iio (N - ℓ).toNat).subset fun j hj => ?_
  rw [Set.mem_Iio]
  by_contra hge
  have h : V.smul v (ℓ + j) u = 0 := hN _ (by omega)
  exact hj (by simp only [h, map_zero, smul_zero])

/-- **Skew-symmetry** of the products of a super near-VOA:
`u₍ℓ₎ v = ε(u, v) ∑_{j ≥ 0} (-1)^(ℓ + j + 1) / j! · (L₋₁)^j (v₍ℓ + j₎ u)`. -/
theorem superSkew_mode (V : SuperNearVOA 𝒱) {p q : ZMod 2} {u v : 𝒱}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (ℓ : ℤ) :
    V.smul u ℓ v = koszul p q • ∑ᶠ j : ℕ, (negOnePow (ℓ + j + 1) * (j.factorial : ℂ)⁻¹) •
      (V.L (-1) ^ j) (V.smul v (ℓ + j) u) := by
  have hJ := V.superJacobi hv hu V.vacuum ℓ (-1) 0
  -- On the left only `v₍₋₁₎ 𝟙` contributes.
  rw [finsum_eq_single _ 0 fun i hi => by
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [cbz_apply_neg ℓ hi, mul_zero, zero_smul]
    · rw [V.smul_vacuum_eq_zero u (by omega), V.smul_vacuum_eq_zero v (by omega),
        smul_zero_rightε, smul_zero_rightε, smul_zero, sub_zero, smul_zero]] at hJ
  simp only [add_zero, sub_zero, V.smul_vacuum_eq_zero u le_rfl, smul_zero_rightε, zero_sub,
    V.smul_neg_one_vacuum, cbz_zero, mul_one, show negOnePow 0 = 1 from ite_eq_left Even.zero,
    one_smul] at hJ
  -- On the right the modes `(v₍ℓ + j₎ u)₍₋₁₋ⱼ₎ 𝟙` are divided powers of `L₋₁`.
  rw [← VertexOperatorAlgebra.finsum_nat_to_int
    (fun j : ℕ => ((-1 : ℂ) ^ j * (j.factorial : ℂ)⁻¹) • (V.L (-1) ^ j) (V.smul v (ℓ + j) u)) _
    (fun i hi => by rw [cbz_apply_neg _ hi, zero_smul])
    fun j => by
      rw [cbz_apply_nonneg _ j.cast_nonneg, Int.toNat_natCast, gBinom_neg_one,
        show (-1 : ℤ) - j = -(j : ℤ) - 1 by ring, creation_powε, smul_smul]] at hJ
  have hs : -(koszul p q * negOnePow ℓ) * -(koszul p q * negOnePow ℓ) = 1 := by
    rw [neg_mul_neg, mul_mul_mul_comm, koszul_mul_self, negOnePow_mul_self, one_mul]
  rw [koszul_comm q p, ← neg_smul] at hJ
  rw [← one_smul ℂ (V.smul u ℓ v), ← hs, mul_smul, hJ, smul_finsum, smul_finsum]
  refine finsum_congr fun j => ?_
  rw [smul_smul, smul_smul, negOnePow_succ, VertexOperatorAlgebra.negOnePow_add',
    negOnePow_natCast]
  congr 1
  ring

/-- Skew-symmetry for a nonnegative mode, with natural-number exponents. -/
theorem superSkew_mode_nat (V : SuperNearVOA 𝒱) {p q : ZMod 2} {u v : 𝒱}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (m : ℕ) :
    V.smul u (m : ℤ) v = koszul p q • ∑ᶠ j : ℕ, ((-1 : ℂ) ^ (m + j + 1) * (j.factorial : ℂ)⁻¹) •
      (V.L (-1) ^ j) (V.smul v ((m + j : ℕ) : ℤ) u) := by
  rw [superSkew_mode V hu hv m]
  refine congrArg _ (finsum_congr fun j => ?_)
  rw [show (m : ℤ) + j + 1 = ((m + j + 1 : ℕ) : ℤ) by push_cast; ring, negOnePow_natCast,
    Nat.cast_add]

end VOA.SuperNearVOA
