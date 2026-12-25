/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.LocalSystemJacobi
import VOA.Examples.LiOperators
import VOA.Examples.Sl2CosetConcreteTranslation
import VOA.Modules.ModuleMaps

/-!
# The Jacobi identity for even states of a vertex superalgebra

Let `V` be a vertex superalgebra with a translation operator `T`; no conformal vector is assumed.
The fields of the even states are local, and their products as fields are the fields of the products
of the states (`TranslationCovariant.prod_fld`).  So the Jacobi identity of local fields gives the
Jacobi identity for the even states (`TranslationCovariant.even_jacobi_sum`).  On the vacuum it is
the **skew symmetry** (`TranslationCovariant.skew_sum`)

  `v₍ₙ₎u = ∑_{i ≥ 0} (−1)^{n+1+i} T^i/i! (u₍ₙ₊ᵢ₎v)`.

## Main declarations

* `TranslationCovariant.divT` — the divided powers of the translation; `mode_pow_T`,
  `creation_divT`.
* `TranslationCovariant.fld`, `TranslationCovariant.prod_fld`.
* **`TranslationCovariant.even_jacobi_sum`**, **`TranslationCovariant.skew_sum`**.
-/

namespace VOA.Sl2SemiInfinite.TranslationCovariant

open Module (End)
open Finset (range)

noncomputable section

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperVertexAlgebra 𝒱}
  (H : TranslationCovariant V)

/-! ## §1  The powers of the translation -/

/-- The divided powers of the translation. -/
def divT (i : ℕ) : End ℂ 𝒱 := ((i.factorial : ℂ)⁻¹) • H.T ^ i

@[simp] theorem divT_zero : H.divT 0 = 1 := by simp [divT]

/-- `T T^{(i)} = (i + 1) T^{(i+1)}`. -/
theorem T_divT (i : ℕ) (x : 𝒱) : H.T (H.divT i x) = ((i : ℂ) + 1) • H.divT (i + 1) x := by
  have h : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [divT, divT, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, pow_succ',
    Module.End.mul_apply, Nat.factorial_succ]
  congr 1
  push_cast
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- `(T^k u)₍₋ₘ₋₁₎ = ((m + k)!/m!) u₍₋ₘ₋ₖ₋₁₎`. -/
theorem mode_pow_T (u : 𝒱) (k m : ℕ) (x : 𝒱) :
    (m.factorial : ℂ) • mode (V.Y ((H.T ^ k) u)) (-(m : ℤ) - 1) x =
      ((m + k).factorial : ℂ) • mode (V.Y u) (-((m + k : ℕ) : ℤ) - 1) x := by
  induction k generalizing u with
  | zero => rw [pow_zero, Module.End.one_apply, Nat.add_zero]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih (H.T u),
      Sl2CosetConcrete.translation_mode, LinearMap.smul_apply,
      ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Nat.add_assoc, Nat.factorial_succ,
      show -((m + k : ℕ) : ℤ) - 1 - 1 = -((m + k + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
    congr 1
    push_cast
    ring

/-- `u₍₋ᵢ₋₁₎𝟙 = T^i/i! u`. -/
theorem creation_divT (u : 𝒱) (i : ℕ) :
    mode (V.Y u) (-(i : ℤ) - 1) V.vacuum = H.divT i u := by
  have h := H.mode_pow_T u i 0 V.vacuum
  rw [Nat.factorial_zero, Nat.cast_one, one_smul, Nat.zero_add, Nat.cast_zero, neg_zero, zero_sub,
    (V.creation _).1] at h
  rw [divT, LinearMap.smul_apply, h, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr i.factorial_ne_zero), one_smul]

theorem T_pow_even {u : 𝒱} (hu : u ∈ V.parity 0) (k : ℕ) : (H.T ^ k) u ∈ V.parity 0 := by
  induction k with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact H.T_mem_parity ih

/-- The field of a power of the translation applied to a state. -/
theorem Y_pow_T (u : 𝒱) (k : ℕ) : V.Y ((H.T ^ k) u) = deriv^[k] (V.Y u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, Sl2CosetConcrete.translation_state, ih,
      Function.iterate_succ_apply']

/-! ## §2  The products of the fields of even states -/

/-- The field of a state. -/
def fld (V : SuperVertexAlgebra 𝒱) (u : 𝒱) : Fld 𝒱 := ⟨V.Y u, TensorVA.isField_superY V u⟩

/-- The fields of even states are local. -/
theorem local_fld {u v : 𝒱} (hu : u ∈ V.parity 0) (hv : v ∈ V.parity 0) :
    Local (fld V u).1 (fld V v).1 := by
  have h := V.locality u hu v hv
  rw [koszul_zero_left] at h
  exact (localε_one_iff _ _).mp h

include H in
/-- **The products of the fields of even states are the fields of the products.** -/
theorem prod_fld {u v : 𝒱} (hu : u ∈ V.parity 0) (hv : v ∈ V.parity 0) (n : ℤ) :
    (Fld.prod n (fld V u) (fld V v)).1 = V.Y (mode (V.Y u) n v) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h := H.nth_productε hu hv k
    rw [koszul_zero_left, bracketDistε_one] at h
    rw [Fld.prod_of_nonneg hn, Int.toNat_natCast]
    exact h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h := H.normal_product (H.T_pow_even hu k) hv
    rw [koszul_zero_left, nprodε_one] at h
    have h1 := H.mode_pow_T u k 0 v
    rw [Nat.factorial_zero, Nat.cast_one, one_smul, Nat.zero_add, Nat.cast_zero, neg_zero,
      zero_sub] at h1
    rw [h1, map_smul] at h
    rw [Fld.prod_of_neg hn, show (-(-(k : ℤ) - 1) - 1).toNat = k by omega, negProd,
      ← (smul_right_injective _ hf).eq_iff, smul_smul, mul_inv_cancel₀ hf, one_smul, h]
    exact (Fld.raw_nprod_congr _ _ _ (H.Y_pow_T u k)).symm

/-! ## §3  The Jacobi identity -/

include H in
/-- **The Jacobi identity for even states**, with finite sums over all sufficiently long ranges. -/
theorem even_jacobi_sum {u v : 𝒱} (hu : u ∈ V.parity 0) (hv : v ∈ V.parity 0) (x : 𝒱)
    (ℓ m n : ℤ) : ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
          (mode (V.Y u) (ℓ + m - i) (mode (V.Y v) (n + i) x) -
            negOnePow ℓ • mode (V.Y v) (ℓ + n - i) (mode (V.Y u) (m + i) x)) =
        ∑ i ∈ range J, cbz m i • mode (V.Y (mode (V.Y u) (ℓ + i) v)) (m + n - i) x := by
  obtain ⟨N₁, h₁⟩ := V.regularity u x
  obtain ⟨N₂, h₂⟩ := V.regularity v x
  obtain ⟨N₃, h₃⟩ := V.regularity u v
  refine ⟨max (N₁ - m).toNat (max (N₂ - n).toNat (N₃ - ℓ).toNat), fun I hI J hJ => ?_⟩
  have hj := Fld.field_jacobi_of_local (local_fld hu hv) x ℓ m n
  simp only [H.prod_fld hu hv] at hj
  change (∑ᶠ i : ℤ, (negOnePow i * cbz ℓ i) •
      (mode (V.Y u) (ℓ + m - i) (mode (V.Y v) (n + i) x) -
        negOnePow ℓ • mode (V.Y v) (ℓ + n - i) (mode (V.Y u) (m + i) x))) = _ at hj
  rw [finsum_int_eq_sum_range _ I
      (fun i hi => by rw [cbz_apply_neg _ hi, mul_zero, zero_smul])
      (fun i hi => by rw [h₁ (m + i) (by omega), h₂ (n + i) (by omega), map_zero, map_zero,
        smul_zero, sub_zero, smul_zero]),
    finsum_int_eq_sum_range _ J
      (fun i hi => by rw [cbz_apply_neg _ hi, zero_smul])
      (fun i hi => by
        rw [h₃ (ℓ + i) (by omega), map_zero, mode_zero, LinearMap.zero_apply, smul_zero])] at hj
  simpa only [negOnePow_natCast] using hj

/-- **Skew symmetry for even states**: `v₍ₙ₎u = ∑_i (−1)^{n+1+i} T^i/i! (u₍ₙ₊ᵢ₎v)`. -/
theorem skew_sum {u v : 𝒱} (hu : u ∈ V.parity 0) (hv : v ∈ V.parity 0) (n : ℤ) {K : ℕ}
    (hK : ∀ i : ℕ, K ≤ i → mode (V.Y u) (n + i) v = 0) :
    mode (V.Y v) n u = ∑ i ∈ range K,
      (negOnePow (n + 1) * (-1 : ℂ) ^ i) • H.divT i (mode (V.Y u) (n + i) v) := by
  obtain ⟨I₀, h⟩ := H.even_jacobi_sum hu hv V.vacuum n (-1) 0
  have h1 := h (I₀ + 1) (Nat.le_succ _) (I₀ + K) (Nat.le_add_right _ _)
  have hm : 0 ∈ range (I₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos I₀)
  rw [Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun hn => absurd hm hn)] at h1
  · rw [Nat.cast_zero, add_zero (0 : ℤ), (V.creation v).2 0 le_rfl, map_zero, zero_sub,
      add_zero (-1 : ℤ), (V.creation u).1, cbz_zero, pow_zero, one_mul, one_smul, sub_zero,
      add_zero n] at h1
    have h2 : mode (V.Y v) n u = -(negOnePow n) • (-(negOnePow n • mode (V.Y v) n u)) := by
      rw [smul_neg, neg_smul, neg_neg, smul_smul, ← negOnePow_add]
      rw [show n + n = 2 * n by ring]
      simp [negOnePow]
    rw [h2, h1, ← Finset.sum_subset (Finset.range_mono (Nat.le_add_left K I₀)) fun i _ hi => ?_,
      Finset.smul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (-1 : ℤ) - i = -(i : ℤ) - 1 by ring, creation_divT, smul_smul]
      congr 1
      rw [show cbz (-1) (i : ℤ) = (-1 : ℂ) ^ i by
        have h3 := LiOp.cbz_neg_succ 0 i
        rw [Nat.cast_zero, neg_zero, zero_sub, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one] at h3
        exact h3, negOnePow_add]
      simp [negOnePow]
    · rw [hK i (not_lt.mp (mt Finset.mem_range.mpr hi)), map_zero, mode_zero, LinearMap.zero_apply,
        smul_zero]
  · rw [(V.creation v).2 (0 + i) (by omega), map_zero, (V.creation u).2 (-1 + i) (by omega),
      map_zero, smul_zero, sub_zero, smul_zero]

end

end VOA.Sl2SemiInfinite.TranslationCovariant
