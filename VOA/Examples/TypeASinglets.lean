/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CartanSectors
import VOA.Examples.FermionMolienWeyl

/-!
# Horizontal singlet multiplicities at level one

At each weight in the Weyl alternating sum, compare the actual Cartan
sector to the product of charged one-pair characters with the common
oscillator removed. All comparisons are coefficientwise.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents TypeAWeyl ChargedFermion PowerSeries
open QSeries QSeries.JTP Finset
noncomputable section

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "I" => Fin (r + 1)
local notation "Wt" => Fin (r + 1) → ℤ

theorem doubled_energy (σ : Equiv.Perm I) :
    (∑ i, (weight σ i).natAbs ^ 2) = 2 * (groundEnergy (weight σ)).toNat := by
  have eq : normSq (weight σ) + 2 * ∑ i, ((σ i).val : ℤ) * weight σ i = 0 := by
    apply (Int.cast_injective (α := ℂ))
    simp only [normSq, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Int.cast_zero, mul_sum, ← mul_assoc, ← sum_add_distrib]
    exact weight_square σ
  have e : (↑(∑ i, (weight σ i).natAbs ^ 2) : ℤ) = normSq (weight σ) := by
    simp [normSq, sq_abs]
  unfold groundEnergy
  omega

theorem charged_product (σ : Equiv.Perm I) :
    evenEuler * (∏ i, character (weight σ i) : PowerSeries ℤ) =
      PowerSeries.expand 2 two_ne_zero
        (X ^ (groundEnergy (weight σ)).toNat * reciprocalEuler ^ r) := by
  simp only [character_eq, prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ,
    Fintype.card_fin, doubled_energy, map_mul, map_pow, expand_X, pow_mul]
  rw [mul_left_comm (evenEuler : PowerSeries ℤ), pow_succ' _ r,
    ← mul_assoc (evenEuler : PowerSeries ℤ), evenEuler_mul_expand_reciprocalEuler, one_mul]

variable (W : VertexOperatorAlgebra V) (B : VacuumCurrents (form (Fin (r + 1))) 1 W.vacuum)
namespace CartanModel
variable {W B} (C : CartanModel W B)
include C

theorem sector_count (w : Wt) (hw : ∑ i, w i = 0) (d : ℕ) :
    (Module.finrank ℂ (sector W B w d) : ℤ) =
      coeff d (X ^ (groundEnergy w).toNat * reciprocalEuler ^ r : PowerSeries ℤ) := by
  have hn : 0 ≤ groundEnergy w := by
    have : 0 ≤ normSq w := sum_nonneg (fun _ _ => sq_nonneg _)
    unfold groundEnergy
    omega
  rw [coeff_X_pow_mul']
  split
  · rename_i h
    have e := C.sector_dimension w hw (d - (groundEnergy w).toNat)
    rwa [show groundEnergy w + ↑(d - (groundEnergy w).toNat) = (d:ℤ) by omega] at e
  · rename_i h
    have e : sector W B w d = ⊥ :=
      eq_bot_iff.mpr fun _ hx => C.below hx (by omega)
    rw [e, finrank_bot, Nat.cast_zero]

theorem sector_character (σ : Equiv.Perm I) (d : ℕ) :
    (Module.finrank ℂ (sector W B (weight σ) d) : ℤ) =
      coeff (2*d) (evenEuler * ∏ i, character (weight σ i) : PowerSeries ℤ) := by
  rw [charged_product, coeff_expand_mul, C.sector_count _ (weight_sum σ)]

/-- The Weyl sum equals the neutral fermionic determinant coefficient. -/
theorem singlet_molien (d : ℕ) :
    (Module.finrank ℂ ↥(singlets B ⊓ W.toPreVertexAlgebra.toSuper.grading d) : ℤ) =
      coeff (2*d) (evenEuler * molien (r + 1) 0 : PowerSeries ℤ) := by
  rw [singlet_weyl W B C.real C.one, molien, TypeAMolienWeyl.toeplitz,
    ← Matrix.det_transpose, Matrix.det_apply', mul_sum, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [C.sector_character σ, mul_left_comm (evenEuler : PowerSeries ℤ),
    ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simp [weight]

/-- The exact character of horizontal singlets. -/
theorem singlet_count (d : ℕ) :
    Module.finrank ℂ ↥(singlets B ⊓ W.toPreVertexAlgebra.toSuper.grading d) =
      Nat.card (OscillatorTowers.Parts (fun i : Fin r => i.val+1) d) := by
  have h := coeff_remove_charge (R := ℤ) r 0 d
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add] at h
  exact_mod_cast (C.singlet_molien d).trans h

end CartanModel

end
end VOA.AffineGeneral.MatrixCurrent
