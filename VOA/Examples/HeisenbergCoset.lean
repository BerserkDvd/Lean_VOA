/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.CosetVOA
import VOA.Core.HeisenbergVector
import VOA.Examples.HeisenbergNVOA

/-!
# Removing one current from a rank-r Heisenberg VOA

Each single-boson Sugawara tensor supplies a denominator of charge one.
The other currents survive and retain their oscillator products in the coset.
-/

namespace VOA.HeisenbergCoset

open ModeCommutant HeisenbergN

noncomputable section

variable {r : ℕ} {k : ℂ} (hk : k ≠ 0) (a : Fin r)

/-- Current state of the chosen boson. -/
def J (k : ℂ) (a : Fin r) : FockN r := oscN r k a (-1) (vacuumN r)

theorem mode_current (n : ℤ) :
    mode ((heisenbergNVOA r k hk).Y (J k a)) n = oscN r k a n := by
  change mode (YN r k (oscN r k a (-1) (vacuumN r))) n = _
  rw [YN_current, currentN_mode]

theorem current_products (n : ℤ) (hn : 0 ≤ n) :
    (heisenbergNVOA r k hk).smul (J k a) n (J k a) =
      if n = 1 then k • (heisenbergNVOA r k hk).vacuum else 0 := by
  rw [PreVertexAlgebra.smul_def, mode_current, J]
  have e := DFunLike.congr_fun (oscN_comm r k a a n (-1)) (vacuumN r)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, oscN_vacuum r k a n hn, map_zero,
    sub_zero, true_and, LinearMap.smul_apply, LinearMap.id_apply] at e
  rw [e]
  by_cases h : n = 1
  · subst n
    simp only [add_neg_cancel, ite_true, Int.cast_one, one_mul]
    rfl
  · rw [ite_eq_right (fun he => h (by omega)), ite_eq_right h, zero_smul]

theorem denominator : Denominator (heisenbergNVOA r k hk) {J k a} (ωNa r k a) 1 := by
  apply Denominator.of_generators
  · have h := subset_iterProdSpan (heisenbergNVOA r k hk) {J k a} (Set.mem_singleton _)
    have hh := smul_mem_iterProdSpan _ _ (Set.mem_singleton (J k a)) (le_refl 1) h
    rw [PreVertexAlgebra.smul_def, mode_current] at hh
    exact (iterProdSpan _ _).smul_mem (1 / (2 * k)) hh
  · have hv := heisenbergTensor_virasoro hk (current_products hk a)
    rw [heisenbergTensor, PreVertexAlgebra.smul_def, mode_current] at hv
    exact hv
  · rintro _ rfl n hn
    change mode (YN r k (ωNa r k a)) n (J k a) = mode (YN r k (ωN r k)) n (J k a)
    have hp : -1 ≤ n - 1 := by omega
    rw [← sub_add_cancel n 1, ← LvirNa_eq_mode_YN_omegaNa, ← LvirN_eq_mode_YN_omega, J,
      LvirNa_oscN_same r k hk, LvirN_oscN r k hk, LvirNa_vacuum _ _ _ hp, LvirN_vacuum _ _ hp]

/-- The resulting charge is nonzero for rank at least two. -/
theorem charge : (denominator hk a).coset.centralCharge = (r : ℂ) - 1 :=
  (denominator hk a).centralCharge

/-- An independent current has regular OPE with the denominator. -/
theorem other_mem {b : Fin r} (hab : a ≠ b) :
    J k b ∈ commutant (heisenbergNVOA r k hk) {J k a} := by
  rintro _ rfl
  apply regular_iff_commute.mpr
  intro m n
  rw [mode_current, mode_current]
  apply sub_eq_zero.mp
  rw [oscN_comm, ite_eq_right (fun h => hab h.1), zero_smul]

/-- A surviving current has the original level in the coset. -/
theorem other_product {b : Fin r} (hab : a ≠ b) :
    let j := (⟨J k b, other_mem hk a hab⟩ : commutant (heisenbergNVOA r k hk) {J k a})
    (denominator hk a).coset.smul j 1 j = k • (denominator hk a).coset.vacuum := by
  intro j
  apply Subtype.ext
  have h := current_products hk b 1 zero_le_one
  rw [ite_eq_left rfl] at h
  exact h

end
end VOA.HeisenbergCoset
