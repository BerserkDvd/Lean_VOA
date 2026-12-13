/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalVirasoro
import VOA.Examples.CubicCoset

/-!
# Ward identities for an even spin-three primary

The Virasoro action determines the positive-mode tests on each
singular product. Skew symmetry relates the even-index products to
derivatives of the odd-index ones.
-/

namespace VOA.SpinThree
open Sl2SemiInfinite Sl2CosetConcrete AffineGeneral.VacuumCurrents
open Module (End)
noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {U : SuperVertexAlgebra M} {H : TranslationCovariant U} {ω w : M} {c : ℂ}

local notation "L" => fun n : ℤ => mode (U.Y ω) (n + 1)
local notation "P" => fun n : ℤ => mode (U.Y w) n w
local notation "D" => H.T

/-- An even stress tensor and a spin-three primary. Translation by the
stress tensor is required only on these two states. -/
structure Pair (H : TranslationCovariant U) (ω w : M) (c : ℂ) : Prop where
  evenT : ω ∈ U.parity 0
  evenW : w ∈ U.parity 0
  vir : VirasoroModes U ω c
  transT : mode (U.Y ω) 0 ω = H.T ω
  transW : mode (U.Y ω) 0 w = H.T w
  primary : PrimaryThree U ω w

namespace Pair

variable (B : Pair H ω w c)
include B

theorem ward (m n : ℤ) (hm : 0 < m) :
    (L) m ((P) n) = (2 * ((m : ℂ) + 1) - n) • (P) (m+n) := by
  have hi (j : ℤ) (hj : 2 ≤ j) : mode (U.Y ω) j w = 0 := by
    simpa only [sub_add_cancel] using B.primary.2 (j - 1) (by omega)
  have e := H.mode_commutator_two B.evenT B.evenW hi (m+1) n
  rw [B.transW, translation_mode, B.primary.1, map_smul, mode_smul,
    koszul_zero_left, one_smul, ← Int.cast_smul_eq_zsmul ℂ,
    show m + 1 + n - 1 = m+n by ring] at e
  have h := LinearMap.congr_fun e w
  simp only [LinearMap.sub_apply, Module.End.mul_apply, B.primary.2 m hm,
    map_zero, sub_zero, LinearMap.add_apply, LinearMap.smul_apply] at h
  rw [h]
  push_cast
  module

theorem act (m n : ℤ) (x : M) :
    (L) m ((L) n x) = (L) n ((L) m x) + ((m : ℂ) - n) • (L) (m+n) x +
      (if m + n = 0 then ((m : ℂ)^3 - m) / 12 * c else 0) • x := by
  have e := B.vir m n
  rw [LieRing.of_associative_ring_bracket] at e
  have h := LinearMap.congr_fun e x
  split <;> rename_i ht <;> simp only [ht, ↓reduceIte, LinearMap.sub_apply,
    Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    LinearMap.zero_apply, zero_smul] at h ⊢ <;> rw [sub_eq_iff_eq_add.mp h] <;> abel

theorem minus_one (x : M) (h : mode (U.Y ω) 0 x = D x) (n : ℤ) :
    (L) n (D x) = (L) (-1) ((L) n x) + ((n : ℂ) + 1) • (L) (n-1) x := by
  rw [← h]
  change (L) n ((L) (-1) x) = _
  rw [B.act]
  split
  · rename_i he
    have : n = -1 + 2 := by omega
    subst n
    norm_num
  · simp [sub_eq_add_neg]

theorem stress (m : ℤ) (hm : 0 ≤ m) :
    (L) m ω = ((m : ℂ) + 2) • (L) (m-2) U.vacuum +
      (if m = 2 then c/2 else 0) • U.vacuum := by
  have h : (L) (-2) U.vacuum = ω := (U.creation ω).1
  have e := B.act m (-2) U.vacuum
  rw [h, show (L) m U.vacuum = 0 from (U.creation ω).2 _ (by omega), map_zero,
    zero_add] at e
  rw [e, show m + -2 = m - 2 by ring]
  by_cases h' : m = 2
  · subst m; norm_num; module
  · rw [ite_eq_right (by omega), ite_eq_right h']
    norm_num

theorem stress_zero : (L) 0 ω = (2 : ℂ) • ω := by
  rw [B.stress 0 le_rfl]
  norm_num
  exact (U.creation ω).1

theorem stress_one : (L) 1 ω = 0 := by
  rw [B.stress 1 (by decide)]
  norm_num
  exact (U.creation ω).2 0 le_rfl

theorem stress_two : (L) 2 ω = (c/2) • U.vacuum := by
  rw [B.stress 2 (by decide)]
  norm_num
  exact (U.creation ω).2 1 (by decide)


theorem trans2 : (L) (-1) (D ω) = D (D ω) := by
  have h := H.comm_Ycoeff ω (-1)
  rw [LieRing.of_associative_ring_bracket, neg_add_cancel, zero_smul, sub_eq_zero] at h
  change D * mode (U.Y ω) 0 = mode (U.Y ω) 0 * D at h
  exact (LinearMap.congr_fun h ω).symm.trans (congrArg D B.transT)

theorem dt1 : (L) 1 (D ω) = (4 : ℂ) • ω := by
  rw [B.minus_one _ B.transT, B.stress_one, show (1 : ℤ)-1 = 0 by decide,
    B.stress_zero, map_zero, zero_add, Int.cast_one]
  module

theorem dt2 : (L) 2 (D ω) = 0 := by
  rw [B.minus_one _ B.transT, B.stress_two, show (2 : ℤ)-1 = 1 by decide,
    B.stress_one, map_smul, show (L) (-1) U.vacuum = 0 from (U.creation ω).2 0 le_rfl]
  simp

theorem dt0 : (L) 0 (D ω) = (3 : ℂ) • D ω := by
  rw [B.minus_one _ B.transT, B.stress_zero, map_smul,
    show (0 : ℤ)-1 = -1 by decide, show (L) (-1) ω = D ω from B.transT, Int.cast_zero]
  module

theorem ddt1 : (L) 1 (D (D ω)) = (10 : ℂ) • D ω := by
  rw [B.minus_one _ B.trans2, B.dt1, map_smul,
    show (1 : ℤ)-1 = 0 by decide, B.dt0, show (L) (-1) ω = D ω from B.transT, Int.cast_one]
  module

theorem ddt2 : (L) 2 (D (D ω)) = (12 : ℂ) • ω := by
  rw [B.minus_one _ B.trans2, B.dt2, map_zero, show (2 : ℤ)-1 = 1 by decide, B.dt1]
  push_cast
  module

theorem square1 : (L) 1 ((L) (-2) ω) = (3 : ℂ) • D ω := by
  rw [B.act, B.stress_one, map_zero, show (1 : ℤ) + -2 = -1 by decide,
    show (L) (-1) ω = D ω from B.transT, ite_eq_right (by decide)]
  norm_num

theorem square2 : (L) 2 ((L) (-2) ω) = (8 + c) • ω := by
  rw [B.act, B.stress_two, map_smul, show (L) (-2) U.vacuum = ω from (U.creation ω).1,
    show (2 : ℤ) + -2 = 0 by decide, B.stress_zero, ite_eq_left rfl]
  push_cast
  module

theorem dw1 : (L) 1 (D w) = (6 : ℂ) • w := by
  rw [B.minus_one _ B.transW, B.primary.2 1 (by decide), map_zero,
    show (1 : ℤ)-1 = 0 by decide, show (L) 0 w = _ from B.primary.1, Int.cast_one]
  module

theorem dw2 : (L) 2 (D w) = 0 := by
  rw [B.minus_one _ B.transW, B.primary.2 2 (by decide), map_zero,
    show (2 : ℤ)-1 = 1 by decide, B.primary.2 1 (by decide), smul_zero, add_zero]

end Pair

private theorem create2 (H : TranslationCovariant U) (x : M) :
    mode (U.Y x) (-2) U.vacuum = H.T x := by
  have e := (U.creation (H.T x)).1
  rw [translation_mode, neg_neg, one_smul] at e
  exact e

private theorem create3 (H : TranslationCovariant U) (x : M) :
    mode (U.Y x) (-3) U.vacuum = (1/2 : ℂ) • H.T (H.T x) := by
  rw [← create2 H (H.T x), translation_mode, ← Int.cast_smul_eq_zsmul ℂ,
    LinearMap.smul_apply, show (-2 : ℤ) - 1 = -3 by decide]
  push_cast
  module

private theorem create4 (H : TranslationCovariant U) (x : M) :
    mode (U.Y x) (-4) U.vacuum = (1/6 : ℂ) • H.T (H.T (H.T x)) := by
  have e := create3 H (H.T x)
  rw [translation_mode, ← Int.cast_smul_eq_zsmul ℂ, LinearMap.smul_apply,
    show (-3 : ℤ) - 1 = -4 by decide] at e
  push_cast at e
  linear_combination (norm := module) (1/3 : ℂ) • e

theorem even_products (H : TranslationCovariant U) (he : w ∈ U.parity 0)
    (hi : ∀ j : ℕ, 6 ≤ j → (P) j = 0) (h4 : (P) 4 = 0)
    (h5 : (P) 5 = (c/3) • U.vacuum) :
    (P) 2 = (1/2 : ℂ) • H.T ((P) 3) ∧
    (P) 0 = (1/2 : ℂ) • H.T ((P) 1) - (1/4 : ℂ) • H.T (H.T ((P) 2)) +
      (1/12 : ℂ) • H.T (H.T (H.T ((P) 3))) := by
  have e (n : ℤ) (hn : 0 ≤ n) := LinearMap.congr_fun
    (H.mode_commutator_bound he he 6 hi (-1) n) U.vacuum
  have a := e 2 (by decide)
  have b := e 0 le_rfl
  simp only [koszul_zero_left, one_smul, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, gBinom_neg_one, h4, h5,
    LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    (U.creation w).1, (U.creation w).2 2 (by decide), (U.creation w).2 0 le_rfl,
    map_zero, mode_zero, smul_zero, add_zero, map_smul, mode_smul,
    U.vacuum_Y] at a b
  norm_num only [show (-1 : ℤ) + 2 = 1 by decide, add_zero, sub_zero,
    show (1 : ℤ)-1 = 0 by decide, show (1 : ℤ)-2 = -1 by decide,
    show (1 : ℤ)-3 = -2 by decide, show (1 : ℤ)-5 = -4 by decide,
    show (-1 : ℤ)-1 = -2 by decide, show (-1 : ℤ)-2 = -3 by decide,
    show (-1 : ℤ)-3 = -4 by decide, show (-1 : ℤ)-5 = -6 by decide,
    (U.creation _).1, (U.creation _).2 1 (by decide), (U.creation _).2 0 le_rfl,
    create2 H, create3 H, create4 H] at a b
  norm_num [mode_apply, FormalDist.one_apply] at a b ⊢
  constructor
  · linear_combination (norm := module) (-1/2 : ℂ) • a
  · linear_combination (norm := module) (-1/2 : ℂ) • b

end
end VOA.SpinThree
