/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CosetStressModes

/-!
# Virasoro relations for the diagonal conformal difference
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} {v : M} {w : N} (D : LieData κ ι)

/-- Virasoro relations of a state on the entire ambient space. -/
def VirasoroModes (U : SuperVertexAlgebra M) (ω : M) (c : ℂ) : Prop :=
  ∀ m n : ℤ, ⁅mode (U.Y ω) (m + 1), mode (U.Y ω) (n + 1)⁆ =
    ((m : ℂ) - n) • mode (U.Y ω) (m + n + 1) +
    if m + n = 0 then (((m : ℂ) ^ 3 - m) / 12 * c) • (1 : End ℂ M) else 0

/-- The singular products of an even state determine its mode relations. -/
theorem virasoro_of_products (U : SuperVertexAlgebra M) (H : TranslationCovariant U)
    {ω : M} (he : ω ∈ U.parity 0) {c : ℂ}
    (ht : mode (U.Y ω) 0 ω = H.T ω)
    (hw : mode (U.Y ω) 1 ω = (2 : ℂ) • ω)
    (hp : mode (U.Y ω) 2 ω = 0)
    (hc : mode (U.Y ω) 3 ω = (c / 2) • U.vacuum)
    (hh : ∀ j : ℕ, 4 ≤ j → mode (U.Y ω) j ω = 0) :
    VirasoroModes U ω c := by
  intro m n
  have h := H.mode_commutator_bound he he 4 hh (m + 1) (n + 1)
  simp only [koszul_zero_left, one_smul, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ht, hw, hp, hc, gBinom_zero,
    AffineGeneral.gBinom_one, AffineGeneral.gBinom_three, map_smul, mode_smul,
    map_zero, mode_zero, smul_zero,
    add_zero, U.vacuum_Y, sub_zero, translation_mode H] at h
  rw [LieRing.of_associative_ring_bracket, h,
    show m + 1 + (n + 1) - 1 = m + n + 1 by ring,
    show m + 1 + (n + 1) - 3 = m + n - 1 by ring,
    ← Int.cast_smul_eq_zsmul ℂ (-(m + 1 + (n + 1)) : ℤ)]
  congr 1
  · rw [smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · rw [mode_apply, FormalDist.one_apply]
    split <;> rename_i heq
    · rw [ite_eq_left_iff.mpr (by omega), smul_smul]
      congr 1
      push_cast
      ring
    · rw [ite_eq_right (by omega), smul_zero, smul_zero]

variable (A : VacuumCurrents κ k v) {P : End ℂ M}

theorem sugawara_high {n : ℤ} (hn : 3 ≤ n) (hp : P v = 0) (hc : A.Covariant P n) :
    P (sugawara D A) = 0 := by
  unfold Covariant at hc
  simp only [sugawara, map_smul, map_sum, hc, hp, map_zero,
    A.comm (n + -1) (-1), A.vacuum (n + -1) (by omega),
    A.vacuum (n + -1 + -1) (by omega), ite_eq_right (show n + -1 + -1 ≠ 0 by omega),
    zero_smul, add_zero, Finset.sum_const_zero, smul_zero]


variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (X : VacuumCurrents κ k V.vacuum) (Y : VacuumCurrents κ l W.vacuum)

/-- The conformal difference has Virasoro modes of the difference charge.
The hypotheses only involve the individual affine actions and the levels. -/
theorem coset_virasoro (hd : D.h ≠ 0)
    (hk : k + D.h ≠ 0) (hl : l + D.h ≠ 0) (hkl : k + l + D.h ≠ 0)
    (hx : V.conformalVector = sugawara D X) (hy : W.conformalVector = sugawara D Y)
    (rx : Realized V.toPreVertexAlgebra.toSuper X) (ry : Realized W.toPreVertexAlgebra.toSuper Y)
    (ha : ∀ n, X.Covariant (V.L n) n) (hb : ∀ n, Y.Covariant (W.L n) n) :
    VirasoroModes (ambient V W) (cosetOmega D V W X Y)
      (centralChargeA D k + centralChargeA D l - centralChargeA D (k + l)) := by
  have hw := cosetOmega_mem D V W X Y hd hk hl hkl hx hy
  have e := coset_mode D V W X Y rx ry hw
  apply virasoro_of_products _ (ambient_translation V W) (ambient_even V W _)
  · have h := e (-1) le_rfl
    rw [neg_add_cancel] at h
    rw [h]
    rfl
  · have h := e 0 (by decide)
    rw [zero_add] at h
    rw [h, coset_weight D V W X Y hx hy ha hb]
  · have h := e 1 (by decide)
    rw [one_add_one_eq_two] at h
    rw [h, coset_first D V W X Y hx hy ha hb]
  · have h := e 2 (by decide)
    rw [show (2 : ℤ) + 1 = 3 by decide] at h
    rw [h, coset_second D V W X Y hx hy ha hb]
    rfl
  · intro j hj
    have hn : 3 ≤ (j : ℤ) - 1 := by omega
    have hp := ambientL_vacuum V W (j - 1) (by omega)
    have f := covariant_left X V W (w := W.vacuum) (ha (j - 1))
    have g := covariant_right Y V W (v := V.vacuum) (hb (j - 1))
    have h := e (j - 1) (by omega)
    rw [sub_add_cancel] at h
    rw [h, cosetOmega_eq D V W X Y hx hy, map_sub, map_add,
      sugawara_high D _ hn hp f, sugawara_high D _ hn hp g,
      sugawara_high D (X.tensor Y) hn hp (covariant_diagonal _ _ (tensor_commutes X Y) f g),
      add_zero, sub_zero]

end
end VOA.AffineGeneral.VacuumCurrents
