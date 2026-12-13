/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CosetStressTensor

/-!
# Conformal weight, first mode and central term of the Sugawara difference
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2CosetConcrete Sl2SemiInfinite
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} {v : M} {w : N} (D : LieData κ ι)

open InvariantCubic
variable (A : VacuumCurrents κ k v) (C : VacuumCurrents κ l v)
  {P : End ℂ M}

theorem covariant_diagonal (h : A.Commutes C) {n : ℤ}
    (ha : A.Covariant P n) (hc : C.Covariant P n) :
    (A.diagonal C h).Covariant P n := by
  intro a u
  simp only [diagonal, LinearMap.add_apply, map_add, ha a u, hc a u]
  abel

theorem sugawara_weight (hp : P v = 0) (hc : A.Covariant P 0) :
    P (sugawara D A) = (2 : ℂ) • sugawara D A := by
  unfold Covariant at hc
  simp only [sugawara, map_smul, map_sum, hc, hp, zero_add, map_zero,
    Finset.sum_add_distrib, smul_add, two_smul]

theorem sugawara_first (hp : P v = 0) (hc : A.Covariant P 1) :
    P (sugawara D A) = 0 := by
  have e : ∑ i, ⁅D.basis i, D.dual i⁆ = 0 := by
    have h := dual_exchange D (fun a c => ⁅a, c⁆)
      (by intros; constructor <;> intros <;> simp)
      (by intros; constructor <;> intros <;> simp)
    have h2 : (2 : ℂ) • ∑ i, ⁅D.basis i, D.dual i⁆ = 0 := by
      rw [two_smul]
      conv_lhs => lhs; rw [h]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← lie_skew (D.basis i), add_neg_cancel]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h := congrArg (fun x => A.op (-1) x v) e
  simp only [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at h
  unfold Covariant at hc
  simp only [sugawara, map_smul, map_sum, hc, hp, map_zero, zero_add, add_neg_cancel,
    A.vacuum 0 le_rfl, zero_create, h, smul_zero]

theorem sugawara_second (hp : P v = 0) (hc : A.Covariant P 2) :
    P (sugawara D A) = (centralChargeA D k / 2) • v := by
  unfold Covariant at hc
  simp only [sugawara, map_smul, map_sum, hc, hp, map_zero, zero_add,
    show (2 : ℤ) + -1 = 1 by decide, A.vacuum 1 (by decide), one_create_vac,
    D.pair, ite_true, mul_one, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  unfold centralChargeA
  rw [mul_inv_rev]
  ring

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (X : VacuumCurrents κ k V.vacuum) (Y : VacuumCurrents κ l W.vacuum)
  (hx : V.conformalVector = sugawara D X) (hy : W.conformalVector = sugawara D Y)
  (ha : ∀ n, X.Covariant (V.L n) n) (hb : ∀ n, Y.Covariant (W.L n) n)

include hx hy in
theorem cosetOmega_eq :
    cosetOmega D V W X Y =
      sugawara D (X.left W.vacuum) + sugawara D (Y.right V.vacuum) -
        sugawara D (X.tensor Y) := by
  rw [cosetOmega, tensorConformal, hx, hy]
  simp only [sugawara, ← TensorProduct.smul_tmul', TensorProduct.sum_tmul,
    TensorProduct.tmul_smul, TensorProduct.tmul_sum]
  rfl

include hx hy ha hb

theorem coset_weight :
    ambientL V W 0 (cosetOmega D V W X Y) = (2 : ℂ) • cosetOmega D V W X Y := by
  have hp := ambientL_vacuum V W 0 le_rfl
  have e := covariant_left X V W (w := W.vacuum) (ha 0)
  have f := covariant_right Y V W (v := V.vacuum) (hb 0)
  rw [cosetOmega_eq D V W X Y hx hy, map_sub, map_add, sugawara_weight D _ hp e,
    sugawara_weight D _ hp f, sugawara_weight D (X.tensor Y) hp
      (covariant_diagonal _ _ (tensor_commutes X Y) e f), smul_sub, smul_add]

theorem coset_first :
    ambientL V W 1 (cosetOmega D V W X Y) = 0 := by
  have hp := ambientL_vacuum V W 1 (by decide)
  have e := covariant_left X V W (w := W.vacuum) (ha 1)
  have f := covariant_right Y V W (v := V.vacuum) (hb 1)
  rw [cosetOmega_eq D V W X Y hx hy, map_sub, map_add, sugawara_first D _ hp e,
    sugawara_first D _ hp f, sugawara_first D (X.tensor Y) hp
      (covariant_diagonal _ _ (tensor_commutes X Y) e f), add_zero, sub_zero]

theorem coset_second :
    ambientL V W 2 (cosetOmega D V W X Y) =
      ((centralChargeA D k + centralChargeA D l - centralChargeA D (k + l)) / 2) •
        (V.vacuum ⊗ₜ[ℂ] W.vacuum) := by
  have hp := ambientL_vacuum V W 2 (by decide)
  have e := covariant_left X V W (w := W.vacuum) (ha 2)
  have f := covariant_right Y V W (v := V.vacuum) (hb 2)
  rw [cosetOmega_eq D V W X Y hx hy, map_sub, map_add, sugawara_second D _ hp e,
    sugawara_second D _ hp f, sugawara_second D (X.tensor Y) hp
      (covariant_diagonal _ _ (tensor_commutes X Y) e f)]
  module

end
end VOA.AffineGeneral.VacuumCurrents
