/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnReductionModule
import VOA.Examples.MatrixEnergyOperator

/-!
# The stress tensor of the Drinfeld–Sokolov complex of `V^ℓ(𝔰𝔩_N)`

Let `N = n + 2` and `ℓ + N ≠ 0`.  The complex `V^ℓ(𝔰𝔩_N) ⊗ (bc)^{N(N−1)/2}` of the principal
Drinfeld–Sokolov reduction is freely generated (`Examples.DSSlnFree`), and the Sugawara vector is a
stress tensor for it (`dsData_stress`), so the general statements about such complexes
(`Examples.DSSlnEnergy` and the files that use it) apply to it.

The reduction is the Miura algebra `W_N` at `α = ℓ + N − 1` (`Examples.DSSlnWAlgebra`); here this
isomorphism is restated on the classes in ghost number zero, which are all of the reduction
(`reductionToW`).

## Main declarations

* `DSSln.Data.ofTensor_stress`, **`DSSln.dsData_stress`**.
* **`DSSln.reductionToW`**, `alpha_irrational`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura
open scoped TensorProduct

noncomputable section

/-! ## §1  The stress tensor of the complex -/

section Tensor

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (G : SuperVertexAlgebra B)
  (hV : TensorVA.ParityCompatible V) (hG : TensorVA.ParityCompatible G)
  (hg : TensorVA.TensorGradingHyp V G)
  (HV : TranslationCovariant V) {ι : Type*} [DecidableEq ι]
  (F : ComplexFermion.Family ι G) {N : ℕ} (e : Root N ≃ ι) (ℓ : ℂ)
  (j : Fin N → Fin N → A) (j_even : ∀ r s, j r s ∈ V.parity 0)
  (j_j : ∀ (r s t u : Fin N) (n : ℕ), mode (V.Y (j r s)) n (j t u) =
    if n = 0 then (if s = t then j r u else 0) - (if u = r then j t s else 0)
    else if n = 1 then (ℓ * kd N r s t u) • V.vacuum else 0)

/-- A stress tensor for the currents gives one for the complex. -/
theorem Data.ofTensor_stress {T : A} (hT : T ∈ V.parity 0)
    (h : ∀ (r s : Fin N) (i : ℕ), mode (V.Y (j r s)) i T = if i = 1 then j r s else 0) :
    (Data.ofTensor V G hV hG hg HV F e ℓ j j_even j_j).Stress (T ⊗ₜ[ℂ] G.vacuum) where
  even := by
    apply TensorVA.tmul_mem_tenParity V G hT
    rw [sub_zero]
    exact G.vacuum_parity
  J_S r s i := by
    rw [Data.ofTensor_J, TensorVA.mode_left_tmul, h]
    split_ifs
    · rfl
    · exact TensorProduct.zero_tmul _ _
  b_S r s i := by
    rw [Data.ofTensor_b, mode_right_tmul_of_even_left V G hV hG hg _ _ hT,
      (G.creation _).2 _ (Int.natCast_nonneg i), TensorProduct.tmul_zero]
  c_S r s i := by
    rw [Data.ofTensor_c, mode_right_tmul_of_even_left V G hV hG hg _ _ hT,
      (G.creation _).2 _ (Int.natCast_nonneg i), TensorProduct.tmul_zero]

end Tensor

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)

theorem cur_mode_conformalVector (x : sl (Fin (n + 2)) ℂ) (i : ℕ) :
    mode ((affSVA n ℓ hℓ).Y (cur n ℓ x)) i (affineVOA (slD n) ℓ hℓ).conformalVector =
      if i = 1 then cur n ℓ x else 0 :=
  (LinearMap.congr_fun (cur_realized n ℓ hℓ x i) _).trans
    ((congrArg ((universal (slD n) ℓ).op i x) (universal_sugawara (slD n) ℓ)).trans
      (op_sugawara (slD n) (universal (slD n) ℓ) hℓ x i))

/-- **The Sugawara vector is a stress tensor for the complex of `V^ℓ(𝔰𝔩_N)`.** -/
theorem dsData_stress :
    (dsData n ℓ hℓ).Stress ((affineVOA (slD n) ℓ hℓ).conformalVector ⊗ₜ[ℂ] (ghM n).W.vacuum) :=
  Data.ofTensor_stress (affSVA n ℓ hℓ) (ghM n).W (affSVA_compatible n ℓ hℓ) (ghM n).compatible
    (ds_gradingHyp n ℓ hℓ) (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) ℓ hℓ))
    (ghM n).fields (rootEquiv n) ℓ (fun r s => cur n ℓ (proj (unit (r, s))))
    (fun _ _ => DSMor.mem_parity_zero_toSuper _ _) (cur_J_J n ℓ hℓ)
    (DSMor.mem_parity_zero_toSuper _ _) fun r s i =>
      cur_mode_conformalVector n ℓ hℓ (proj (unit (r, s))) i

/-! ## §2  The reduction as `W_N` -/

/-- **The reduction of `V^ℓ(𝔰𝔩_N)` is `W_N`**: the isomorphism of the classes in ghost number zero
of the complex with the states of `W_N` at `α = ℓ + N − 1`.  On the class of a closed state in the
span of the hatted monomials it is the Miura map (`Data.coe_cohZeroEquivW`). -/
def reductionToW : (dsData n ℓ hℓ).CohZero 1 (fun _ => 0) ≃ₗ[ℂ]
    ModeCommutant.commutant (Miura.algebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2))
      {Miura.genS (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) 1} :=
  Data.cohZeroEquivW (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) (Nat.succ_ne_zero _)

/-- The parameter `α = ℓ + N − 1` is irrational at an irrational level. -/
theorem alpha_irrational (n : ℕ) {ℓ : ℂ} (hirr : ∀ q : ℚ, ℓ ≠ q) (x : ℚ) :
    ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ x := fun h => hirr (x - (n + 2 : ℕ)) (by
  push_cast at h ⊢
  linear_combination h)

end

end VOA.DSSln
