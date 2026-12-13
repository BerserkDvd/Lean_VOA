/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.TensorCurrentLength
import VOA.Examples.CurrentSymbolFields

/-!
# Universal affine tensor products and their first-factor symbols
-/

namespace VOA.AffineGeneral.VacuumCurrents

open Sl2SemiInfinite CurrentLength
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [LinearOrder ι]
  (D : LieData κ ι) (k : ℂ)
  {R : Type*} [CommRing R] [Algebra ℂ R] (J : 𝔤 →ₗ[ℂ] PowerSeries R)
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {l : ℂ} (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (X : VacuumCurrents κ k V.vacuum) (Y : VacuumCurrents κ l W.vacuum)

omit [FiniteDimensional ℂ 𝔤] in
theorem left_realized (hx : Realized V.toPreVertexAlgebra.toSuper X) :
    Realized (ambient V W) (X.left W.vacuum) := by
  intro n a
  apply TensorProduct.ext'
  intro x y
  change mode (TensorVA.tenY V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    (X.op (-1) a V.vacuum ⊗ₜ[ℂ] W.vacuum)) n (x ⊗ₜ[ℂ] y) = X.op n a x ⊗ₜ[ℂ] y
  erw [← hx n a]
  exact tenY_left_unit V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper _ x y (-n - 1)

omit [FiniteDimensional ℂ 𝔤] in
theorem right_realized (hy : Realized W.toPreVertexAlgebra.toSuper Y) :
    Realized (ambient V W) (Y.right V.vacuum) := by
  intro n a
  apply TensorProduct.ext'
  intro x y
  change mode (TensorVA.tenY V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    (V.vacuum ⊗ₜ[ℂ] Y.op (-1) a W.vacuum)) n (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] Y.op n a y
  erw [← hy n a]
  exact tenY_right_unit_even V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
    (DSMor.mem_parity_zero_toSuper W.toPreVertexAlgebra _) x y (-n - 1)

variable (ε : N →ₗ[ℂ] ℂ) (hk : k + D.h ≠ 0)

local notation "U" => affineVOA D k hk
local notation "A" => universal D k
local notation "S" => CurrentLength.symbols D k J ε

theorem symbols_left :
    CurrentSymbols J S (ambient U W) ((A).left W.vacuum) := by
  have e := left_realized k U W A (universal_realized D k hk)
  refine ⟨e, ?_⟩
  intro x n v r hv i
  have h := e (-i - 1) x
  rw [mode_apply, show -(-i - 1) - 1 = i by omega] at h
  erw [h, Nat.add_comm 1, LeadingSymbol.seriesCoeff]
  split
  · rename_i hi
    have eq := negative D k J ε x i.toNat hv
    rw [Int.toNat_of_nonneg hi] at eq
    exact eq
  · rw [zero_mul]
    obtain ⟨_, hp⟩ := positive D k J ε (-i - 1) (by omega) x hv
    exact presents_raise D k J ε hp

theorem symbols_right (hy : Realized W.toPreVertexAlgebra.toSuper Y) :
    CurrentSymbols 0 S (ambient U W) (Y.right (vacuumA D k)) := by
  have e := right_realized U W Y hy
  refine ⟨e, ?_⟩
  intro x n v r hv i
  have h := e (-i - 1) x
  rw [mode_apply, show -(-i - 1) - 1 = i by omega] at h
  erw [h, Nat.add_comm 1]
  have h0 : LeadingSymbol.seriesCoeff (0 : PowerSeries R) i = 0 := by
    simp [LeadingSymbol.seriesCoeff]
  rw [LinearMap.zero_apply, h0, zero_mul]
  obtain ⟨_, hp⟩ := second D k J ε (Y.op (-i - 1) x) hv
  exact presents_raise D k J ε hp

theorem stress_symbol (hy : Realized W.toPreVertexAlgebra.toSuper Y)
    (hω : W.conformalVector = sugawara D Y) :
    (S).Represents (ambient U W) 2 (cosetOmega D U W A Y)
      (((2 * (k + D.h))⁻¹ - (2 * (k + l + D.h))⁻¹) • CurrentInvariants.quadratic D J) := by
  rw [cosetOmega_eq D U W A Y (universal_sugawara D k) hω]
  exact symbols_difference D J S _ _ _ (ambient_translation U W) (ambient_even U W)
    (tensor_commutes A Y) (symbols_left D k J W ε hk) (symbols_right D k J W Y ε hk hy)

theorem cubic_symbol (t : InvariantCubic 𝔤)
    (hy : Realized W.toPreVertexAlgebra.toSuper Y) :
    (S).Represents (ambient U W) 3
      (cubic D t ((A).left W.vacuum) (Y.right (vacuumA D k)))
      ((l * (2 * l + D.h) * (l + D.h)) • CurrentInvariants.cubic D t J) :=
  symbols_cubic D J S _ (ambient_translation U W) (ambient_even U W) _ _ t
    (symbols_left D k J W ε hk) (symbols_right D k J W Y ε hk hy)

end
end VOA.AffineGeneral.VacuumCurrents
