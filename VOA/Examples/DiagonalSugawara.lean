/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.AffineTensorConformal

/-!
# Diagonal Sugawara subtraction on current invariants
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

/-- Compatibility of a current action with the state-field map. -/
def Realized (U : SuperVertexAlgebra M) (A : VacuumCurrents κ k U.vacuum) : Prop :=
  ∀ n x, mode (U.Y (A.op (-1) x U.vacuum)) n = A.op n x

variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : VacuumCurrents κ k V.vacuum) (B : VacuumCurrents κ l W.vacuum)

theorem tensor_realized (ha : Realized V.toPreVertexAlgebra.toSuper A)
    (hb : Realized W.toPreVertexAlgebra.toSuper B) :
    Realized (ambient V W) (A.tensor B) := by
  intro n x
  change mode (TensorVA.tenY _ _ ((A.tensor B).op (-1) x (V.vacuum ⊗ₜ[ℂ] W.vacuum))) n = _
  rw [tensor_tmul, map_add, mode_add]
  apply TensorProduct.ext'
  intro a b
  erw [LinearMap.add_apply, tensor_tmul A B n x a b, ← ha n x, ← hb n x]
  exact congrArg₂ (· + ·)
    (tenY_left_unit V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      _ a b (-n - 1))
    (tenY_right_unit_even V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (DSMor.mem_parity_zero_toSuper W.toPreVertexAlgebra _) a b (-n - 1))

theorem universal_realized [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0) :
    Realized (affineVOA D k hk).toPreVertexAlgebra.toSuper (universal D k) := by
  intro n x
  rw [← universal_modes D k hk, ← universal_modes D k hk]
  have h := ((affineVOA D k hk).creation (currentState D k x)).1
  change mode ((affineVOA D k hk).Y (mode ((affineVOA D k hk).Y (currentState D k x))
    (-1) (affineVOA D k hk).vacuum)) n = _
  rw [h]
  rfl

theorem simple_realized [FiniteDimensional ℂ 𝔤] (k : ℂ) (hk : k + D.h ≠ 0) :
    Realized (simpleVOA D k hk).toPreVertexAlgebra.toSuper (simple D k hk) := by
  intro n x
  have h := ((simpleVOA D k hk).creation (simpleCurrentState D k hk x)).1
  change mode ((simpleVOA D k hk).Y (mode ((simpleVOA D k hk).Y (simpleCurrentState D k hk x))
    (-1) (simpleVOA D k hk).vacuum)) n = _
  rw [h]
  rfl

/-- The quadratic current vector in the dual-basis convention. -/
def sugawara (C : VacuumCurrents κ k v) : M :=
  (2 * (k + D.h))⁻¹ • ∑ i, C.op (-1) (D.basis i) (C.op (-1) (D.dual i) v)

private theorem swap_zero (U : SuperVertexAlgebra M) (H : TranslationCovariant U)
    (he : ∀ a, a ∈ U.parity 0) (a b : M)
    (hz : ∀ n : ℤ, 0 ≤ n → mode (U.Y a) n b = 0) (n : ℤ) (hn : 0 ≤ n) :
    mode (U.Y b) n a = 0 := by
  have h := H.mode_commutator_bound (he a) (he b) 0
    (fun j _ => hz j (Int.natCast_nonneg j)) (-1) n
  simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty,
    sub_eq_zero] at h
  have hv := congrArg (fun f : End ℂ M => f U.vacuum) h
  simpa only [Module.End.mul_apply, (U.creation _).2 n hn, (U.creation _).1,
    map_zero] using hv.symm

/-- All nonnegative modes of the quadratic vector kill current invariants. -/
theorem sugawara_zero (U : SuperVertexAlgebra M) (H : TranslationCovariant U)
    (he : ∀ a, a ∈ U.parity 0) (C : VacuumCurrents κ k U.vacuum)
    (hr : Realized U C) {u : M} (hu : u ∈ C.invariants) (n : ℤ) (hn : 0 ≤ n) :
    mode (U.Y (sugawara D C)) n u = 0 := by
  apply swap_zero U H he u _ _ n hn
  intro m hm
  have move (x : 𝔤) (b : M) :
      mode (U.Y u) m (C.op (-1) x b) = C.op (-1) x (mode (U.Y u) m b) := by
    have h := H.mode_commutator_bound (he (C.op (-1) x U.vacuum)) (he u) 0
      (fun j _ => by rw [hr j x]; exact hu j (Int.natCast_nonneg j) x) (-1) m
    simp only [koszul_zero_left, one_smul, Finset.range_zero, Finset.sum_empty,
      sub_eq_zero, hr (-1) x] at h
    exact congrArg (fun f : End ℂ M => f b) h.symm
  simp only [sugawara, map_smul, map_sum, move, (U.creation u).2 m hm,
    map_zero, Finset.sum_const_zero, smul_zero]

/-- The difference of the ambient and diagonal conformal vectors. -/
def cosetOmega : M ⊗[ℂ] N := tensorConformal V W - sugawara D (A.tensor B)

theorem coset_mode (ha : Realized V.toPreVertexAlgebra.toSuper A)
    (hb : Realized W.toPreVertexAlgebra.toSuper B)
    {u : M ⊗[ℂ] N} (hu : u ∈ (A.tensor B).invariants) (n : ℤ) (hn : -1 ≤ n) :
    mode ((ambient V W).Y (cosetOmega D V W A B)) (n + 1) u = ambientL V W n u := by
  erw [cosetOmega, map_sub, mode_sub, LinearMap.sub_apply,
    sugawara_zero D _ (ambient_translation V W) (ambient_even V W) _
      (tensor_realized V W A B ha hb) hu (n + 1) (by omega), sub_zero]
  exact congrArg (fun f : End ℂ (M ⊗[ℂ] N) => f u) (tensorConformal_mode V W (n + 1))

end
end VOA.AffineGeneral.VacuumCurrents
