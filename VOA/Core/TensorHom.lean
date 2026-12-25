/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.TensorVOA

/-!
# Tensoring a homomorphism of vertex superalgebras with the identity

Let `f : A → A'` be a linear map between the spaces of two vertex superalgebras `V` and `V'`
that preserves all products and the parity.  Then `f ⊗ 1 : A ⊗ B → A' ⊗ B` preserves all
products of the tensor products `V ⊗ W` and `V' ⊗ W` (`TensorVA.rTensor_tenY`).

A vertex superalgebra that is purely even is parity compatible, as the tensor product asks for
(`TensorVA.parityCompatible_of_parity_zero_eq_top`).

## Main declarations

* `TensorVA.parityCompatible_of_parity_zero_eq_top`.
* `TensorVA.rTensor_rawCoeff`, **`TensorVA.rTensor_tenY`** — `f ⊗ 1` preserves products.
-/

namespace VOA

namespace TensorVA

open scoped TensorProduct
open Module (End)

variable {A A' B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A']
  [AddCommGroup B] [Module ℂ B]

/-- **A purely even vertex superalgebra is parity compatible**: its parity involution is the
identity. -/
theorem parityCompatible_of_parity_zero_eq_top (V : SuperVertexAlgebra A)
    (hV : V.parity 0 = ⊤) : ParityCompatible V := by
  intro h u hu
  have hu0 : u ∈ (parGr V).parity 0 := by
    change u ∈ V.parity 0
    rw [hV]
    exact Submodule.mem_top
  rw [(parGr V).parityInvol_homog hu0, parSign_zero, one_smul]
  exact hu

section Hom

variable (V : SuperVertexAlgebra A) (V' : SuperVertexAlgebra A') (W : SuperVertexAlgebra B)
  (f : A →ₗ[ℂ] A')

/-- `f ⊗ 1` intertwines the sign-free tensor coefficients, if `f` preserves all products. -/
theorem rTensor_rawCoeff (hf : ∀ u s x, f (V.Y u s x) = V'.Y (f u) s (f x)) (a : A) (b : B)
    (s : ℤ) (z : A ⊗[ℂ] B) :
    f.rTensor B (rawCoeff V W a b s z) = rawCoeff V' W (f a) b s (f.rTensor B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [rawCoeff_tmul, LinearMap.rTensor_tmul, rawCoeff_tmul,
      map_finsum _ (raw_support V W a b s x y)]
    exact finsum_congr fun m => by rw [LinearMap.rTensor_tmul, hf]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

/-- A parity-preserving linear map commutes with the parity involutions. -/
theorem parityInvol_comm (hpar : ∀ (p : ZMod 2) (u : A), u ∈ V.parity p → f u ∈ V'.parity p)
    (u : A) : f ((parGr V).parityInvol u) = (parGr V').parityInvol (f u) := by
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := (parGr V).exists_parity_decomp u
  have e₀ : (parGr V').parityInvol (f u₀) = parSign 0 • f u₀ :=
    (parGr V').parityInvol_homog (show f u₀ ∈ (parGr V').parity 0 from hpar 0 u₀ h₀)
  have e₁ : (parGr V').parityInvol (f u₁) = parSign 1 • f u₁ :=
    (parGr V').parityInvol_homog (show f u₁ ∈ (parGr V').parity 1 from hpar 1 u₁ h₁)
  simp only [map_add, (parGr V).parityInvol_homog h₀, (parGr V).parityInvol_homog h₁, e₀, e₁,
    map_smul]

/-- `f ⊗ 1` commutes with the Koszul dressing, if `f` preserves the parity. -/
theorem rTensor_kappaTen
    (hpar : ∀ (p : ZMod 2) (u : A), u ∈ V.parity p → f u ∈ V'.parity p) (q : ZMod 2)
    (z : A ⊗[ℂ] B) :
    f.rTensor B (kappaTen V W q z) = kappaTen V' W q (f.rTensor B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [kappaTen_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, kappaTen_tmul]
    rcases zmod2_cases q with h | h <;> subst h
    · simp only [koszulOp_zero, LinearMap.id_coe, id_eq]
    · rw [koszulOp_one, koszulOp_one, parityInvol_comm V V' f hpar]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

/-- **`f ⊗ 1` preserves all products of the tensor product**, if `f` preserves all products
and the parity:
`(f ⊗ 1)(u₍ₙ₎z) = ((f ⊗ 1)u)₍ₙ₎((f ⊗ 1)z)`, stated for every coefficient of the vertex
operators. -/
theorem rTensor_tenY (hf : ∀ u s x, f (V.Y u s x) = V'.Y (f u) s (f x))
    (hpar : ∀ (p : ZMod 2) (u : A), u ∈ V.parity p → f u ∈ V'.parity p)
    (u : A ⊗[ℂ] B) (s : ℤ) (z : A ⊗[ℂ] B) :
    f.rTensor B (tenY V W u s z) = tenY V' W (f.rTensor B u) s (f.rTensor B z) := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, tenY_tmul_apply, tenY_tmul_apply, map_smul, map_add,
      rTensor_rawCoeff V V' W f hf, rTensor_rawCoeff V V' W f hf, map_add, map_sub,
      rTensor_kappaTen V V' W f hpar]
  | add u v hu hv =>
    rw [map_add, map_add, map_add]
    change f.rTensor B ((tenY V W u s + tenY V W v s) z)
      = (tenY V' W (f.rTensor B u) s + tenY V' W (f.rTensor B v) s) (f.rTensor B z)
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hu, hv]

end Hom

end TensorVA

end VOA
