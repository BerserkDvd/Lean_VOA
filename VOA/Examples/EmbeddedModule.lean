/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.EvenJacobi

/-!
# Modules inside a vertex superalgebra

Let `V` be a vertex operator algebra, `Ω` a vertex superalgebra with a translation operator, and
`j : V → Ω` a linear map with even values that preserves the vacuum and the products.  Let
`ε : X → Ω` be an injective linear map whose image is stable under the modes of the states `j(a)`,

  `ε(a₍ₙ₎x) = j(a)₍ₙ₎ ε(x)`.

Then `X` with these operators `a₍ₙ₎` is a weak module of `V` (`WeakModule.ofEmbedding`): the Jacobi
identity is that of the even states of `Ω`.

In the square-zero extension `V ⊕ M` of `V` by a module `M` (`Modules.SquareZero`) this gives back
the module `M`.  It is used for the products of a coset with the vectors of a tensor product
(`Examples.TypeACosetWeylModule`).

## Main declarations

* **`WeakModule.ofEmbedding`**, `WeakModule.ofEmbedding_mode`.
-/

namespace VOA.WeakModule

open Sl2SemiInfinite
open Module (End)
open Finset (range)

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}
  {A : Type*} [AddCommGroup A] [Module ℂ A] {Ω : SuperVertexAlgebra A}
  {X : Type*} [AddCommGroup X] [Module ℂ X] (H : TranslationCovariant Ω) {j : 𝒱 →ₗ[ℂ] A}
  (hj : j W.vacuum = Ω.vacuum) (heven : ∀ a, j a ∈ Ω.parity 0)
  (hmode : ∀ a n b, j (mode (W.Y a) n b) = mode (Ω.Y (j a)) n (j b))
  {ε : X →ₗ[ℂ] A} (hε : Function.Injective ε) (act : ℤ → 𝒱 →ₗ[ℂ] End ℂ X)
  (hact : ∀ n a x, ε (act n a x) = mode (Ω.Y (j a)) n (ε x))

/-- The operators of a family of modes as fields. -/
def fieldsOfModes : 𝒱 →ₗ[ℂ] (End ℂ X)⟦z^±⟧ where
  toFun a := fun e => act (-e - 1) a
  map_add' a b := by
    funext e
    exact map_add _ a b
  map_smul' c a := by
    funext e
    exact map_smul _ c a

theorem mode_fieldsOfModes (a : 𝒱) (n : ℤ) : mode (fieldsOfModes act a) n = act n a := by
  refine LinearMap.ext fun x => ?_
  rw [mode_apply]
  change act (-(-n - 1) - 1) a x = _
  rw [show -(-n - 1) - 1 = n by ring]

/-- **A module inside a vertex superalgebra**: a vector space `X` with operators `a₍ₙ₎` for the
states `a` of `V`, and an injective map `ε` to a vertex superalgebra that takes them to the modes of
the images of the states. -/
def ofEmbedding : WeakModule W X :=
  ofJacobiSum (fieldsOfModes act)
    (by
      apply FormalDist.ext
      intro e
      refine LinearMap.ext fun x => hε ?_
      have h1 := hact (-e - 1) W.vacuum x
      rw [hj, Ω.vacuum_Y, mode_apply, show -(-e - 1) - 1 = e by ring] at h1
      refine h1.trans ?_
      rw [FormalDist.one_apply, FormalDist.one_apply]
      split_ifs
      · rfl
      · exact (map_zero ε).symm)
    (fun a x => by
      obtain ⟨N, hN⟩ := Ω.regularity (j a) (ε x)
      exact ⟨N, fun n hn => hε (by rw [mode_fieldsOfModes, hact, hN n hn, map_zero])⟩)
    (fun a b x ℓ m n => by
      obtain ⟨I₀, h⟩ := H.even_jacobi_sum (heven a) (heven b) (ε x) ℓ m n
      refine ⟨I₀, fun I hI J hJ => hε ?_⟩
      have h1 := h I hI J hJ
      simp only [mode_fieldsOfModes, map_sum, map_smul, map_sub, hact, hmode]
      exact h1)

/-- The modes of the module are the given operators. -/
theorem ofEmbedding_mode (a : 𝒱) (n : ℤ) :
    mode ((ofEmbedding H hj heven hmode hε act hact).YM a) n = act n a :=
  mode_fieldsOfModes act a n

end VOA.WeakModule
