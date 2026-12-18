/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.Sl2SemiInfiniteGhosts

/-!
# The modes of `a ⊗ 𝟙` and `𝟙 ⊗ b` on pure tensors

In the tensor product `TensorVA.tensorSVA V G` of two super vertex algebras, a state `a ⊗ 𝟙` of
the first factor acts on a pure tensor through its modes in `V` (`mode_left_tmul`), and a state
`𝟙 ⊗ b` of the second factor acts without a sign on a pure tensor whose first factor is the
vacuum (`mode_right_tmul`).  These are the mode forms of `Sl2SemiInfinite.tenY_left_unit` and
`Sl2SemiInfinite.tenY_right_unit`.

## Main declarations

* `TensorVA.mode_left_tmul`, `TensorVA.mode_right_tmul`.
-/

namespace VOA.TensorVA

open Sl2SemiInfinite
open scoped TensorProduct

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : SuperVertexAlgebra A) (G : SuperVertexAlgebra B)
  (hV : ParityCompatible V) (hG : ParityCompatible G) (hg : TensorGradingHyp V G)

/-- The modes of a state of the first factor on a pure tensor. -/
theorem mode_left_tmul (a x : A) (y : B) (m : ℤ) :
    mode ((tensorSVA V G hV hG hg).Y (a ⊗ₜ[ℂ] G.vacuum)) m (x ⊗ₜ[ℂ] y) =
      mode (V.Y a) m x ⊗ₜ[ℂ] y := by
  rw [mode_apply, mode_apply]
  exact tenY_left_unit V G a x y _

/-- The modes of a state of the second factor on a pure tensor with the vacuum. -/
theorem mode_right_tmul (b y : B) (m : ℤ) :
    mode ((tensorSVA V G hV hG hg).Y (V.vacuum ⊗ₜ[ℂ] b)) m (V.vacuum ⊗ₜ[ℂ] y) =
      V.vacuum ⊗ₜ[ℂ] mode (G.Y b) m y := by
  rw [mode_apply, mode_apply]
  exact tenY_right_unit V G b y _

end VOA.TensorVA
