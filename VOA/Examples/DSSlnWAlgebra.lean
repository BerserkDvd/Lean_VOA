/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraCommutant
import VOA.Examples.DSSlnFree

/-!
# The Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` is the Miura algebra `W_N`

For `N = n + 2` and `ℓ + N ≠ 0`, the cohomology of the Drinfeld–Sokolov complex of the universal
affine vertex algebra `V^ℓ(𝔰𝔩_N)` is isomorphic to `W_N = Miura.wAlgebra`, the commutant of the
Heisenberg current `W^(1)` in the Miura algebra of `N` free bosons at the parameter
`α = ℓ + N − 1`: the Miura map induces a linear isomorphism that preserves the vacuum and all the
products (`dsCohEquivW`, `exists_dsCohEquivW`).

The complex is freely generated (`Examples.DSSlnFree`), so this is the general statement
`DSSln.Data.cohEquivW` of `Examples.DSSlnMiuraCommutant`.

## Main declarations

* `DSSln.dsCohEquivW`, `dsCohEquivW_vacuum`, `dsCohEquivW_smul`, `coe_dsCohEquivW`.
* `DSSln.exists_dsCohEquivW` — **the Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` is `W_N`.**
-/

namespace VOA.DSSln

open Miura HeisenbergN

noncomputable section

variable (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)

include hℓ in
theorem alpha_ne : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0 := by
  rw [slD_h] at hℓ
  rw [sub_add_cancel]
  push_cast
  convert hℓ using 1

/-- **The isomorphism from the Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` onto `W_N`**, induced
by the Miura map. -/
def dsCohEquivW : (dsDifferential n ℓ hℓ).Coh ≃ₗ[ℂ]
    ModeCommutant.commutant (Miura.algebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2))
      {Miura.genS (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) 1} :=
  (dsData n ℓ hℓ).cohEquivW (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) (by omega)

/-- The isomorphism is the Miura map. -/
theorem coe_dsCohEquivW (a : (dsDifferential n ℓ hℓ).Coh) :
    ((dsCohEquivW n ℓ hℓ a :
      (Miura.subalgebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2)).carrier) :
        FockN (n + 2)) = (dsData n ℓ hℓ).miuraCoh (dsData_free n ℓ hℓ) a := rfl

/-- The isomorphism takes the vacuum to the vacuum. -/
theorem dsCohEquivW_vacuum :
    dsCohEquivW n ℓ hℓ (dsDifferential n ℓ hℓ).vacuum =
      (Miura.wAlgebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) (by omega)).vacuum :=
  (dsData n ℓ hℓ).cohEquivW_vacuum (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) (by omega)

/-- The isomorphism preserves all the products. -/
theorem dsCohEquivW_smul (a : (dsDifferential n ℓ hℓ).Coh) (m : ℤ)
    (b : (dsDifferential n ℓ hℓ).Coh) :
    dsCohEquivW n ℓ hℓ ((dsDifferential n ℓ hℓ).smul a m b) =
      (Miura.wAlgebra (ℓ + ((n + 2 : ℕ) : ℂ) - 1) (alpha_ne n ℓ hℓ) (n + 2) (by omega)).smul
        (dsCohEquivW n ℓ hℓ a) m (dsCohEquivW n ℓ hℓ b) :=
  (dsData n ℓ hℓ).cohEquivW_smul (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) (by omega) a m b

/-- **The Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` is the Miura algebra `W_N`**, `N = n + 2`,
`ℓ + N ≠ 0`, for a parameter `α` given with a proof of `α = ℓ + N − 1`: a linear isomorphism
from the cohomology onto the commutant of `W^(1)` in the Miura algebra that preserves the vacuum
and all the products. -/
theorem exists_dsCohEquivW (α : ℂ) (hα : α + 1 ≠ 0) (h : ℓ + (n : ℂ) + 1 = α) :
    ∃ e : (dsDifferential n ℓ hℓ).Coh ≃ₗ[ℂ]
        ModeCommutant.commutant (Miura.algebra α hα (n + 2)) {Miura.genS α hα (n + 2) 1},
      e (dsDifferential n ℓ hℓ).vacuum = (Miura.wAlgebra α hα (n + 2) (by omega)).vacuum ∧
      ∀ a m b, e ((dsDifferential n ℓ hℓ).smul a m b) =
        (Miura.wAlgebra α hα (n + 2) (by omega)).smul (e a) m (e b) := by
  have e : α = ℓ + ((n + 2 : ℕ) : ℂ) - 1 := by
    rw [← h]
    push_cast
    ring
  clear h
  subst e
  exact ⟨dsCohEquivW n ℓ hℓ, dsCohEquivW_vacuum n ℓ hℓ, dsCohEquivW_smul n ℓ hℓ⟩

end

end VOA.DSSln
