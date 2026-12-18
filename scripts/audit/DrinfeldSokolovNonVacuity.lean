/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
/-
Non-vacuity witness for the Drinfeld–Sokolov reduction of `V^ℓ(𝔰𝔩_N)` (audit probe; not part of
`lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met.  The headline
`DSSln.exists_dsCohEquivW` assumes `ℓ + h∨ ≠ 0`, `α + 1 ≠ 0` and `ℓ + N − 1 = α`.  It is
instantiated here at level `ℓ = 0` and `α = N − 1`, for every `N = n + 2`, with every hypothesis
discharged by a closed proof, so that its conclusion is reached unconditionally for every `N`.
This rules out an unsatisfiable hypothesis bundle.  It does not certify the strength of the
conclusion.

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/DrinfeldSokolovNonVacuity.lean
-/
import VOA.Examples.DSSlnWAlgebra

namespace VOA.DrinfeldSokolovNonVacuity

open DSSln

/-- The level `0` is not critical: `0 + h∨ ≠ 0` for `𝔰𝔩_{n+2}`. -/
theorem level_zero_ne (n : ℕ) : (0 : ℂ) + (slD n).h ≠ 0 := by
  rw [slD_h, zero_add]
  exact_mod_cast (show n + 2 ≠ 0 by omega)

/-- The parameter `α = n + 1` satisfies `α + 1 ≠ 0`. -/
theorem parameter_ne (n : ℕ) : (n : ℂ) + 1 + 1 ≠ 0 := by
  exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)

/-- **Witness.** For every `N = n + 2`, the Drinfeld–Sokolov reduction of `V⁰(𝔰𝔩_N)` is the
Miura algebra `W_N` at `α = N − 1`. -/
theorem reduction_level_zero (n : ℕ) :
    ∃ e : (dsDifferential n 0 (level_zero_ne n)).Coh ≃ₗ[ℂ]
        ModeCommutant.commutant (Miura.algebra ((n : ℂ) + 1) (parameter_ne n) (n + 2))
          {Miura.genS ((n : ℂ) + 1) (parameter_ne n) (n + 2) 1},
      e (dsDifferential n 0 (level_zero_ne n)).vacuum =
          (Miura.wAlgebra ((n : ℂ) + 1) (parameter_ne n) (n + 2) (by omega)).vacuum ∧
      ∀ a m b, e ((dsDifferential n 0 (level_zero_ne n)).smul a m b) =
        (Miura.wAlgebra ((n : ℂ) + 1) (parameter_ne n) (n + 2) (by omega)).smul (e a) m (e b) :=
  exists_dsCohEquivW n 0 (level_zero_ne n) ((n : ℂ) + 1) (parameter_ne n) (by ring)

end VOA.DrinfeldSokolovNonVacuity

#print axioms VOA.DrinfeldSokolovNonVacuity.reduction_level_zero
