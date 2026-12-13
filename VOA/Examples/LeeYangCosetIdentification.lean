/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.LeeYangCosetNull
import VOA.Examples.LeeYangTransferAssemblySimple

/-!
# The diagonal Lee–Yang coset

The commutant of the diagonal nonnegative current modes on the simple
affine factors of levels -4/3 and 1 is the simple Virasoro VOA at -22/5.
The isomorphism is unique among conformal VOA isomorphisms. Its existence
also gives injectivity of the coset map to BRST cohomology.

This is the (2,5) instance of the admissible diagonal coset construction.
See Kac and Wakimoto, *Branching functions for winding subalgebras and tensor
products* (1990), and Arakawa, Creutzig and Linshaw, *W-algebras as coset
vertex algebras*, Main Theorem 1. Here the proof uses current modes and
the weight-four relation directly.
-/

namespace VOA.LeeYangTransferAssembly

open Sl2CosetConcrete VirModule VirSimple LeeYang

noncomputable section

/-- Identification of the full diagonal commutant, with uniqueness. -/
theorem existsUnique_cosetEquiv :
    ∃! e : CosetSpace ≃ₗ[ℂ] LeeYangSpace,
      IsVOAHom cosetVOA (virasoroSimple leeYangC) e.toLinearMap ∧
      e cosetVOA.conformalVector = (virasoroSimple leeYangC).conformalVector := by
  have hv : cosetVOA.vacuum ≠ 0 := fun h =>
    abVacuum_ne_zero (congrArg Subtype.val h)
  exact LeeYangRecognition.identify hv coset_level_four_null rfl

/-- Supply the identification required by the coset transfer construction. -/
def cosetIdentification : CosetIdentification where
  equiv := existsUnique_cosetEquiv.exists.choose
  hom := existsUnique_cosetEquiv.exists.choose_spec.1
  conformal := existsUnique_cosetEquiv.exists.choose_spec.2

theorem coset_simple : cosetVOA.IsSimple := cosetIdentification.coset_isSimple

theorem coset_injective : Function.Injective leeYangCosetToH0 :=
  cosetIdentification.cosetToH0_injective

end
end VOA.LeeYangTransferAssembly
