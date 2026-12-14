/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Core.RelativeProducts
import VOA.Examples.Sl2CosetRelativeAuxiliary

/-! # The relative coset map preserves every product and translation -/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite Sl2Coset
open Module (End)
noncomputable section
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : SuperVertexAlgebra M} {W : SuperVertexAlgebra N}

section
variable (A : TranslatedAffineSl2Action V (-4)) (hv : TensorVA.ParityCompatible V)
  (ht : TensorVA.TensorGradingHyp V sl2GhostSVA)

theorem stable : RelativeProducts.Stable (semiInfiniteBRSTComplex A hv ht)
    (relativeCarrier A.toAffineSl2Action) where
  differential _ hx := semiInfiniteQ_mem_relativeCarrier A hv ht hx
  product _ hx _ hy n := relativeCarrier_mode _ A.translation hv ht hx hy n
  parity x hx := by
    rw [mem_relativeCarrier] at hx ⊢
    exact ⟨fun a => RelativeProducts.sign_kernel (V := matterGhostSVA V hv ht)
      (totalCurrentState_even _ a) 0 (hx.1 a),
      fun a => RelativeProducts.sign_kernel (V := matterGhostSVA V hv ht)
      (tensorAntighost_odd a) 0 (hx.2 a)⟩

def relativeMode (n : ℤ) :
    RelativeCohomology A hv ht →ₗ[ℂ] End ℂ (RelativeCohomology A hv ht) :=
  (stable A hv ht).prod n

def translation (x : RelativeCohomology A hv ht) : RelativeCohomology A hv ht :=
  relativeMode A hv ht (-2) x (relativeVacuumClass A hv ht)

end
variable {k l : ℂ} (A : TranslatedAffineSl2Action V k) (B : TranslatedAffineSl2Action W l)
  (hv : TensorVA.ParityCompatible V) (hw : TensorVA.ParityCompatible W)
  (ht : TensorVA.TensorGradingHyp V W) (hl : k + l = -4)
  (hg : TensorVA.TensorGradingHyp (TensorVA.tensorSVA V W hv hw ht) sl2GhostSVA)
local notation "D" => tensorTranslatedAffineActionAt A B hv hw ht (-4) hl
local notation "hp" => parityCompatible_tensorSVA V W hv hw ht
local notation "φ" => auxiliaryCosetToRelativeCohomology A B hv hw ht hl hg
local notation "S" => cosetSubspace A.toAffineSl2Action

theorem map_mode (x y : S) (n : ℤ) :
    φ (cosetMode A.toAffineSl2Action A.translation x n y) =
      relativeMode D hp hg n (φ x) (φ y) := by
  let Z := (cosetToRelativeCycles D hp hg).comp
    (auxiliaryCosetEmbedding A.toAffineSl2Action B.toAffineSl2Action hv hw ht)
  apply congrArg (relativeBoundaries D hp hg).mkQ
    (show Z (cosetMode A.toAffineSl2Action A.translation x n y) =
      (stable D hp hg).productZ n (Z x) (Z y) from
      Subtype.ext (Subtype.ext (auxiliaryCosetToComplex_mode A B hv hw ht hl x y n)))

theorem map_translation (x : S) :
    φ (cosetMode A.toAffineSl2Action A.translation x (-2) (cosetVacuum A.toAffineSl2Action)) =
      translation D hp hg (φ x) :=
  map_mode A B hv hw ht hl hg x (cosetVacuum _) (-2)

end
end VOA.RelativeEnergy
