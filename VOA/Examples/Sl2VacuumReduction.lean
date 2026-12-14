/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2RelativeComparison
import VOA.Examples.Sl2RelativeProducts

/-! # The complementary universal vacuum and the conformal boundary -/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete AffineSl2GeneralRigidity
open VOA.RelativeCochain.Spectral
open scoped TensorProduct
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {V : SuperVertexAlgebra M} {k l : ℂ} (A : TranslatedAffineSl2Action V k)
  (hv : TensorVA.ParityCompatible V) (hn : DSMor.NatSupported V.grading)

section
variable (W : VertexOperatorAlgebra N)
  (B : TranslatedAffineSl2Action W.toPreVertexAlgebra.toSuper l)
  (hl : k + l = -4) (hk : k + 2 ≠ 0)
  (hb : sugawaraState B.toAffineSl2Action = W.conformalVector)

local notation "U" => W.toPreVertexAlgebra.toSuper
local notation "par" => voaParityCompatible W
local notation "ten" => DSMor.tensorGradingHyp_of_natSupported V U hn (voaNatSupported W)
local notation "M₁" => TensorVA.tensorSVA V U hv par ten
local notation "D" => tensorTranslatedAffineActionAt A B hv par ten (-4) hl
local notation "hp" => parityCompatible_tensorSVA V U hv par ten
local notation "hg" => DSMor.tensorGradingHyp_of_natSupported M₁ sl2GhostSVA
  (natSupported_tensorSVA V U hv par ten hn (voaNatSupported W)) natSupported_sl2GhostSVA

include hk hb in
/-- For any choice of ambient state ω the difference is relatively exact,
with a primitive in ghost degree -1. This only needs noncriticality. -/
theorem conformal_difference (ω : M) :
    ∃ y ∈ relativeGhostGrading (D).toAffineSl2Action (-1),
      (relativeQ D hp hg y).val =
        ((ω ⊗ₜ[ℂ] W.vacuum + V.vacuum ⊗ₜ[ℂ] W.conformalVector) ⊗ₜ[ℂ] sl2GhostSVA.vacuum +
          (M₁).vacuum ⊗ₜ[ℂ] stress) -
        ((ω - sugawaraState A.toAffineSl2Action) ⊗ₜ[ℂ] W.vacuum) ⊗ₜ[ℂ] sl2GhostSVA.vacuum := by
  let p := normalized A B hv par ten hl hk
  refine ⟨⟨p.primitive, DualCurrent.relative D hp hg p⟩, p.degree, p.charge.trans ?_⟩
  unfold p
  rw [normalized_quad, hb, show (U).vacuum = W.vacuum from rfl]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul]
  abel
end

variable (hk : Sl2Sugawara.Nonresonant k)

def complement (k : ℂ) := -k-4

theorem sum_complement (k : ℂ) : k + complement k = -4 := by unfold complement; ring

theorem noncritical_complement (h : Sl2Sugawara.Nonresonant k) : complement k + 2 ≠ 0 := by
  rw [show complement k + 2 = -(k+2) by unfold complement; ring]
  exact neg_ne_zero.mpr h.ne

local notation "l₀" => complement k
local notation "hl₀" => noncritical_complement hk
local notation "B₀" => universalAction l₀ hl₀
local notation "U₀" => universalSVA l₀ hl₀
local notation "hp" => universalParityCompatible l₀ hl₀
local notation "hu" => universalNatSupported l₀ hl₀
local notation "ten" => DSMor.tensorGradingHyp_of_natSupported V U₀ hn hu
local notation "M₁" => TensorVA.tensorSVA V U₀ hv hp ten
local notation "D" => tensorTranslatedAffineActionAt A B₀ hv hp ten (-4) (sum_complement k)
local notation "pg" => parityCompatible_tensorSVA V U₀ hv hp ten
local notation "hg" => DSMor.tensorGradingHyp_of_natSupported M₁ sl2GhostSVA
  (natSupported_tensorSVA V U₀ hv hp ten hn hu) natSupported_sl2GhostSVA

/-- No condition that the currents on V factor through a particular quotient. -/
theorem universal_comparison :
    Function.Bijective (auxiliaryCosetToRelativeCohomology A B₀ hv hp ten (sum_complement k) hg) ∧
    Function.Bijective (fun x : cosetSubspace A.toAffineSl2Action =>
      (vacuumInclusion A B₀ hv hp ten (sum_complement k) hg).HMap 0 (classOf x)) ∧
    (∀ j : ℤ, j ≠ 0 → Subsingleton ((rel D pg hg).Cohomology j)) :=
  let h := comparison A (universal l₀ hl₀) B₀ hv hn (universalVacuum_ne_zero l₀ hl₀)
    (sum_complement k) (universalAction_sugawara l₀ hl₀) hk
  ⟨h.1, h.2.1, h.2.2.1⟩

end
end VOA.RelativeEnergy
