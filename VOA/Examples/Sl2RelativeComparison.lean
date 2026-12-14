/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2DualCurrent
import VOA.Examples.Sl2RelativeBridge
import VOA.Examples.Sl2SugawaraKernel
import VOA.Examples.Sl2CosetConcreteTensorConformal

/-!
# An arbitrary affine sl₂ action and the complementary vacuum algebra

The cochain maps and the homotopy use no simplicity hypothesis on V or
its commutant. The auxiliary input can be any nonzero ordinary VOA whose
conformal vector equals the Sugawara vector of its action.
-/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete
open VOA.RelativeCochain VOA.RelativeCochain.Spectral
open scoped TensorProduct
noncomputable section

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem mode_sum (V : SuperVertexAlgebra M) (W : SuperVertexAlgebra N)
    (x : M) (y : N) (hy : y ∈ W.parity 0) :
    mode (TensorVA.tenY V W (x ⊗ₜ[ℂ] W.vacuum + V.vacuum ⊗ₜ[ℂ] y)) 1 =
      total (mode (V.Y x) 1) (mode (W.Y y) 1) := by
  apply TensorProduct.ext'
  intro a b
  rw [map_add, mode_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·) (tenY_left_unit V W x a b (-1-1))
    (tenY_right_unit_even V W hy a b (-1-1))

def auxiliary (W : VertexOperatorAlgebra N) (hw : W.vacuum ≠ 0) : Ground ℂ N Empty :=
  groundOfGrading W.toPreVertexAlgebra.toSuper (voaNatSupported W) hw
    (fun e => nomatch e) (by
      intro x hx _
      change x ∈ W.toPreVertexAlgebra.gradingC 0 at hx
      rw [← show ((0 : ℤ) : ℂ) = 0 by simp, PreVertexAlgebra.gradingC_intCast,
        W.vacuum_grade] at hx
      exact hx)

theorem auxiliary_energy (W : VertexOperatorAlgebra N) (hw : W.vacuum ≠ 0) :
    mode (W.Y W.conformalVector) 1 = (auxiliary W hw).H := by
  classical
  let U := W.toPreVertexAlgebra.toSuper
  let := U.isInternal.chooseDecomposition _
  apply LinearMap.ext
  intro x
  obtain ⟨s,hs,_⟩ := exists_sum_homogProj U.grading x
  rw [← hs, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have h := homogProj_mem U.grading d x
  exact (voa_L0_complex_grading W d _ h).trans (wt_act U d _ h).symm

variable {V : SuperVertexAlgebra M} {k l : ℂ} (A : TranslatedAffineSl2Action V k)
  (W : VertexOperatorAlgebra N) (B : TranslatedAffineSl2Action W.toPreVertexAlgebra.toSuper l)
  (hv : TensorVA.ParityCompatible V) (hn : DSMor.NatSupported V.grading)
  (hw : W.vacuum ≠ 0) (hl : k + l = -4)
  (hb : sugawaraState B.toAffineSl2Action = W.conformalVector)
  (hk : Sl2Sugawara.Nonresonant k)

theorem regular (hn : DSMor.NatSupported V.grading) (hk : Sl2Sugawara.Nonresonant k) :
    Regular (Sl2Sugawara.energy A.toAffineSl2Action) where
  zero x h := by
    apply (Sl2Sugawara.energy_zero_iff _ A.translation hk hn x).mpr
    apply (Sl2Sugawara.generalized_zero_iff _ A.translation hk hn x).mp
    exact ⟨2, by rw [pow_two, Module.End.mul_apply]; exact h⟩
  negative m hm x h := by
    have h' := eq_neg_of_add_eq_zero_left h
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul] at h'
    exact (smul_eq_zero.mp (Sl2Sugawara.eigen_nonpos_all _ A.translation hk hn h').2).resolve_left
      (Nat.cast_ne_zero.mpr hm)

local notation "U" => W.toPreVertexAlgebra.toSuper
local notation "par" => voaParityCompatible W
local notation "ten" => DSMor.tensorGradingHyp_of_natSupported V U hn (voaNatSupported W)
local notation "M₁" => TensorVA.tensorSVA V U hv par ten
local notation "D" => tensorTranslatedAffineActionAt A B hv par ten (-4) hl
local notation "hp" => parityCompatible_tensorSVA V U hv par ten
local notation "hg" => DSMor.tensorGradingHyp_of_natSupported M₁ sl2GhostSVA
  (natSupported_tensorSVA V U hv par ten hn (voaNatSupported W)) natSupported_sl2GhostSVA
local notation "C" => rel D hp hg
local notation "S" => cosetSubspace A.toAffineSl2Action
local notation "ι₀" => vacuumMap A B hv par ten hl
local notation "realiz" => model A B hv par ten hl hg (auxiliary W hw) rfl
local notation "F" => auxiliaryCosetToRelativeCohomology A B hv par ten hl hg

section
variable (h₀ : k + 2 ≠ 0)
local notation "P" => normalized A B hv par ten hl h₀
local notation "g₀" => G D hp hg P

include hb in
theorem energy_identity : (realiz).Identity (Sl2Sugawara.energy A.toAffineSl2Action) g₀ := by
  intro x
  have e := embedded_energy D hp hg P x
  rw [semiInfiniteBRSTComplex_Q, DualCurrent.charge, normalized_quad, hb] at e
  change _ = mode (TensorVA.tenY M₁ sl2GhostSVA
    ((sugawaraState A.toAffineSl2Action ⊗ₜ[ℂ] W.vacuum + V.vacuum ⊗ₜ[ℂ]
      W.conformalVector) ⊗ₜ[ℂ] sl2GhostSVA.vacuum + (M₁).vacuum ⊗ₜ[ℂ] stress)) 1 x.val at e
  rw [mode_sum _ _ _ _ stress_even, show mode (sl2GhostSVA.Y stress) 1 = ghosts.H from
    stress_energy] at e
  have h := mode_sum V U (sugawaraState A.toAffineSl2Action) W.conformalVector
    (DSMor.mem_parity_zero_toSuper W.toPreVertexAlgebra _)
  rw [show mode ((U).Y W.conformalVector) 1 = (auxiliary W hw).H from
    auxiliary_energy W hw] at h
  change mode ((M₁).Y (sugawaraState A.toAffineSl2Action ⊗ₜ[ℂ] W.vacuum +
    V.vacuum ⊗ₜ[ℂ] W.conformalVector)) 1 = _ at h
  rw [h] at e
  exact e

/-- A version for a special level, conditional on the operator on this
particular matter representation. It does not require arithmetic nonresonance. -/
def spectralDeformation (hj : Regular (Sl2Sugawara.energy A.toAffineSl2Action))
    (hs : ∀ x, Sl2Sugawara.energy A.toAffineSl2Action x = 0 ↔ x ∈ S) :
    Retraction C ι₀ :=
  (realiz).contraction hj hs (lower D hp hg P)
    (energy_identity A W B hv hn hw hl hb h₀) (local_energy D hp hg P)

end

/-- The comparison is induced by the specified vacuum insertion. -/
def deformation : Retraction C ι₀ :=
  spectralDeformation A W B hv hn hw hl hb hk.ne (regular A hn hk)
    (Sl2Sugawara.energy_zero_iff A.toAffineSl2Action A.translation hk hn)

include hb hw hk in
theorem comparison :
    Function.Bijective F ∧
    Function.Bijective (fun x : S =>
      (vacuumInclusion A B hv par ten hl hg).HMap 0 (classOf x)) ∧
    (∀ j : ℤ, j ≠ 0 → Subsingleton ((C).Cohomology j)) ∧
    (∀ x, (C).d x = 0 → ∃! v : S, ∃ y, (C).d y = x - ι₀ v) := by
  let r := deformation A W B hv hn hw hl hb hk
  have z := closed A B hv par ten hl hg
  exact ⟨(r.totalEquiv z).bijective, r.zero_bijective (degree A B hv par ten hl) z,
    fun j hj => ((C).isAcyclicAt_iff_subsingleton j).mp (r.acyclic hj),
    fun x hx => r.representatives hx⟩

end
end VOA.RelativeEnergy
