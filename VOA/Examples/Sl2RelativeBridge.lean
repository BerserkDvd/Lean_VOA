/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.Sl2Transgression

/-! # Relative ghost cohomology in the cochain convention -/

namespace VOA.RelativeEnergy
open Sl2SemiInfinite Sl2Coset
open VOA.RelativeCochain VOA.RelativeCochain.Spectral
open Module (End)
open scoped TensorProduct
noncomputable section
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {V : SuperVertexAlgebra M}
    (A : TranslatedAffineSl2Action V (-4)) (hv : TensorVA.ParityCompatible V)
    (ht : TensorVA.TensorGradingHyp V sl2GhostSVA)

local notation "R" => relativeCarrier A.toAffineSl2Action
local notation "B" => semiInfiniteBRSTComplex A hv ht
local notation "X" => matterGhostSVA V hv ht

/-- A relative coboundary of degree j must have a relative primitive of degree j-1. -/
abbrev rel : ZGradedComplex ℂ where
  carrier := R
  degSub := relativeGhostGrading A.toAffineSl2Action
  d := relativeQ A hv ht
  d_sq := relativeQ_sq A hv ht
  d_deg j := by
    rintro _ ⟨x,hx,rfl⟩
    exact relativeQ_ghost A hv ht j x hx

/-- Even before the contraction the graded group embeds in the full relative quotient. -/
theorem forget_injective (j : ℤ) : Function.Injective (forget (rel A hv ht) j) := by
  let C := rel A hv ht
  let := (relativeGhostGrading_isInternal A.toAffineSl2Action).chooseDecomposition _
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨x,rfl⟩ := (C).mkCoh_surjective j z
  intro h
  let y : LinearMap.ker (C).d := ⟨x.val, x.2.2⟩
  change (boundaries C).mkQ y = 0 at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨a,ha⟩ := h
  change (C).d a = x.val at ha
  rw [(C).mkCoh_eq_zero_iff]
  refine ⟨homogProj (relativeGhostGrading A.toAffineSl2Action) (j-1) a, homogProj_mem _ _ _, ?_⟩
  have e := BRST.homogProj_shift (relativeGhostGrading A.toAffineSl2Action)
    (C).d (BRST.shiftOne ℤ) (relativeQ_ghost A hv ht) (j-1) a
  change homogProj _ (j-1+1) ((C).d a) = _ at e
  rw [sub_add_cancel, ha, homogProj_of_mem _ (show x.val ∈
    relativeGhostGrading A.toAffineSl2Action j from x.2.1)] at e
  exact e.symm

theorem horizontal (x : R) (a : Fin 3) :
    (bzero a).lTensor M x.val = 0 := by
  apply unsigned V
  have h := ((mem_relativeCarrier _ _).mp x.property).2 a
  unfold antighostZero tensorAntighost at h
  rw [tenY_right_unit_field V sl2GhostSVA (bGhost_odd a)] at h
  exact h

variable (P : DualCurrent A.toAffineSl2Action)

/-- The conformal zero mode of the primitive restricts to the relative carrier. -/
def G : End ℂ (rel A hv ht).carrier :=
  (mode ((X).Y P.primitive) 1).restrict (fun _ hx =>
    relativeCarrier_mode _ A.translation hv ht (DualCurrent.relative A hv ht P) hx 1)

theorem lower : Lowers (rel A hv ht) (G A hv ht P) := by
  intro j x hx
  have e := tenY_mem_matterGhostGrading V P.degree
    (show x.val ∈ matterGhostGrading M j from hx) (-1 - 1)
  rw [show (-1 : ℤ) + j = j - 1 by omega] at e
  exact e

theorem embedded_energy (x : R) :
    (energy (rel A hv ht) (G A hv ht P) x).val =
      mode ((X).Y ((B).Q P.primitive)) 1 x.val :=
  cartan B P.odd x.val

theorem local_energy : LocallyFinite (energy (rel A hv ht) (G A hv ht P)) := by
  apply finite_of_embedding (R).subtype (R).subtype_injective (energy (rel A hv ht) (G A hv ht P))
    (mode ((X).Y ((B).Q P.primitive)) 1) (embedded_energy A hv ht P)
  apply finite X
  intro w x hx
  have h := (X).grading_mode _ ((B).Q_wt 2 _ P.weight) _ hx 1
  rw [show (2 : ℂ) + w - ((1 : ℤ) : ℂ) - 1 = w by push_cast; ring] at h
  exact h

/-- The identity in the *relative* boundary space, at state level. -/
theorem conformal_boundary :
    ∃ y : R, (relativeQ A hv ht y).val =
      P.quad ⊗ₜ[ℂ] sl2GhostSVA.vacuum + V.vacuum ⊗ₜ[ℂ] stress :=
  ⟨⟨P.primitive, DualCurrent.relative A hv ht P⟩, P.charge⟩

section Auxiliary
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
  {W : SuperVertexAlgebra N} {k l : ℂ}
  (A₁ : TranslatedAffineSl2Action V k) (A₂ : TranslatedAffineSl2Action W l)
  (hV : TensorVA.ParityCompatible V) (hW : TensorVA.ParityCompatible W)
  (hT : TensorVA.TensorGradingHyp V W) (hL : k + l = -4)
  (hG : TensorVA.TensorGradingHyp (TensorVA.tensorSVA V W hV hW hT) sl2GhostSVA)

local notation "D" => tensorTranslatedAffineActionAt A₁ A₂ hV hW hT (-4) hL
local notation "hc" => parityCompatible_tensorSVA V W hV hW hT
local notation "C" => rel D hc hG
local notation "S" => cosetSubspace A₁.toAffineSl2Action
local notation "I₀" => auxiliaryCosetToRelativeCohomology A₁ A₂ hV hW hT hL hG

def vacuumMap : S →ₗ[ℂ] relativeCarrier (D).toAffineSl2Action :=
  (auxiliaryCosetToComplex A₁ A₂ hV hW hT hL).codRestrict _
    (auxiliaryCosetToComplex_relative A₁ A₂ hV hW hT hL)

local notation "inc" => vacuumMap A₁ A₂ hV hW hT hL

theorem closed (x : S) : (C).d (inc x) = 0 :=
  Subtype.ext (auxiliaryCosetToComplex_closed A₁ A₂ hV hW hT hL x)

theorem degree (x : S) : inc x ∈ relativeGhostGrading (D).toAffineSl2Action 0 :=
  auxiliaryCosetToComplex_ghost A₁ A₂ hV hW hT hL x

def vacuumInclusion : ZGradedMap (single ℂ S) C :=
  inclusion C inc (degree A₁ A₂ hV hW hT hL) (closed A₁ A₂ hV hW hT hL hG)

/-- This is equality in the pre-existing ungraded relative quotient. -/
theorem representative (x : S) :
    forget C 0 ((vacuumInclusion A₁ A₂ hV hW hT hL hG).HMap 0 (classOf x)) = I₀ x := rfl

def model (u : Ground ℂ N Empty) (hu : u.vac = W.vacuum) :
    Realization C S u ghosts where
  embed := (relativeCarrier (D).toAffineSl2Action).subtype
  faithful := Submodule.subtype_injective _
  horizontal := horizontal D
  i := inc
  pure x := by rw [hu]; rfl
  closed := closed A₁ A₂ hV hW hT hL hG
  deg := degree A₁ A₂ hV hW hT hL
  separate _ hj :=
    (relativeGhostGrading_isInternal (D).toAffineSl2Action).submodule_iSupIndep.pairwiseDisjoint hj

end Auxiliary
end
end VOA.RelativeEnergy
