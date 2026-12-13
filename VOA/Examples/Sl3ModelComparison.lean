/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.AffineGeneral.Sl3Instance
import VOA.Examples.TypeACosetCurrents

/-!
# The two models of affine sl₃ agree

The library describes `sl₃` by two `LieData` structures on the same
Lie algebra with the same trace form. `sl3Data` uses the Chevalley
basis and is the input of the cubic coset. `MatrixCurrent.data (Fin 3)`
uses the basis chosen for the trace construction in every rank.
The two vacuum modules are the same type. This file proves that the
two universal affine vertex operator algebras are equal as structures
on that type, and that the canonical map between the two simple
quotients is a conformal isomorphism.

The comparison stops at the affine factors. It does not identify the
two diagonal cosets, nor the normalized cubic with the trace generator
of spin three.
-/

namespace VOA

/-- Two vertex operator algebra structures with the same grading, fields,
vacuum, conformal vector and central charge are equal. -/
theorem VertexOperatorAlgebra.ext_data {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W T : VertexOperatorAlgebra V} (hg : W.grading = T.grading) (hY : W.Y = T.Y)
    (hv : W.vacuum = T.vacuum) (hω : W.conformalVector = T.conformalVector)
    (hc : W.centralCharge = T.centralCharge) : W = T := by
  obtain ⟨⟨⟨g, _, _, Y, v, _, _, _, _, _, _⟩, ω, _, c, _, _, _, _⟩, _, _⟩ := W
  obtain ⟨⟨⟨g', _, _, Y', v', _, _, _, _, _, _⟩, ω', _, c', _, _, _, _⟩, _, _⟩ := T
  simp only at hg hY hv hω hc
  subst hg hY hv hω hc
  rfl

/-- Equal structures have canonically isomorphic simple quotients. -/
theorem QuotVOA.maxQuotient_congr {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W T : VertexOperatorAlgebra V} (h : W = T) :
    IsVOAHom (maxQuotientVOA W) (maxQuotientVOA T)
      (Submodule.quotEquivOfEq _ _ (congrArg maxGradedIdeal h)).toLinearMap ∧
    Submodule.quotEquivOfEq _ _ (congrArg maxGradedIdeal h)
      (maxQuotientVOA W).conformalVector = (maxQuotientVOA T).conformalVector ∧
    (maxQuotientVOA W).centralCharge = (maxQuotientVOA T).centralCharge := by
  subst h
  have e : (Submodule.quotEquivOfEq (maxGradedIdeal W) (maxGradedIdeal W) rfl).toLinearMap =
      LinearMap.id := by
    ext x
    rfl
  refine ⟨?_, ?_, rfl⟩
  · rw [e]
    exact IsVOAHom.id _
  · exact LinearMap.congr_fun e _

namespace AffineGeneral.Sl3Comparison
open VacuumCurrents VacuumMoments MatrixCurrent QuotVOA

local notation "D₁" => sl3Data
local notation "D₂" => MatrixCurrent.data (Fin 3)

variable (k : ℂ) (hk : k + (D₁).h ≠ 0) (hk' : k + (D₂).h ≠ 0)

/-- Both normalizations are the dual Coxeter number three. -/
theorem h_eq : (D₁).h = (D₂).h := by
  change (3 : ℂ) = ((Fintype.card (Fin 3) : ℕ) : ℂ)
  simp

/-- The identity intertwines the current modes, hence all fields. -/
theorem isVOAHom_id : IsVOAHom (affineVOA D₁ k hk) (affineVOA D₂ k hk') LinearMap.id := by
  refine (VacuumCurrents.universal_cyclic D₁ k hk).hom_of_modes (LinearEquiv.refl ℂ _) rfl ?_
  intro x n v
  have h₁ := congrFun (congrArg DFunLike.coe
    (congrFun (congrArg DFunLike.coe (universal_modes D₁ k hk n)) x)) v
  have h₂ := congrFun (congrArg DFunLike.coe
    (congrFun (congrArg DFunLike.coe (universal_modes D₂ k hk' n)) x)) v
  exact h₁.trans h₂.symm

theorem Y_eq : (affineVOA D₁ k hk).Y = (affineVOA D₂ k hk').Y := by
  refine LinearMap.ext fun a => funext fun m => LinearMap.ext fun b => ?_
  have h := (isVOAHom_id k hk hk').map_smul a (-m-1) b
  change mode ((affineVOA D₁ k hk).Y a) (-m-1) b = mode ((affineVOA D₂ k hk').Y a) (-m-1) b at h
  rw [mode_apply, mode_apply, show -(-m-1)-1 = m by ring] at h
  exact h

/-- The two Sugawara vectors are computed from different dual bases. -/
theorem conformalVector_eq :
    (affineVOA D₁ k hk).conformalVector = (affineVOA D₂ k hk').conformalVector := by
  change omegaA D₁ k = omegaA D₂ k
  rw [universal_sugawara D₁ k, universal_sugawara D₂ k]
  have e₁ := sugawara_square (J := universal D₂ k) D₁
  have e₂ := sugawara_square (J := universal D₂ k) D₂
  rw [h_eq] at e₁
  exact e₁.trans e₂.symm

theorem centralCharge_eq :
    (affineVOA D₁ k hk).centralCharge = (affineVOA D₂ k hk').centralCharge := by
  change centralChargeA D₁ k = centralChargeA D₂ k
  have hd := MatrixCurrent.dimension (Fin 3)
  simp only [centralChargeA, Fintype.card_fin, ← h_eq] at hd ⊢
  rw [hd]
  norm_num

/-- The two universal affine `sl₃` vertex operator algebras are the same
structure on the common vacuum module. -/
theorem affineVOA_eq : affineVOA D₁ k hk = affineVOA D₂ k hk' :=
  VertexOperatorAlgebra.ext_data rfl (Y_eq k hk hk') rfl (conformalVector_eq k hk hk')
    (centralCharge_eq k hk hk')

/-- The two maximal ideals are the same subspace. -/
theorem maxIdeal_eq : maxIdeal D₁ k hk = maxIdeal D₂ k hk' :=
  congrArg maxGradedIdeal (affineVOA_eq k hk hk')

/-- The canonical identification of the two simple quotients. -/
noncomputable def simpleEquiv :
    (Vacuum D₁ k ⧸ maxIdeal D₁ k hk) ≃ₗ[ℂ] (Vacuum D₂ k ⧸ maxIdeal D₂ k hk') :=
  Submodule.quotEquivOfEq (maxGradedIdeal (affineVOA D₁ k hk))
    (maxGradedIdeal (affineVOA D₂ k hk')) (congrArg maxGradedIdeal (affineVOA_eq k hk hk'))

/-- It sends each class to the class of the same vector. -/
theorem simpleEquiv_mk (x : Vacuum D₁ k) :
    simpleEquiv k hk hk' (simpleProjection D₁ k hk x) = simpleProjection D₂ k hk' x :=
  rfl

/-- The canonical map between the two simple quotients is a conformal
isomorphism of vertex operator algebras. -/
theorem simpleVOA_equiv :
    IsVOAHom (simpleVOA D₁ k hk) (simpleVOA D₂ k hk') (simpleEquiv k hk hk').toLinearMap ∧
    simpleEquiv k hk hk' (simpleVOA D₁ k hk).conformalVector =
      (simpleVOA D₂ k hk').conformalVector ∧
    (simpleVOA D₁ k hk).centralCharge = (simpleVOA D₂ k hk').centralCharge :=
  maxQuotient_congr (affineVOA_eq k hk hk')

end AffineGeneral.Sl3Comparison
end VOA
