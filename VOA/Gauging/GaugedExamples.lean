/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetCurrents
import VOA.Gauging.GaugedBetaGamma

/-!
# Examples of gauged beta-gamma systems

* `adjointMatter`: any finite-dimensional Lie algebra `𝔤` with matter in `𝔤 ⊕ 𝔤*`. For unimodular
  `𝔤` the central charge is `-3 dim 𝔤`.
* `adjointPair`: the same matter in the form `𝔤 ⊗ ℂ²`, for `𝔤` with nondegenerate Killing form.
  Here `𝔰𝔩₂` acts by currents of level `-(dim 𝔤) / 2` with respect to the trace over `ℂ²`.
* `fundamentalMatter`: `𝔰𝔩_N`, for `N ≥ 2`, with `2N` copies of the defining representation and
  their duals. The central charge is `2 - 4N²`, and endomorphisms of the multiplicity space act by
  currents of level `-N tr`.
* `halfHypers`: `𝔰𝔩₂` with matter `ℂ² ⊗ S` for an eight-dimensional orthogonal space `S`. The
  central charge is `-14`, and Lie algebras preserving the form on `S` act by currents of level
  `-tr`. For `𝔰𝔬₈` this is level `-2` with respect to `(1/2) tr`.
-/

namespace VOA.AffineGeneral.Gauging

open Module (End finrank)
open RelativeEnergy (GhostPower)
open LieAlgebra.SpecialLinear
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Adjoint matter -/

section Adjoint

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

/-- **Adjoint matter.** No condition on the Lie algebra is needed. -/
theorem adjointMatter :
    GaugedBetaGamma (cotangentRep (LieAlgebra.ad ℂ 𝔤)) (cotangentForm 𝔤) :=
  .cotangent traceForm_ad

variable {𝔤} {n : ℕ} (A : SymplecticBosonAlgebra (cotangentForm 𝔤))
  (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)

theorem adjointMatter_centralCharge (hu : Unimodular 𝔤) :
    ((adjointMatter 𝔤).nearVOA A e P hu).centralCharge = -3 * finrank ℂ 𝔤 := by
  rw [GaugedBetaGamma.nearVOA_centralCharge, Module.finrank_prod, Subspace.dual_finrank_eq]
  push_cast
  ring

end Adjoint

/-! ### Matter in the defining representation -/

section Fundamental

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The defining representation of `𝔰𝔩_N`. -/
def slRep : sl ι ℂ →ₗ⁅ℂ⁆ End ℂ (ι → ℂ) :=
  (lieEquivMatrix'.symm : Matrix ι ι ℂ ≃ₗ⁅ℂ⁆ End ℂ (ι → ℂ)).toLieHom.comp (sl ι ℂ).incl

theorem slRep_apply (x : sl ι ℂ) : slRep ι x = Matrix.toLin' x.val := rfl

theorem trace_slRep (x : sl ι ℂ) : LinearMap.trace ℂ _ (slRep ι x) = 0 := by
  rw [slRep_apply, Matrix.trace_toLin'_eq]
  exact x.property

theorem traceForm_slRep : traceForm (slRep ι) = MatrixCurrent.form ι := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [traceForm_apply, slRep_apply, slRep_apply, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    Matrix.trace_toLin'_eq]
  rfl

theorem killingForm_sl [Nontrivial ι] :
    killingForm ℂ (sl ι ℂ) = (2 * Fintype.card ι : ℂ) • MatrixCurrent.form ι :=
  (MatrixCurrent.data ι).killing

theorem unimodular_sl [Nontrivial ι] : Unimodular (sl ι ℂ) := .of_lieData (MatrixCurrent.data ι)

variable [Nontrivial ι] {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

/-- **`𝔰𝔩_N` with `2N` copies of the defining representation**, for `N ≥ 2`. The matter is
`V ⊗ S ⊕ (V ⊗ S)*` with `V = ℂ^N` and `dim S = 2N`. -/
theorem fundamentalMatter (hS : finrank ℂ S = 2 * Fintype.card ι) :
    GaugedBetaGamma (cotangentRep (copiesRep (slRep ι) S)) (cotangentForm ((ι → ℂ) ⊗[ℂ] S)) :=
  .cotangent (by
    rw [traceForm_copiesRep, traceForm_slRep, killingForm_sl, hS]
    push_cast
    rfl)

variable {ι} (hS : finrank ℂ S = 2 * Fintype.card ι) {n : ℕ}
  (A : SymplecticBosonAlgebra (cotangentForm ((ι → ℂ) ⊗[ℂ] S)))
  (e : Module.Basis (Fin n) ℂ (sl ι ℂ)) (P : GhostPower n)

theorem fundamentalMatter_centralCharge :
    ((fundamentalMatter ι hS).nearVOA A e P (unimodular_sl ι)).centralCharge =
      2 - 4 * (Fintype.card ι : ℂ) ^ 2 := by
  rw [GaugedBetaGamma.nearVOA_centralCharge, Module.finrank_prod, Subspace.dual_finrank_eq,
    Module.finrank_tensorProduct, hS, Module.finrank_fintype_fun_eq_card,
    MatrixCurrent.dimension]
  push_cast
  ring

/-- Flavour currents: the endomorphisms of the multiplicity space, at level `-N tr`. -/
def fundamentalFlavor : Currents ((fundamentalMatter ι hS).cohomology A e P)
    (-(Fintype.card ι : ℂ) • traceForm (LieHom.id : End ℂ S →ₗ⁅ℂ⁆ End ℂ S)) :=
  ((fundamentalMatter ι hS).cotangentFlavor e P A (flavorRep (ι → ℂ) LieHom.id)
    (commute_copiesRep_flavorRep _ _) fun x y => by
      rw [trace_copiesRep_mul_flavorRep, trace_slRep, zero_mul]).congr (by
        rw [traceForm_flavorRep, Module.finrank_fintype_fun_eq_card]
        module)

end Fundamental

/-! ### Half-hypermultiplets of `𝔰𝔩₂` -/

section HalfHypers

/-- The area form on `ℂ²`. -/
def areaForm : LinearMap.BilinForm ℂ (Fin 2 → ℂ) := Matrix.toBilin' !![0, 1; -1, 0]

theorem areaForm_apply (u v : Fin 2 → ℂ) : areaForm u v = u 0 * v 1 - u 1 * v 0 := by
  rw [areaForm, Matrix.toBilin'_apply]
  simp [Fin.sum_univ_two]
  ring

theorem isAlt_areaForm : areaForm.IsAlt := fun u => by
  rw [areaForm_apply, mul_comm, sub_self]

theorem nondegenerate_areaForm : areaForm.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp [Matrix.det_fin_two])

theorem preserves_areaForm : Preserves (slRep (Fin 2)) areaForm := fun x u v => by
  have h : x.val 1 1 = -x.val 0 0 := by
    have : Matrix.trace x.val = 0 := x.property
    rw [Matrix.trace_fin_two] at this
    exact (eq_neg_of_add_eq_zero_right this)
  simp only [areaForm_apply, slRep_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, h]
  ring

variable {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
  {η : LinearMap.BilinForm ℂ S}

/-- **`𝔰𝔩₂` with matter `ℂ² ⊗ S`**, for `S` of dimension eight with a nondegenerate symmetric
form. -/
theorem halfHypers (hη : η.Nondegenerate) (hs : η.IsSymm) (hS : finrank ℂ S = 8) :
    GaugedBetaGamma (copiesRep (slRep (Fin 2)) S) (LinearMap.BilinForm.tmul areaForm η) :=
  .copies nondegenerate_areaForm hη (isAlt_tmul isAlt_areaForm hs) preserves_areaForm (by
    rw [traceForm_slRep, killingForm_sl, hS, smul_smul, Fintype.card_fin]
    norm_num)

variable (hη : η.Nondegenerate) (hs : η.IsSymm) (hS : finrank ℂ S = 8) {n : ℕ}
  (A : SymplecticBosonAlgebra (LinearMap.BilinForm.tmul areaForm η))
  (e : Module.Basis (Fin n) ℂ (sl (Fin 2) ℂ)) (P : GhostPower n)

theorem halfHypers_centralCharge :
    ((halfHypers hη hs hS).nearVOA A e P (unimodular_sl (Fin 2))).centralCharge = -14 := by
  rw [GaugedBetaGamma.nearVOA_centralCharge, Module.finrank_tensorProduct, hS,
    Module.finrank_fintype_fun_eq_card, MatrixCurrent.dimension, Fintype.card_fin]
  norm_num

/-- Flavour currents: a Lie algebra preserving `η` acts at level `-tr_S`. -/
def halfHypersFlavor {𝔣 : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣] (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S)
    (hσ : Preserves σ η) : Currents ((halfHypers hη hs hS).cohomology A e P) (-traceForm σ) :=
  ((halfHypers hη hs hS).copiesFlavor e P A hη σ hσ).congr (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    push_cast
    module)

end HalfHypers

/-! ### Adjoint matter with its `𝔰𝔩₂` symmetry -/

section AdjointPair

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤]

/-- **Adjoint matter in the form `𝔤 ⊗ ℂ²`**, for a Lie algebra with nondegenerate Killing form. -/
theorem adjointPair : GaugedBetaGamma (copiesRep (LieAlgebra.ad ℂ 𝔤) (Fin 2 → ℂ))
    (LinearMap.BilinForm.tmul (killingForm ℂ 𝔤) areaForm) :=
  .copies (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ 𝔤) nondegenerate_areaForm
    (isAlt_tmul_of_isSymm ⟨LieModule.traceForm_comm ℂ 𝔤 𝔤⟩ isAlt_areaForm)
    (LieModule.traceForm_lieInvariant ℂ 𝔤 𝔤) (by
      rw [traceForm_ad, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      norm_num)

variable {𝔤} {n : ℕ}
  (A : SymplecticBosonAlgebra (LinearMap.BilinForm.tmul (killingForm ℂ 𝔤) areaForm))
  (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)

theorem adjointPair_centralCharge :
    ((adjointPair 𝔤).nearVOA A e P .of_isKilling).centralCharge = -3 * finrank ℂ 𝔤 := by
  rw [GaugedBetaGamma.nearVOA_centralCharge, Module.finrank_tensorProduct,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  push_cast
  ring

/-- Flavour currents: `𝔰𝔩₂` acts at level `-(dim 𝔤) / 2` with respect to the trace over `ℂ²`. -/
def adjointPairFlavor : Currents ((adjointPair 𝔤).cohomology A e P)
    (-(finrank ℂ 𝔤 / 2 : ℂ) • MatrixCurrent.form (Fin 2)) :=
  ((adjointPair 𝔤).copiesFlavor e P A nondegenerate_areaForm (slRep (Fin 2))
    preserves_areaForm).congr (by rw [traceForm_slRep])

end AdjointPair

end
end VOA.AffineGeneral.Gauging
