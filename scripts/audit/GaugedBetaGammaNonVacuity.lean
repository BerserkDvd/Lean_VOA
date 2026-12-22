/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
/-
Non-vacuity witnesses for gauged beta-gamma systems and relative BRST cohomology
(audit probe; not part of `lake build`).

A clean `#print axioms` does not show that a theorem's hypotheses can be met. Each headline with
nontrivial hypotheses is instantiated here at concrete parameters, with every hypothesis
discharged. In each example the BRST charge and the vacuum class are nonzero. Where the example has
flavour currents, one of them is shown to be nonzero, since its double pole does not vanish.

For adjoint matter of `𝔰𝔩₂` the theorems on correlation functions are applied to nonzero ones: the
two-point function of a flavour current, that of a cycle representing it, and that of the ghosts.

Two statements about the limits of the construction are also checked. For the nonabelian Lie algebra
of dimension two the stress tensor is not closed, and for an abelian gauge algebra the map from the
commutant to relative cohomology is not injective.

Run (from the repository root, after building the imports):
  lake env lean -DmaxSynthPendingDepth=3 scripts/audit/GaugedBetaGammaNonVacuity.lean
-/
import Mathlib.Algebra.Lie.Classical
import VOA.Gauging

namespace VOA.GaugedBetaGammaNonVacuity

open AffineGeneral AffineGeneral.Gauging
open LieAlgebra.SpecialLinear
open Module (End finrank)
open RelativeEnergy (GhostPower)
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Currents with a nonzero double pole are nonzero. -/
theorem K_ne_zero {𝔣 M : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣] [AddCommGroup M] [Module ℂ M]
    {W : SuperVertexAlgebra M} {B : LinearMap.BilinForm ℂ 𝔣} (X : Currents W B)
    (hW : W.vacuum ≠ 0) {x : 𝔣} (hx : B x x ≠ 0) : X.K x ≠ 0 := fun h => by
  have := X.double x x
  rw [h, map_zero] at this
  exact (smul_ne_zero hx hW) this.symm

/-- The auxiliary data exist, for every symplectic space and every finite-dimensional Lie
algebra. -/
theorem auxiliary {𝔤 E : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {ω : LinearMap.BilinForm ℂ E}
    (hω : ω.Nondegenerate) (ha : ω.IsAlt) : Nonempty (SymplecticBosonAlgebra ω) ∧
      Nonempty (Module.Basis (Fin (finrank ℂ 𝔤)) ℂ 𝔤) ∧ Nonempty (GhostPower (finrank ℂ 𝔤)) :=
  ⟨exists_symplecticBosonAlgebra hω ha, ⟨Module.finBasis ℂ 𝔤⟩, ⟨ghostPower _⟩⟩

/-! ### Adjoint matter of `𝔰𝔩₂` -/

abbrev sl2 := sl (Fin 2) ℂ

/-- The element `diag (1, -1)`. -/
def cartan : sl2 := ⟨!![1, 0; 0, -1], by
  change Matrix.trace !![(1 : ℂ), 0; 0, -1] = 0
  rw [Matrix.trace_fin_two_of]
  norm_num⟩

theorem killing_cartan : killingForm ℂ sl2 cartan cartan = 8 := by
  rw [killingForm_sl, LinearMap.smul_apply, LinearMap.smul_apply, Fintype.card_fin]
  change (2 * ((2 : ℕ) : ℂ)) • Matrix.trace (!![(1 : ℂ), 0; 0, -1] * !![1, 0; 0, -1]) = 8
  rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  norm_num

section Charge

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ρ : sl2 →ₗ⁅ℂ⁆ End ℂ E}
  {ω : LinearMap.BilinForm ℂ E} (H : GaugedBetaGamma ρ ω)
include H

/-- The matter of a gauged beta-gamma system with gauge algebra `𝔰𝔩₂` is not trivial, since the
Killing form is not zero. -/
theorem rep_cartan : ρ cartan ≠ 0 := fun h => by
  have h1 : traceForm ρ cartan cartan = 0 := by rw [traceForm_apply, h, zero_mul, map_zero]
  rw [H.anomaly, LinearMap.smul_apply, LinearMap.smul_apply, killing_cartan] at h1
  norm_num at h1

/-- The charge and the vacuum class are nonzero, for every choice of auxiliary data. -/
theorem charge_vacuum [FiniteDimensional ℂ E] (A : SymplecticBosonAlgebra ω) {n : ℕ}
    (e : Module.Basis (Fin n) ℂ sl2) (P : GhostPower n) :
    (H.gauge A e P).Q ≠ 0 ∧ (H.cohomology A e P).vacuum ≠ 0 :=
  ⟨H.Q_ne_zero A e P (rep_cartan H), (H.weight_zero A e P).1⟩

end Charge

/-- `adjointMatter` for `𝔰𝔩₂`: the vacuum class spans weight zero, and the central charge is
`-9`. -/
theorem adjoint_sl2 (A : SymplecticBosonAlgebra (cotangentForm sl2)) {n : ℕ}
    (e : Module.Basis (Fin n) ℂ sl2) (P : GhostPower n) :
    (((adjointMatter sl2).gauge A e P).Q ≠ 0 ∧
      ((adjointMatter sl2).cohomology A e P).vacuum ≠ 0) ∧
      ((adjointMatter sl2).cohomology A e P).grading 0 =
        Submodule.span ℂ {((adjointMatter sl2).cohomology A e P).vacuum} ∧
      ((adjointMatter sl2).nearVOA A e P (unimodular_sl (Fin 2))).centralCharge = -9 := by
  refine ⟨charge_vacuum _ A e P, ((adjointMatter sl2).weight_zero A e P).2, ?_⟩
  rw [adjointMatter_centralCharge, MatrixCurrent.dimension, Fintype.card_fin]
  norm_num

/-- `adjointPair` for `𝔰𝔩₂`: central charge `-9`, and the flavour current of `diag (1, -1)` is not
zero. -/
theorem adjoint_pair_sl2 {n : ℕ} (e : Module.Basis (Fin n) ℂ sl2) (P : GhostPower n)
    (A : SymplecticBosonAlgebra (LinearMap.BilinForm.tmul (killingForm ℂ sl2) areaForm)) :
    (((adjointPair sl2).gauge A e P).Q ≠ 0 ∧ ((adjointPair sl2).cohomology A e P).vacuum ≠ 0) ∧
      ((adjointPair sl2).nearVOA A e P .of_isKilling).centralCharge = -9 ∧
      (adjointPairFlavor A e P).K cartan ≠ 0 := by
  refine ⟨charge_vacuum _ A e P, ?_, ?_⟩
  · rw [adjointPair_centralCharge, MatrixCurrent.dimension, Fintype.card_fin]
    norm_num
  · refine K_ne_zero _ (GaugedBetaGamma.weight_zero _ A e P).1 ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, MatrixCurrent.dimension, Fintype.card_fin]
    change (-((((2 : ℕ) : ℂ) ^ 2 - 1) / 2)) • Matrix.trace
      (!![(1 : ℂ), 0; 0, -1] * !![1, 0; 0, -1]) ≠ 0
    rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    norm_num

/-! ### Correlation functions of this example -/

section Correlators

open SphereCorrelators

/-- If a class has a nonzero two-point function, so has a cycle that represents it. -/
theorem cycle_two_point {𝔤 E : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E}
    {ω : LinearMap.BilinForm ℂ E} (H : GaugedBetaGamma ρ ω) (A : SymplecticBosonAlgebra ω) {n : ℕ}
    (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n) (hu : Unimodular 𝔤) (y : H.Coh A e P)
    (hy : sphereCorr (H.uniqueVacuum A e P hu).vacuumFunctional 2 ![y, y] ≠ 0) :
    ∃ v ∈ (H.gauge A e P).relative, (H.gauge A e P).Q v = 0 ∧
      sphereCorr (H.isolatesVacuum A e P).vacuumFunctional 2 (fun _ => v) ≠ 0 := by
  have h2 : ![y, y] = fun _ => y := by funext i; fin_cases i <;> rfl
  rw [h2] at hy
  obtain ⟨v, hv, hQ, rfl⟩ := (H.gauge A e P).exists_cls y
  exact ⟨v, hv, hQ, fun h =>
    hy ((H.sphereCorr_cls A e P hu (m := 2) (fun _ => v) (fun _ => hv) fun _ => hQ).trans h)⟩

variable {n : ℕ} (e : Module.Basis (Fin n) ℂ sl2) (P : GhostPower n)
  (A : SymplecticBosonAlgebra (LinearMap.BilinForm.tmul (killingForm ℂ sl2) areaForm))

/-- The two-point function of the flavour current of `diag (1, -1)` is `-3 / (z₀ - z₁)²`. -/
theorem flavor_two_point :
    sphereCorr ((adjointPair sl2).uniqueVacuum A e P .of_isKilling).vacuumFunctional 2
        ![(adjointPairFlavor A e P).K cartan, (adjointPairFlavor A e P).K cartan] =
      (-3 : ℂ) • zDiff 2 0 1 ^ (-2 : ℤ) := by
  refine ((adjointPairFlavor A e P).sphereCorr_two
    (V := (adjointPair sl2).nearVOA A e P .of_isKilling) _ _ _).trans (congrArg (· • _) ?_)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, MatrixCurrent.dimension, Fintype.card_fin]
  change (-((((2 : ℕ) : ℂ) ^ 2 - 1) / 2)) • Matrix.trace
    (!![(1 : ℂ), 0; 0, -1] * !![1, 0; 0, -1]) = -3
  rw [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  norm_num

/-- `GaugedBetaGamma.sphereCorr_cls` applies to a cycle with a nonzero two-point function. -/
theorem flavor_cycle : ∃ v ∈ ((adjointPair sl2).gauge A e P).relative,
    ((adjointPair sl2).gauge A e P).Q v = 0 ∧
      sphereCorr ((adjointPair sl2).isolatesVacuum A e P).vacuumFunctional 2 (fun _ => v) ≠ 0 :=
  cycle_two_point (adjointPair sl2) A e P .of_isKilling _ (by
    rw [flavor_two_point]
    exact smul_ne_zero (by norm_num) (zpow_ne_zero _ (zDiff_ne_zero (by decide))))

/-- The ghosts have nonzero correlation functions: `⟨b_i(z₀) cⁱ(z₁)⟩ = 1 / (z₀ - z₁)`. -/
theorem ghost_two_point (i : Fin n) :
    sphereCorr ((adjointPair sl2).isolatesVacuum A e P).vacuumFunctional 2
        ![A.algebra.va.vacuum ⊗ₜ[ℂ] P.fields.ψ i, A.algebra.va.vacuum ⊗ₜ[ℂ] P.fields.χ i] =
      zPole 2 0 1 0 := by
  refine (((adjointPair sl2).freeFields A e P).sphereCorr_two (.inr (i, 0)) (.inr (i, 1))).trans ?_
  rw [GaugedBetaGamma.contraction, ite_eq_left ⟨rfl, rfl⟩, one_smul]

end Correlators

/-! ### Matter in the defining representation -/

theorem four_copies : finrank ℂ (Fin 4 → ℂ) = 2 * Fintype.card (Fin 2) := by simp

/-- `fundamentalMatter` for `𝔰𝔩₂` with four copies: central charge `-14`, and the identity of the
multiplicity space acts by a nonzero current. -/
theorem fundamental_sl2 {n : ℕ} (e : Module.Basis (Fin n) ℂ sl2) (P : GhostPower n)
    (A : SymplecticBosonAlgebra (cotangentForm ((Fin 2 → ℂ) ⊗[ℂ] (Fin 4 → ℂ)))) :
    (((fundamentalMatter (Fin 2) four_copies).gauge A e P).Q ≠ 0 ∧
      ((fundamentalMatter (Fin 2) four_copies).cohomology A e P).vacuum ≠ 0) ∧
      ((fundamentalMatter (Fin 2) four_copies).nearVOA A e P
        (unimodular_sl (Fin 2))).centralCharge = -14 ∧
      (fundamentalFlavor four_copies A e P).K 1 ≠ 0 := by
  refine ⟨charge_vacuum _ A e P, ?_, ?_⟩
  · rw [fundamentalMatter_centralCharge four_copies, Fintype.card_fin]
    norm_num
  · refine K_ne_zero _ (GaugedBetaGamma.weight_zero _ A e P).1 ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, traceForm_apply]
    change _ • LinearMap.trace ℂ _ ((1 : End ℂ (Fin 4 → ℂ)) * 1) ≠ 0
    rw [mul_one, LinearMap.trace_one]
    simp

/-- `GaugedBetaGamma.sum`: the same matter as the sum of two representations, each with two copies
and with half of the required trace form. -/
theorem fundamental_sum : GaugedBetaGamma
    (sumRep (cotangentRep (copiesRep (slRep (Fin 2)) (Fin 2 → ℂ)))
      (cotangentRep (copiesRep (slRep (Fin 2)) (Fin 2 → ℂ))))
    (orthogonalSum (cotangentForm ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))
      (cotangentForm ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)))) :=
  .sum nondegenerate_cotangentForm nondegenerate_cotangentForm isAlt_cotangentForm
    isAlt_cotangentForm (preserves_cotangentForm _) (preserves_cotangentForm _) (by
      rw [traceForm_cotangentRep, traceForm_copiesRep, traceForm_slRep, killingForm_sl,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      push_cast
      module)

/-! ### Half-hypermultiplets with their orthogonal symmetry -/

/-- The standard form on `ℂ⁸`. -/
def euclid : LinearMap.BilinForm ℂ (Fin 8 → ℂ) := Matrix.toBilin' 1

theorem euclid_apply (u v : Fin 8 → ℂ) : euclid u v = u ⬝ᵥ v := by
  rw [euclid, Matrix.toBilin'_apply', Matrix.one_mulVec]

theorem euclid_nondegenerate : euclid.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
    (by rw [Matrix.det_one]; exact one_ne_zero)

theorem euclid_symm : euclid.IsSymm := ⟨fun u v => by
  rw [euclid_apply, euclid_apply, dotProduct_comm]⟩

theorem eight : finrank ℂ (Fin 8 → ℂ) = 8 := by simp

abbrev so8 := LieAlgebra.Orthogonal.so (Fin 8) ℂ

/-- The defining representation of `𝔰𝔬₈`. -/
def so8Rep : so8 →ₗ⁅ℂ⁆ End ℂ (Fin 8 → ℂ) :=
  (lieEquivMatrix'.symm : Matrix (Fin 8) (Fin 8) ℂ ≃ₗ⁅ℂ⁆ End ℂ (Fin 8 → ℂ)).toLieHom.comp so8.incl

theorem so8Rep_apply (x : so8) : so8Rep x = Matrix.toLin' x.val := rfl

theorem so8Rep_preserves : Preserves so8Rep euclid := fun x u v => by
  have hx := (LieAlgebra.Orthogonal.mem_so (Fin 8) ℂ x.val).mp x.property
  rw [euclid_apply, euclid_apply, so8Rep_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx, Matrix.neg_mulVec, neg_dotProduct,
    neg_neg]

/-- The rotation of the first two coordinates. -/
def rotation : so8 := ⟨Matrix.single 0 1 1 - Matrix.single 1 0 1, by
  rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_sub, Matrix.transpose_single,
    Matrix.transpose_single, neg_sub]⟩

/-- `halfHypers` with flavour algebra `𝔰𝔬₈`: central charge `-14`, and the current of a rotation is
not zero. -/
theorem half_hypers {n : ℕ} (e : Module.Basis (Fin n) ℂ sl2) (P : GhostPower n)
    (A : SymplecticBosonAlgebra (LinearMap.BilinForm.tmul areaForm euclid)) :
    (((halfHypers euclid_nondegenerate euclid_symm eight).gauge A e P).Q ≠ 0 ∧
      ((halfHypers euclid_nondegenerate euclid_symm eight).cohomology A e P).vacuum ≠ 0) ∧
      ((halfHypers euclid_nondegenerate euclid_symm eight).nearVOA A e P
        (unimodular_sl (Fin 2))).centralCharge = -14 ∧
      (halfHypersFlavor euclid_nondegenerate euclid_symm eight A e P so8Rep
        so8Rep_preserves).K rotation ≠ 0 := by
  refine ⟨charge_vacuum _ A e P,
    halfHypers_centralCharge euclid_nondegenerate euclid_symm eight A e P, ?_⟩
  refine K_ne_zero _ (GaugedBetaGamma.weight_zero _ A e P).1 ?_
  rw [LinearMap.neg_apply, LinearMap.neg_apply, traceForm_apply, so8Rep_apply,
    Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  change -Matrix.trace ((Matrix.single 0 1 1 - Matrix.single 1 0 1) *
    (Matrix.single 0 1 1 - Matrix.single 1 0 1) : Matrix (Fin 8) (Fin 8) ℂ) ≠ 0
  simp [sub_mul, mul_sub, Matrix.trace_sub]

/-! ### The level is forced -/

/-- The hypotheses of `Currents.level_eq_of_complex` hold for the matter currents, the ghosts and
the BRST complex of adjoint matter. -/
theorem level_forced (A : SymplecticBosonAlgebra (cotangentForm sl2)) {n : ℕ}
    (e : Module.Basis (Fin n) ℂ sl2) (P : GhostPower n) :
    ∃ Z : Currents (A.algebra.tensor (ghostSpace P)).va (-killingForm ℂ sl2 + 0),
      ∃ C : BRST.BRSTComplex (A.algebra.tensor (ghostSpace P)).va,
        (∀ i t x (m : ℤ), 0 ≤ m → mode ((A.algebra.tensor (ghostSpace P)).va.Y
          ((ghosts A.algebra (ghostSpace P) P.fields).gen i t)) m (Z.K x) = 0) ∧
        (∀ a, C.Q ((ghosts A.algebra (ghostSpace P) P.fields).ψ a) =
          Z.K (e a) + adjointGhost e (ghosts A.algebra (ghostSpace P) P.fields) a) ∧
        (A.algebra.tensor (ghostSpace P)).va.vacuum ≠ 0 := by
  have hK (x : sl2) : (((adjointMatter sl2).currents A).tensor
      (Currents.trivial (ghostSpace P).va)).K x =
        ((adjointMatter sl2).currents A).K x ⊗ₜ[ℂ] (ghostSpace P).va.vacuum := by
    change _ + _ ⊗ₜ[ℂ] (0 : P.space) = _
    rw [TensorProduct.tmul_zero, add_zero]
    rfl
  refine ⟨((adjointMatter sl2).currents A).tensor (Currents.trivial (ghostSpace P).va),
    ((adjointMatter sl2).gauge A e P).absolute, fun i t x m hm => ?_, fun a => ?_,
    Space.tensor_vacuum_ne_zero (W := ghostSpace P) A.vacuum_ne_zero P.nz⟩
  · rw [hK]
    exact bare A.algebra (ghostSpace P) P.fields _ i t m hm
  · rw [hK]
    exact ((adjointMatter sl2).gauge A e P).Q_b a

/-! ### A Lie algebra that is not unimodular -/

/-- The nonabelian Lie algebra of dimension two. -/
def Affine := ℂ × ℂ

instance : AddCommGroup Affine := inferInstanceAs (AddCommGroup (ℂ × ℂ))
instance : Module ℂ Affine := inferInstanceAs (Module ℂ (ℂ × ℂ))
instance : FiniteDimensional ℂ Affine := inferInstanceAs (FiniteDimensional ℂ (ℂ × ℂ))

instance : LieRing Affine where
  bracket x y := ((0 : ℂ), x.1 * y.2 - x.2 * y.1)
  add_lie x y z := Prod.ext (add_zero 0).symm (by
    change (x.1 + y.1) * z.2 - (x.2 + y.2) * z.1 = x.1 * z.2 - x.2 * z.1 + (y.1 * z.2 - y.2 * z.1)
    ring)
  lie_add x y z := Prod.ext (add_zero 0).symm (by
    change x.1 * (y.2 + z.2) - x.2 * (y.1 + z.1) = x.1 * y.2 - x.2 * y.1 + (x.1 * z.2 - x.2 * z.1)
    ring)
  lie_self x := Prod.ext rfl (by
    change x.1 * x.2 - x.2 * x.1 = 0
    ring)
  leibniz_lie x y z := Prod.ext (add_zero 0).symm (by
    change x.1 * (y.1 * z.2 - y.2 * z.1) - x.2 * 0 =
      (0 * z.2 - (x.1 * y.2 - x.2 * y.1) * z.1) + (y.1 * (x.1 * z.2 - x.2 * z.1) - y.2 * 0)
    ring)

instance : LieAlgebra ℂ Affine where
  lie_smul c x y := Prod.ext (mul_zero c).symm (by
    change x.1 * (c * y.2) - x.2 * (c * y.1) = c * (x.1 * y.2 - x.2 * y.1)
    ring)

theorem not_unimodular : ¬ Unimodular Affine := fun h => by
  have h1 := h ((1, 0) : ℂ × ℂ)
  rw [show LieAlgebra.ad ℂ Affine ((1, 0) : ℂ × ℂ) =
      (LinearMap.prodMap 0 LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) from
    LinearMap.ext fun y => Prod.ext rfl (by
      change 1 * y.2 - 0 * y.1 = y.2
      ring)] at h1
  have h2 := LinearMap.trace_prodMap' (R := ℂ) (0 : ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  rw [map_zero, zero_add, LinearMap.trace_id, Module.finrank_self, Nat.cast_one] at h2
  exact one_ne_zero (h2.symm.trans h1)

/-- `adjointMatter` for this Lie algebra is a gauged beta-gamma system, but the charge does not
annihilate the total stress tensor. -/
theorem stress_not_closed (A : SymplecticBosonAlgebra (cotangentForm Affine)) {n : ℕ}
    (e : Module.Basis (Fin n) ℂ Affine) (P : GhostPower n) :
    ((adjointMatter Affine).gauge A e P).Q
      ((A.stressTensor nondegenerate_cotangentForm).tensor P.stressTensor).vector ≠ 0 := fun h =>
  not_unimodular ((((adjointMatter Affine).currents A).conformal e P
    (A.stressTensor nondegenerate_cotangentForm) fun _ =>
      A.fields.stress_quadratic nondegenerate_cotangentForm _).Q_stress_eq_zero_iff
        (Space.tensor_vacuum_ne_zero (W := ghostSpace P) A.vacuum_ne_zero P.nz) |>.mp h)

/-! ### Abelian gauging -/

/-- `ℂ` as an abelian Lie algebra. -/
instance : IsLieAbelian ℂ := isMulCommutative_iff_isLieAbelian.mp inferInstance

/-- Charge one under a one-dimensional Lie algebra. -/
def charge : ℂ →ₗ[ℂ] (Fin 1 → ℂ) := LinearMap.pi fun _ => LinearMap.id

theorem charge_one : charge 1 ≠ 0 := fun h => one_ne_zero (congrFun h 0)

/-- `abelianNearVOA` for one beta-gamma system of charge one and one free boson: the charge is
nonzero, the vacuum class is nonzero, and the central charge is `-2`. -/
theorem abelian_one (A : SymplecticBosonAlgebra (cotangentForm (Fin 1 → ℂ))) {n : ℕ}
    (e : Module.Basis (Fin n) ℂ ℂ) (P : GhostPower n) :
    ((abelianCurrents charge A).standardGauge e P).Q ≠ 0 ∧
      ((abelianCurrents charge A).standardGauge e P).cohomology.vacuum ≠ 0 ∧
      (abelianNearVOA charge A e P).centralCharge = -2 := by
  refine ⟨abelian_Q_ne_zero charge A e P (x := 1) charge_one,
    (abelian_weight_zero charge A e P).1, ?_⟩
  rw [abelianNearVOA_centralCharge, Module.finrank_self]
  norm_num

/-- The gauge current of this example is a nonzero element of its own commutant, and its class
vanishes. -/
theorem abelian_not_injective (A : SymplecticBosonAlgebra (cotangentForm (Fin 1 → ℂ))) {n : ℕ}
    (e : Module.Basis (Fin n) ℂ ℂ) (P : GhostPower n) :
    ¬ Function.Injective
      ((abelianCurrents charge A).toCohomology (W := ghostSpace P) e P.fields) :=
  (abelianCurrents charge A).toCohomology_not_injective (W := ghostSpace P) e P.fields
    (abelianCurrents_K_ne_zero charge A charge_one)

end

end VOA.GaugedBetaGammaNonVacuity

#print axioms VOA.GaugedBetaGammaNonVacuity.charge_vacuum
#print axioms VOA.GaugedBetaGammaNonVacuity.auxiliary
#print axioms VOA.GaugedBetaGammaNonVacuity.adjoint_sl2
#print axioms VOA.GaugedBetaGammaNonVacuity.adjoint_pair_sl2
#print axioms VOA.GaugedBetaGammaNonVacuity.flavor_two_point
#print axioms VOA.GaugedBetaGammaNonVacuity.flavor_cycle
#print axioms VOA.GaugedBetaGammaNonVacuity.ghost_two_point
#print axioms VOA.GaugedBetaGammaNonVacuity.fundamental_sl2
#print axioms VOA.GaugedBetaGammaNonVacuity.fundamental_sum
#print axioms VOA.GaugedBetaGammaNonVacuity.half_hypers
#print axioms VOA.GaugedBetaGammaNonVacuity.level_forced
#print axioms VOA.GaugedBetaGammaNonVacuity.stress_not_closed
#print axioms VOA.GaugedBetaGammaNonVacuity.abelian_one
#print axioms VOA.GaugedBetaGammaNonVacuity.abelian_not_injective
