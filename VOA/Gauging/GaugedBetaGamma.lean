/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging.ConformalRelative
import VOA.Gauging.Flavor
import VOA.Gauging.SymplecticBosons

/-!
# Gauged beta-gamma systems

A gauged beta-gamma system is given by a finite-dimensional Lie algebra `𝔤` and a
finite-dimensional symplectic representation `(E, ω)` with

`tr_E (ρ x ρ y) = 2 tr_𝔤 (ad x ad y)`.

The symplectic bosons of `E` carry quadratic currents `J_x` of level `-(1/2) tr_E`, so this is the
condition that the level be minus the Killing form. The BRST charge is the zero mode of
`cᵃ J_a - (1/2) f_{ab}^c :b_c cᵃ cᵇ:`, and the algebra attached to the system is the cohomology of
this charge relative to the zero modes of `b_a` and of the total currents.

For a representation `R` with `tr_R (ρ x ρ y) = tr_𝔤 (ad x ad y)` one takes `E = R ⊕ R*`. The
symplectic bosons are then beta-gamma systems of weight one half valued in `R`.

## Main definitions and results

* `GaugedBetaGamma`: the condition on `(ρ, ω)`, with `GaugedBetaGamma.cotangent` for `R ⊕ R*` and
  `GaugedBetaGamma.sum` for direct sums of representations.
* `GaugedBetaGamma.cohomology`: **relative BRST cohomology**, a vertex superalgebra.
* `GaugedBetaGamma.half`, `GaugedBetaGamma.weight_zero`: weights lie in `½ℤ≥0`, and weight zero
  consists of the multiples of a nonzero vacuum.
* `GaugedBetaGamma.nearVOA`: for unimodular `𝔤`, the conformal structure, of central charge
  `-(1/2) dim E - 2 dim 𝔤` by `GaugedBetaGamma.nearVOA_centralCharge`.
* `GaugedBetaGamma.flavor`: a representation `σ` on `E` that preserves `ω`, commutes with the gauge
  action and satisfies `tr_E (ρ x σ y) = 0` gives currents of level `-(1/2) tr_E (σ x σ y)` in
  relative cohomology. The special cases are `GaugedBetaGamma.cotangentFlavor` for symmetries of
  `R`, and `GaugedBetaGamma.copiesFlavor` for symmetries of a multiplicity space.
* `GaugedBetaGamma.copies`: matter `E ⊗ S`, with `S` a multiplicity space.
* `SymplecticBosonAlgebra.couple`: symplectic bosons together with any other algebra that carries
  currents, with the corresponding condition on the levels. The conformal structure is
  `SymplecticBosonAlgebra.coupleNearVOA`.

Worked examples are in `VOA.Gauging.GaugedExamples` and `VOA.Gauging.AbelianExamples`.

The construction takes an algebra of symplectic bosons, a basis of `𝔤` and a system of ghosts as
arguments. All three exist, by `exists_symplecticBosonAlgebra`, `Module.finBasis` and `ghostPower`.
Independence of these choices is not proved here.
-/

namespace VOA.AffineGeneral.Gauging

open Sl2SemiInfinite ComplexFermion
open Module (End Dual finrank)
open RelativeEnergy (GhostPower)
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- **A gauged beta-gamma system**: a symplectic representation whose trace form is twice the
Killing form. Both spaces are meant to be finite-dimensional, and the results below assume it. In
infinite dimension `LinearMap.trace` is zero and the last condition has no content. -/
structure GaugedBetaGamma (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (ω : LinearMap.BilinForm ℂ E) : Prop where
  nondegenerate : ω.Nondegenerate
  alternating : ω.IsAlt
  invariant : Preserves ρ ω
  /-- The level of the matter currents is minus the Killing form. -/
  anomaly : traceForm ρ = (2 : ℂ) • killingForm ℂ 𝔤

namespace GaugedBetaGamma

/-- Matter in `R ⊕ R*`. The condition is that the trace form of `R` be the Killing form. -/
theorem cotangent {R : Type*} [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ R} (h : traceForm ρ = killingForm ℂ 𝔤) :
    GaugedBetaGamma (cotangentRep ρ) (cotangentForm R) where
  nondegenerate := nondegenerate_cotangentForm
  alternating := isAlt_cotangentForm
  invariant := preserves_cotangentForm ρ
  anomaly := by rw [traceForm_cotangentRep, h]

/-- Matter in `E ⊗ S`, with `𝔤` acting on `E`. The product of the two forms has to be alternating,
so one of them is alternating and the other symmetric. -/
theorem copies {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ S] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {κ : LinearMap.BilinForm ℂ E}
    {η : LinearMap.BilinForm ℂ S} (hκ : κ.Nondegenerate) (hη : η.Nondegenerate)
    (ha : (LinearMap.BilinForm.tmul κ η).IsAlt) (hρ : Preserves ρ κ)
    (h : (finrank ℂ S : ℂ) • traceForm ρ = (2 : ℂ) • killingForm ℂ 𝔤) :
    GaugedBetaGamma (copiesRep ρ S) (LinearMap.BilinForm.tmul κ η) where
  nondegenerate := hκ.tmul hη
  alternating := ha
  invariant := hρ.copies η
  anomaly := by rw [traceForm_copiesRep, h]

/-- Matter in a direct sum. The trace forms add. -/
theorem sum {E' : Type*} [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ E'] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {σ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E'}
    {ω : LinearMap.BilinForm ℂ E} {η : LinearMap.BilinForm ℂ E'} (hω : ω.Nondegenerate)
    (hη : η.Nondegenerate) (aω : ω.IsAlt) (aη : η.IsAlt) (hρ : Preserves ρ ω)
    (hσ : Preserves σ η) (h : traceForm ρ + traceForm σ = (2 : ℂ) • killingForm ℂ 𝔤) :
    GaugedBetaGamma (sumRep ρ σ) (orthogonalSum ω η) where
  nondegenerate := nondegenerate_orthogonalSum hω hη
  alternating := isAlt_orthogonalSum aω aη
  invariant := hρ.sum hσ
  anomaly := by rw [traceForm_sumRep, h]

variable {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {ω : LinearMap.BilinForm ℂ E} (H : GaugedBetaGamma ρ ω)
  [FiniteDimensional ℂ E]

/-- An algebra of symplectic bosons for the matter representation exists. -/
theorem nonempty_matter (H : GaugedBetaGamma ρ ω) : Nonempty (SymplecticBosonAlgebra ω) :=
  exists_symplecticBosonAlgebra H.nondegenerate H.alternating

variable (A : SymplecticBosonAlgebra ω)

/-- The matter currents, of level minus the Killing form. -/
def currents : Currents A.algebra.va (-killingForm ℂ 𝔤) :=
  (A.fields.currents H.nondegenerate ρ H.invariant).congr (by
    rw [H.anomaly, koszul_zero_left]
    module)

theorem currents_K (x : 𝔤) :
    (H.currents A).K x = A.fields.quadratic H.nondegenerate (ρ x) := rfl

variable {n : ℕ} (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)

/-- The gauge datum on symplectic bosons tensored with ghosts. -/
abbrev gauge : Gauge e (ghosts A.algebra (ghostSpace P) P.fields) :=
  (H.currents A).standardGauge e P

/-- The space underlying relative BRST cohomology. -/
abbrev Coh : Type _ := (H.gauge A e P).relativeComplex.Coh

/-- **The vertex superalgebra of a gauged beta-gamma system**: relative BRST cohomology. -/
abbrev cohomology : SuperVertexAlgebra (H.Coh A e P) := (H.gauge A e P).cohomology

/-- The vacuum is nonzero and spans weight zero. -/
theorem weight_zero : (H.cohomology A e P).vacuum ≠ 0 ∧
    (H.cohomology A e P).grading 0 = Submodule.span ℂ {(H.cohomology A e P).vacuum} :=
  (H.currents A).gauge_weight_zero e P A.weight_zero A.vacuum_ne_zero

/-- The BRST charge is not zero unless `𝔤` acts trivially. -/
theorem Q_ne_zero {x : 𝔤} (hx : ρ x ≠ 0) : (H.gauge A e P).Q ≠ 0 :=
  (H.currents A).standardGauge_Q_ne_zero e P (x := x)
    (A.fields.quadratic_ne_zero H.nondegenerate (H.invariant x) A.vacuum_ne_zero hx)

/-- Weights lie in `½ℤ≥0`. -/
theorem half (h : ℂ) (hh : (H.cohomology A e P).grading h ≠ ⊥) : ∃ m : ℕ, (m : ℂ) = 2 * h := by
  have h1 : (A.algebra.tensor (ghostSpace P)).va.grading h ≠ ⊥ := by
    intro h0
    refine hh ((H.gauge A e P).relativeComplex.weight_eq_bot ?_)
    refine (Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext ?_
    exact (Submodule.mem_bot ℂ).mp (h0 ▸ (show (x : A.space ⊗[ℂ] P.space) ∈ _ from hx))
  obtain ⟨a, b, ha, hb, rfl⟩ := PositiveEnergy.exists_of_tenGrading_ne_bot h1
  obtain ⟨k, hk⟩ := A.half a ha
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, b = l := by
    by_contra hl
    exact hb (P.nat b fun ⟨l, h⟩ => hl ⟨l, h.symm⟩)
  exact ⟨k + 2 * l, by push_cast; rw [hk]; ring⟩

/-- Translation on relative cohomology. -/
def translation : TranslationCovariant (H.cohomology A e P) :=
  (H.gauge A e P).cohomologyTranslation

/-! ### Conformal structure -/

variable (hu : Unimodular 𝔤)

/-- **Conformal structure.** For a unimodular Lie algebra, relative BRST cohomology is a super
near-VOA. -/
def nearVOA : SuperNearVOA (H.Coh A e P) :=
  (H.currents A).nearVOA e P (A.stressTensor H.nondegenerate)
    (fun x => A.fields.stress_quadratic H.nondegenerate (ρ x)) hu

/-- **The central charge.** -/
theorem nearVOA_centralCharge :
    (H.nearVOA A e P hu).centralCharge = -(finrank ℂ E / 2 : ℂ) - 2 * finrank ℂ 𝔤 := by
  have h := (H.currents A).nearVOA_centralCharge e P (A.stressTensor H.nondegenerate)
    (fun x => A.fields.stress_quadratic H.nondegenerate (ρ x)) hu
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  exact h

theorem nearVOA_toSuperVertexAlgebra :
    (H.nearVOA A e P hu).toSuperVertexAlgebra = H.cohomology A e P := rfl

/-! ### Flavour symmetries -/

variable {𝔣 : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣] {σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ E}
  (hσ : Preserves σ ω) (hc : ∀ x y, Commute (ρ x) (σ y))
  (ht : ∀ x y, LinearMap.trace ℂ E (ρ x * σ y) = 0)

/-- The matter currents of a flavour symmetry. -/
def flavorMatter : Currents A.algebra.va (-(1 / 2 : ℂ) • traceForm σ) :=
  (A.fields.currents H.nondegenerate σ hσ).congr (by rw [koszul_zero_left])

include hc ht in
theorem flavorMatter_mem_commutant (y : 𝔣) :
    (H.flavorMatter A hσ).K y ∈ (H.currents A).commutant :=
  A.fields.quadratic_mem_commutant H.nondegenerate ρ H.invariant (fun x => hc x y) fun x => ht x y

/-- **Flavour currents.** Symmetries of the matter that commute with the gauge algebra, with
vanishing mixed traces, act on relative cohomology by currents of level `-(1/2) tr_E`. -/
def flavor : Currents (H.cohomology A e P) (-(1 / 2 : ℂ) • traceForm σ) :=
  (H.currents A).descend (W := ghostSpace P) e P.fields (H.flavorMatter A hσ)
    (H.flavorMatter_mem_commutant A hσ hc ht)

end GaugedBetaGamma

namespace GaugedBetaGamma

variable {𝔣 : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣] {n : ℕ} (e : Module.Basis (Fin n) ℂ 𝔤)
  (P : GhostPower n)

/-- Flavour currents for matter in `R ⊕ R*`. A representation on `R` that commutes with the gauge
algebra, with vanishing mixed traces, gives currents of level `-tr_R`. -/
def cotangentFlavor {R : Type*} [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ R} (H : GaugedBetaGamma (cotangentRep ρ) (cotangentForm R))
    (A : SymplecticBosonAlgebra (cotangentForm R)) (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ R)
    (hc : ∀ x y, Commute (ρ x) (σ y)) (ht : ∀ x y, LinearMap.trace ℂ R (ρ x * σ y) = 0) :
    Currents (H.cohomology A e P) (-traceForm σ) :=
  (H.flavor A e P (preserves_cotangentForm σ) (fun x y => commute_cotangentRep (hc x y))
    fun x y => by rw [trace_cotangentRep_mul, ht, mul_zero]).congr (by
      rw [traceForm_cotangentRep]
      module)

/-- Flavour currents for matter in `E ⊗ S`. A representation on `S` that preserves the form gives
currents of level `-(1/2) (dim E) tr_S`. The mixed traces vanish. -/
def copiesFlavor {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ S] {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {κ : LinearMap.BilinForm ℂ E}
    {η : LinearMap.BilinForm ℂ S}
    (H : GaugedBetaGamma (copiesRep ρ S) (LinearMap.BilinForm.tmul κ η))
    (A : SymplecticBosonAlgebra (LinearMap.BilinForm.tmul κ η)) (hη : η.Nondegenerate)
    (σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ S) (hσ : Preserves σ η) :
    Currents (H.cohomology A e P) (-(finrank ℂ E / 2 : ℂ) • traceForm σ) :=
  (H.flavor A e P (hσ.flavor κ) (fun x y => commute_copiesRep_flavorRep ρ σ x y)
    fun x y => by
      rw [trace_copiesRep_mul_flavorRep, DualPair.trace_eq_zero hη (hσ y), mul_zero]).congr (by
        rw [traceForm_flavorRep]
        module)

end GaugedBetaGamma

/-! ### Further matter -/

namespace SymplecticBosonAlgebra

variable [FiniteDimensional ℂ E] {ω : LinearMap.BilinForm ℂ E} (A : SymplecticBosonAlgebra ω)
  (hω : ω.Nondegenerate) {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} (hρ : Preserves ρ ω)
  {N : Type*} [AddCommGroup N] [Module ℂ N] {W : Space N} {B : LinearMap.BilinForm ℂ 𝔤}
  (Z : Currents W.va B) (h : traceForm ρ = (2 : ℂ) • (killingForm ℂ 𝔤 + B))

/-- **Further matter.** Symplectic bosons together with another vertex superalgebra that carries
currents of level `B`. The total level is minus the Killing form if `tr_E` is twice the sum of the
Killing form and `B`. -/
def couple : Currents (A.algebra.tensor W).va (-killingForm ℂ 𝔤) :=
  ((A.fields.currents hω ρ hρ).tensor Z).congr (by
    rw [h, koszul_zero_left]
    module)

/-- The currents do not vanish unless `𝔤` acts trivially on the symplectic bosons. -/
theorem couple_K_ne_zero (hne : W.va.vacuum ≠ 0) {x : 𝔤} (hx : ρ x ≠ 0) :
    (A.couple hω hρ Z h).K x ≠ 0 :=
  (A.fields.currents hω ρ hρ).tensor_K_ne_zero Z hne
    (A.fields.quadratic_ne_zero hω (hρ x) A.vacuum_ne_zero hx)

variable {n : ℕ} (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)

/-- The BRST charge is not zero unless `𝔤` acts trivially on the symplectic bosons. -/
theorem couple_Q_ne_zero (hne : W.va.vacuum ≠ 0) {x : 𝔤} (hx : ρ x ≠ 0) :
    ((A.couple hω hρ Z h).standardGauge e P).Q ≠ 0 :=
  (A.couple hω hρ Z h).standardGauge_Q_ne_zero e P (A.couple_K_ne_zero hω hρ Z h hne hx)

/-- If the vacuum of the further matter is nonzero and spans weight zero, the same holds in
relative BRST cohomology. -/
theorem couple_weight_zero (h0 : W.va.grading 0 ≤ Submodule.span ℂ {W.va.vacuum})
    (hne : W.va.vacuum ≠ 0) :
    ((A.couple hω hρ Z h).standardGauge e P).cohomology.vacuum ≠ 0 ∧
      ((A.couple hω hρ Z h).standardGauge e P).cohomology.grading 0 =
        Submodule.span ℂ {((A.couple hω hρ Z h).standardGauge e P).cohomology.vacuum} :=
  (A.couple hω hρ Z h).gauge_weight_zero e P
    (weight_zero_tensor A.weight_zero h0 (.inl A.im_eq_zero))
    (Space.tensor_vacuum_ne_zero A.vacuum_ne_zero hne)

variable {d : ℂ} (R : StressTensor W d) (hZ : ∀ x, mode (W.va.Y R.vector) 2 (Z.K x) = 0)
  (hu : Unimodular 𝔤)

/-- The conformal structure of relative BRST cohomology with further matter. -/
def coupleNearVOA :
    SuperNearVOA ((A.couple hω hρ Z h).standardGauge e P).relativeComplex.Coh :=
  (A.couple hω hρ Z h).nearVOA e P ((A.stressTensor hω).tensor R)
    (Currents.tensor_two (X := A.fields.currents hω ρ hρ)
      (fun x => A.fields.stress_quadratic hω (ρ x)) hZ) hu

theorem coupleNearVOA_centralCharge :
    (A.coupleNearVOA hω hρ Z h e P R hZ hu).centralCharge =
      d - finrank ℂ E / 2 - 2 * finrank ℂ 𝔤 := by
  refine ((A.couple hω hρ Z h).nearVOA_centralCharge e P ((A.stressTensor hω).tensor R)
    (Currents.tensor_two (X := A.fields.currents hω ρ hρ)
      (fun x => A.fields.stress_quadratic hω (ρ x)) hZ) hu).trans ?_
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  ring

end SymplecticBosonAlgebra

end
end VOA.AffineGeneral.Gauging
