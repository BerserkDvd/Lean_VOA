/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging.GaugedBetaGamma
import VOA.SphereCorrelators.ChargeGrading
import VOA.SphereCorrelators.TwoThreePoint
import VOA.SphereCorrelators.Wick

/-!
# Correlation functions of gauged systems

In the relative BRST cohomology of a gauged system the vacuum spans the states of weight zero, so
there is a canonical vacuum functional and with it correlation functions on the sphere.  This file
shows that they are free-field correlation functions: a correlation function of BRST classes is the
correlation function of representatives in the algebra of matter fields and ghosts.

The ghosts `cᵃ` have weight zero, so the vacuum functional on the free fields is not determined by
the weight.  It is the one for which the ghost number is conserved, see `IsolatesVacuum`: each
antighost zero mode lowers the ghost number by one, so a state of weight zero and ghost number at
most zero is annihilated by all of them, and is a multiple of the vacuum.

## Main definitions and results

* `Gauge.Conformal.isolatesVacuum`, `Gauge.Conformal.uniqueVacuum`: the two vacuum functionals.
* `Gauge.Conformal.sphereCorr_cls`: **correlation functions of BRST classes are those of their
  representatives.**
* `GaugedBetaGamma.sphereCorr_cls`: the same for gauged beta-gamma systems, where no condition is
  left, and `GaugedBetaGamma.freeFields`: Wick's theorem applies to the right-hand side.
* `Currents.sphereCorr_toCohomology`: gauge-invariant matter states have the same correlation
  functions in relative cohomology as in the matter algebra.
* `Currents.mobius`: if `L₁` vanishes on the matter states of weight one, correlation functions on
  relative cohomology are Möbius invariant; `GaugedBetaGamma.mobius`: for gauged beta-gamma systems
  this always holds.
* `Currents.sphereCorr_two`, `Currents.sphereCorr_three`: the two- and three-point functions of
  currents, with `GaugedBetaGamma.sphereCorr_flavor` and `GaugedBetaGamma.sphereCorr_flavor_three`
  for flavour currents.
-/

namespace VOA.AffineGeneral

open Sl2SemiInfinite ComplexFermion SphereCorrelators
open RelativeEnergy (GhostPower)
open scoped TensorProduct

noncomputable section

/-! ### Gauge data -/

namespace Gauge.Conformal

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {U : Gauging.Space V} {e : Module.Basis ι ℂ 𝔤}
  {F : Family ι U.va} {A : Gauge e F} {c : ℂ} {S : Gauging.StressTensor U c}
  (H : A.Conformal S)
include H

variable (hne : U.va.vacuum ≠ 0)
  (h0 : ∀ x ∈ U.va.grading 0, (∀ a, mode (U.va.Y (F.ψ a)) 0 x = 0) →
    x ∈ Submodule.span ℂ {U.va.vacuum})
  (hr : ∀ h, U.va.grading h ≠ ⊥ → h.im = 0) (hu : Unimodular 𝔤)
include hne h0 hr

/-- **The ghost number isolates the vacuum** if the states of weight zero annihilated by all
antighost zero modes are the multiples of a nonzero vacuum and all weights are real. -/
theorem isolatesVacuum : IsolatesVacuum S.nearVOA A.absolute.ghost where
  isInternal := A.absolute.ghost_isInternal
  additive := A.absolute_ghostAdditive
  vacuum_mem := (F.mem_grading 0 _).mpr <| by
    rw [Int.cast_zero, zero_smul]
    exact F.number_zero _ (fun _ => (U.va.creation _).2) fun _ => (U.va.creation _).2
  conformal_mem := (F.mem_grading 0 _).mpr <| by
    rw [Int.cast_zero, zero_smul]
    exact H.number_stress
  vacuum_ne_zero := hne
  weight_zero g hg x hx hgx := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (F.weight_zero_of_mem_grading h0 hg hx hgx)
    exact ⟨c, hc.symm⟩
  pos h hh hb := lt_of_le_of_ne (U.pos.nonneg h hb) fun h1 =>
    hh (Complex.ext h1.symm (hr h hb))

/-- Under the same conditions relative BRST cohomology has a unique vacuum. -/
theorem uniqueVacuum : UniqueVacuum (H.nearVOA hu) where
  vacuum_ne_zero := A.cohomology_vacuum_ne_zero
    (fun x hx hw => h0 x hw ((A.mem_relative x).mp hx).1) hne
  weight_zero := (A.cohomology_weight_zero
    fun x hx hw => h0 x hw ((A.mem_relative x).mp hx).1).le
  pos h hh hb := by
    have hU : U.va.grading h ≠ ⊥ := fun h1 => hb <| A.relativeComplex.weight_eq_bot <|
      (Submodule.eq_bot_iff _).mpr fun x hx =>
        Subtype.ext ((Submodule.mem_bot ℂ).mp (h1 ▸ (show (x : V) ∈ U.va.grading h from hx)))
    exact lt_of_le_of_ne (U.pos.nonneg h hU) fun h1 => hh (Complex.ext h1.symm (hr h hU))

omit hne h0 hr in
/-- **Correlation functions of BRST classes are the correlation functions of their
representatives**, for the canonical vacuum functional on relative cohomology and the vacuum
functional of the ghost number on the complex. -/
theorem sphereCorr_cls (I : IsolatesVacuum S.nearVOA A.absolute.ghost)
    (J : UniqueVacuum (H.nearVOA hu)) {m : ℕ} (v : Fin m → V) (hv : ∀ i, v i ∈ A.relative)
    (hQ : ∀ i, A.Q (v i) = 0) :
    sphereCorr J.vacuumFunctional m (fun i => A.cls (v i) (hv i) (hQ i)) =
      sphereCorr I.vacuumFunctional m v := by
  have hI : BRSTInvariant (W := S.nearVOA) A.absolute I.vacuumFunctional := I.brstInvariant
  rw [← J.eq_vacuumFunctional (I.vacuumFunctional.toRelative (W := S.nearVOA) A.absolute
    A.relativeSubalgebra A.relative_Q A.internal H.stress_mem_relative (H.Q_stress_eq_zero hu) hI)]
  · exact sphereCorr_relative (W := S.nearVOA) A.absolute A.relativeSubalgebra A.relative_Q
      A.internal H.stress_mem_relative (H.Q_stress_eq_zero hu) I.vacuumFunctional hI
      fun i => ⟨⟨v i, hv i⟩, A.relativeComplex.mem_kerQ.mpr (Subtype.ext (hQ i))⟩
  · intro h hh y hy
    obtain ⟨x, hx, rfl⟩ := A.relativeComplex.mem_gradingH.mp hy
    exact I.vacuumFunctional_of_weight_ne hh hx

end Gauge.Conformal

/-! ### Matter tensored with ghosts -/

namespace Gauging

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- **Two-point function of currents**: `⟨K_x(z₀) K_y(z₁)⟩ = B(x, y) / (z₀ - z₁)²`. -/
theorem Currents.sphereCorr_two {M : Type*} [AddCommGroup M] [Module ℂ M] {V : SuperNearVOA M}
    {B : LinearMap.BilinForm ℂ 𝔤} (X : Currents V.toSuperVertexAlgebra B) (J : UniqueVacuum V)
    (x y : 𝔤) : sphereCorr J.vacuumFunctional 2 ![X.K x, X.K y] =
      B x y • zDiff 2 0 1 ^ (-2 : ℤ) := by
  rw [sphereCorr_two_homog _ J.vacuumFunctional_of_mem_ne (X.weight x) (X.weight y) (k := 1)
    (by norm_num), SuperVertexAlgebra.smul_def, X.double, map_smul, VacuumFunctional.apply_vacuum,
    smul_eq_mul, mul_one]
  norm_num

/-- **Three-point function of currents**:
`⟨K_x(z₀) K_y(z₁) K_z(z₂)⟩ = B([x, y], z) / ((z₀ - z₁) (z₀ - z₂) (z₁ - z₂))`. -/
theorem Currents.sphereCorr_three {M : Type*} [AddCommGroup M] [Module ℂ M] {V : SuperNearVOA M}
    {B : LinearMap.BilinForm ℂ 𝔤} (X : Currents V.toSuperVertexAlgebra B) (J : UniqueVacuum V)
    (ω : MobiusVacuumFunctional V) (x y z : 𝔤) :
    sphereCorr ω.toVacuumFunctional 3 ![X.K x, X.K y, X.K z] =
      B ⁅x, y⁆ z • (zDiff 3 0 1 * zDiff 3 0 2 * zDiff 3 1 2)⁻¹ := by
  have h (x : 𝔤) : V.L 1 (X.K x) = 0 := J.L_one_eq_zero ω (X.weight x)
  rw [sphereCorr_three_current ω (X.weight x) (X.weight y) (X.weight z) (h x) (h y) (h z),
    SuperVertexAlgebra.smul_def, SuperVertexAlgebra.smul_def, X.simple, X.double, map_smul,
    VacuumFunctional.apply_vacuum, smul_eq_mul, mul_one]

namespace Currents

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {T : Space M} {c : ℂ} {n : ℕ}
  (X : Currents T.va (-killingForm ℂ 𝔤)) (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)
  (S : StressTensor T c) (hX : ∀ x, mode (T.va.Y S.vector) 2 (X.K x) = 0)
  (hT : UniqueVacuum S.nearVOA) (hr : ∀ h, T.va.grading h ≠ ⊥ → h.im = 0)

include hr in
/-- The weights of matter tensored with ghosts are real if those of the matter are. -/
private theorem im_eq_zero_tensor (h : ℂ) (hh : (T.tensor (ghostSpace P)).va.grading h ≠ ⊥) :
    h.im = 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := PositiveEnergy.exists_of_tenGrading_ne_bot hh
  rw [Complex.add_im, hr a ha, im_eq_zero_of_natSupported P.nat b hb, add_zero]

include X e hX hT hr in
/-- If the vacuum of the matter algebra is unique and all its weights are real, the ghost number
isolates the vacuum of the algebra of matter fields and ghosts. -/
theorem isolatesVacuum : IsolatesVacuum (S.tensor P.stressTensor).nearVOA
    (ghosts T (ghostSpace P) P.fields).grading :=
  (X.conformal e P S hX).isolatesVacuum
    (Space.tensor_vacuum_ne_zero (W := ghostSpace P) hT.vacuum_ne_zero P.nz)
    (fun _ hx hb => weight_zero_clean P hT.weight_zero hT.vacuum_ne_zero hx hb)
    (im_eq_zero_tensor P hr)

include hT hr in
/-- Relative cohomology has a unique vacuum. -/
theorem uniqueVacuum (hu : Unimodular 𝔤) : UniqueVacuum (X.nearVOA e P S hX hu) :=
  (X.conformal e P S hX).uniqueVacuum
    (Space.tensor_vacuum_ne_zero (W := ghostSpace P) hT.vacuum_ne_zero P.nz)
    (fun _ hx hb => weight_zero_clean P hT.weight_zero hT.vacuum_ne_zero hx hb)
    (im_eq_zero_tensor P hr) hu

/-- **Correlation functions on relative cohomology are Möbius invariant** if `L₁` vanishes on the
matter states of weight one. -/
def mobius (hu : Unimodular 𝔤) (h1 : ∀ x ∈ T.va.grading 1, S.nearVOA.L 1 x = 0) :
    MobiusVacuumFunctional (X.nearVOA e P S hX hu) :=
  (X.uniqueVacuum e P S hX hT hr hu).mobius fun _ hy => X.L_one_eq_zero e P S hX hu h1 hy

/-- **Gauge-invariant matter states** have the same correlation functions in relative cohomology as
in the matter algebra. -/
theorem sphereCorr_toCohomology (hu : Unimodular 𝔤) {m : ℕ} (v : Fin m → X.commutant) :
    sphereCorr (X.uniqueVacuum e P S hX hT hr hu).vacuumFunctional m
        (fun i => X.toCohomology (W := ghostSpace P) e P.fields (v i)) =
      sphereCorr hT.vacuumFunctional m fun i => (v i : M) := by
  have I := X.isolatesVacuum e P S hX hT hr
  refine ((X.conformal e P S hX).sphereCorr_cls hu I (X.uniqueVacuum e P S hX hT hr hu) _
    (fun i => X.tmul_vacuum_mem_relative (W := ghostSpace P) e P.fields (v i).2)
    fun i => X.Q_tmul_vacuum (W := ghostSpace P) e P.fields (v i).2).trans ?_
  have hs (u x : M) (k : ℤ) : S.nearVOA.smul u k x ⊗ₜ[ℂ] P.sva.vacuum =
      (S.tensor P.stressTensor).nearVOA.smul (u ⊗ₜ[ℂ] P.sva.vacuum) k (x ⊗ₜ[ℂ] P.sva.vacuum) :=
    (tenY_left_unit T.va (ghostSpace P).va u x _ (-k - 1)).symm
  rw [← hT.eq_vacuumFunctional (I.vacuumFunctional.pullback ((TensorProduct.mk ℂ M P.space).flip
    P.sva.vacuum) rfl (fun p x hx => ?_) fun u k x => hs u x k) fun h hh x hx => ?_]
  · exact sphereCorr_map _ I.vacuumFunctional (· ⊗ₜ[ℂ] P.sva.vacuum) rfl (fun u k x => hs u x k)
      (fun _ => rfl) _
  · exact TensorVA.tmul_mem_tenParity T.va (ghostSpace P).va hx
      (by rw [sub_self]; exact P.sva.vacuum_parity)
  · have := tmul_mem_tenGrading_add T.va (ghostSpace P).va hx P.sva.vacuum_mem
    rw [add_zero] at this
    exact I.vacuumFunctional_of_weight_ne hh this

end Currents

/-! ### Gauged beta-gamma systems -/

/-- The vacuum of the symplectic bosons is unique. -/
theorem SymplecticBosonAlgebra.uniqueVacuum {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {ω : LinearMap.BilinForm ℂ E} (A : SymplecticBosonAlgebra ω)
    (hω : ω.Nondegenerate) : UniqueVacuum (A.stressTensor hω).nearVOA where
  vacuum_ne_zero := A.vacuum_ne_zero
  weight_zero := A.weight_zero
  pos h hh hb := lt_of_le_of_ne (A.algebra.pos.nonneg h hb) fun h1 =>
    hh (Complex.ext h1.symm (A.im_eq_zero h hb))

/-- The correlation functions of symplectic bosons are Möbius invariant. -/
def SymplecticBosonAlgebra.mobius {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {ω : LinearMap.BilinForm ℂ E} (A : SymplecticBosonAlgebra ω)
    (hω : ω.Nondegenerate) : MobiusVacuumFunctional (A.stressTensor hω).nearVOA :=
  (A.uniqueVacuum hω).mobius fun _ hx => A.fields.stress_weight_one hω A.generated hx

namespace GaugedBetaGamma

open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E} {ω : LinearMap.BilinForm ℂ E} (H : GaugedBetaGamma ρ ω)
  (A : SymplecticBosonAlgebra ω) {n : ℕ} (e : Module.Basis (Fin n) ℂ 𝔤) (P : GhostPower n)

include H e in
/-- The ghost number isolates the vacuum of the algebra of symplectic bosons and ghosts. -/
theorem isolatesVacuum :
    IsolatesVacuum ((A.stressTensor H.nondegenerate).tensor P.stressTensor).nearVOA
      (ghosts A.algebra (ghostSpace P) P.fields).grading :=
  (H.currents A).isolatesVacuum e P (A.stressTensor H.nondegenerate)
    (fun x => A.fields.stress_quadratic H.nondegenerate (ρ x)) (A.uniqueVacuum H.nondegenerate)
    A.im_eq_zero

/-- Relative BRST cohomology has a unique vacuum. -/
theorem uniqueVacuum (hu : Unimodular 𝔤) : UniqueVacuum (H.nearVOA A e P hu) :=
  (H.currents A).uniqueVacuum e P (A.stressTensor H.nondegenerate)
    (fun x => A.fields.stress_quadratic H.nondegenerate (ρ x)) (A.uniqueVacuum H.nondegenerate)
    A.im_eq_zero hu

/-- **The correlation functions of a gauged beta-gamma system are Möbius invariant.** -/
def mobius (hu : Unimodular 𝔤) : MobiusVacuumFunctional (H.nearVOA A e P hu) :=
  (H.currents A).mobius e P (A.stressTensor H.nondegenerate)
    (fun x => A.fields.stress_quadratic H.nondegenerate (ρ x)) (A.uniqueVacuum H.nondegenerate)
    A.im_eq_zero hu fun _ hx => A.fields.stress_weight_one H.nondegenerate A.generated hx

@[simp] theorem mobius_toVacuumFunctional (hu : Unimodular 𝔤) :
    (H.mobius A e P hu).toVacuumFunctional = (H.uniqueVacuum A e P hu).vacuumFunctional := rfl

/-- **Correlation functions of a gauged beta-gamma system** are the correlation functions of
representatives in the algebra of symplectic bosons and ghosts. -/
theorem sphereCorr_cls (hu : Unimodular 𝔤) {m : ℕ} (v : Fin m → A.space ⊗[ℂ] P.space)
    (hv : ∀ i, v i ∈ (H.gauge A e P).relative) (hQ : ∀ i, (H.gauge A e P).Q (v i) = 0) :
    sphereCorr (H.uniqueVacuum A e P hu).vacuumFunctional m
        (fun i => (H.gauge A e P).cls (v i) (hv i) (hQ i)) =
      sphereCorr (H.isolatesVacuum A e P).vacuumFunctional m v :=
  ((H.currents A).conformal e P (A.stressTensor H.nondegenerate)
    fun x => A.fields.stress_quadratic H.nondegenerate (ρ x)).sphereCorr_cls hu
      (H.isolatesVacuum A e P) (H.uniqueVacuum A e P hu) v hv hQ

/-- The two-point function of the flavour currents. -/
theorem sphereCorr_flavor (hu : Unimodular 𝔤) {𝔣 : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣]
    {σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ E} (hσ : Preserves σ ω) (hc : ∀ x y, Commute (ρ x) (σ y))
    (ht : ∀ x y, LinearMap.trace ℂ E (ρ x * σ y) = 0) (x y : 𝔣) :
    sphereCorr (H.uniqueVacuum A e P hu).vacuumFunctional 2
        ![(H.flavor A e P hσ hc ht).K x, (H.flavor A e P hσ hc ht).K y] =
      (-(1 / 2) * LinearMap.trace ℂ E (σ x * σ y)) • zDiff 2 0 1 ^ (-2 : ℤ) :=
  (H.flavor A e P hσ hc ht).sphereCorr_two (V := H.nearVOA A e P hu) (H.uniqueVacuum A e P hu) x y

/-- The three-point function of the flavour currents. -/
theorem sphereCorr_flavor_three (hu : Unimodular 𝔤) {𝔣 : Type*} [LieRing 𝔣] [LieAlgebra ℂ 𝔣]
    {σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ E} (hσ : Preserves σ ω) (hc : ∀ x y, Commute (ρ x) (σ y))
    (ht : ∀ x y, LinearMap.trace ℂ E (ρ x * σ y) = 0) (x y z : 𝔣) :
    sphereCorr (H.uniqueVacuum A e P hu).vacuumFunctional 3 ![(H.flavor A e P hσ hc ht).K x,
        (H.flavor A e P hσ hc ht).K y, (H.flavor A e P hσ hc ht).K z] =
      (-(1 / 2) * LinearMap.trace ℂ E (σ ⁅x, y⁆ * σ z)) •
        (zDiff 3 0 1 * zDiff 3 0 2 * zDiff 3 1 2)⁻¹ :=
  (H.flavor A e P hσ hc ht).sphereCorr_three (V := H.nearVOA A e P hu) (H.uniqueVacuum A e P hu)
    (H.mobius A e P hu) x y z

variable (ω n) in
/-- The contractions of symplectic bosons, indexed by `E`, and of the ghosts `b_a` and `cᵃ`, indexed
by `(a, 0)` and `(a, 1)`. -/
def contraction : E ⊕ Fin n × Fin 2 → E ⊕ Fin n × Fin 2 → ℂ
  | .inl u, .inl v => ω u v
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr i, .inr j => if i.1 = j.1 ∧ i.2 + 1 = j.2 then 1 else 0

/-- **The symplectic bosons and the ghosts are free fields** for the vacuum functional of
`GaugedBetaGamma.sphereCorr_cls`, so Wick's theorem gives their correlation functions, see
`SphereCorrelators.FreeFields.sphereCorr_add_two`. -/
theorem freeFields :
    SphereCorrelators.FreeFields (H.isolatesVacuum A e P).vacuumFunctional
      (Sum.elim (fun u => A.fields.q u ⊗ₜ[ℂ] P.sva.vacuum) fun j : Fin n × Fin 2 =>
        A.algebra.va.vacuum ⊗ₜ[ℂ] P.fields.gen j.1 j.2)
      (Sum.elim (fun _ => 0) fun _ => 1) (fun _ _ => 0) (contraction ω n) where
  mem_parity
    | .inl u => TensorVA.tmul_mem_tenParity A.algebra.va P.sva (A.fields.parity u)
        (by simpa using P.sva.vacuum_parity)
    | .inr j => (ghosts A.algebra (ghostSpace P) P.fields).odd j.1 j.2
  map_eq_zero
    | .inl u => (H.isolatesVacuum A e P).vacuumFunctional_of_weight_ne (h := 1 / 2 + 0)
        (by norm_num) (tmul_mem_tenGrading_add A.algebra.va P.sva (A.fields.weight u)
          P.sva.vacuum_mem)
    | .inr (i, t) => by
      let F := ghosts A.algebra (ghostSpace P) P.fields
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · exact (H.isolatesVacuum A e P).vacuumFunctional_of_charge_ne (g := -1) (by decide)
          ((F.mem_grading _ _).mpr ((F.number_ψ i).trans (by simp; rfl)))
      · exact (H.isolatesVacuum A e P).vacuumFunctional_of_charge_ne (g := 1) (by decide)
          ((F.mem_grading _ _).mpr ((F.number_χ i).trans (by simp; rfl)))
  smul_eq
    | .inl u, .inl v, m => by
      refine (tenY_left_unit A.algebra.va P.sva (A.fields.q u) _ _ (-m - 1)).trans ?_
      refine (congrArg (· ⊗ₜ[ℂ] P.sva.vacuum) (A.fields.product u v m m.cast_nonneg)).trans ?_
      simp only [Nat.cast_eq_zero]
      split_ifs
      · exact TensorProduct.smul_tmul' _ _ _
      · exact TensorProduct.zero_tmul _ _
    | .inl u, .inr j, m => by
      refine (tenY_left_unit A.algebra.va P.sva (A.fields.q u) _ _ (-m - 1)).trans ?_
      refine (congrArg (· ⊗ₜ[ℂ] P.fields.gen j.1 j.2)
        ((A.algebra.va.creation (A.fields.q u)).2 m m.cast_nonneg)).trans ?_
      rw [TensorProduct.zero_tmul, contraction, zero_smul, ite_self]
    | .inr i, .inl v, m => by
      refine (bare A.algebra (ghostSpace P) P.fields _ i.1 i.2 m m.cast_nonneg).trans ?_
      rw [contraction, zero_smul, ite_self]
    | .inr i, .inr j, m => by
      refine ((ghosts A.algebra (ghostSpace P) P.fields).product i.1 j.1 i.2 j.2 m
        m.cast_nonneg).trans ?_
      rw [contraction]
      by_cases hm : m = 0
      · by_cases h : i.1 = j.1 ∧ i.2 + 1 = j.2
        · rw [ite_eq_left ⟨h.1, h.2, by rw [hm, Nat.cast_zero]⟩, ite_eq_left hm, ite_eq_left h,
            one_smul]
          rfl
        · rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩, ite_eq_left hm, ite_eq_right h, zero_smul]
      · rw [ite_eq_right fun h' => hm (by exact_mod_cast h'.2.2), ite_eq_right hm]

end GaugedBetaGamma

end Gauging

end
end VOA.AffineGeneral
