/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging.Currents

/-!
# Gauge-invariant states and flavour currents

A matter state with no singular products with the gauge currents defines a relative class of ghost
number zero. This gives a homomorphism of vertex superalgebras from the commutant of the gauge
currents to relative cohomology. It is not injective in general: if the gauge algebra is abelian,
the gauge currents lie in their own commutant, and their classes vanish.

In particular, currents of another Lie algebra that commute with the gauge currents descend to
relative cohomology with the same level.

## Main definitions and results

* `Currents.toCohomology`: the map, with `toCohomology_vacuum`, `toCohomology_mode`,
  `toCohomology_mem_grading`, `toCohomology_mem_parity` and `toCohomology_mem_degree`. It is the map
  `Gauge.Insertion.mapH` used for commutants of affine actions, see `insertion_mapH`.
* `Currents.toCohomology_current`, `Currents.toCohomology_not_injective`: the classes of abelian
  gauge currents vanish.
* `Currents.descend`: **flavour currents in relative cohomology**.
-/

namespace VOA.AffineGeneral.Gauging.Currents

open Sl2SemiInfinite ComplexFermion
open scoped TensorProduct

noncomputable section

variable {𝔤 𝔣 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔣] [LieAlgebra ℂ 𝔣]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {U : Space M} {W : Space N} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (X : Currents U.va (-killingForm ℂ 𝔤)) (e : Module.Basis ι ℂ 𝔤) (F : Family ι W.va)

private theorem tmul_vacuum_singlet {x : M} (hx : x ∈ X.commutant) (a : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode ((U.tensor W).va.Y ((X.gauge e W F).K a)) m (x ⊗ₜ[ℂ] W.va.vacuum) = 0 := by
  rw [X.gauge_K_tmul e F, hx _ m hm, TensorProduct.zero_tmul]

theorem tmul_vacuum_mem_relative {x : M} (hx : x ∈ X.commutant) :
    x ⊗ₜ[ℂ] W.va.vacuum ∈ (X.gauge e W F).relative :=
  Gauge.relative_bare _ (bare U W F x) fun a => X.tmul_vacuum_singlet e F hx a 0 le_rfl

theorem Q_tmul_vacuum {x : M} (hx : x ∈ X.commutant) :
    (X.gauge e W F).Q (x ⊗ₜ[ℂ] W.va.vacuum) = 0 :=
  Gauge.Q_closed _ (bare U W F x) fun a m hm => X.tmul_vacuum_singlet e F hx a m hm

/-- The class of a state with no singular products with the gauge currents. -/
def toCohomology : X.commutant →ₗ[ℂ] (X.gauge e W F).relativeComplex.Coh where
  toFun x := (X.gauge e W F).cls (x ⊗ₜ[ℂ] W.va.vacuum) (X.tmul_vacuum_mem_relative e F x.2)
    (X.Q_tmul_vacuum e F x.2)
  map_add' x y := by
    refine Eq.trans ?_ (map_add (X.gauge e W F).relativeComplex.prj _ _)
    exact congrArg (X.gauge e W F).relativeComplex.prj
      (Subtype.ext (Subtype.ext (TensorProduct.add_tmul _ _ _)))
  map_smul' c x := by
    refine Eq.trans ?_ (map_smul (X.gauge e W F).relativeComplex.prj _ _)
    exact congrArg (X.gauge e W F).relativeComplex.prj
      (Subtype.ext (Subtype.ext (TensorProduct.smul_tmul' _ _ _).symm))

theorem toCohomology_apply (x : X.commutant) : X.toCohomology e F x =
    (X.gauge e W F).cls (x ⊗ₜ[ℂ] W.va.vacuum) (X.tmul_vacuum_mem_relative e F x.2)
      (X.Q_tmul_vacuum e F x.2) := rfl

theorem insertion_mapH (hne : W.va.vacuum ≠ 0) :
    (X.insertion e F hne).mapH = X.toCohomology e F := rfl

theorem toCohomology_vacuum : X.toCohomology e F ⟨U.va.vacuum, X.vacuum_mem_commutant⟩ =
    (X.gauge e W F).cohomology.vacuum := rfl

/-- The map preserves all products. -/
theorem toCohomology_mode (x y : X.commutant) (n : ℤ) : X.toCohomology e F
      (mode ((X.commutantSubalgebra U.cov).toSuperVertexAlgebra.Y x) n y) =
    mode ((X.gauge e W F).cohomology.Y (X.toCohomology e F x)) n (X.toCohomology e F y) := by
  refine Eq.trans ?_ ((X.gauge e W F).cls_mode (hxQ := X.Q_tmul_vacuum e F x.2)
    (hyQ := X.Q_tmul_vacuum e F y.2) n).symm
  exact congrArg (X.gauge e W F).relativeComplex.prj (Subtype.ext (Subtype.ext
    (tenY_left_unit U.va W.va _ _ _ _).symm))

theorem toCohomology_mem_grading {x : X.commutant} {h : ℂ} (hx : (x : M) ∈ U.va.grading h) :
    X.toCohomology e F x ∈ (X.gauge e W F).cohomology.grading h := by
  refine (X.gauge e W F).relativeComplex.mem_gradingH.mpr ⟨_, ?_, rfl⟩
  have := tmul_mem_tenGrading_add U.va W.va hx W.va.vacuum_mem
  rwa [add_zero] at this

theorem toCohomology_mem_parity {x : X.commutant} {p : ZMod 2} (hx : (x : M) ∈ U.va.parity p) :
    X.toCohomology e F x ∈ (X.gauge e W F).cohomology.parity p := by
  refine (X.gauge e W F).relativeComplex.mem_parityH.mpr ⟨_, ?_, rfl⟩
  exact TensorVA.tmul_mem_tenParity U.va W.va hx (by rw [sub_self]; exact W.va.vacuum_parity)

/-- The classes in the image have ghost number zero. -/
theorem toCohomology_mem_degree (x : X.commutant) :
    X.toCohomology e F x ∈ (X.gauge e W F).cohomologyDegree 0 := by
  refine (X.gauge e W F).relativeComplex.mem_ghostH.mpr ⟨_, ?_, rfl⟩
  refine ((ghosts U W F).mem_grading 0 _).mpr ?_
  rw [Int.cast_zero, zero_smul]
  exact Gauge.Bare.neutral (bare U W F x)

/-! ### Abelian gauge algebras -/

section Abelian

variable [IsLieAbelian 𝔤]

include X in
/-- Abelian gauge currents have no singular products with each other. -/
theorem current_mem_commutant (x : 𝔤) : X.K x ∈ X.commutant := fun y m hm => by
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h
  · rw [X.simple, trivial_lie_zero, map_zero]
  · rw [X.double, killingForm, LieModule.traceForm_eq_zero_of_isTrivial, neg_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_smul]
  · have := U.va.grading_mode _ (X.weight y) _ (X.weight x) m
    rwa [show (1 : ℂ) + 1 - (m : ℂ) - 1 = ((1 - m : ℤ) : ℂ) by push_cast; ring,
      U.pos.int _ (by omega), Submodule.mem_bot] at this

/-- The classes of abelian gauge currents vanish: the current of a basis vector is the image of
the corresponding antighost. -/
theorem toCohomology_current (x : 𝔤) :
    X.toCohomology e F ⟨X.K x, X.current_mem_commutant x⟩ = 0 := by
  refine LinearMap.congr_fun (e.ext fun a => ?_ :
    X.toCohomology e F ∘ₗ X.K.codRestrict X.commutant X.current_mem_commutant = 0) x
  have hs : adMatrix e a = 0 := by
    ext i j
    rw [adMatrix, structureConstant, trivial_lie_zero, map_zero]
    rfl
  have hQ : (X.gauge e W F).Q ((ghosts U W F).ψ a) = X.K (e a) ⊗ₜ[ℂ] W.va.vacuum := by
    rw [Gauge.Q_b, Gauge.total, adjointGhost, hs, map_zero, add_zero]
    rfl
  have hb (i : ι) : mode ((U.tensor W).va.Y ((ghosts U W F).ψ i)) 0 ((ghosts U W F).ψ a) = 0 :=
    ((ghosts U W F).product i a 0 0 0 le_rfl).trans (ite_eq_right (by simp))
  refine ((X.gauge e W F).cls_eq_zero
    (hQ := X.Q_tmul_vacuum e F (X.current_mem_commutant (e a)))).mpr
      ⟨(ghosts U W F).ψ a, ((X.gauge e W F).mem_relative _).mpr ⟨hb, fun i => ?_⟩, hQ⟩
  rw [← (X.gauge e W F).cartan i 0, LinearMap.add_apply, Module.End.mul_apply,
    Module.End.mul_apply, hb, map_zero, add_zero, hQ]
  exact (X.gauge e W F).free i 0 a 0 le_rfl

/-- For an abelian gauge algebra the map is not injective, unless all gauge currents vanish. -/
theorem toCohomology_not_injective {x : 𝔤} (hx : X.K x ≠ 0) :
    ¬Function.Injective (X.toCohomology e F) := fun h =>
  hx (congrArg Subtype.val (h ((X.toCohomology_current e F x).trans (map_zero _).symm)))

end Abelian

/-! ### Flavour currents -/

/-- **Flavour currents.** Currents that commute with the gauge currents descend to relative
cohomology, and their level does not change. -/
def descend {C : LinearMap.BilinForm ℂ 𝔣} (Z : Currents U.va C) (hZ : ∀ y, Z.K y ∈ X.commutant) :
    Currents (X.gauge e W F).cohomology C where
  K := X.toCohomology e F ∘ₗ Z.K.codRestrict X.commutant hZ
  even y := X.toCohomology_mem_parity e F (Z.even y)
  weight y := X.toCohomology_mem_grading e F (Z.weight y)
  simple x y := (X.toCohomology_mode e F ⟨_, hZ x⟩ ⟨_, hZ y⟩ 0).symm.trans
    (congrArg (X.toCohomology e F) (Subtype.ext (Z.simple x y)))
  double x y := (X.toCohomology_mode e F ⟨_, hZ x⟩ ⟨_, hZ y⟩ 1).symm.trans <| by
    rw [← toCohomology_vacuum, ← map_smul]
    exact congrArg (X.toCohomology e F) (Subtype.ext (Z.double x y))

end
end VOA.AffineGeneral.Gauging.Currents
