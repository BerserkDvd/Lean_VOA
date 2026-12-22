/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.GaugeRelative
import VOA.Gauging.Closure
import VOA.Gauging.Space

/-!
# Relative BRST cohomology of a gauged current algebra

For a gauge datum `A : Gauge e F` the relative subspace is the joint kernel of the zero modes
`b_a(0)` and `T_a(0)`, where `T_a` is `Gauge.total`, the sum of the matter current `K_a` and the
ghost current. It is a vertex subalgebra, the BRST charge preserves it, and the cohomology of the
restricted charge is a vertex superalgebra. A class is a relative cycle modulo the image of
relative vectors, not modulo all exact vectors.

## Main definitions and results

* `Gauge.relativeSubalgebra`: the relative subspace as a vertex subalgebra.
* `Gauge.relativeComplex`: the restricted BRST complex, graded by ghost number.
* `Gauge.cohomology`: **relative BRST cohomology as a vertex superalgebra**.
* `Gauge.cohomology_mode`: its products are those of `RelativeProducts`.
* `Gauge.cohomologyDegree`: the grading by ghost number, which is additive under all products by
  `Gauge.mode_mem_cohomologyDegree`.
* `Gauge.cohomology_vacuum_ne_zero`, `Gauge.cohomology_weight_zero`: weight zero consists of the
  multiples of a nonzero vacuum class whenever this holds in the relative subspace.
* `Gauge.cohomologySpace`: relative cohomology with its translation operator and the properties of
  its gradings, so that it can serve as matter in a further gauging.
-/

namespace VOA.AffineGeneral.Gauge

open ComplexFermion Sl2SemiInfinite
open Module (End)

noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
  {e : Module.Basis ι ℂ 𝔤} {F : Family ι W} (A : Gauge e F)

/-- The relative subspace is a vertex subalgebra. -/
def relativeSubalgebra : SuperVertexSubalgebra W :=
  .ofModes A.relative (Sum.elim F.ψ A.total) (fun _ => 0) (fun _ => le_rfl)
    (fun x => by rw [A.mem_relative, Sum.forall]; rfl) (h := fun _ => 1)
    (p := Sum.elim (fun _ => 1) fun _ => 0) (Sum.rec (fun a => F.weight a 0) A.total_wt)
    (Sum.rec (fun a => F.odd a 0) A.total_even) fun _ x hx _ n y hy => A.relative_mode x hx y hy n

theorem mem_relativeSubalgebra (x : V) : x ∈ A.relativeSubalgebra.carrier ↔
    (∀ a, mode (W.Y (F.ψ a)) 0 x = 0) ∧ ∀ a, mode (W.Y (A.total a)) 0 x = 0 :=
  A.mem_relative x

/-- The relative complex: the BRST charge and the ghost grading on the relative subalgebra. -/
def relativeComplex : BRST.BRSTComplex A.relativeSubalgebra.toSuperVertexAlgebra :=
  A.absolute.restrict A.relativeSubalgebra A.relative_Q A.internal

/-- **Relative BRST cohomology as a vertex superalgebra.** -/
def cohomology : SuperVertexAlgebra A.relativeComplex.Coh :=
  A.relativeComplex.cohomology

/-- The products are those defined on the relative quotient by `RelativeProducts`. -/
theorem cohomology_mode (n : ℤ) (x y : A.relativeComplex.Coh) :
    mode (A.cohomology.Y x) n y = A.stable.prod n x y :=
  A.absolute.restrict_mode A.relativeSubalgebra A.relative_Q A.internal n x y

/-- The class of a relative cycle. -/
def cls (x : V) (hx : x ∈ A.relative) (hQ : A.Q x = 0) : A.relativeComplex.Coh :=
  A.relativeComplex.prj ⟨⟨x, hx⟩, A.relativeComplex.mem_kerQ.mpr (Subtype.ext hQ)⟩

/-- Every class has a relative cycle as representative. -/
theorem exists_cls (y : A.relativeComplex.Coh) : ∃ x hx hQ, A.cls x hx hQ = y := by
  obtain ⟨⟨⟨x, hx⟩, hQ⟩, rfl⟩ := A.relativeComplex.prj_surjective y
  exact ⟨x, hx, congrArg Subtype.val (A.relativeComplex.mem_kerQ.mp hQ), rfl⟩

/-- A class vanishes exactly when the cycle has a relative primitive. -/
theorem cls_eq_zero {x : V} {hx : x ∈ A.relative} {hQ : A.Q x = 0} :
    A.cls x hx hQ = 0 ↔ ∃ y ∈ A.relative, A.Q y = x := by
  rw [cls, A.relativeComplex.prj_eq_zero, A.relativeComplex.mem_imQ]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, y.2, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- Products of classes are classes of products. -/
theorem cls_mode {x y : V} {hx : x ∈ A.relative} {hxQ : A.Q x = 0} {hy : y ∈ A.relative}
    {hyQ : A.Q y = 0} (n : ℤ) :
    mode (A.cohomology.Y (A.cls x hx hxQ)) n (A.cls y hy hyQ) =
      A.cls (mode (W.Y x) n y) (A.relative_mode x hx y hy n)
        (A.absolute.Q_mode_eq_zero hxQ n hyQ) :=
  A.relativeComplex.mode_Ycohom _ n _

theorem cohomology_vacuum :
    A.cohomology.vacuum = A.cls W.vacuum A.vacuum_mem A.absolute.Q_vacuum := rfl

/-! ### Ghost number -/

/-- Ghost number is additive under all products. -/
theorem absolute_ghostAdditive : A.absolute.GhostAdditive := by
  intro g g' u hu v hv n
  have h : F.number (mode (W.Y u) n v) =
      mode (W.Y (F.number u)) n v + mode (W.Y u) n (F.number v) := by
    obtain ⟨a, ha, b, hb, rfl⟩ := (BRST.parGrading W).exists_parity_decomp u
    simp only [map_add, mode_add, LinearMap.add_apply, F.number_derivation ha,
      F.number_derivation hb]
    abel
  refine (F.mem_grading _ _).mpr ?_
  rw [h, (F.mem_grading g u).mp hu, (F.mem_grading g' v).mp hv, map_smul, map_smul, mode_smul,
    LinearMap.smul_apply, ← add_smul, Int.cast_add]

theorem relativeComplex_ghostAdditive : A.relativeComplex.GhostAdditive :=
  fun g g' u hu v hv n => A.absolute_ghostAdditive g g' u hu v hv n

/-- Relative cohomology in a given ghost number. -/
abbrev cohomologyDegree (j : ℤ) : Submodule ℂ A.relativeComplex.Coh := A.relativeComplex.ghostH j

/-- Relative cohomology is the direct sum of its ghost-number components. -/
theorem cohomologyDegree_internal : DirectSum.IsInternal A.cohomologyDegree :=
  A.relativeComplex.ghostH_isInternal

theorem mode_mem_cohomologyDegree {i j : ℤ} {x y : A.relativeComplex.Coh}
    (hx : x ∈ A.cohomologyDegree i) (hy : y ∈ A.cohomologyDegree j) (n : ℤ) :
    mode (A.cohomology.Y x) n y ∈ A.cohomologyDegree (i + j) :=
  A.relativeComplex.ghostH_mode A.relativeComplex_ghostAdditive hx hy n

theorem vacuum_mem_cohomologyDegree : A.cohomology.vacuum ∈ A.cohomologyDegree 0 := by
  refine A.relativeComplex.mem_ghostH.mpr ⟨_, ?_, rfl⟩
  refine (F.mem_grading 0 W.vacuum).mpr ?_
  rw [F.number_zero W.vacuum (fun _ => (W.creation _).2) (fun _ => (W.creation _).2),
    Int.cast_zero, zero_smul]

section Vacuum

variable (h0 : ∀ x ∈ A.relative, x ∈ W.grading 0 → x ∈ Submodule.span ℂ {W.vacuum})

include h0 in
theorem relative_weight_zero : A.relativeSubalgebra.toSuperVertexAlgebra.grading 0 ≤
    Submodule.span ℂ {A.relativeSubalgebra.toSuperVertexAlgebra.vacuum} := by
  intro x hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h0 x x.2 hx)
  exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩

include h0 in
/-- The vacuum class is nonzero if relative vectors of weight zero are multiples of a nonzero
vacuum. -/
theorem cohomology_vacuum_ne_zero (hne : W.vacuum ≠ 0) : A.cohomology.vacuum ≠ 0 :=
  A.relativeComplex.vacuum_ne_zero_of_weight_zero (A.relative_weight_zero h0)
    fun h => hne (congrArg Subtype.val h)

include h0 in
/-- If relative vectors of weight zero are multiples of the vacuum, weight zero in cohomology is
spanned by the vacuum class. -/
theorem cohomology_weight_zero :
    A.cohomology.grading 0 = Submodule.span ℂ {A.cohomology.vacuum} :=
  le_antisymm (A.relativeComplex.weight_zero_cohomology (A.relative_weight_zero h0))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr A.cohomology.vacuum_mem)

end Vacuum

/-! ### Closure properties -/

/-- Translation on relative cohomology. -/
def cohomologyTranslation : TranslationCovariant A.cohomology :=
  A.relativeComplex.translation (A.relativeSubalgebra.translation F.translation)

theorem cohomology_parityCompatible (h : TensorVA.ParityCompatible W) :
    TensorVA.ParityCompatible A.cohomology :=
  A.relativeComplex.parityCompatible (A.relativeSubalgebra.parityCompatible h)

theorem cohomology_positiveEnergy (h : PositiveEnergy W.grading) :
    PositiveEnergy A.cohomology.grading :=
  A.relativeComplex.positiveEnergy (A.relativeSubalgebra.positiveEnergy h)

/-- Relative cohomology with the data that tensor products need. -/
def cohomologySpace {U : Gauging.Space V} {F : Family ι U.va} (A : Gauge e F) :
    Gauging.Space A.relativeComplex.Coh where
  va := A.cohomology
  cov := A.cohomologyTranslation
  par := A.cohomology_parityCompatible U.par
  pos := A.cohomology_positiveEnergy U.pos

end
end VOA.AffineGeneral.Gauge
