/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.BRSTRestriction
import VOA.Examples.Sl2CosetConcreteTranslation
import VOA.Gauging.PositiveEnergy

/-!
# Translation, parity and positivity on subalgebras and on cohomology

Tensor products of vertex superalgebras use three properties beyond the axioms: a translation
operator, compatibility of the two gradings, and positivity of weights. Each of them passes to a
vertex subalgebra and to BRST cohomology. `Gauge.cohomologySpace` combines the three for relative
cohomology, which can therefore be tensored with other matter and gauged again.

The translation operator is unique when it exists, so no choice is involved.
-/

namespace VOA

open Module (End)
open Sl2SemiInfinite (TranslationCovariant)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Translation as a mode of the state; this is `Sl2CosetConcrete.translation_vacuum_coefficient`
written with `mode`. -/
theorem translation_apply {W : SuperVertexAlgebra M} (H : TranslationCovariant W) (x : M) :
    H.T x = mode (W.Y x) (-2) W.vacuum :=
  Sl2CosetConcrete.translation_vacuum_coefficient H x

/-- The translation operator is determined by the fields. -/
instance (W : SuperVertexAlgebra M) : Subsingleton (TranslationCovariant W) where
  allEq H K := by
    have h : H.T = K.T := LinearMap.ext fun x =>
      (translation_apply H x).trans (translation_apply K x).symm
    cases H
    cases K
    cases h
    rfl

/-- A smaller grading inherits positivity. -/
theorem PositiveEnergy.of_ne_bot {N : Type*} [AddCommGroup N] [Module ℂ N]
    {G : ℂ → Submodule ℂ M} {K : ℂ → Submodule ℂ N} (hG : PositiveEnergy G)
    (h : ∀ w, K w ≠ ⊥ → G w ≠ ⊥) : PositiveEnergy K where
  nonneg w hw := hG.nonneg w (h w hw)
  finite r := (hG.finite r).subset fun w hw => ⟨h w hw.1, hw.2⟩

namespace SuperVertexSubalgebra

variable {W : SuperVertexAlgebra M} (S : SuperVertexSubalgebra W)

/-- Translation restricts, because it is a product with the vacuum. -/
def translation (H : TranslationCovariant W) : TranslationCovariant S.toSuperVertexAlgebra where
  T := H.T.restrict fun x hx => by
    rw [translation_apply]
    exact S.mode_mem x hx (-2) _ S.vacuum_mem
  vacuum_zero := Subtype.ext H.vacuum_zero
  covariant u m := LinearMap.ext fun x => Subtype.ext <| by
    have h := LinearMap.congr_fun (H.covariant (u : M) m) (x : M)
    exact h

theorem parityCompatible (h : TensorVA.ParityCompatible W) :
    TensorVA.ParityCompatible S.toSuperVertexAlgebra := by
  intro w x hx
  change BRST.sgn S.toSuperVertexAlgebra x ∈ _
  rw [S.mem_grading, S.sgn_coe]
  exact h w x hx

theorem positiveEnergy (h : PositiveEnergy W.grading) :
    PositiveEnergy S.toSuperVertexAlgebra.grading :=
  h.of_ne_bot fun w hw hb => hw <| by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : (x : M) ∈ W.grading w := hx
    rw [hb, Submodule.mem_bot] at hx'
    exact Subtype.ext hx'

end SuperVertexSubalgebra

namespace BRST.BRSTComplex

variable {V : SuperVertexAlgebra M} (C : BRSTComplex V)

theorem Q_translation (H : TranslationCovariant V) (x : M) : C.Q (H.T x) = H.T (C.Q x) := by
  rw [translation_apply, translation_apply, C.Q_deriv, C.Q_vacuum, map_zero, add_zero]

/-- Translation on cohomology. -/
def translation (H : TranslationCovariant V) : TranslationCovariant C.cohomology where
  T := C.imQ'.mapQ C.imQ' (H.T.restrict (p := C.kerQ) (q := C.kerQ) fun x hx => by
      rw [C.mem_kerQ] at hx ⊢
      rw [C.Q_translation H, hx, map_zero]) <| by
    rintro x hx
    obtain ⟨y, hy⟩ := C.mem_imQ.mp (C.mem_imQ'.mp hx)
    refine C.mem_imQ'.mpr (C.mem_imQ.mpr ⟨H.T y, ?_⟩)
    rw [C.Q_translation H, hy]
    rfl
  vacuum_zero := by
    refine (C.prj_eq_zero (x := (H.T.restrict (p := C.kerQ) (q := C.kerQ) _) C.vacK)).mpr ?_
    change H.T V.vacuum ∈ C.imQ
    rw [H.vacuum_zero]
    exact Submodule.zero_mem _
  covariant u m := by
    obtain ⟨a, rfl⟩ := C.prj_surjective u
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := C.prj_surjective y
    have h := LinearMap.congr_fun (H.covariant (a : M) m) (x : M)
    exact congrArg C.prj (Subtype.ext h)

/-- The sign operator of the cohomology is induced by the one of the complex. -/
theorem sgn_prj (x : C.kerQ) :
    sgn C.cohomology (C.prj x) =
      C.prj ⟨sgn V x, C.mem_kerQ.mpr (C.sgn_mem_ker (C.mem_kerQ.mp x.2))⟩ := by
  let s : C.kerQ := ⟨sgn V x, C.mem_kerQ.mpr (C.sgn_mem_ker (C.mem_kerQ.mp x.2))⟩
  obtain ⟨u, hu, v, hv, he⟩ := (parGrading V).exists_parity_decomp (x : M)
  have hs : (s : M) = u - v := by
    change sgn V (x : M) = _
    rw [← he, map_add, sgn_even hu, sgn_odd hv, sub_eq_add_neg]
  have ha : (((1 / 2 : ℂ) • (x + s) : C.kerQ) : M) = u := by
    rw [Submodule.coe_smul, Submodule.coe_add, hs, ← he]
    module
  have hb : (((1 / 2 : ℂ) • (x - s) : C.kerQ) : M) = v := by
    rw [Submodule.coe_smul, Submodule.coe_sub, hs, ← he]
    module
  have h0 : C.prj ((1 / 2 : ℂ) • (x + s)) ∈ C.cohomology.parity 0 :=
    C.mem_parityH.mpr ⟨_, by rw [ha]; exact hu, rfl⟩
  have h1 : C.prj ((1 / 2 : ℂ) • (x - s)) ∈ C.cohomology.parity 1 :=
    C.mem_parityH.mpr ⟨_, by rw [hb]; exact hv, rfl⟩
  have hx : x = (1 / 2 : ℂ) • (x + s) + (1 / 2 : ℂ) • (x - s) := by module
  conv_lhs => rw [hx, map_add, map_add, sgn_even h0, sgn_odd h1, ← map_neg, ← map_add]
  exact congrArg C.prj (by module)

theorem parityCompatible (h : TensorVA.ParityCompatible V) :
    TensorVA.ParityCompatible C.cohomology := by
  intro w y hy
  obtain ⟨x, hx, rfl⟩ := C.mem_gradingH.mp hy
  change sgn C.cohomology (C.prj x) ∈ _
  rw [C.sgn_prj]
  exact C.mem_gradingH.mpr ⟨_, h w x hx, rfl⟩

theorem positiveEnergy (h : PositiveEnergy V.grading) : PositiveEnergy C.cohomology.grading :=
  h.of_ne_bot fun _ hw hb => hw (C.weight_eq_bot hb)

end BRST.BRSTComplex

end VOA
