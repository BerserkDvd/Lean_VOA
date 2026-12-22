/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.RelativeProducts
import VOA.Core.SuperVertexSubalgebra

/-!
# Restricting a BRST complex to a vertex subalgebra

A subalgebra that is preserved by the differential and graded by ghost number carries a BRST
complex of its own, and `BRSTComplex.cohomology` makes its cohomology a vertex superalgebra.
Relative cohomology is the case where the subalgebra is a joint kernel of zero modes: cycles are
relative, and a boundary counts only if it has a relative primitive.

## Main definitions and results

* `BRSTComplex.restrict`: the restricted complex.
* `BRSTComplex.restrict_stable`: the same data in the form used by `RelativeProducts`.
* `BRSTComplex.restrict_mode`: the products of the vertex superalgebra are the products of
  `RelativeProducts.Stable.prod`. The two quotients agree definitionally.
* `BRSTComplex.vacuum_ne_zero_of_weight_zero`: the vacuum class is nonzero as soon as the vectors
  of weight zero are multiples of a nonzero vacuum.
* `BRSTComplex.relativeNearVOA`: the conformal version.
-/

namespace VOA.BRST.BRSTComplex

open Module (End)

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

section Restrict

variable {V : SuperVertexAlgebra 𝒱} (C : BRSTComplex V) (S : SuperVertexSubalgebra V)
  (hQ : ∀ x ∈ S.carrier, C.Q x ∈ S.carrier)
  (hg : DirectSum.IsInternal fun j => (C.ghost j).comap S.carrier.subtype)

/-- The complex on a vertex subalgebra preserved by the differential. -/
def restrict : BRSTComplex S.toSuperVertexAlgebra where
  ghost j := (C.ghost j).comap S.carrier.subtype
  ghost_isInternal := hg
  Q := C.Q.restrict hQ
  Q_wt h x hx := C.Q_wt h (x : 𝒱) hx
  Q_odd p x hx := C.Q_odd p (x : 𝒱) hx
  Q_ghost j x hx := C.Q_ghost j (x : 𝒱) hx
  Q_sq := LinearMap.ext fun x => Subtype.ext (C.Q_apply_Q (x : 𝒱))
  Q_deriv u v n := Subtype.ext <| by
    have h := C.Q_deriv (u : 𝒱) (v : 𝒱) n
    rw [← S.sgn_coe] at h
    exact h

@[simp] theorem restrict_Q_coe (x : S.carrier) :
    (((C.restrict S hQ hg).Q x : S.carrier) : 𝒱) = C.Q x := rfl

include hQ in
/-- The subalgebra is stable in the sense of `RelativeProducts`. -/
theorem restrict_stable : RelativeProducts.Stable C S.carrier where
  differential := hQ
  parity x hx := by
    rw [← S.sgn_coe ⟨x, hx⟩]
    exact Subtype.property _
  product x hx y hy n := S.mode_mem x hx n y hy

/-- The products of the vertex superalgebra are those defined on the relative quotient. -/
theorem restrict_mode (n : ℤ) (x y : (C.restrict S hQ hg).Coh) :
    mode ((C.restrict S hQ hg).cohomology.Y x) n y =
      (C.restrict_stable S hQ).prod n x y := by
  obtain ⟨a, rfl⟩ := (C.restrict S hQ hg).prj_surjective x
  obtain ⟨b, rfl⟩ := (C.restrict S hQ hg).prj_surjective y
  exact (C.restrict S hQ hg).mode_Ycohom a n b

end Restrict

section Vacuum

variable {V : SuperVertexAlgebra 𝒱} (C : BRSTComplex V)

/-- If the vectors of weight zero are multiples of a nonzero vacuum, the vacuum is not exact. -/
theorem vacuum_not_mem_imQ_of_weight_zero (h0 : V.grading 0 ≤ Submodule.span ℂ {V.vacuum})
    (hne : V.vacuum ≠ 0) : V.vacuum ∉ C.imQ := by
  classical
  let := V.isInternal.chooseDecomposition
  intro hmem
  obtain ⟨a, ha⟩ := C.mem_imQ.mp hmem
  have hs := homogProj_shift V.grading C.Q (Equiv.refl ℂ) C.Q_wt 0 a
  rw [Equiv.refl_apply, ha, homogProj_of_mem V.grading V.vacuum_mem] at hs
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h0 (homogProj_mem V.grading 0 a))
  rw [← hc, map_smul, C.Q_vacuum, smul_zero] at hs
  exact hne hs

/-- The vacuum class is nonzero under the same hypothesis. -/
theorem vacuum_ne_zero_of_weight_zero (h0 : V.grading 0 ≤ Submodule.span ℂ {V.vacuum})
    (hne : V.vacuum ≠ 0) : C.cohomology.vacuum ≠ 0 := by
  intro hz
  rw [cohomology_vacuum, C.prj_eq_zero, vacK_coe] at hz
  exact C.vacuum_not_mem_imQ_of_weight_zero h0 hne hz

/-- Weight zero in cohomology is spanned by the vacuum class. -/
theorem weight_zero_cohomology (h0 : V.grading 0 ≤ Submodule.span ℂ {V.vacuum}) :
    C.cohomology.grading 0 ≤ Submodule.span ℂ {C.cohomology.vacuum} := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := C.mem_gradingH.mp hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h0 hx)
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  rw [cohomology_vacuum, ← map_smul]
  exact congrArg C.prj (Subtype.ext hc)

/-- A weight that does not occur in the complex does not occur in cohomology. -/
theorem weight_eq_bot {h : ℂ} (hh : V.grading h = ⊥) : C.cohomology.grading h = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := C.mem_gradingH.mp hy
  rw [hh, Submodule.mem_bot] at hx
  rw [show x = 0 from Subtype.ext hx, map_zero]

end Vacuum

section Conformal

variable {W : SuperNearVOA 𝒱} (C : BRSTComplex W.toSuperVertexAlgebra)
  (S : SuperVertexSubalgebra W.toSuperVertexAlgebra)
  (hQ : ∀ x ∈ S.carrier, C.Q x ∈ S.carrier)
  (hg : DirectSum.IsInternal fun j => (C.ghost j).comap S.carrier.subtype)
  (hω : W.conformalVector ∈ S.carrier) (hc : C.Q W.conformalVector = 0)

/-- **Conformal structure on relative cohomology.** If the conformal vector is closed and lies in
the subalgebra, its class makes the relative cohomology a super near-VOA of the same central
charge. -/
noncomputable def relativeNearVOA : SuperNearVOA (C.restrict S hQ hg).Coh :=
  cohomologyNearVOA (W := (S.toVOASubalgebra hω).toSuperNearVOA) (C.restrict S hQ hg)
    (Subtype.ext hc)

@[simp] theorem relativeNearVOA_centralCharge :
    (C.relativeNearVOA S hQ hg hω hc).centralCharge = W.centralCharge := rfl

theorem relativeNearVOA_toSuperVertexAlgebra :
    (C.relativeNearVOA S hQ hg hω hc).toSuperVertexAlgebra = (C.restrict S hQ hg).cohomology := rfl

end Conformal

end VOA.BRST.BRSTComplex
