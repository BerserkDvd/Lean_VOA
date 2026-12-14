/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Homogeneous cohomology of a single differential

Keep all degrees in one space so the same differential also defines an
ungraded quotient. No splitting or completeness of the grading is required.
-/

namespace VOA.RelativeCochain

noncomputable section

/-- A square-zero operator raising an integer degree by one. -/
structure ZGradedComplex (K : Type*) [Field K] where
  carrier : Type*
  [add : AddCommGroup carrier]
  [smul : Module K carrier]
  degSub : ℤ → Submodule K carrier
  d : Module.End K carrier
  d_sq : d.comp d = 0
  d_deg : ∀ j, (degSub j).map d ≤ degSub (j + 1)

attribute [instance] ZGradedComplex.add ZGradedComplex.smul

variable {K : Type*} [Field K]

namespace ZGradedComplex

variable (C : ZGradedComplex K)

theorem d_d (x : C.carrier) : C.d (C.d x) = 0 :=
  DFunLike.congr_fun C.d_sq x

theorem d_mem_degSub {j : ℤ} {x : C.carrier} (hx : x ∈ C.degSub j) :
    C.d x ∈ C.degSub (j + 1) :=
  C.d_deg j ⟨x, hx, rfl⟩

variable (j : ℤ)

abbrev cocycles := C.degSub j ⊓ LinearMap.ker C.d
abbrev exactSub := ((C.degSub (j - 1)).map C.d).comap (C.cocycles j).subtype
abbrev Cohomology := C.cocycles j ⧸ C.exactSub j
abbrev mkCoh := (C.exactSub j).mkQ

theorem mkCoh_surjective : Function.Surjective (C.mkCoh j) :=
  (C.exactSub j).mkQ_surjective

theorem mkCoh_eq_zero_iff (x : C.cocycles j) :
    C.mkCoh j x = 0 ↔ ∃ y ∈ C.degSub (j - 1), C.d y = x.val :=
  Submodule.Quotient.mk_eq_zero _

/-- Every homogeneous cycle in the indicated degree has a homogeneous primitive. -/
def IsAcyclicAt := ∀ x : C.cocycles j, ∃ y ∈ C.degSub (j - 1), C.d y = x.val

theorem isAcyclicAt_iff_subsingleton : C.IsAcyclicAt j ↔ Subsingleton (C.Cohomology j) := by
  simp only [IsAcyclicAt, ← C.mkCoh_eq_zero_iff]
  constructor
  · intro vanish
    have allzero (v : C.Cohomology j) : v = 0 := by
      obtain ⟨z, rfl⟩ := C.mkCoh_surjective j v
      exact vanish z
    exact ⟨fun x y => (allzero x).trans (allzero y).symm⟩
  · intro h x
    exact h.elim _ _

end ZGradedComplex

/-- A linear map preserving degrees and intertwining the two differentials. -/
structure ZGradedMap (C D : ZGradedComplex K) where
  toLinearMap : C.carrier →ₗ[K] D.carrier
  map_deg : ∀ j, (C.degSub j).map toLinearMap ≤ D.degSub j
  comm_d : D.d.comp toLinearMap = toLinearMap.comp C.d

namespace ZGradedMap

variable {C D : ZGradedComplex K} (f : ZGradedMap C D) (j : ℤ)

def onCycles : C.cocycles j →ₗ[K] D.cocycles j :=
  f.toLinearMap.restrict fun x hx => by
    refine ⟨f.map_deg j ⟨x, hx.1, rfl⟩, ?_⟩
    exact (LinearMap.congr_fun f.comm_d x).trans
      ((congrArg f.toLinearMap (LinearMap.mem_ker.mp hx.2)).trans (map_zero _))

/-- Functoriality uses witnesses one degree lower in the target. -/
def HMap : C.Cohomology j →ₗ[K] D.Cohomology j :=
  Submodule.mapQ _ _ (f.onCycles j) (by
    rintro z ⟨w, hw, he⟩
    refine ⟨f.toLinearMap w, f.map_deg _ ⟨w, hw, rfl⟩, ?_⟩
    exact (LinearMap.congr_fun f.comm_d w).trans (congrArg f.toLinearMap he))

def IsQuasiIso := ∀ q, Function.Bijective (f.HMap q)

end ZGradedMap
end
end VOA.RelativeCochain
