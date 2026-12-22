/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.SphereCorrelators.BRST

/-!
# Vacuum functionals from a grading by charge

If a super near-VOA has states of weight zero besides the multiples of the vacuum, a vacuum
functional has to be chosen.  Suppose that the algebra is also graded by an integer charge, which
is additive under all products, and that the states of weight zero with charge at most zero are the
multiples of the vacuum.  Then the coefficient of the vacuum among the states of weight zero and
charge zero is a vacuum functional.  It is multiplicative on the states of weight zero, because the
product of two states of positive charge has positive charge.

The example to keep in mind is a ghost system `b_a(z) c^b(w) ∼ δ_a^b / (z - w)` with `b_a` of weight
one and `c^a` of weight zero, where the states of weight zero are the polynomials in the zero modes
of the `c^a`.  The charge is the ghost number, and the functional is the one for which correlation
functions vanish unless the numbers of `b_a` and of `c^a` agree.

An operator that preserves the weight, does not lower the charge and annihilates the vacuum, such as
a BRST differential for the ghost number, has image in the kernel of this functional.

## Main declarations

* `IsolatesVacuum` — the conditions on the grading.
* `IsolatesVacuum.vacuumFunctional` — **the vacuum functional.**
* `IsolatesVacuum.vacuumFunctional_of_charge_ne`, `vacuumFunctional_of_weight_ne` — it vanishes on
  states of nonzero charge and on states of nonzero weight.
* `IsolatesVacuum.vacuumFunctional_map` — it vanishes on the image of the operators just described.
* `IsolatesVacuum.brstInvariant` — **it is BRST-invariant**, for every BRST complex with this
  grading.
-/

open scoped BigOperators

namespace VOA

/-- A linear map vanishes on a vector if it vanishes on its homogeneous components. -/
theorem map_eq_zero_of_homogProj {ι : Type*} [DecidableEq ι] {M N : Type*} [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N] (A : ι → Submodule ℂ M) [DirectSum.Decomposition A]
    (f : M →ₗ[ℂ] N) {x : M} (h : ∀ i, f (homogProj A i x) = 0) : f x = 0 := by
  obtain ⟨s, hs, -⟩ := exists_sum_homogProj A x
  rw [← hs, map_sum]
  exact Finset.sum_eq_zero fun i _ => h i

end VOA

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-- A grading of a super near-VOA by an integer charge **isolates the vacuum** if the states of
weight zero with charge at most zero are the multiples of the vacuum. -/
structure IsolatesVacuum (V : SuperNearVOA 𝒱) (G : ℤ → Submodule ℂ 𝒱) : Prop where
  isInternal : DirectSum.IsInternal G
  /-- The charge is additive under all products. -/
  additive : ∀ g g', ∀ u ∈ G g, ∀ v ∈ G g', ∀ n : ℤ, V.smul u n v ∈ G (g + g')
  vacuum_mem : V.vacuum ∈ G 0
  conformal_mem : V.conformalVector ∈ G 0
  vacuum_ne_zero : V.vacuum ≠ 0
  weight_zero : ∀ g ≤ 0, ∀ x ∈ V.grading 0, x ∈ G g → ∃ c : ℂ, x = c • V.vacuum
  /-- All weights other than zero have positive real part. -/
  pos : ∀ h : ℂ, h ≠ 0 → V.grading h ≠ ⊥ → 0 < h.re

namespace IsolatesVacuum

variable {V : SuperNearVOA 𝒱} {G : ℤ → Submodule ℂ 𝒱} (H : IsolatesVacuum V G)
include H

/-- The components of given charge of a state of definite weight have the same weight. -/
theorem homogProj_mem_grading [DirectSum.Decomposition G] (g : ℤ) {h : ℂ} {x : 𝒱}
    (hx : x ∈ V.grading h) : homogProj G g x ∈ V.grading h := by
  refine V.mem_grading_of_L0_eq ?_
  rw [← homogProj_comm G (V.L 0) (fun j y hy => ?_), V.L0_eigenvalue hx, map_smul]
  have := H.additive 0 j _ H.conformal_mem y hy (0 + 1)
  rwa [zero_add] at this

/-- The coefficient of the vacuum among the states of weight zero and charge zero. -/
noncomputable def coord : 𝒱 →ₗ[ℂ] ℂ :=
  letI := H.isInternal.chooseDecomposition
  (Module.Projective.exists_dual_eq_one ℂ H.vacuum_ne_zero).choose ∘ₗ V.wtProj 0 ∘ₗ homogProj G 0

private theorem coord_vacuum : H.coord V.vacuum = 1 := by
  let := H.isInternal.chooseDecomposition
  refine Eq.trans ?_ (Module.Projective.exists_dual_eq_one ℂ H.vacuum_ne_zero).choose_spec
  rw [coord, LinearMap.comp_apply, LinearMap.comp_apply, homogProj_of_mem G H.vacuum_mem,
    V.wtProj_of_mem V.vacuum_mem]

private theorem coord_of_charge_ne {g : ℤ} (hg : g ≠ 0) {x : 𝒱} (hx : x ∈ G g) : H.coord x = 0 := by
  let := H.isInternal.chooseDecomposition
  rw [coord, LinearMap.comp_apply, LinearMap.comp_apply, homogProj_of_mem_ne G hg hx, map_zero,
    map_zero]

private theorem coord_of_weight_ne {h : ℂ} (hh : h ≠ 0) {x : 𝒱} (hx : x ∈ V.grading h) :
    H.coord x = 0 := by
  let := H.isInternal.chooseDecomposition
  rw [coord, LinearMap.comp_apply, LinearMap.comp_apply,
    V.wtProj_of_mem_ne hh (H.homogProj_mem_grading 0 hx), map_zero]

/-- The coefficient of the vacuum is multiplicative on the states of weight zero. -/
private theorem coord_smul {u x : 𝒱} (hu : u ∈ V.grading 0) (hx : x ∈ V.grading 0) :
    H.coord (V.smul u (-1) x) = H.coord u * H.coord x := by
  -- Both sides are bilinear, so `u` and `x` can be taken to have a definite charge.
  let := H.isInternal.chooseDecomposition
  obtain ⟨B, hB⟩ : ∃ B : 𝒱 →ₗ[ℂ] 𝒱 →ₗ[ℂ] ℂ, ∀ u x, B u x =
      H.coord (V.smul u (-1) x) - H.coord u * H.coord x := by
    refine ⟨LinearMap.mk₂ ℂ (fun u x => H.coord (V.smul u (-1) x) - H.coord u * H.coord x)
      (fun u v x => ?_) (fun c u x => ?_) (fun u x y => ?_) fun c u x => ?_, fun _ _ => rfl⟩
    · rw [V.smul_add_left, map_add, map_add]; ring
    · rw [V.smul_smul_left, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    · rw [V.smul_add_right, map_add, map_add]; ring
    · rw [V.smul_smul_right, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [← sub_eq_zero, ← hB, ← LinearMap.flip_apply]
  refine map_eq_zero_of_homogProj G (B.flip x) fun g => ?_
  refine map_eq_zero_of_homogProj G (B _) fun g' => ?_
  rw [hB]
  have hu := H.homogProj_mem_grading g hu
  have hx := H.homogProj_mem_grading g' hx
  have hu' := homogProj_mem G g u
  have hx' := homogProj_mem G g' x
  generalize homogProj G g u = u at hu hu' ⊢
  generalize homogProj G g' x = x at hx hx' ⊢
  rcases le_or_gt g 0 with hg | hg
  · obtain ⟨c, rfl⟩ := H.weight_zero g hg u hu hu'
    rw [V.smul_smul_left, map_smul, map_smul, H.coord_vacuum, SuperVertexAlgebra.smul_def,
      V.vacuum_Y, mode_one, ite_eq_left rfl, Module.End.one_apply, smul_eq_mul, smul_eq_mul,
      mul_one, sub_self]
  rw [H.coord_of_charge_ne hg.ne' hu', zero_mul, sub_zero]
  rcases le_or_gt g' 0 with hg' | hg'
  · obtain ⟨c, rfl⟩ := H.weight_zero g' hg' x hx hx'
    rw [V.smul_smul_right, V.smul_neg_one_vacuum, map_smul, H.coord_of_charge_ne hg.ne' hu',
      smul_zero]
  · exact H.coord_of_charge_ne (by omega) (H.additive g g' u hu' x hx' (-1))

/-- **The vacuum functional of a grading by charge that isolates the vacuum**: the coefficient of
the vacuum among the states of weight zero and charge zero. -/
noncomputable def vacuumFunctional : VacuumFunctional V :=
  .ofCharacter V H.coord H.coord_vacuum (fun _ hu _ hx => H.coord_smul hu hx)
    (fun _ hh _ hx => H.coord_of_weight_ne hh hx) H.pos

theorem vacuumFunctional_of_charge_ne {g : ℤ} (hg : g ≠ 0) {x : 𝒱} (hx : x ∈ G g) :
    H.vacuumFunctional x = 0 := H.coord_of_charge_ne hg hx

theorem vacuumFunctional_of_weight_ne {h : ℂ} (hh : h ≠ 0) {x : 𝒱} (hx : x ∈ V.grading h) :
    H.vacuumFunctional x = 0 := H.coord_of_weight_ne hh hx

/-- The vacuum functional vanishes on the image of an operator that preserves the weight, raises the
charge by `d ≥ 0` and annihilates the vacuum: only states of weight zero and charge `-d` could
contribute, and these are multiples of the vacuum. -/
theorem vacuumFunctional_map {D : Module.End ℂ 𝒱} (hD : ∀ h, ∀ x ∈ V.grading h, D x ∈ V.grading h)
    {d : ℤ} (hd : 0 ≤ d) (hG : ∀ g, ∀ x ∈ G g, D x ∈ G (g + d)) (hvac : D V.vacuum = 0) (x : 𝒱) :
    H.vacuumFunctional (D x) = 0 := by
  let := H.isInternal.chooseDecomposition
  refine map_eq_zero_of_homogProj V.grading (H.coord ∘ₗ D) fun h => ?_
  have hx := homogProj_mem V.grading h x
  rcases eq_or_ne h 0 with rfl | hh
  · refine map_eq_zero_of_homogProj G (H.coord ∘ₗ D) fun g => ?_
    have hx := H.homogProj_mem_grading g hx
    have hx' := homogProj_mem G g (homogProj V.grading 0 x)
    rw [LinearMap.comp_apply]
    rcases le_or_gt g 0 with hg | hg
    · obtain ⟨c, hc⟩ := H.weight_zero g hg _ hx hx'
      rw [hc, map_smul, hvac, smul_zero, map_zero]
    · exact H.coord_of_charge_ne (by omega) (hG g _ hx')
  · exact H.coord_of_weight_ne hh (hD h _ hx)

end IsolatesVacuum

/-- **BRST invariance.**  If the ghost number of a BRST complex isolates the vacuum, the vacuum
functional vanishes on all exact states. -/
theorem IsolatesVacuum.brstInvariant {V : SuperNearVOA 𝒱}
    {C : BRST.BRSTComplex V.toSuperVertexAlgebra} (H : IsolatesVacuum V C.ghost) :
    BRSTInvariant C H.vacuumFunctional :=
  H.vacuumFunctional_map C.Q_wt zero_le_one C.Q_ghost C.Q_vacuum

end VOA.SphereCorrelators
