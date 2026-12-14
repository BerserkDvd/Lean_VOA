/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeMatter

/-!
# Transgression of the current difference for arbitrary finite Lie data

The double pole fixes the normalization and produces precisely the ghost
stress tensor. The coadjoint simple pole cancels the adjoint ghost current.
-/

namespace VOA.AffineGeneral
open ComplexFermion Sl2SemiInfinite
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
  {D : LieData κ ι} {F : Family ι W}
namespace Gauge
variable (A : Gauge D F)
local notation "b" => F.ψ
local notation "c" => F.χ
local notation "J" => D.adjointGhost F
local notation "f" => D.structureConstant
local notation "Y" => W.Y


/-- A normalized dual matter current. -/
structure Dual (A : Gauge D F) where
  state : ι → V
  wt : ∀ i, state i ∈ W.grading 1
  even : ∀ i, state i ∈ W.parity 0
  bare : ∀ i, Bare F (state i)
  simple : ∀ a i, mode (Y (A.K a)) 0 (state i) = -∑ j, f a j i • state j
  double : ∀ a i, mode (Y (A.K a)) 1 (state i) = if a = i then W.vacuum else 0

def stress (F : Family ι W) := ∑ i, mode (W.Y (F.χ i)) (-2) (F.ψ i)

namespace Dual
variable {A : Gauge D F} (P : Dual A)

def primitive := ∑ i, mode (Y (b i)) (-1) (P.state i)
def quad := ∑ i, mode (Y (A.K i)) (-1) (P.state i)

theorem weight : P.primitive ∈ W.grading 2 := by
  refine Submodule.sum_mem _ fun i _ => ?_
  have h := W.grading_mode _ (F.weight i 0) _ (P.wt i) (-1)
  norm_num at h
  exact h

theorem odd : P.primitive ∈ W.parity 1 :=
  Submodule.sum_mem _ fun i _ => W.parity_mode _ (F.odd i 0) _ (P.even i) (-1)

theorem number : F.number P.primitive = -P.primitive := by
  rw [primitive, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.number_derivation (F.odd i 0), F.number_ψ, map_neg, mode_neg, LinearMap.neg_apply,
    (P.bare i).neutral, map_zero, add_zero]

theorem Q_state (i : ι) :
    A.Q (P.state i) =
      -(∑ a, ∑ j, f a j i • mode (Y (c a)) (-1) (P.state j)) +
      mode (Y (c i)) (-2) W.vacuum := by
  rw [A.Q_current (P.bare i) (P.wt i), Finset.sum_add_distrib]
  simp only [P.simple, P.double, map_neg, map_sum, map_smul, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro a _ ha
    rw [ite_eq_right ha, map_zero]
  · simp

private theorem cancel :
    ∑ i, mode (Y (J i)) (-1) (P.state i) =
      -(∑ i, ∑ a, ∑ j, f a j i • mode (Y (b i)) (-1) (mode (Y (c a)) (-1) (P.state j))) := by
  have e (i : ι) := (P.bare i).adjoint D i (-1) le_rfl
  simp only [e, ite_true, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D.structureConstant_antisymm j a i, neg_smul]

theorem transgression : A.Q P.primitive = P.quad + stress F := by
  have step (i : ι) :
      A.Q (mode (Y (b i)) (-1) (P.state i)) =
        mode (Y (A.K i)) (-1) (P.state i) + mode (Y (J i)) (-1) (P.state i) +
        (∑ a, ∑ j, f a j i • mode (Y (b i)) (-1) (mode (Y (c a)) (-1) (P.state j))) +
        mode (Y (c i)) (-2) (b i) := by
    have e := LinearMap.congr_fun (A.cartan i (-1)) (P.state i)
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, P.Q_state,
      total, map_add W.Y, mode_add, LinearMap.add_apply] at e
    have h := LinearMap.congr_fun (F.car i i 0 1 (-1) (-2)) W.vacuum
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, (W.creation _).1,
      ite_eq_right (by omega), LinearMap.zero_apply] at h
    rw [eq_sub_of_add_eq' e, map_add, eq_neg_of_add_eq_zero_left h]
    simp only [map_neg, map_sum, map_smul]
    abel
  simp only [primitive, map_sum, step, Finset.sum_add_distrib]
  rw [P.cancel, quad, stress]
  abel

theorem horizontal (a : ι) : mode (Y (b a)) 0 P.primitive = 0 := by
  rw [primitive, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e := LinearMap.congr_fun (F.car a i 0 0 0 (-1)) (P.state i)
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    P.bare i a 0 0 le_rfl, map_zero, add_zero, ite_eq_right (by omega)] at e
  exact e

theorem relative : P.primitive ∈ A.relative := by
  rw [A.mem_relative]
  refine ⟨P.horizontal, fun a => ?_⟩
  have e := LinearMap.congr_fun (A.cartan a 0) P.primitive
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, P.horizontal, map_zero,
    add_zero, P.transgression] at e
  rw [← e, map_add, quad, stress, map_sum, map_sum]
  refine (congrArg₂ (· + ·) (show _ = (0 : V) from ?_)
    (show _ = (0 : V) from ?_)).trans (zero_add _)
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [← commute F.translation (F.odd a 0) (A.even i) (A.free a 0 i),
      P.bare i a 0 0 le_rfl, map_zero]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have t := LinearMap.congr_fun (F.car a i 0 1 0 (-2)) (b i)
    have h : mode (Y (b a)) 0 (b i) = 0 := by
      rw [F.product a i 0 0 0 le_rfl, ite_eq_right (by omega)]
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, h, map_zero,
      add_zero, ite_eq_right (by omega)] at t
    exact t

end Dual
end Gauge
end
end VOA.AffineGeneral
