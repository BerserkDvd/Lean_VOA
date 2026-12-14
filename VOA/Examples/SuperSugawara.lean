/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.GaugeReduction
import VOA.Examples.DiagonalCubic
import VOA.Examples.CosetStressTensor
import VOA.Examples.InvariantCubic

/-!
# The current energy on a superalgebra with a realized action

The primary mode calculation adapts the Casimir formula to even currents
in a translated super vertex algebra.
-/

namespace VOA.AffineGeneral.Gauging.Action
open Sl2SemiInfinite Sl2CosetConcrete VacuumCurrents
open Module (End)
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {d : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℂ} {U : Space M}
    (D : LieData κ (Fin d)) (X : Action U κ k)

private theorem current_high (j : ℤ) (hj : 2 ≤ j) (x y : 𝔤) :
    X.C.op j x (X.state y) = 0 := by
  rw [state, X.C.comm, X.C.vacuum j (by omega), map_zero, X.C.vacuum _ (by omega),
    ite_eq_right (by omega), zero_smul, zero_add, add_zero]

/-- The first mode of the Sugawara state suffices to control higher
poles by the adjoint Casimir identity. -/
theorem high (hd : D.h ≠ 0) (hk : k + D.h ≠ 0) (j : ℤ) (hj : 2 ≤ j) (x : 𝔤) :
    X.C.op j x (sugawara D X.C) = 0 := by
  revert x
  induction j, hj using Int.leInduction with
  | base =>
    have kill (a b : 𝔤) : X.C.op 2 ⁅a,b⁆ (sugawara D X.C) = 0 := by
      have t := X.C.comm 1 1 a b (sugawara D X.C)
      rw [one_sugawara D X.C hk, one_sugawara D X.C hk, ite_eq_right (by omega),
        zero_smul, add_zero, show (1+1:ℤ) = 2 by decide] at t
      change X.C.op 1 a (X.state b) = X.C.op 1 b (X.state a) + _ at t
      rw [X.one, X.one, D.invariant.symm b a] at t
      exact (add_left_cancel (t.symm.trans (add_zero _).symm))
    intro x
    have e := congrArg (fun z => X.C.op 2 z (sugawara D X.C)) (D.casimir x)
    simp only [map_sum, LinearMap.sum_apply, kill, Finset.sum_const_zero, map_smul,
      LinearMap.smul_apply] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (mul_ne_zero two_ne_zero hd)
  | succ j hj ih =>
    have kill (a b : 𝔤) : X.C.op (j+1) ⁅a,b⁆ (sugawara D X.C) = 0 := by
      have t := X.C.comm j 1 a b (sugawara D X.C)
      rw [one_sugawara D X.C hk, ih, map_zero, zero_add, ite_eq_right (by omega),
        zero_smul, add_zero] at t
      exact t.symm.trans (X.current_high j hj a b)
    intro x
    have e := congrArg (fun z => X.C.op (j+1) z (sugawara D X.C)) (D.casimir x)
    simp only [map_sum, LinearMap.sum_apply, kill, Finset.sum_const_zero, map_smul,
      LinearMap.smul_apply] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (mul_ne_zero two_ne_zero hd)

theorem energy_comm (hd : D.h ≠ 0) (hk : k + D.h ≠ 0) (m : ℤ) (a : 𝔤) (x : M) :
    X.energy D (X.C.op m a x) = X.C.op m a (X.energy D x) - (m : ℂ) • X.C.op m a x := by
  have e := U.cov.mode_commutator_two (X.even a) (X.even_sugawara D)
    (fun j hj => by rw [X.real]; exact X.high D hd hk j hj a) m 1
  simp only [koszul_zero_left, one_smul, X.real m a, X.real 0 a, X.real 1 a, zero_sugawara,
    one_sugawara D _ hk,
    map_zero, mode_zero, zero_add, add_sub_cancel_right] at e
  have t := LinearMap.congr_fun e x
  simp only [LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply] at t
  unfold energy
  linear_combination (norm := module) -t

theorem energy_grade (d : ℂ) (x : M) (hx : x ∈ U.va.grading d) :
    X.energy D x ∈ U.va.grading d := by
  have h2 : sugawara D X.C ∈ U.va.grading 2 := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    rw [← X.real (-1) (D.basis i)]
    have e := U.va.grading_mode _ (X.wt (D.basis i)) _ (X.wt (D.dual i)) (-1)
    norm_num at e
    exact e
  have e := U.va.grading_mode _ h2 _ hx 1
  rw [show 2 + d - ((1:ℤ):ℂ) - 1 = d by push_cast; ring] at e
  exact e

variable {u : M} (hu : ∀ m, 0 < m → ∀ a, X.C.op m a u = 0)
include hu

theorem pair_primary (a b : 𝔤) :
    mode (U.va.Y (X.C.op (-1) a (X.state b))) 1 u = X.C.op 0 b (X.C.op 0 a u) := by
  have h : mode (U.va.Y (mode (U.va.Y (X.state a)) (-1) (X.state b))) 1 u =
      ∑ᶠ m : ℤ, if 0 ≤ m then X.C.op (-m-1) a (X.C.op (m+1) b u)
        else X.C.op (m+1) b (X.C.op (-m-1) a u) := by
    rw [U.cov.normal_product_mode (X.even a) (X.even b)]
    apply finsum_congr
    intro m
    rw [normalOrderedε_apply, koszul_zero_left, ← X.real (-m-1) a, ← X.real (m+1) b]
    split <;> simp only [one_smul, End.mul_apply, mode_apply,
      show -(-m-1)-1 = m by omega, show -(m+1)-1 = -1-1-m by omega]
  unfold state at *
  rw [X.real (-1) a] at h
  rw [h, finsum_eq_single _ (-1)]
  · norm_num
  intro m hm
  split
  · rw [hu _ (by omega), map_zero]
  · rw [hu _ (by omega), map_zero]

theorem energy_primary :
    X.energy D u =
      (2 * (k + D.h))⁻¹ • ∑ i, X.C.op 0 (D.dual i) (X.C.op 0 (D.basis i) u) := by
  let f : M →ₗ[ℂ] M :=
    { toFun := fun x => mode (U.va.Y x) 1 u
      map_add' := by intros; rw [map_add, mode_add, LinearMap.add_apply]
      map_smul' := by intros; rw [map_smul, mode_smul, LinearMap.smul_apply]; rfl }
  change f (sugawara D X.C) = _
  rw [sugawara, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => X.pair_primary hu _ _

omit hu in
theorem energy_vanishes (hx : u ∈ X.C.invariants) : X.energy D u = 0 := by
  rw [X.energy_primary D (fun m hm => hx m hm.le)]
  simp only [hx 0 le_rfl, map_zero, Finset.sum_const_zero, smul_zero]

end
end VOA.AffineGeneral.Gauging.Action
