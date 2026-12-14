/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeCurrent

/-!
# The BRST state and Cartan relation for a finite current algebra

Writing the cubic term as half the adjoint current paired with c fixes
both the order of the factors and the sign.

The total current includes the adjoint ghost current. Its zero modes and
the antighost zero modes define the relative complex for the entire Lie
algebra, as in Beem and Garner, equation (3.2). See Notes/AffineGauging.md.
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

/-- Half of `:c^a (K_a + Jtot_a):`, with `K` the matter current. -/
def q : V := (1/2 : ℂ) • ∑ a, mode (Y (c a)) (-1) (A.K a + A.total a)

def Q : End ℂ V := mode (Y A.q) 0

theorem odd : A.q ∈ W.parity 1 := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => ?_)
  simpa only [add_zero] using W.parity_mode _ (F.odd a 1) _
    (Submodule.add_mem _ (A.even a) (A.total_even a)) (-1)

theorem weight : A.q ∈ W.grading 1 := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => ?_)
  have h := W.grading_mode _ (F.weight a 1) _
    (Submodule.add_mem _ (A.wt a) (A.total_wt a)) (-1)
  norm_num at h ⊢
  exact h

theorem degree : F.number A.q = A.q := by
  rw [q, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.number_derivation (F.odd a 1), F.number_χ, map_add F.number,
    A.neutral, A.total_neutral, zero_add, map_zero, add_zero]

omit [Fintype ι] in
theorem cb (a i : ι) :
    mode (Y (c a)) (-1) (b i) = -mode (Y (b i)) (-1) (c a) := by
  have e := LinearMap.congr_fun (F.car a i 1 0 (-1) (-1)) W.vacuum
  rw [ite_eq_right (by omega), LinearMap.add_apply, Module.End.mul_apply,
    Module.End.mul_apply, (W.creation _).1, (W.creation _).1] at e
  exact eq_neg_of_add_eq_zero_left e

private theorem contraction (i a : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (Y (b i)) m (mode (Y (c a)) (-1) (A.K a + A.total a)) =
      (if i = a ∧ m = 0 then A.K a + A.total a else 0) +
      (if m = 0 then ∑ j, f i a j • mode (Y (b j)) (-1) (c a) else 0) := by
  have e := LinearMap.congr_fun (F.car i a 0 1 m (-1)) (A.K a + A.total a)
  simp only [LinearMap.add_apply, Module.End.mul_apply, zero_add, true_and,
    show m + -1 + 1 = m by omega, map_add (mode (Y (F.gen i 0)) m),
    A.free i 0 a m hm, A.b_total i a m hm] at e
  rw [eq_sub_iff_add_eq.mpr e]
  by_cases h : m = 0
  · simp only [h, ite_true, and_true, map_neg, map_sum, map_smul, sub_eq_add_neg, neg_neg]
    congr 1
    · split <;> rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [cb, D.structureConstant_antisymm i a j, neg_smul, smul_neg]
  · simp [h]

/-- All nonnegative antighost products with the BRST state. -/
theorem b_q (i : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (Y (b i)) m A.q = if m = 0 then A.total i else 0 := by
  rw [q, map_smul, map_sum]
  simp only [A.contraction i _ m hm]
  by_cases h : m = 0
  · simp only [h, and_true, ite_true, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ]
    have e : ∑ a, ∑ j, f i a j • mode (Y (b j)) (-1) (c a) = J i := by
      rw [Finset.sum_comm]
      rfl
    rw [e, total]
    module
  · simp [h]

/-- The complete anticommutator holds at every mode, including the relative constraint. -/
theorem cartan (i : ι) (m : ℤ) :
    mode (Y (b i)) m * A.Q + A.Q * mode (Y (b i)) m = mode (Y (A.total i)) m := by
  have e := F.translation.mode_commutator_two (F.odd i 0) A.odd
    (fun j hj => by rw [A.b_q i j (by omega), ite_eq_right (by omega)]) m 0
  rw [koszul_one_one, neg_one_smul, sub_neg_eq_add, A.b_q i 0 le_rfl,
    A.b_q i 1 (by omega), ite_eq_left rfl, ite_eq_right one_ne_zero, map_zero, mode_zero,
    smul_zero, add_zero, add_zero] at e
  exact e

theorem Q_b (i : ι) : A.Q (b i) = A.total i := by
  have e := LinearMap.congr_fun (A.cartan i (-1)) W.vacuum
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Q,
    (W.creation _).2 0 le_rfl, map_zero, zero_add, (W.creation _).1, (W.creation _).1] at e
  exact e

end Gauge
end
end VOA.AffineGeneral
