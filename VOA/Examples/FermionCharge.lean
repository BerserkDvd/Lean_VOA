/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionCurrents
import VOA.Examples.SeriesExponential
import VOA.Examples.MatrixEndpointStress

/-!
# Removing the charge oscillator from a matrix bilinear

The trace current has level equal to the number of pairs. Its positive
modes act on the two-point series by monomial shifts. Multiplying by the
exponential of the negative charge modes cancels these shifts and leaves
the traceless affine Ward identities unchanged.
-/

namespace VOA.ComplexFermion.Family
open AffineGeneral AffineGeneral.MatrixCurrent LieAlgebra.SpecialLinear
open Sl2SemiInfinite Sl2CosetConcrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : SuperVertexAlgebra V} (F : Family ι W)

local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "tr" => Matrix.trace

open SeriesExponential
variable [Fintype ι]

/-- Coefficients of the exponent, with only strictly positive indices used. -/
def correction (r : ℕ) : Module.End ℂ V :=
  (-((r:ℂ) * N)⁻¹) • F.charge (-(r:ℤ))

theorem correct_affine (m : ℤ) (x : S) :
    Relation F.correction (F.affine.op m x) 0 0 := by
  intro r hr v
  simp only [correction, LinearMap.smul_apply, map_smul, F.affine_charge, zero_smul,
    ite_self, add_zero]

theorem correct_zero : Relation F.correction (F.charge 0) 0 0 := by
  intro r hr v
  simp only [correction, LinearMap.smul_apply, map_smul, F.charge_comm 0 _ v,
    Int.cast_zero, zero_mul, ite_self, zero_smul, add_zero]

theorem correct_positive [Nonempty ι] (m : ℕ) (hm : 0 < m) :
    Relation F.correction (F.charge m) m (-1) := by
  intro r hr v
  simp only [correction, LinearMap.smul_apply, map_smul, F.charge_comm m (-(r:ℤ)) v, smul_add]
  by_cases e : m = r
  · subst r
    have h : (m:ℂ) * N ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') card_ne
    rw [ite_eq_left rfl, ite_eq_left (by omega), smul_smul, neg_mul, Int.cast_natCast,
      inv_mul_cancel₀ h]
  · rw [ite_eq_right e, ite_eq_right (by omega), zero_smul, smul_zero]

def series : M →ₗ[ℂ] (ℕ → V) := LinearMap.pi F.bare

/-- Coefficients of the charge-subtracted two-point series. -/
def stripped (d : ℕ) : M →ₗ[ℂ] V := (exponential F.correction d).comp F.series

theorem stripped_initial (X : M) : F.stripped 0 X = tr X • W.vacuum := by
  rw [stripped, LinearMap.comp_apply, exponential_zero]
  exact F.initial X

theorem stripped_first [Nonempty ι] (X : M) :
    F.stripped 1 X = F.affine.op (-1) (proj X) W.vacuum := by
  rw [stripped, LinearMap.comp_apply, exponential_one]
  change F.state X + F.correction 1 (F.bare 0 X) =
    mode (W.Y (F.state (proj X).val)) (-1) W.vacuum
  rw [F.initial, correction, LinearMap.smul_apply, Nat.cast_one, Nat.cast_one, one_mul,
    map_smul, (W.creation _).1, proj_val, map_sub, map_smul]
  have h : F.charge (-1) W.vacuum = F.state 1 := (W.creation _).1
  rw [h, neg_smul, smul_smul, mul_comm, ← div_eq_mul_inv, sub_eq_add_neg]

/-- Every coefficient is killed by the entire nonnegative charge algebra. -/
theorem stripped_highest [Nonempty ι] (m d : ℕ) (X : M) :
    F.charge m (F.stripped d X) = 0 := by
  rw [stripped, LinearMap.comp_apply]
  by_cases hm : m = 0
  · subst m
    have h : post (F.charge 0) (F.series X) = 0 :=
      funext fun r => F.charge_neutral r X
    rw [Nat.cast_zero, F.correct_zero.pass (Or.inr rfl), h, map_zero, zero_smul, add_zero]
  · have h : post (F.charge m) (F.series X) = delay m (F.series X) :=
      funext fun r => F.charge_pos r m (by omega) X
    rw [(F.correct_positive m (by omega)).pass (Or.inl (by omega)), h,
      exponential_delay, neg_one_smul, add_neg_cancel]

theorem stripped_action (m : ℤ) (x : S) (d : ℕ) (X : M) :
    F.affine.op m x (F.stripped d X) =
      exponential F.correction d (post (F.affine.op m x) (F.series X)) := by
  rw [stripped, LinearMap.comp_apply, (F.correct_affine m x).pass (Or.inr rfl),
    zero_smul, add_zero]

theorem stripped_zero (x : S) (d : ℕ) (X : M) :
    F.affine.op 0 x (F.stripped d X) = F.stripped d (x.val*X-X*x.val) := by
  have h : post (F.affine.op 0 x) (F.series X) = F.series (x.val*X-X*x.val) :=
    funext fun r => F.ward_zero x.val X r
  rw [stripped_action, h]
  rfl

theorem stripped_pos (m : ℕ) (hm : 0 < m) (x : S) (d : ℕ) (X : M) :
    F.affine.op m x (F.stripped d X) =
      if m ≤ d then F.stripped (d-m) (x.val*X) else 0 := by
  have h : post (F.affine.op m x) (F.series X) = delay m (F.series (x.val*X)) :=
    funext fun r => F.ward_pos x.val X r m hm
  rw [stripped_action, h, exponential_delay]
  rfl

theorem stripped_moving : Moving F.affine F.stripped where
  initial := F.stripped_initial
  zero d x X := F.stripped_zero x d X
  one d x X := by
    have h := F.stripped_pos 1 (by decide) x (d+1) X
    rwa [ite_eq_left (by omega), Nat.add_sub_cancel, Nat.cast_one] at h

theorem bare_grade (d : ℕ) (X : M) : F.bare d X ∈ W.grading d :=
  bilinear_grade W F.ψ F.χ 1 0 (by norm_num) (fun i => F.weight i 0) (fun i => F.weight i 1) d X

theorem stripped_grade (d : ℕ) (X : M) : F.stripped d X ∈ W.grading d := by
  refine exponential_mem F.correction (fun j => W.grading j) ?_ (F.series X)
    (fun j => F.bare_grade j X) d
  intro r _ j v hv
  apply Submodule.smul_mem
  have h := W.grading_mode _ (F.bare_grade 1 1) v hv (-(r:ℤ))
  rw [Nat.cast_one, Int.cast_neg, Int.cast_natCast,
    show (1:ℂ) + j - -(r:ℂ) - 1 = ↑(j+r : ℕ) by push_cast; ring] at h
  exact h

end
end VOA.ComplexFermion.Family
