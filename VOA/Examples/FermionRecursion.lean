/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionTranslation
import VOA.Examples.FermionCharge

/-!
# The matrix recursion for a pair of fermions

Commute the fixed dual state through each negative current. The last
vacuum contribution cancels the extra endpoint of the translated product.
The resulting recursion has only ordinary matrix multiplication and a
single trace term.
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
open TranslationCovariant
variable [Fintype ι]

private theorem column (i b a j : ι) (d : ℕ) :
    ∑ r ∈ Finset.range (d+1),
      create W (F.matrixState i b) r (F.bare (d-r) (unit (a,j))) =
    -create W (F.χ j) 0 (∑ r ∈ Finset.range d,
      create W (F.matrixState i b) r (divided W (d-(r+1)) (F.ψ a))) +
    (if i = j then F.bare (d+1) (unit (a,b)) - divided W d (F.matrixState a b) else 0) +
    (if a = j then divided W d (F.matrixState i b) else 0) := by
  rw [Finset.sum_range_succ, Nat.sub_self, F.initial, ← F.endpoint, map_sum,
    ← Finset.sum_neg_distrib, Finset.ite_sum_zero, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    have h := Finset.mem_range.mp hr
    rw [show d-r = d-(r+1)+1 by omega, F.bare_unit_succ, map_neg, F.through_χ]
    abel
  · by_cases e : a = j
    · subst a
      simp [unit, divided_apply]
    · simp [unit, e]

private theorem translate_sum (i b : ι) (d : ℕ) :
    (∑ r ∈ Finset.range d,
      create W (F.matrixState i b) r (divided W (d-(r+1)) (F.ψ b))) +
    (∑ r ∈ Finset.range d,
      create W (F.matrixState b b) r (divided W (d-(r+1)) (F.ψ i))) =
    (d:ℂ) • divided W d (F.ψ i) + if b = i then (d:ℂ) • divided W d (F.ψ i) else 0 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [← Finset.sum_add_distrib, Nat.cast_succ]
    simp only [Nat.add_sub_add_right]
    exact F.translated_cubic i b d

theorem two_colors (i j b : ι) (d : ℕ) :
    (∑ r ∈ Finset.range (d+1),
      create W (F.matrixState i b) r (F.bare (d-r) (unit (b,j)))) +
    (∑ r ∈ Finset.range (d+1),
      create W (F.matrixState b b) r (F.bare (d-r) (unit (i,j)))) =
    (d:ℂ) • F.bare (d+1) (unit (i,j)) +
    (if b = i then (d:ℂ) • F.bare (d+1) (unit (i,j)) else 0) +
    (if i = j then F.bare (d+1) (unit (b,b)) else 0) +
    (if b = j then F.bare (d+1) (unit (i,b)) else 0) := by
  rw [F.column, F.column]
  have h := congrArg (create W (F.χ j) 0) (F.translate_sum i b d)
  rw [map_add, map_add, map_smul, ← neg_eq_iff_eq_neg.mpr (F.bare_unit_succ i j d)] at h
  split_ifs at h ⊢ <;> simp only [map_smul, map_zero,
    ← neg_eq_iff_eq_neg.mpr (F.bare_unit_succ i j d), smul_neg] at h <;>
    rw [eq_sub_of_add_eq h] <;> abel

theorem diagonal_units : (∑ b : ι, (unit (b,b) : M)) = 1 := by
  ext i j
  simp [Matrix.sum_apply, unit, Matrix.single_apply, Matrix.one_apply, ite_and]

private theorem trace_action (r : ℕ) (v : V) :
    (∑ b, create W (F.matrixState b b) r v) = F.charge (-↑(r+1:ℕ)) v := by
  unfold charge
  rw [← diagonal_units, map_sum, LinearMap.sum_apply,
    show -↑(r+1:ℕ) = -(r:ℤ)-1 by omega]
  rfl

private theorem matrix_action (r : ℕ) (f : M →ₗ[ℂ] V) (i j : ι) :
    (∑ p : ι × ι, F.op (-↑(r+1:ℕ)) (unit p) (f (unit p.swap * unit (i,j)))) =
    ∑ b, create W (F.matrixState i b) r (f (unit (b,j))) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [show -↑(r+1:ℕ) = -(r:ℤ)-1 by omega]
    simp only [unit, Prod.swap_prod_mk, Matrix.single_mul_single_same, one_mul]
    rfl
  · intro a _ ha
    simp [unit, Matrix.single_mul_single_of_ne _ _ _ _ ha _]

private theorem collect (i j : ι) (d : ℕ) (f : M →ₗ[ℂ] V) :
    (∑ b, ((d:ℂ) • f (unit (i,j)) +
      (if b = i then (d:ℂ) • f (unit (i,j)) else 0) +
      (if i = j then f (unit (b,b)) else 0) +
      (if b = j then f (unit (i,b)) else 0))) =
    f (shift (↑(d+1:ℕ) * (1+N)) (unit (i,j))) := by
  simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ← map_sum, diagonal_units, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, shift_apply, map_add, map_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_succ]
  by_cases h : i = j
  · subst i
    simp only [unit, Matrix.trace_single_eq_same, one_smul, ite_true]
    module
  · rw [ite_eq_right h, show tr (unit (i,j)) = 0 from Matrix.trace_single_eq_of_ne i j 1 h,
      zero_smul]
    module

theorem unit_recursion (i j : ι) (d : ℕ) :
    F.bare (d+1) (shift (↑(d+1:ℕ) * (1+N)) (unit (i,j))) =
    ∑ r ∈ Finset.range (d+1),
      ((∑ p : ι × ι, F.op (-↑(r+1:ℕ)) (unit p) (F.bare (d-r) (unit p.swap * unit (i,j)))) +
      F.charge (-↑(r+1:ℕ)) (F.bare (d-r) (unit (i,j)))) := by
  rw [← collect i j d]
  simp_rw [← F.two_colors, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, F.trace_action, F.matrix_action]

/-- All-rank negative-mode recursion before charge subtraction. -/
theorem bare_recursion (d : ℕ) (X : M) :
    F.bare d (shift (d * (1+N)) X) =
    ∑ r ∈ Finset.range d,
      ((∑ p : ι × ι, F.op (-↑(r+1:ℕ)) (unit p) (F.bare (d-(r+1)) (unit p.swap * X))) +
      F.charge (-↑(r+1:ℕ)) (F.bare (d-(r+1)) X)) := by
  cases d with
  | zero => rw [F.initial, trace_shift]; simp
  | succ d =>
    conv_lhs => rw [← expand X]
    simp only [map_sum, map_smul, F.unit_recursion, Finset.smul_sum, smul_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Nat.add_sub_add_right, ← map_smul, ← map_sum, ← mul_smul_comm,
      ← Finset.mul_sum, expand]

/-- One charged pair gives the scalar exponential recursion. -/
theorem single_recursion [Unique ι] (d : ℕ) :
    (d:ℂ) • F.bare d 1 = ∑ r ∈ Finset.range d,
      F.charge (-↑(r+1:ℕ)) (F.bare (d-(r+1)) 1) := by
  have e : ∀ p : ι × ι, unit p = (1 : M) := by
    intro p
    ext i j
    simp [unit, Matrix.one_apply, Subsingleton.elim i p.1,
      Subsingleton.elim j p.2, Subsingleton.elim p.1 p.2]
  have h := F.bare_recursion d 1
  simp only [shift_apply, Matrix.trace_one, Fintype.card_unique, Nat.cast_one, one_smul,
    map_add, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    one_mul, one_smul, e, Finset.sum_add_distrib, charge] at h
  apply smul_right_injective V (by norm_num : (2:ℂ) ≠ 0)
  dsimp only
  unfold charge
  rw [two_smul ℂ (∑ _ ∈ _, _), ← h]
  module

end
end VOA.ComplexFermion.Family
