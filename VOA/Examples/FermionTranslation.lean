/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DividedTranslation
import VOA.Examples.FermionCurrents

/-!
# Translated fermion identities

For two fixed colors the cubic terms cancel at the first creation mode.
Divided translation propagates this equality to all coefficients.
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

/-- Matrix unit current. -/
abbrev matrixState (i b : ι) := F.state (unit (i,b))

theorem matrixState_eq (i b : ι) :
    F.matrixState i b = create W (F.ψ i) 0 (F.χ b) :=
  bilinear_unit W F.ψ F.χ 1 i b

omit [Fintype ι] in
theorem anticomm (i j : ι) (a b : Fin 2) (m n : ℕ) (v : V) :
    create W (F.gen i a) m (create W (F.gen j b) n v) =
      -create W (F.gen j b) n (create W (F.gen i a) m v) := by
  have h := F.car i j a b (-(m:ℤ)-1) (-(n:ℤ)-1)
  rw [ite_eq_right (by omega)] at h
  exact eq_neg_of_add_eq_zero_left (LinearMap.congr_fun h v)

omit [Fintype ι] in
theorem skew (i j : ι) (a b : Fin 2) :
    create W (F.gen i a) 0 (F.gen j b) = -create W (F.gen j b) 0 (F.gen i a) := by
  have h := F.anticomm i j a b 0 0 W.vacuum
  rwa [create_zero, create_zero, (W.creation _).1, (W.creation _).1] at h

private theorem through (X : M) {v : V} (hv : v ∈ W.parity 1)
    (hp : ∀ n : ℕ, 0 < n → F.op n X v = 0) (r : ℕ) (u : V) :
    create W (F.state X) r (create W v 0 u) =
      create W v 0 (create W (F.state X) r u) + create W (F.op 0 X v) (r+1) u := by
  have h := F.translation.mode_commutator_bound (F.even X) hv 1 hp (-(r:ℤ)-1) (-1)
  simp only [koszul_zero_left, one_smul, Finset.sum_range_one, gBinom_zero,
    Nat.cast_zero, sub_zero, show -(r:ℤ)-1 + -1 = -↑(r+1:ℕ)-1 by omega] at h
  exact sub_eq_iff_eq_add'.mp (LinearMap.congr_fun h u)

theorem through_ψ (i b a : ι) :
    create W (F.matrixState i b) 0 (F.ψ a) =
      create W (F.ψ a) 0 (F.matrixState i b) +
      if b = a then divided W 1 (F.ψ i) else 0 := by
  have e : F.op 0 (unit (i,b)) (F.ψ a) = if b = a then F.ψ i else 0 := by
    change mode (W.Y _) _ _ = _
    rw [act_ψ _ _ _ _ le_rfl, ite_eq_left rfl]
    simp [unit, Matrix.single_apply, ite_and]
  have h := F.through (unit (i,b)) (F.odd a 0) (fun n hn =>
    (F.act_ψ _ _ n (by omega)).trans (ite_eq_right (by omega))) 0 W.vacuum
  rw [e, create_zero, create_zero, (W.creation _).1, (W.creation _).1] at h
  refine h.trans ?_
  split <;> first | rfl | simp [create]

theorem through_χ (i b j : ι) (r : ℕ) (v : V) :
    create W (F.matrixState i b) r (create W (F.χ j) 0 v) =
      create W (F.χ j) 0 (create W (F.matrixState i b) r v) -
      if i = j then create W (F.χ b) (r+1) v else 0 := by
  have e : F.op 0 (unit (i,b)) (F.χ j) = -(if i = j then F.χ b else 0) := by
    change mode (W.Y _) _ _ = _
    rw [act_χ _ _ _ _ le_rfl, ite_eq_left rfl]
    by_cases h : i = j <;> simp [unit, Matrix.single_apply, h]
  have h := F.through (unit (i,b)) (F.odd j 1) (fun n hn =>
    (F.act_χ _ _ n (by omega)).trans (ite_eq_right (by omega))) r v
  rw [e] at h
  rw [h, sub_eq_add_neg]
  split <;> simp only [create, map_neg, mode_neg, LinearMap.neg_apply, map_zero, mode_zero,
    LinearMap.zero_apply, neg_zero]

/-- The negative-current relation on a single fermion. The remaining
two cubic words have the same last state and opposite CAR signs. -/
theorem cubic_cancel (i b : ι) :
    create W (F.matrixState i b) 0 (F.ψ b) +
    create W (F.matrixState b b) 0 (F.ψ i) =
    divided W 1 (F.ψ i) + if b = i then divided W 1 (F.ψ i) else 0 := by
  rw [F.through_ψ, F.through_ψ, ite_eq_left rfl, F.matrixState_eq, F.matrixState_eq,
    F.anticomm b i 0 0]
  by_cases e : b = i
  · subst b
    abel
  · rw [ite_eq_right e, ite_eq_right e]
    abel

/-- Translated form of the relation, with no fermion sums evaluated. -/
theorem translated_cubic (i b : ι) (n : ℕ) :
    ∑ r ∈ Finset.range (n+1),
      (create W (F.matrixState i b) r (divided W (n-r) (F.ψ b)) +
       create W (F.matrixState b b) r (divided W (n-r) (F.ψ i))) =
      ((n:ℂ)+1) • divided W (n+1) (F.ψ i) +
      if b = i then ((n:ℂ)+1) • divided W (n+1) (F.ψ i) else 0 := by
  rw [Finset.sum_add_distrib, ← F.translation.divided_product, ← F.translation.divided_product,
    ← map_add, ← create_zero, ← create_zero, F.cubic_cancel, map_add,
    F.translation.divided_one]
  split <;> simp only [F.translation.divided_one, map_zero]

theorem bare_unit_succ (i j : ι) (n : ℕ) :
    F.bare (n+1) (unit (i,j)) = -create W (F.χ j) 0 (divided W n (F.ψ i)) := by
  rw [bare, bilinear_unit, show -↑(n+1:ℕ) = -(n:ℤ)-1 by omega]
  change create W (F.ψ i) n (F.χ j) = _
  rw [divided_apply, ← F.anticomm i j 0 1, create_zero, (W.creation _).1]

/-- Boundary term from commuting the fixed endpoint through the currents. -/
theorem endpoint (i b : ι) (n : ℕ) :
    ∑ r ∈ Finset.range n, create W (F.χ b) (r+1) (divided W (n-(r+1)) (F.ψ i)) =
      F.bare (n+1) (unit (i,b)) - divided W n (F.matrixState i b) := by
  have h := F.translation.divided_product (F.χ b) (F.ψ i) n
  rw [← create_zero, F.skew b i 1 0, ← F.matrixState_eq, map_neg,
    Finset.sum_range_succ', Nat.sub_zero, ← neg_eq_iff_eq_neg.mpr (F.bare_unit_succ i b n)] at h
  rw [eq_sub_of_add_eq h.symm]
  abel

end
end VOA.ComplexFermion.Family
