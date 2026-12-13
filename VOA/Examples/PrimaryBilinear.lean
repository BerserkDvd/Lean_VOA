/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEndpointGrading
import VOA.Examples.MatrixCurrentScaling

/-!
# Dressing bilinears of affine primary fields

Two dual multiplets suffice. Only the moving field needs a parity
hypothesis. The action on every bilinear follows from the current OPE.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear
open scoped TensorProduct
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "tr" => Matrix.trace

open Sl2SemiInfinite Sl2CosetConcrete VacuumCurrents
variable {U : Type*} [AddCommGroup U] [Module ℂ U] {l : ℂ}
  (W : SuperVertexAlgebra U) (B : VacuumCurrents (form ι) l W.vacuum) (ψ χ : ι → U)

/-- Coefficients of the product with its simple pole stripped off. -/
def bilinear (d : ℕ) : M →ₗ[ℂ] U where
  toFun X := ∑ i, ∑ j, X i j • mode (W.Y (ψ i)) (-(d : ℤ)) (χ j)
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul, Finset.smul_sum]

theorem bilinear_unit (d : ℕ) (i j : ι) :
    bilinear W ψ χ d (unit (i,j)) = mode (W.Y (ψ i)) (-(d : ℤ)) (χ j) := by
  simp [bilinear, unit, Matrix.single_apply, ite_and]

theorem bilinear_trace (d : ℕ) :
    bilinear W ψ χ d 1 = ∑ i, mode (W.Y (ψ i)) (-(d : ℤ)) (χ i) := by
  simp [bilinear, Matrix.one_apply]

theorem bilinear_left (d : ℕ) (X : M) (i j : ι) :
    bilinear W ψ χ d (X * unit (i,j)) =
    ∑ a, X a i • mode (W.Y (ψ a)) (-(d : ℤ)) (χ j) := by
  simp [bilinear, unit, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem bilinear_right (d : ℕ) (X : M) (i j : ι) :
    bilinear W ψ χ d (unit (i,j) * X) =
    ∑ a, X j a • mode (W.Y (ψ i)) (-(d : ℤ)) (χ a) := by
  simp [bilinear, unit, Matrix.mul_apply, Matrix.single_apply, ite_and]

omit [DecidableEq ι] in
theorem bilinear_grade (a b : ℂ) (h : a + b = 1)
    (hp : ∀ i, ψ i ∈ W.grading a) (hc : ∀ i, χ i ∈ W.grading b) (d : ℕ) (X : M) :
    bilinear W ψ χ d X ∈ W.grading d := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ ?_
  have e := W.grading_mode _ (hp i) _ (hc j) (-(d : ℤ))
  rwa [Int.cast_neg, Int.cast_natCast, h, show 1 - -(d : ℂ) - 1 = d by ring] at e

structure DualPrimaries : Prop where
  real : Realized W B
  even : ∀ x, B.op (-1) x W.vacuum ∈ W.parity 0
  parity : ∀ i, ∃ p, ψ i ∈ W.parity p
  positive : ∀ (n : ℕ), 1 ≤ n → ∀ x i, B.op n x (ψ i) = 0
  dualPositive : ∀ (n : ℕ), 1 ≤ n → ∀ x j, B.op n x (χ j) = 0
  defining : ∀ x i, B.op 0 x (ψ i) = ∑ a, x.val a i • ψ a
  dual : ∀ x j, B.op 0 x (χ j) = -∑ a, x.val j a • χ a
  normalize : ∀ i j, mode (W.Y (ψ i)) 0 (χ j) = if i = j then W.vacuum else 0

variable (H : TranslationCovariant W) (P : DualPrimaries W B ψ χ)
include H P

theorem primary_action (m n : ℤ) (x : S) (i j : ι) :
    B.op m x (mode (W.Y (ψ i)) n (χ j)) =
      mode (W.Y (ψ i)) n (B.op m x (χ j)) +
      ∑ a, x.val a i • mode (W.Y (ψ a)) (m+n) (χ j) := by
  obtain ⟨p, hp⟩ := P.parity i
  have t := H.mode_commutator_two (P.even x) hp (fun r hr => by
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
    rw [P.real]
    exact P.positive q (by omega) x i) m n
  have one : B.op 1 x (ψ i) = 0 := P.positive 1 le_rfl x i
  simp only [P.real _ _, one, koszul_zero_left, one_smul, map_zero, mode_zero, smul_zero,
    add_zero, P.defining] at t
  have e := LinearMap.congr_fun t (χ j)
  let L : U →ₗ[ℂ] U :=
    { toFun := fun y => mode (W.Y y) (m+n) (χ j)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  change B.op m x (mode (W.Y (ψ i)) n (χ j)) -
    mode (W.Y (ψ i)) n (B.op m x (χ j)) = L (∑ a, x.val a i • ψ a) at e
  rw [map_sum] at e
  simp only [map_smul] at e
  exact (sub_eq_iff_eq_add'.mp e)

theorem bilinear_moving : Moving B (bilinear W ψ χ) where
  initial X := by
    simp only [bilinear, Nat.cast_zero, neg_zero, P.normalize]
    simp [Matrix.trace, Finset.sum_smul]
  zero d x X := by
    conv_lhs => rw [← expand X]
    conv_rhs => rw [← expand X]
    simp only [map_sum, map_smul, orbit, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
      mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub]
    refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
    rw [bilinear_unit, primary_action W B ψ χ H P, P.dual, map_sub, bilinear_left,
      bilinear_right, zero_add, map_neg, map_sum]
    simp only [map_smul]
    abel_nf
  one d x X := by
    conv_lhs => rw [← expand X]
    conv_rhs => rw [← expand X]
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
    rw [bilinear_unit, primary_action W B ψ χ H P,
      show B.op 1 x (χ j) = 0 from P.dualPositive 1 le_rfl x j,
      map_zero, zero_add,
      bilinear_left, show (1:ℤ) + -((d+1 : ℕ) : ℤ) = -(d : ℤ) by omega]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} {k : ℂ}
  (J : VacuumCurrents (form ι) k v)

/-- The dressed bilinear has regular OPE with the diagonal currents. -/
theorem dressed_mem [Nontrivial ι] (hk : Regular ι k) (d : ℕ) :
    coefficient J (bilinear W ψ χ) d ∈ (J.tensor B).invariants :=
  coefficient_mem J B _ hk (bilinear_moving W B ψ χ H P) d

omit H P in
/-- The first vacuum coefficient recovers the bare bilinear, with the
same normalization in every degree. -/
theorem dressed_projection [Nonempty ι] (Z : VertexOperatorAlgebra V)
    (X : VacuumCurrents (form ι) k Z.vacuum) (h : Raises Z X) (hv : Z.vacuum ≠ 0) (d : ℕ) :
    DiagonalProjection.project (VacuumMoments.bra Z hv)
      (coefficient X (bilinear W ψ χ) d) =
      N⁻¹ • ∑ i, mode (W.Y (ψ i)) (-(d : ℤ)) (χ i) := by
  rw [coefficient_project Z X h hv, bilinear_trace]

/-- Only the moving endpoint contributes to a positive current mode. -/
theorem positive_bilinear (n d : ℕ) (h : n + 1 ≤ d) (x : S) :
    B.op (↑(n+1 : ℕ)) x (bilinear W ψ χ d 1) =
      bilinear W ψ χ (d-(n+1)) x.val := by
  rw [bilinear_trace, map_sum]
  simp only [primary_action W B ψ χ H P, P.dualPositive (n+1) (by omega),
    map_zero, zero_add, show (↑(n+1 : ℕ) : ℤ) + -(d : ℤ) = -↑(d-(n+1) : ℕ) by omega]
  rw [Finset.sum_comm]
  rfl

omit H P in
theorem bare_limit (d : ℕ) (b : Word ι → U →ₗ[ℂ] ℂ) :
    tested (bilinear W ψ χ) d b 0 =
      b [] (N⁻¹ • ∑ i, mode (W.Y (ψ i)) (-(d : ℤ)) (χ i)) := by
  rw [tested_origin, bilinear_trace]

/-- A test of the one-letter term factors through traceless currents
if it vanishes on the sum of the diagonal letters. -/
theorem dressed_first [Nonempty ι] (d : ℕ) (b : Word ι → U →ₗ[ℂ] ℂ)
    (hb : ∀ r y, ∑ i, b [(r, (i, i))] y = 0) :
    HasDerivAt (tested (bilinear W ψ χ) d b)
      (N⁻¹ * ∑ n ∈ Finset.range d, -(((n+1 : ℕ) : ℂ)⁻¹) *
        ∑ p : ι × ι, b [(n+1,p)]
          (B.op (↑(n+1 : ℕ)) (proj (unit p.swap)) (bilinear W ψ χ d 1))) 0 := by
  convert tested_first (bilinear W ψ χ) d b using 1
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun n hn => ?_)
  have h : n + 1 ≤ d := Finset.mem_range.mp hn
  simp only [positive_bilinear W B ψ χ H P n d h, proj_val, map_sub, map_smul,
    Finset.sum_sub_distrib]
  have zero (y : U) :
      ∑ p : ι × ι, (tr (unit p.swap) / N) • b [(n+1,p)] y = 0 := by
    rw [Fintype.sum_prod_type]
    have aux (i j : ι) : tr (unit (j,i)) = if i = j then 1 else 0 := by
      by_cases e : i = j
      · subst i; simp [unit]
      · rw [ite_eq_right e]
        exact Matrix.trace_single_eq_of_ne j i 1 (Ne.symm e)
    simp only [Prod.swap_prod_mk, aux, ite_div, zero_div, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum, hb, smul_zero]
  rw [zero, sub_zero]

end
end VOA.AffineGeneral.MatrixCurrent
