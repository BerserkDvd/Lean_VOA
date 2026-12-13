/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceDiagonal
import VOA.Examples.MatrixEndpointPair
import VOA.Examples.TensorCurrentSymbols
import VOA.Examples.DiagonalCurrentVOA
import VOA.Filtered.TranslatedSymbols

/-!
# First-factor symbols of the trace fields

Only repeated first creation contributes at full length. The other
factor can carry an arbitrary series of states with the given constant term.
-/

namespace VOA.AffineGeneral.MatrixCurrent.TraceSeries
open LieAlgebra.SpecialLinear VacuumCurrents Sl2CosetConcrete Sl2SemiInfinite
open scoped TensorProduct
noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]
  {k : ℂ} (j : ι → PowerSeries R)
local notation "N" => (Fintype.card ι : ℂ)
local notation "Z" => fun r : ℕ => (r : ℂ) * (k + N)
local notation "M" => Matrix ι ι ℂ
local notation "L" => sl ι ℂ

section
variable [Nonempty ι] {V U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] {v : V} (X : VacuumCurrents (form ι) k v)
  (A : VertexOperatorAlgebra U) (S : LeadingSymbol U R)
  (Y : VacuumCurrents (form ι) k A.vacuum) (φ : V →ₗ[ℂ] U)
  (hj : ∑ i, j i = 0)
  (hs : CurrentSymbols (current j) S A.toPreVertexAlgebra.toSuper Y)
  (he : ∀ m x u, φ (X.op m x u) = Y.op m x (φ u))
local notation "T" => A.toPreVertexAlgebra.toSuper

include hj hs he in
theorem lift_symbol {t : ℕ} {g : PowerSeries R} (hv : S.Represents T t (φ v) g)
    (d : ℕ) (a : M) :
    S.Represents T (d+t) (φ (lift X d a)) (evaluate (entry k j d) a * g) := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    cases d with
    | zero =>
      rw [lift_zero, map_smul, evaluate_initial, smul_mul_assoc, one_mul, zero_add]
      exact S.represents_smul T _ hv
    | succ d =>
      let b := unshift ((Z) (d+1)) a
      let F (r : ℕ) (p : ι × ι) := current j (proj (unit p)) *
        (evaluate (entry k j (d-r)) (b * unit p.swap) * g)
      have h (r : ℕ) (hr : r ∈ Finset.range (d+1)) :
          S.Represents T (d+1+t) (φ (step X (r+1) (lift X (d-r)) b))
            (if r = 0 then ∑ p, F r p else 0) := by
        have hle := Finset.mem_range.mp hr
        rw [step_apply, map_sum]
        have each (p : ι × ι) :
            S.Represents T (d+1+t)
              (φ (X.op (-↑(r+1 : ℕ)) (proj (unit p))
                (lift X (d-r) (b * unit p.swap))))
              (if r = 0 then F r p else 0) := by
          have e := S.represents_negative A (voaTranslation A)
            (hs.current (proj (unit p))) (ih (d-r) (by omega) (b * unit p.swap)) r
          erw [hs.realized (-(r:ℤ)-1) (proj (unit p)), show 1+r+(d-r+t) = d+1+t by omega] at e
          rw [he, show -((r+1 : ℕ) : ℤ) = -(r:ℤ)-1 by omega]
          exact e
        have hs' := S.represents_sum T Finset.univ each
        split <;> rename_i h0 <;> simpa only [h0, ite_true, ite_false, Finset.sum_const_zero]
          using hs'
      have hs' := S.represents_sum_on A _ h
      rw [Finset.sum_ite_eq' _ 0, ite_eq_left (Finset.mem_range.mpr (by omega))] at hs'
      have eq : ∑ p, F 0 p = evaluate (fun i => j i * entry k j d i) b * g := by
        simp only [F, Nat.sub_zero, ← mul_assoc, ← Finset.sum_mul, contract j hj]
      rw [eq] at hs'
      have hn := S.represents_smul T (-1) hs'
      rw [neg_one_smul, neg_one_smul] at hn
      rw [lift, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply,
        map_neg, map_sum, evaluate_step, neg_mul]
      exact hn

end

variable {U : Type*} [AddCommGroup U] [Module ℂ U] (hj : ∑ i, j i = 0)

section
variable [Nontrivial ι] (W : VertexOperatorAlgebra U)
  (ε : U →ₗ[ℂ] ℂ) (hk : k + (data ι).h ≠ 0)

local notation "D" => data ι
local notation "P" => affineVOA D k hk
local notation "Q" => CurrentLength.symbols D k (current j) ε
local notation "E" => ambient P W
local notation "C" => universal D k

theorem right_symbol (u : U) {t : ℕ} (ht : 0 < t) :
    (Q).Represents E t ((P).vacuum ⊗ₜ[ℂ] u) 0 := by
  intro n v r hv i
  have heq : (E).Y ((P).vacuum ⊗ₜ[ℂ] u) i = (W.Y u i).lTensor (Vacuum D k) := by
    apply TensorProduct.ext'
    intro x y
    exact tenY_right_unit_even (P).toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (DSMor.mem_parity_zero_toSuper _ u) x y i
  rw [heq, show LeadingSymbol.seriesCoeff (0 : PowerSeries R) i = 0 by
    simp [LeadingSymbol.seriesCoeff], zero_mul]
  obtain ⟨_, hp⟩ := CurrentLength.second D k (current j) ε (W.Y u i) hv
  exact (Q).weaken hp (by omega)

include hj in
theorem tensor_symbol (u : U) {t : ℕ} {g : PowerSeries R}
    (hu : (Q).Represents E t ((P).vacuum ⊗ₜ[ℂ] u) g) (r : ℕ) (a : M) :
    (Q).Represents E (r+t) (lift C r a ⊗ₜ[ℂ] u) (evaluate (entry k j r) a * g) :=
  lift_symbol j C ((P).tensor W) Q ((C).left W.vacuum)
    ((TensorProduct.mk ℂ (Vacuum D k) U).flip u) hj
    ⟨(symbols_left D k (current j) W ε hk).realized,
     (symbols_left D k (current j) W ε hk).current⟩ (fun _ _ _ => rfl) hu r a

variable (F : ℕ → Matrix ι ι ℂ →ₗ[ℂ] U)
  (hF : ∀ a, F 0 a = Matrix.trace a • W.vacuum)

include hj hF in
theorem pair_symbol (r t : ℕ) :
    (Q).Represents E (r+t) (pair (lift C r) (F t))
      (if t = 0 then mixed k j r 0 else 0) := by
  unfold pair
  by_cases ht : t = 0
  · subst t
    rw [ite_eq_left rfl]
    have h (p : ι × ι) : (Q).Represents E (r+0)
        (lift C r (unit p) ⊗ₜ[ℂ] F 0 (unit p.swap))
        (Matrix.trace (unit p.swap) • evaluate (entry k j r) (unit p)) := by
      rw [hF, TensorProduct.tmul_smul]
      apply LeadingSymbol.represents_smul
      have a := tensor_symbol j hj W ε hk W.vacuum
        ((Q).represents_vacuum ((P).tensor W)) r (unit p)
      rwa [mul_one] at a
    have hsum := (Q).represents_sum E Finset.univ h
    have eq := congrArg (evaluate (entry k j r)) (expand (1 : M))
    simp only [mul_one, map_sum, map_smul, evaluate_one] at eq
    rw [eq] at hsum
    simpa only [mixed, pow_zero, one_mul] using hsum
  rw [ite_eq_right ht]
  have h (p : ι × ι) := tensor_symbol j hj W ε hk (F t (unit p.swap))
    (right_symbol j W ε hk _ (Nat.pos_of_ne_zero ht)) r (unit p)
  simpa only [mul_zero, Finset.sum_const_zero] using (Q).represents_sum E Finset.univ h

include hj hF in
theorem coefficient_symbol (d : ℕ) :
    (Q).Represents E d (coefficient C F d) (normalized k j d) := by
  unfold coefficient normalized
  apply LeadingSymbol.represents_smul
  have h (r : ℕ) (hr : r ∈ Finset.range (d+1)) :
      (Q).Represents E d (pair (lift C r) (F (d-r)))
        (if r = d then mixed k j r 0 else 0) := by
    have he := Finset.mem_range.mp hr
    have a := pair_symbol j hj W ε hk F hF r (d-r)
    simpa only [Nat.add_sub_of_le (by omega : r ≤ d), show d-r = 0 ↔ r = d by omega] using a
  have e := (Q).represents_sum_on ((P).tensor W) _ h
  rwa [Finset.sum_ite_eq' _ d, ite_eq_left (Finset.mem_range.mpr (by omega))] at e

end

end
end VOA.AffineGeneral.MatrixCurrent.TraceSeries
