/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CartanOscillators
import VOA.Examples.FermionFreeLimit

/-!
# Diagonal recursions and symbols in a level-one module

Transport the exponential recursion, coefficient by coefficient, on the
cyclic submodule. No homomorphism of vertex algebras is needed. Normal
ordering and the symbol calculation then take place in the target VOA.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents PowerSumJets
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "P" => MvPolynomial (ι × ℕ) ℂ

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V}

/-- The diagonal entries solve the integrated Cartan current equation. -/
def DiagonalRecursion (B : VacuumCurrents (form ι) 1 v) : Prop :=
  ∀ (i : ι) (d : ℕ), (d:ℂ) • companion B d (unit (i,i)) =
    ∑ r ∈ Finset.range d, B.op (-↑(r+1:ℕ)) (axis i)
      (companion B (d-(r+1)) (unit (i,i)))

end
end VOA.AffineGeneral.MatrixCurrent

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

open SeriesExponential VacuumCurrents
variable [Fintype ι] [Nontrivial ι]

theorem stripped_axis (i : ι) (d : ℕ) :
    (d:ℂ) • F.stripped d (unit (i,i)) =
      ∑ r ∈ Finset.range d, F.affine.op (-↑(r+1:ℕ)) (axis i)
        (F.stripped (d-(r+1)) (unit (i,i))) := by
  simp only [F.diagonal_stripped]
  have hz : euler (constant W.vacuum) = 0 := by
    ext n
    change (n:ℂ) • constant W.vacuum n = 0
    by_cases e : n = 0 <;> simp [constant, e]
  have h := (F.integrated_commutes (proj (unit (i,i))).val).euler_exp (constant W.vacuum) d
  rw [hz, map_zero, zero_add, F.weighted_integrated, SeriesExponential.step_apply] at h
  exact h

theorem companion_axis {A : Type*} [AddCommGroup A] [Module ℂ A] {u : A}
    {B : VacuumCurrents (form ι) 1 u} {P : V →ₗ[ℂ] A}
    (hP : Compares F.affine B P) : DiagonalRecursion B := by
  intro i d
  have hmap (n : ℕ) : P (F.stripped n (unit (i,i))) = companion B n (unit (i,i)) := by
    rw [F.stripped_eq_companion]
    exact hP (paired_companion F.affine B (levelOne_regular ι) _ _)
  have e := congrArg P (F.stripped_axis i d)
  simp only [map_smul, map_sum, hP.intertwines (F.stripped_cyclic _ _), hmap] at e
  exact e

theorem diagonal_of_model (h : F.ModelsCoset) :
    DiagonalRecursion (simple (data ι) 1 (levelOne_shift ι)) := by
  obtain ⟨P,hP,_,_⟩ := h
  exact F.companion_axis hP

end
end VOA.ComplexFermion.Family

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents PowerSumJets
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "P" => MvPolynomial (ι × ℕ) ℂ

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V}

/-- Normalized trace of the companion coefficients. -/
def freeCurrent (B : VacuumCurrents (form ι) 1 v) (d : ℕ) : V :=
  N⁻¹ • companion B d 1

variable (W : VertexOperatorAlgebra V) (B : VacuumCurrents (form ι) 1 W.vacuum)
local notation "U" => W.toPreVertexAlgebra.toSuper

theorem diagonal_symbol (hv : W.vacuum ≠ 0) (hr : Realized U B) (he : DiagonalRecursion B)
    (i : ι) (d : ℕ) :
    (cartan B hv).symbols.Represents U d (companion B d (unit (i,i)))
      ((d.factorial:ℂ)⁻¹ • (jet N⁻¹ i)^d) := by
  apply (cartan B hv).symbols.represents_exponential W (Sl2CosetConcrete.voaTranslation W)
    (axis_symbol W B hv hr i) (fun n => companion B n (unit (i,i)))
  · rw [companion_apply, lift_zero, Matrix.trace_transpose]
    simp [unit]
  · intro n
    rw [he i n]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hh := hr (-(r:ℤ)-1) (axis i)
    rw [show -(r:ℤ)-1 = -↑(r+1:ℕ) by omega] at hh
    rw [show -(r:ℤ)-1 = -↑(r+1:ℕ) by omega, ← hh]
    rfl

/-- The maximal-length part is a power sum of the centered series. -/
theorem free_symbol (hv : W.vacuum ≠ 0) (hr : Realized U B) (he : DiagonalRecursion B)
    (d : ℕ) :
    (cartan B hv).symbols.Represents U d (freeCurrent B d)
      ((N⁻¹ * (d.factorial:ℂ)⁻¹) • powers (I := ι) N⁻¹ d) := by
  have h := (cartan B hv).symbols.represents_smul U N⁻¹
    ((cartan B hv).symbols.represents_sum U Finset.univ
      (fun i => diagonal_symbol W B hv hr he i d))
  rw [← map_sum, ComplexFermion.Family.diagonal_units, ← Finset.smul_sum, smul_smul] at h
  exact h

end
end VOA.AffineGeneral.MatrixCurrent
