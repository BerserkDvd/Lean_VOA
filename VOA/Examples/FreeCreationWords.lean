/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CartanExponential
import VOA.Filtered.GradedCreationWords
import VOA.Core.CurrentProjection

/-!
# Independent creation words in the simple level-one algebra

For N ≥ 2 retain one normalized trace in each weight 2 through N.
Distinct multisets of creation modes give independent states, with no
bound on weights or on the number of modes in a word.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open VacuumCurrents PowerSumJets
noncomputable section

variable {τ : Type*} {n : ℕ}

/-- Labels start at zero and the first field has weight two. -/
def spin (i : Fin n) : ℕ := i.val + 1 + 1

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (W : VertexOperatorAlgebra V) (B : VacuumCurrents (form (Fin (n + 1))) 1 W.vacuum)
local notation "U" => W.toPreVertexAlgebra.toSuper

local notation "N" => (Fintype.card (Fin (n + 1)) : ℂ)

private theorem trace_coefficients :
    AlgebraicIndependent ℂ (CreationWord.coefficients (fun i : Fin n =>
      (N⁻¹ * ((spin i).factorial:ℂ)⁻¹) • powers (I := Fin (n + 1)) N⁻¹ (spin i))) := by
  apply centered n N⁻¹ (fun i => N⁻¹ * ((spin i).factorial:ℂ)⁻¹)
  intro i
  exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
    (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _))

theorem independent_of_diagonal (hv : W.vacuum ≠ 0) (hr : Realized U B)
    (he : DiagonalRecursion B) (w : τ → List (Fin n × ℕ))
    (hi : Function.Injective fun t => (w t : Multiset (Fin n × ℕ))) :
    LinearIndependent ℂ (fun t => CreationWord.state U
      (fun i => freeCurrent B (spin i)) (w t)) :=
  CreationWord.independent U (fun i : Fin n => freeCurrent B (spin i))
    (cartan B hv).symbols spin
    (fun i : Fin n => (N⁻¹ * ((spin i).factorial:ℂ)⁻¹) • powers (I := Fin (n + 1)) N⁻¹ (spin i))
    (cartan B hv).vac_has (fun i => free_symbol W B hv hr he (spin i)) w hi
    (trace_coefficients (n := n))

/-- Horizontal singlets for the traceless current algebra. -/
def singlets {L : Type*} [Fintype L] [DecidableEq L] {v : V}
    (C : VacuumCurrents (form L) 1 v) : Submodule ℂ V :=
  DiagonalProjection.horizontal
    (fun p : LieAlgebra.SpecialLinear.sl L ℂ × ℕ => C.op p.2 p.1)

theorem free_horizontal (hr : Realized U B) (w : List (Fin n × ℕ)) :
    CreationWord.state U (fun i => freeCurrent B (spin i)) w ∈ singlets B := by
  simp only [singlets, DiagonalProjection.horizontal, Submodule.mem_iInf, LinearMap.mem_ker,
    Nat.cast_zero]
  intro x
  rw [← hr 0 x]
  apply CreationWord.state_zero_mode W
  intro i
  change mode ((U).Y (B.op (-1) x (U).vacuum)) 0 (freeCurrent B (spin i)) = 0
  rw [hr, freeCurrent, map_smul, (companion_moving B (levelOne_regular _)).zero]
  simp [orbit]

/-- The lower bound is an actual singlet count, assuming the diagonal
recursion and the usual weight-one current realization. -/
theorem singlet_bound (hv : W.vacuum ≠ 0) (hr : Realized U B)
    (he : DiagonalRecursion B) (h1 : WeightOne W B) (d : ℕ) :
    Nat.card (OscillatorTowers.Parts (fun i : Fin n => i.val+1) d) ≤
      Module.finrank ℂ ↥(singlets B ⊓ (U).grading d) := by
  apply CreationWord.parts_bound U (fun i : Fin n => freeCurrent B (spin i))
    (fun i => i.val+1) _ (singlets B) (free_horizontal W B hr) d
  · apply independent_of_diagonal W B hv hr he
    intro x y e
    exact Subtype.ext (by simpa only [Multiset.coe_toList] using e)
  · intro i
    exact Submodule.smul_mem _ _
      (companion_grade W B (raises_of_current W B hr h1) (spin i) 1)

end

local notation "I" => Fin (n + 2)
local notation "D" => data I
local notation "W" => simpleVOA D 1 (levelOne_shift I)
local notation "B" => simple D 1 (levelOne_shift I)

theorem simple_diagonal : DiagonalRecursion B :=
  (ComplexFermion.fock (n + 1)).fields.diagonal_of_model (ComplexFermion.Family.fock_to_coset n)

/-- Independent in the simple quotient itself, even if the comparison
from the fermion representation has a kernel. -/
theorem free_independent (w : τ → List (Fin (n + 1) × ℕ))
    (hi : Function.Injective fun t => (w t : Multiset (Fin (n + 1) × ℕ))) :
    LinearIndependent ℂ (fun t => CreationWord.state (W).toPreVertexAlgebra.toSuper
      (fun i => freeCurrent B (spin i)) (w t)) :=
  independent_of_diagonal W B (simpleVOA_isSimple D 1 (levelOne_shift I)).vacuum_ne_zero
    (simple_realized D 1 (levelOne_shift I)) (simple_diagonal (n := n)) w hi

/-- First project each generator, then form words using the level-one
state-field map. This assertion does not commute projection with products. -/
theorem projected_independent (k : ℂ) (hk : k + (Fintype.card I : ℂ) ≠ 0)
    (hr : Regular I k) (w : τ → List (Fin (n + 1) × ℕ))
    (hi : Function.Injective fun t => (w t : Multiset (Fin (n + 1) × ℕ))) :
    LinearIndependent ℂ (fun t => CreationWord.state (W).toPreVertexAlgebra.toSuper
      (fun i => DiagonalProjection.project
        (VacuumMoments.bra (affineVOA D k hk) (vacuumA_ne_zero D k))
        (current I k hr (spin i)).val) (w t)) := by
  simp only [current_projection I k hk hr]
  exact free_independent w hi

/-- All weights and all N ≥ 2. The series starts with the towers of
weights 2, 3, …, N and the bound is in the simple level-one quotient. -/
theorem free_character_bound (d : ℕ) :
    PowerSeries.coeff d (∏ i : Fin (n + 1),
      OscillatorTowers.tower (i.val+1) : PowerSeries ℤ) ≤
      (Module.finrank ℂ ↥(singlets B ⊓ (W).toPreVertexAlgebra.toSuper.grading d) : ℤ) := by
  have e := OscillatorTowers.coeff_product (R := ℤ) (fun i : Fin (n + 1) => i.val+1) d
  have h := singlet_bound W B (simpleVOA_isSimple D 1 (levelOne_shift I)).vacuum_ne_zero
    (simple_realized D 1 (levelOne_shift I)) (simple_diagonal (n := n))
    (simple_weightOne D 1 (levelOne_shift I)) d
  exact le_trans e.le (Int.ofNat_le.mpr h)

end
end VOA.AffineGeneral.MatrixCurrent
