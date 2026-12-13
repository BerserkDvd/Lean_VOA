/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixEndpointStress
import VOA.Examples.DiagonalCurrentVOA

/-!
# Diagonal type A cosets and their matrix coefficients

Use the universal affine VOA at level k and the simple level-one VOA.
The contracted family at a regular level has one state in each weight.
The vacuum, the vanishing weight-one state and the stress tensor are
identified internally.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents
open scoped TensorProduct
noncomputable section

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
local notation "N" => (Fintype.card ι : ℂ)
local notation "D" => data ι

theorem dimension :
    (Module.finrank ℂ (sl ι ℂ) : ℂ) = N^2 - 1 := by
  let t := Matrix.traceLinearMap ι ℂ ℂ
  have h : Function.Surjective t := by
    obtain ⟨i⟩ : Nonempty ι := inferInstance
    intro z
    exact ⟨Matrix.single i i z, Matrix.trace_single_eq_same i z⟩
  have e := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_self,
    Module.finrank_matrix, Module.finrank_self, mul_one] at e
  have e' : (1 : ℂ) + (Module.finrank ℂ (sl ι ℂ) : ℂ) = N*N := by
    change 1 + (Module.finrank ℂ (LinearMap.ker t) : ℂ) = N*N
    exact_mod_cast e
  linear_combination e'

omit [DecidableEq ι] [Nontrivial ι] in
theorem levelOne_regular : Regular ι 1 := regular_of_re_pos 1 (by simp)

omit [DecidableEq ι] [Nontrivial ι] in
theorem levelOne_shift : 1 + N ≠ 0 := regular_shift (levelOne_regular ι)

variable (k : ℂ) (hk : k + (Fintype.card ι : ℂ) ≠ 0) (hd : k + 1 + (Fintype.card ι : ℂ) ≠ 0)
local notation "V" => affineVOA D k hk
local notation "W" => simpleVOA D 1 (levelOne_shift ι)
local notation "X" => universal D k
local notation "Y" => simple D 1 (levelOne_shift ι)
local notation "J" => VacuumCurrents.tensor X Y
local notation "rX" => universal_realized D k hk
local notation "rY" => simple_realized D 1 (levelOne_shift ι)
local notation "sX" => universal_sugawara D k
local notation "sY" => simple_sugawara D 1 (levelOne_shift ι)

def coset : VertexOperatorAlgebra (J).invariants :=
  diagonalVOA V W D X Y rX rY
    (cosetOmega_mem D V W X Y card_ne hk (levelOne_shift ι) hd sX sY)
    (coset_virasoro D V W X Y card_ne hk (levelOne_shift ι) hd sX sY rX rY
      (universal_covariant D k hk) (simple_covariant D 1 (levelOne_shift ι)))

theorem coset_charge :
    (coset ι k hk hd).centralCharge =
      (N-1) * (1-N*(N+1)/((k+N)*(k+1+N))) := by
  change centralChargeA D k + centralChargeA D 1 - centralChargeA D (k+1) = _
  simp only [centralChargeA, Fintype.card_fin, dimension, show (D).h = N from rfl]
  have h := levelOne_shift ι
  field_simp
  ring

variable (hr : Regular ι k)

/-- Normalized trace contraction inside the diagonal coset. -/
def current (d : ℕ) : (J).invariants :=
  ⟨coefficient X (companion Y) d,
    coefficient_mem X Y _ hr (companion_moving Y (levelOne_regular ι)) d⟩

theorem current_grade (d : ℕ) :
    current ι k hr d ∈ (coset ι k hk hd).grading d := by
  have e := coefficient_grade V W X
    (raises_of_current V X rX (universal_weightOne D k hk)) _
    (companion_grade W Y (raises_of_current W Y rY (simple_weightOne D 1 (levelOne_shift ι)))) d
  change coefficient X (companion Y) d ∈ (ambient V W).grading (↑(d : ℤ))
  rwa [Int.cast_natCast]

theorem current_zero : current ι k hr 0 = (coset ι k hk hd).vacuum :=
  Subtype.ext (coefficient_initial X Y)

theorem current_one : current ι k hr 1 = 0 :=
  Subtype.ext (coefficient_first X Y hr (levelOne_regular ι))

theorem current_two :
    current ι k hr 2 = ((k+1+N)/(N*k)) • (coset ι k hk hd).conformalVector := by
  have e := coefficient_stress V W X Y D rfl hr (levelOne_regular ι) hd sX sY
  rw [mul_one] at e
  exact Subtype.ext e

include hk in
theorem current_projection (d : ℕ) :
    DiagonalProjection.project (VacuumMoments.bra V (vacuumA_ne_zero D k))
      (current ι k hr d).val = N⁻¹ • companion Y d 1 :=
  coefficient_project V X (raises_of_current V X rX (universal_weightOne D k hk))
    (vacuumA_ne_zero D k) (companion Y) d

end
end VOA.AffineGeneral.MatrixCurrent
