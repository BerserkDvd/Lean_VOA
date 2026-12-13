/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.OscillatorSymbol
import VOA.Filtered.TranslatedSymbols
import VOA.Commutative.PowerSumJets
import VOA.Examples.MatrixEndpointStress

/-!
# Symbols for diagonal traceless current modes

Keeping all diagonal labels makes the symmetric group action manifest.
The trace pairing on these redundant generators is the projection
matrix with entries δᵢⱼ − 1/N.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents PowerSumJets
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "P" => MvPolynomial (ι × ℕ) ℂ

/-- Projection of a diagonal matrix unit to the Cartan subalgebra. -/
def axis (i : ι) : S := proj (unit (i,i))

theorem axis_pair (i j : ι) :
    form ι (axis i) (axis j) = (if j = i then 1 else 0) - N⁻¹ := by
  rw [axis, axis, pair_proj, Matrix.trace_mul_comm, unit, Matrix.trace_single_mul, one_smul,
    proj_val]
  simp [unit, Matrix.single_apply, eq_comm]

theorem axis_comm (i j : ι) : ⁅axis i,axis j⁆ = 0 := by
  rw [axis, axis, lie_proj, proj_val, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]
  have h : (unit (i,i) : M) * unit (j,j) = unit (j,j) * unit (i,i) := by
    by_cases e : i = j
    · rw [e]
    simp only [unit, Matrix.single_mul_single_of_ne _ _ _ _ e,
      Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm e)]
  rw [h, sub_self, map_zero]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V}
  {k : ℂ} (J : VacuumCurrents (form ι) k v)

def cartan (hv : v ≠ 0) : Oscillator.System ι V where
  vac := v
  ne := hv
  op m i := J.op m (axis i)
  coord i r := k • coord N⁻¹ i r
  pair i j m r := if m = r then k * form ι (axis i) (axis j) else 0
  vacuum m hm i := J.vacuum m hm _
  zero i j r x := by
    rw [J.comm, axis_comm, map_zero, LinearMap.zero_apply, ite_eq_right (by omega),
      zero_smul, add_zero, add_zero]
  contraction i j m r x := by
    rw [J.comm, axis_comm, map_zero, LinearMap.zero_apply, add_zero,
      Int.cast_add, Int.cast_natCast, Int.cast_one, mul_assoc]
    split_ifs <;> first | rfl | omega | rw [mul_zero]
  constant i r := by
    simp [coord, Algebra.smul_def]
  partial_coord i j m r := by
    rw [axis_pair]
    simp only [coord, Derivation.map_smul, map_sub, map_sum, MvPolynomial.pderiv_X,
      Pi.single_apply, Prod.mk.injEq]
    by_cases e : m = r
    · subst r
      by_cases h : j = i <;> simp [h, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    · simp [e, Ne.symm e]

variable (W : VertexOperatorAlgebra V)
  (B : VacuumCurrents (form ι) 1 W.vacuum)
local notation "U" => W.toPreVertexAlgebra.toSuper

/-- At level one the leading field is the centered coordinate series. -/
theorem axis_symbol (hv : W.vacuum ≠ 0) (hr : Realized U B) (i : ι) :
    (cartan B hv).symbols.Represents U 1 (B.op (-1) (axis i) W.vacuum) (jet N⁻¹ i) := by
  have h := (cartan B hv).represents (W := U) i (B.op (-1) (axis i) W.vacuum)
    (fun n => hr n _)
  have e : (cartan B hv).coord i = coord N⁻¹ i := by
    funext r
    exact one_smul ℂ _
  rwa [e] at h

end
end VOA.AffineGeneral.MatrixCurrent
