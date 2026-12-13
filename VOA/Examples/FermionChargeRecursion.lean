/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionRecursion
import VOA.Examples.SeriesEuler

/-!
# The charge-subtracted matrix recursion

Use the Euler equation for the trace exponential. Its derivative
subtracts precisely the scalar summand of the trace-dual tensor.
The same calculation for one pair gives the bosonic exponential
for the neutral two-point series.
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
local notation "conv" => SeriesExponential.step

/-- Negative trace modes scaled by a scalar sequence. -/
def oscillator (c : ℕ → ℂ) (r : ℕ) : Module.End ℂ V := c r • F.charge (-(r:ℤ))

theorem oscillators (c : ℕ → ℂ) : Compatible (F.oscillator c) (F.oscillator c) := by
  intro r hr s hs v
  simp only [oscillator, LinearMap.smul_apply, map_smul]
  rw [F.charge_comm, ite_eq_right (by omega), zero_smul, add_zero, smul_comm]

/-- The one-pair two-point series equals the exponential of the creation
part of the integrated charge field applied to the vacuum. -/
theorem single_exponential [Unique ι] (d : ℕ) :
    F.bare d 1 = exponential (F.oscillator (fun r => (r:ℂ)⁻¹)) d (constant W.vacuum) := by
  have h := F.oscillators (fun r => (r:ℂ)⁻¹)
  have e : F.bare 0 1 = W.vacuum := by rw [F.initial]; simp
  rw [← e]
  apply h.solution (fun n => F.bare n 1)
  intro n
  rw [F.single_recursion, SeriesExponential.step_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hn : ((r+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  simp only [weighted, oscillator, smul_inv_smul₀ hn]

theorem correction_commutes : Compatible F.correction F.correction :=
  F.oscillators (fun r => -((r:ℂ) * N)⁻¹)

def negative (X : M) (r : ℕ) := F.op (-(r:ℤ)) X

theorem negative_commutes (X : M) : Compatible (F.negative X) F.correction := by
  intro r hr s hs v
  unfold negative correction charge
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, F.comm, mul_one, one_mul,
    sub_self, map_zero, LinearMap.zero_apply, ite_eq_right (by omega), zero_smul,
    add_zero, add_zero]

private theorem split_shift (d : ℕ) (X : M) :
    shift (d*(1+N)) X = (1+N) • (d:ℂ) • X + shift 0 X := by
  simp only [shift_apply]
  module

theorem series_equation (X : M) :
    (1+N) • euler (F.series X) + F.series (shift 0 X) =
    (∑ p : ι × ι, conv (F.negative (unit p)) (F.series (unit p.swap * X))) +
      conv (F.negative 1) (F.series X) := by
  ext d
  change (1+N) • (d:ℂ) • F.bare d X + F.bare d (shift 0 X) = _
  have h := F.bare_recursion d X
  rw [split_shift, map_add, map_smul, map_smul] at h
  rw [h, Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Pi.add_apply, Finset.sum_apply, SeriesExponential.step_apply]
  rfl

theorem weighted_correction (f : ℕ → V) (d : ℕ) :
    conv (weighted F.correction) f d = -N⁻¹ • conv (F.negative 1) f d := by
  rw [SeriesExponential.step_apply, SeriesExponential.step_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [weighted, correction, LinearMap.smul_apply, smul_smul, charge, negative]
  have hn : ((r+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  rw [mul_inv, mul_neg, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

private theorem stripped_full [Nonempty ι] (X : M) (d : ℕ) :
    F.stripped d (shift (d * (1+N)) X) =
    (∑ p : ι × ι, conv (F.negative (unit p))
      (fun s => F.stripped s (unit p.swap * X)) d) -
    N⁻¹ • conv (F.negative 1) (fun s => F.stripped s X) d := by
  rw [split_shift, map_add, map_smul, map_smul]
  simp only [stripped, LinearMap.comp_apply]
  rw [F.correction_commutes.euler_exp, smul_add, add_right_comm, ← map_smul,
    ← map_add, F.series_equation, map_add, map_sum, F.weighted_correction]
  simp only [(F.negative_commutes _).apply_exp]
  rw [add_assoc, smul_smul, add_mul, one_mul, mul_neg, mul_inv_cancel₀ card_ne]
  module

private theorem projected_sum [Nonempty ι] (m : ℤ) (f : M →ₗ[ℂ] V) (X : M) :
    (∑ p : ι × ι, F.op m (unit p) (f (unit p.swap * X))) - N⁻¹ • F.op m 1 (f X) =
    ∑ p : ι × ι, F.affine.op m (proj (unit p)) (f (unit p.swap * X)) := by
  have e : ∑ p : ι × ι, tr (unit p) • (unit p.swap * X) = X := by
    have h := expand_dual (1 : M)
    simp only [one_mul] at h
    simp only [← smul_mul_assoc, ← Finset.sum_mul, h, one_mul]
  change _ = ∑ p : ι × ι, F.op m (proj (unit p)).val (f (unit p.swap * X))
  simp only [proj_val, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, Finset.sum_sub_distrib]
  congr 1
  conv_lhs => rw [← e]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm N⁻¹]

/-- After charge subtraction the right-hand side contains precisely
the traceless projection of the dual tensor. -/
theorem stripped_recursion [Nonempty ι] (X : M) (d : ℕ) :
    F.stripped d (shift (d * (1+N)) X) =
    ∑ r ∈ Finset.range d, ∑ p : ι × ι,
      F.affine.op (-↑(r+1:ℕ)) (proj (unit p)) (F.stripped (d-(r+1)) (unit p.swap * X)) := by
  rw [F.stripped_full]
  simp only [SeriesExponential.step_apply, negative, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => F.projected_sum _ _ _

end
end VOA.ComplexFermion.Family
