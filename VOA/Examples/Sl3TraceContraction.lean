/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.TraceCubic
import VOA.AffineGeneral.Sl3Instance

/-!
# Self-contraction of the symmetric trace tensor on sl₃

The traceless Jordan product raises one index. Its quadratic
contraction follows from the defining and adjoint Casimirs.
-/

namespace VOA.AffineSl3

open AffineGeneral AffineGeneral.InvariantCubic
noncomputable section

local notation "t" => traceCubic (Fin 3)
local notation "tr" => Matrix.trace
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

/-- The traceless part of the anticommutator. -/
def jordan (x y : Sl3) : Sl3 :=
  ⟨x.val*y.val + y.val*x.val - ((2/3 : ℂ)*form x y) • (1 : Mat), by
    change tr (x.val*y.val + y.val*x.val - ((2/3 : ℂ)*form x y) • (1 : Mat)) = 0
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm y.val,
      Matrix.trace_smul, Matrix.trace_one, form_apply, smul_eq_mul, Fintype.card_fin]
    push_cast
    ring⟩

theorem jordan_pair (x y z : Sl3) :
    form (jordan x y) z = (t).form x y z := by
  have hz : tr z.val = 0 := z.property
  rw [form_apply]
  simp only [jordan, sub_mul, add_mul, smul_mul_assoc, one_mul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, hz, smul_zero, sub_zero]
  rfl

set_option maxHeartbeats 1200000 in
-- Evaluate both eight-term Casimirs entry by entry in the defining representation.
private theorem defining_casimir :
    (∑ i, (generator i).val * (dualGenerator i).val) = (8/3 : ℂ) • (1 : Mat) ∧
    (∑ i, (dualGenerator i).val * (generator i).val) = (8/3 : ℂ) • (1 : Mat) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, generator, dualGenerator, e1, e2, e12, f1, f2, f12,
      h1, h2, Matrix.mul_apply, Matrix.single, Matrix.one_apply]

private theorem jordan_step (a b x y : Sl3) :
    (t).form a (jordan b x) y =
      2 * tr (a.val * b.val * x.val * y.val) +
      2 * tr (x.val * (b.val * a.val) * y.val) -
      form ⁅a,⁅b,x⁆⁆ y - (4/3) * form x b * form a y := by
  rw [← form_invariant.symm b x]
  simp only [traceCubic, LinearMap.coe_mk, AddHom.coe_mk, jordan, form_apply,
    LieAlgebra.SpecialLinear.sl_bracket, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, one_mul, mul_assoc, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  ring


theorem jordan_contract (x y : Sl3) :
    ∑ i, (t).form (generator i) (jordan (dualGenerator i) x) y =
      (10/3 : ℂ) * form x y := by
  have hc := congrArg (fun z => form z y) (adjoint_casimir x)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hc
  have he := congrArg (fun z => form z y) (reconstruct x)
  simp only [← form_dual_coordinates, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] at he
  simp only [jordan_step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc (4/3 : ℂ), ← Finset.mul_sum]
  rw [hc, he, ← Matrix.trace_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    defining_casimir.1, ← Finset.sum_mul, ← Finset.mul_sum, defining_casimir.2]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul,
    form_apply]
  ring

private theorem trace_pair (x y a b : Sl3) :
    ∑ i, (t).form x y (dualGenerator i) * (t).form a b (generator i) =
      (t).form a (jordan x y) b := by
  have h := congrArg ((t).form a b) (reconstruct (jordan x y))
  simp only [map_sum, map_smul, smul_eq_mul, ← form_dual_coordinates, jordan_pair] at h
  rw [(t).flip a (jordan x y)]
  exact h

/-- Both sets of indices are contracted using the trace form. -/
theorem trace_contraction :
    eval sl3Data t (fun a b c => (t).form a b c) = (80/3 : ℂ) := by
  unfold eval
  change ∑ i, ∑ j, ∑ k, (t).form (dualGenerator i) (dualGenerator j) (dualGenerator k) •
    (t).form (chevalleyBasis i) (chevalleyBasis j) (chevalleyBasis k) = _
  simp only [chevalleyBasis_apply, smul_eq_mul, trace_pair]
  rw [Finset.sum_comm]
  simp only [jordan_contract, form_invariant.symm (dualGenerator _) (generator _),
    generator_dual, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

end
end VOA.AffineSl3
