/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionSimpleQuotient

/-!
# Free limits of the two matrix-current families

In each diagonal entry the two-point function is a single bosonic
exponential. Removing the charge replaces the diagonal matrix unit
by its traceless projection. This computes the specialization at zero
of every rescaled word test in arbitrary rank.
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

/-- Retain one pair of fields in the original ambient space. -/
def restrictPair (i : ι) : Family (Fin 1) W where
  translation := F.translation
  gen _ := F.gen i
  odd _ := F.odd i
  weight _ := F.weight i
  product a b s t n hn := by
    rw [F.product i i s t n hn, Subsingleton.elim a b]
    simp only [true_and]

theorem restrict_bare (i : ι) (d : ℕ) :
    (F.restrictPair i).bare d 1 = F.bare d (unit (i,i)) := by
  rw [bare, bilinear_trace, Fintype.sum_unique, bare, bilinear_unit]
  rfl

theorem restrict_charge (i : ι) (m : ℤ) :
    (F.restrictPair i).charge m = F.op m (unit (i,i)) := by
  change mode (W.Y ((F.restrictPair i).bare 1 1)) m = _
  rw [restrict_bare]
  rfl

/-- Coefficients of the integrated creation current. -/
def integrated (X : M) (r : ℕ) : Module.End ℂ V := (r:ℂ)⁻¹ • F.negative X r

theorem integrated_commutes (X : M) : Compatible (F.integrated X) (F.integrated X) := by
  intro r hr s hs v
  simp only [integrated, negative, LinearMap.smul_apply, map_smul]
  rw [F.comm, sub_self, map_zero, LinearMap.zero_apply, ite_eq_right (by omega),
    zero_smul, add_zero, add_zero, smul_comm]

theorem weighted_integrated (X : M) (f : ℕ → V) (d : ℕ) :
    conv (weighted (F.integrated X)) f d = conv (F.negative X) f d := by
  rw [SeriesExponential.step_apply, SeriesExponential.step_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hn : ((r+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  simp only [weighted, integrated, smul_inv_smul₀ hn]

theorem diagonal_euler (i : ι) :
    euler (F.series (unit (i,i))) =
    conv (F.negative (unit (i,i))) (F.series (unit (i,i))) := by
  ext d
  have h := (F.restrictPair i).single_recursion d
  simp only [F.restrict_bare, F.restrict_charge] at h
  exact h

theorem diagonal_exponential (i : ι) (d : ℕ) :
    F.bare d (unit (i,i)) =
      exponential (F.integrated (unit (i,i))) d (constant W.vacuum) := by
  have h := (F.restrictPair i).single_exponential d
  have e : (F.restrictPair i).oscillator (fun r => (r:ℂ)⁻¹) = F.integrated (unit (i,i)) := by
    funext r
    rw [oscillator, F.restrict_charge]
    rfl
  rwa [F.restrict_bare, e] at h

variable [Nonempty ι]

private theorem diagonal_projection (i : ι) (f : ℕ → V) (d : ℕ) :
    conv (F.negative (proj (unit (i,i))).val) f d =
      conv (F.negative (unit (i,i))) f d + -N⁻¹ • conv (F.negative 1) f d := by
  simp only [SeriesExponential.step_apply, proj_val, unit, Matrix.trace_single_eq_same,
    one_div, negative, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Finset.sum_sub_distrib, neg_smul, Finset.smul_sum]
  rw [sub_eq_add_neg, Finset.sum_neg_distrib]

theorem diagonal_stripped (i : ι) (d : ℕ) :
    F.stripped d (unit (i,i)) =
      exponential (F.integrated (proj (unit (i,i))).val) d (constant W.vacuum) := by
  have h : F.stripped 0 (unit (i,i)) = W.vacuum := by
    rw [F.stripped_initial]
    simp [unit]
  rw [← h]
  apply (F.integrated_commutes _).solution (fun s => F.stripped s (unit (i,i)))
  intro s
  rw [weighted_integrated, diagonal_projection]
  simp only [stripped, LinearMap.comp_apply]
  rw [F.correction_commutes.euler_exp, F.diagonal_euler,
    (F.negative_commutes _).apply_exp, F.weighted_correction]

omit [Nonempty ι] in
/-- The charged free limit, evaluated by any test on ordered affine words. -/
theorem charged_exponential_limit (d : ℕ) (b : Word ι → V →ₗ[ℂ] ℂ) :
    tested F.bare d b 0 = b [] (N⁻¹ • ∑ i : ι,
      exponential (F.integrated (unit (i,i))) d (constant W.vacuum)) := by
  rw [tested_origin, ← diagonal_units, map_sum]
  simp only [F.diagonal_exponential]

/-- The neutral free limit contains only traceless diagonal oscillators. -/
theorem neutral_exponential_limit (d : ℕ) (b : Word ι → V →ₗ[ℂ] ℂ) :
    tested F.stripped d b 0 = b [] (N⁻¹ • ∑ i : ι,
      exponential (F.integrated (proj (unit (i,i))).val) d (constant W.vacuum)) := by
  rw [tested_origin, ← diagonal_units, map_sum]
  simp only [F.diagonal_stripped]

end
end VOA.ComplexFermion.Family
