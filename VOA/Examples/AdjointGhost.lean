/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import Mathlib.Algebra.Lie.TraceForm
import VOA.AffineGeneral.LieData
import VOA.Examples.FermionCurrents

/-!
# The adjoint ghost current and its level in an arbitrary basis

A basis of a finite-dimensional Lie algebra is the only input. The double pole of the ghost
current is the Killing form. `LieData.killing` expresses it through the dual Coxeter number when
an invariant form and a Casimir eigenvalue are given.
-/

namespace VOA.AffineGeneral
open ComplexFermion
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {ι : Type*} [Fintype ι]
  (e : Module.Basis ι ℂ 𝔤)

/-- Structure constants in a basis, `⁅e_a, e_b⁆ = ∑_c f_{ab}^c e_c`. For the basis of a `LieData`
they are `LieData.structureConstant`. -/
def structureConstant (a b c : ι) : ℂ := e.repr ⁅e a, e b⁆ c

theorem LieData.structureConstant_eq [DecidableEq ι] {κ : LinearMap.BilinForm ℂ 𝔤}
    (D : LieData κ ι) : D.structureConstant = VOA.AffineGeneral.structureConstant D.basis := rfl

theorem basis_bracket (a b : ι) : ⁅e a, e b⁆ = ∑ c, structureConstant e a b c • e c :=
  (e.sum_repr _).symm

omit [Fintype ι] in
theorem structureConstant_antisymm (a b c : ι) :
    structureConstant e a b c = -structureConstant e b a c := by
  simp only [structureConstant, ← lie_skew (e a) (e b), map_neg, Finsupp.neg_apply]

/-- The matrix of `ad e_a`. -/
def adMatrix (a : ι) : Matrix ι ι ℂ := fun i j => structureConstant e a j i

theorem adMatrix_eq_toMatrix [DecidableEq ι] (a : ι) :
    adMatrix e a = LinearMap.toMatrix e e (LieAlgebra.ad ℂ 𝔤 (e a)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

theorem trace_adMatrix (a : ι) :
    Matrix.trace (adMatrix e a) = LinearMap.trace ℂ 𝔤 (LieAlgebra.ad ℂ 𝔤 (e a)) := by
  classical
  rw [adMatrix_eq_toMatrix, LinearMap.trace_eq_matrix_trace ℂ e]

theorem ad_mul (a b i j : ι) :
    (adMatrix e a * adMatrix e b) i j = e.repr ⁅e a, ⁅e b, e j⁆⁆ i := by
  rw [Matrix.mul_apply, basis_bracket e b j, lie_sum]
  simp only [adMatrix, structureConstant, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ad_comm (a b : ι) :
    adMatrix e a * adMatrix e b - adMatrix e b * adMatrix e a =
      ∑ j, structureConstant e a b j • adMatrix e j := by
  ext i k
  rw [Matrix.sub_apply, ad_mul, ad_mul, leibniz_lie, basis_bracket e a b, sum_lie]
  simp only [smul_lie, map_add, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finsupp.coe_add, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply, add_sub_cancel_right, Matrix.sum_apply, Matrix.smul_apply]
  rfl

/-- The trace of two adjoint matrices is the Killing form. -/
theorem ad_trace (a b : ι) :
    Matrix.trace (adMatrix e a * adMatrix e b) = killingForm ℂ 𝔤 (e a) (e b) := by
  classical
  rw [LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, ad_mul, LinearMap.toMatrix_apply]
  rfl

variable [DecidableEq ι]

/-- The Killing form in terms of finite Lie data. -/
theorem LieData.killing {κ : LinearMap.BilinForm ℂ 𝔤} (D : LieData κ ι) :
    killingForm ℂ 𝔤 = (2 * D.h) • κ := by
  refine D.basis.ext fun a => D.basis.ext fun b => ?_
  have hs (x : 𝔤) : ∑ i, ⁅D.dualGenerator i, ⁅D.generator i, x⁆⁆ = (2 * D.h) • x := by
    rw [← D.casimir]
    simp only [D.dualGenerator_expand, lie_sum, sum_lie, smul_lie, lie_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [D.kappaInv_symm j i]
  have t (i : ι) : (adMatrix D.basis a * adMatrix D.basis b) i i =
      κ (D.generator a) ⁅D.dualGenerator i, ⁅D.generator i, D.generator b⁆⁆ := by
    rw [ad_mul, show D.basis.repr ⁅D.basis a, ⁅D.basis b, D.basis i⁆⁆ i = _ from
        (D.form_dual_coordinates _ i).symm, D.invariant.invariant,
      ← lie_skew ⁅D.generator b, D.generator i⁆ (D.dualGenerator i),
      ← lie_skew (D.generator b) (D.generator i), lie_neg, neg_neg]
  rw [← ad_trace]
  change ∑ i, (adMatrix D.basis a * adMatrix D.basis b) i i = _
  simp only [t, ← map_sum, hs, map_smul, LinearMap.smul_apply]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
    (F : Family ι W)

/-- `:b_i c^j: (ad_a)^i_j`. -/
def adjointGhost (a : ι) := F.state (adMatrix e a)

theorem ghost_simple (a b : ι) :
    mode (W.Y (adjointGhost e F a)) 0 (adjointGhost e F b) =
      ∑ i, structureConstant e a b i • adjointGhost e F i := by
  have h := F.ward_zero (adMatrix e a) (adMatrix e b) 1
  rw [ad_comm, map_sum] at h
  simp only [map_smul] at h
  exact h

theorem ghost_double (a b : ι) :
    mode (W.Y (adjointGhost e F a)) 1 (adjointGhost e F b) =
      killingForm ℂ 𝔤 (e a) (e b) • W.vacuum := by
  rw [← ad_trace]
  exact (F.ward_pos (adMatrix e a) (adMatrix e b) 1 1 (by decide)).trans
    ((ite_eq_left le_rfl).trans (F.initial _))

end
end VOA.AffineGeneral
