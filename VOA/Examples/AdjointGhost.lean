/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.AffineGeneral.LieData
import VOA.Examples.FermionCurrents

/-! # The adjoint ghost current and its level in an arbitrary dual basis -/

namespace VOA.AffineGeneral.LieData
open ComplexFermion
noncomputable section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : LieData κ ι)

def adMatrix (a : ι) : Matrix ι ι ℂ := fun i j => D.structureConstant a j i

theorem ad_mul (a b i j : ι) : (D.adMatrix a * D.adMatrix b) i j =
    D.coordinates ⁅D.generator a, ⁅D.generator b, D.generator j⁆⁆ i := by
  rw [Matrix.mul_apply, D.generator_bracket b j, lie_sum]
  simp only [adMatrix, structureConstant, coordinates, lie_smul, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ad_comm (a b : ι) :
    D.adMatrix a * D.adMatrix b - D.adMatrix b * D.adMatrix a =
      ∑ j, D.structureConstant a b j • D.adMatrix j := by
  ext i k
  rw [Matrix.sub_apply, ad_mul, ad_mul, leibniz_lie, D.generator_bracket a b, sum_lie]
  simp only [coordinates, smul_lie, map_add, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finsupp.coe_add, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply, add_sub_cancel_right, Matrix.sum_apply, Matrix.smul_apply]
  rfl

theorem ad_trace (a b : ι) :
    Matrix.trace (D.adMatrix a * D.adMatrix b) = 2 * D.h * D.formTable a b := by
  have hs (x : 𝔤) : ∑ i, ⁅D.dualGenerator i, ⁅D.generator i, x⁆⁆ = (2 * D.h) • x := by
    rw [← D.casimir]
    simp only [D.dualGenerator_expand, lie_sum, sum_lie, smul_lie, lie_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [D.kappaInv_symm j i]
  have e (i : ι) : (D.adMatrix a * D.adMatrix b) i i =
      κ (D.generator a) ⁅D.dualGenerator i, ⁅D.generator i, D.generator b⁆⁆ := by
    rw [ad_mul, ← D.form_dual_coordinates, D.invariant.invariant,
      ← lie_skew ⁅D.generator b, D.generator i⁆ (D.dualGenerator i),
      ← lie_skew (D.generator b) (D.generator i), lie_neg, neg_neg]
  change ∑ i, (D.adMatrix a * D.adMatrix b) i i = _
  simp only [e, ← map_sum, hs, map_smul, smul_eq_mul, formTable]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
    (F : Family ι W)

/-- `:b_i c^j: (ad_a)^i_j`. -/
def adjointGhost (a : ι) := F.state (D.adMatrix a)

theorem ghost_simple (a b : ι) :
    mode (W.Y (D.adjointGhost F a)) 0 (D.adjointGhost F b) =
      ∑ i, D.structureConstant a b i • D.adjointGhost F i := by
  have e := F.ward_zero (D.adMatrix a) (D.adMatrix b) 1
  rw [D.ad_comm, map_sum] at e
  simp only [map_smul] at e
  exact e

theorem ghost_double (a b : ι) :
    mode (W.Y (D.adjointGhost F a)) 1 (D.adjointGhost F b) =
      (2 * D.h * D.formTable a b) • W.vacuum := by
  rw [← D.ad_trace]
  exact (F.ward_pos (D.adMatrix a) (D.adMatrix b) 1 1 (by decide)).trans
    ((ite_eq_left le_rfl).trans (F.initial _))

end
end VOA.AffineGeneral.LieData
