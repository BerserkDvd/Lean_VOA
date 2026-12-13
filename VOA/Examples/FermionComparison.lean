/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionChargeRecursion
import VOA.Examples.FermionDressing

/-!
# Comparison of the fermionic and affine endpoint series

The recursion determines the moving endpoint in any vacuum module
at a regular level. In the charged fermion system this identifies the
charge-subtracted series with the companion formed from traceless
current modes, without a separation hypothesis on the ambient space.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear
open scoped Matrix TensorProduct
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {k : ℂ} {v : V} (J : VacuumCurrents (form ι) k v)

local notation "M" => Matrix ι ι ℂ
local notation "N" => (Fintype.card ι : ℂ)

omit [Fintype ι] [Nonempty ι] in
theorem transpose_unit (i j : ι) : (unit (i,j) : M)ᵀ = unit (j,i) := by
  simp [unit]

theorem companion_equation (hk : Regular ι k) (X : M) (d : ℕ) :
    companion J d (shift (d * (k + N)) X) =
    ∑ r ∈ Finset.range d, ∑ p : ι × ι,
      J.op (-↑(r + 1 : ℕ)) (proj (unit p)) (companion J (d - (r + 1)) (unit p.swap * X)) := by
  have ht (z : ℂ) : (shift z X)ᵀ = shift z Xᵀ := by
    simp [shift_apply]
  rw [companion_apply, ht, equation (twist J) hk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [step_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [companion_apply, Prod.swap_prod_mk, Prod.swap_prod_mk, Matrix.transpose_mul,
    transpose_unit, show d - (r + 1) = d - 1 - r by omega]
  change -(J.op _ (outer (proj (unit (b,i)))) _) = _
  rw [← transpose_unit i b, outer_proj, map_neg, LinearMap.neg_apply, neg_neg]

theorem companion_unique (hk : Regular ι k) (G : ℕ → M →ₗ[ℂ] V)
    (h0 : ∀ X, G 0 X = Matrix.trace X • v)
    (he : ∀ (X : M) (d : ℕ), G d (shift (d * (k + N)) X) =
      ∑ r ∈ Finset.range d, ∑ p : ι × ι,
        J.op (-↑(r + 1 : ℕ)) (proj (unit p)) (G (d - (r + 1)) (unit p.swap * X))) :
    G = companion J := by
  funext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    apply LinearMap.ext
    intro X
    by_cases hd : d = 0
    · subst d
      rw [h0, companion_apply, lift_zero, Matrix.trace_transpose]
    obtain ⟨a,b⟩ := hk d (by omega)
    obtain ⟨Y,rfl⟩ : ∃ Y, shift (d * (k + N)) Y = X := ⟨_, shift_unshift a b X⟩
    rw [he, companion_equation J hk]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih (d - (r + 1)) (by omega)]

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

variable [Fintype ι] [Nonempty ι]

/-- Equality in Fock space in every degree and for every matrix. -/
theorem stripped_eq_companion : F.stripped = companion F.affine :=
  companion_unique F.affine (levelOne_regular ι) _ F.stripped_initial F.stripped_recursion

variable {U : Type*} [AddCommGroup U] [Module ℂ U] {u : U} {k : ℂ}
  (J : VacuumCurrents (form ι) k u)

/-- The two-sided contraction is computed entirely in traceless current modes. -/
theorem neutral_eq_affine (d : ℕ) :
    coefficient J F.stripped d = coefficient J (companion F.affine) d := by
  rw [F.stripped_eq_companion]

end
end VOA.ComplexFermion.Family
