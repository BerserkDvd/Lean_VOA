/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionCharge
import VOA.Examples.TypeACosetCurrents

/-!
# Diagonal invariants with a free fermion factor

Both endpoint families produce diagonal invariants in every degree.
After charge subtraction the states belong to the joint kernel of the
diagonal currents and all nonnegative trace modes. The final theorem
specializes to a universal affine algebra tensored with actual Fock spaces.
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

open scoped TensorProduct
open VacuumCurrents
variable [Fintype ι] [Nontrivial ι]
  {U : Type*} [AddCommGroup U] [Module ℂ U] {u : U} {k : ℂ}
  (J : VacuumCurrents (form ι) k u)

theorem charged_invariant (hk : Regular ι k) (d : ℕ) :
    coefficient J F.bare d ∈ (J.tensor F.affine).invariants :=
  coefficient_mem J F.affine F.bare hk F.moving d

theorem neutral_invariant (hk : Regular ι k) (d : ℕ) :
    coefficient J F.stripped d ∈ (J.tensor F.affine).invariants :=
  coefficient_mem J F.affine F.stripped hk F.stripped_moving d

theorem neutral_highest (m d : ℕ) :
    (F.charge m).lTensor U (coefficient J F.stripped d) = 0 := by
  simp only [coefficient, pair, map_smul, map_sum, LinearMap.lTensor_tmul,
    F.stripped_highest, TensorProduct.tmul_zero, Finset.sum_const_zero, smul_zero]

private theorem first (hk : Regular ι k) (G : ℕ → M →ₗ[ℂ] V)
    (hG : Moving F.affine G) :
    coefficient J G 1 = N⁻¹ • (u ⊗ₜ[ℂ] G 1 1) := by
  have h : G 0 = companion F.affine 0 := by
    apply LinearMap.ext
    intro X
    rw [hG.initial, companion_apply, lift_zero, Matrix.trace_transpose]
  rw [coefficient, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    pair_initial, h, pair_last, lift_first J hk, proj_one, map_zero,
    LinearMap.zero_apply, smul_zero, neg_zero, TensorProduct.zero_tmul, add_zero]

theorem charged_first (hk : Regular ι k) :
    coefficient J F.bare 1 = N⁻¹ • (u ⊗ₜ[ℂ] F.charge (-1) W.vacuum) := by
  rw [F.first J hk _ F.moving, show F.charge (-1) W.vacuum = F.state 1 from (W.creation _).1]
  rfl

theorem neutral_first (hk : Regular ι k) : coefficient J F.stripped 1 = 0 := by
  rw [F.first J hk _ F.stripped_moving, stripped_first, proj_one, map_zero,
    LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero]

theorem neutral_projection (Z : VertexOperatorAlgebra U)
    (A : VacuumCurrents (form ι) k Z.vacuum) (h : Raises Z A) (hv : Z.vacuum ≠ 0) (d : ℕ) :
    DiagonalProjection.project (VacuumMoments.bra Z hv) (coefficient A F.stripped d) =
      N⁻¹ • F.stripped d 1 :=
  coefficient_project Z A h hv _ d

omit [Nontrivial ι] in
/-- The vacuum projection is also the constant term in rescaled affine words. -/
theorem neutral_limit (d : ℕ) (b : Word ι → V →ₗ[ℂ] ℂ) :
    tested F.stripped d b 0 = b [] (N⁻¹ • F.stripped d 1) :=
  tested_origin F.stripped d b

/-- All weights and all ranks at positive real part of the level. The rank
is indexed by n+2 so that the traceless Lie algebra is perfect. -/
theorem fock_invariants (n : ℕ) (k : ℂ) (hk : 0 < k.re) (d : ℕ) :
    let A := universal (data (Fin (n+2))) k
    let B := (fock (n+1)).fields
    coefficient A B.bare d ∈ (A.tensor B.affine).invariants ∧
    coefficient A B.stripped d ∈ (A.tensor B.affine).invariants ∧
    ∀ m : ℕ, (B.charge m).lTensor _ (coefficient A B.stripped d) = 0 :=
  ⟨(fock (n+1)).fields.charged_invariant _ (regular_of_re_pos k hk) d,
   (fock (n+1)).fields.neutral_invariant _ (regular_of_re_pos k hk) d,
   fun m => (fock (n+1)).fields.neutral_highest _ m d⟩

end
end VOA.ComplexFermion.Family
