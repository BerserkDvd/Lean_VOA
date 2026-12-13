/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CubicCentralTerm
import VOA.Examples.SpinThreeProducts
import VOA.Examples.HorizontalProjection
import VOA.Examples.Sl2DiagonalVOA

/-!
# Spin-three products in a diagonal commutant

The rank hypotheses are upper bounds on three small graded pieces.
The central term is computed on the ambient tensor product.
-/

namespace VOA.AffineGeneral.VacuumCurrents
open Sl2SemiInfinite Sl2CosetConcrete InvariantCubic SpinThree
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {k l : ℂ} (D : LieData κ ι) (t : InvariantCubic 𝔤)
  (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra N)
  (A : VacuumCurrents κ k V.vacuum) (B : VacuumCurrents κ l W.vacuum)

local notation "U" => ambient V W
local notation "J" => A.tensor B
local notation "ω" => cosetOmega D V W A B
local notation "u₃" => tensorCubic D t A B
local notation "H" => ambient_translation V W

theorem ambient_vacuum_grading : VacuumGrading U where
  even := ambient_even V W
  positive := Sl2DiagonalQuotient.tensorNat V W
  line := Sl2DiagonalQuotient.tensorGradeZero V W

theorem left_fields (r : Realized V.toPreVertexAlgebra.toSuper A) (h : WeightOne V A) :
    CurrentFields U (A.left W.vacuum) where
  real := by
    intro n x
    change mode (TensorVA.tenY _ _ (A.op (-1) x V.vacuum ⊗ₜ[ℂ] W.vacuum)) n = _
    apply TensorProduct.ext'
    intro a b
    change _ = A.op n x a ⊗ₜ[ℂ] b
    rw [← r n x]
    exact tenY_left_unit V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper _ a b (-n-1)
  one := by
    intro x
    have e := tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper
      W.toPreVertexAlgebra.toSuper (h x) W.toPreVertexAlgebra.toSuper.vacuum_mem
    rw [add_zero] at e
    exact e

theorem right_fields (r : Realized W.toPreVertexAlgebra.toSuper B) (h : WeightOne W B) :
    CurrentFields U (B.right V.vacuum) where
  real := by
    intro n x
    change mode (TensorVA.tenY _ _ (V.vacuum ⊗ₜ[ℂ] B.op (-1) x W.vacuum)) n = _
    apply TensorProduct.ext'
    intro a b
    change _ = a ⊗ₜ[ℂ] B.op n x b
    rw [← r n x]
    exact tenY_right_unit_even V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (DSMor.mem_parity_zero_toSuper W.toPreVertexAlgebra _) a b (-n-1)
  one := by
    intro x
    have e := tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper
      W.toPreVertexAlgebra.toSuper V.toPreVertexAlgebra.toSuper.vacuum_mem (h x)
    rw [zero_add] at e
    exact e

variable (ra : Realized V.toPreVertexAlgebra.toSuper A)
  (rb : Realized W.toPreVertexAlgebra.toSuper B)

include ra rb

theorem tensor_central (ha : WeightOne V A) (hb : WeightOne W B)
    (hd : D.h ≠ 0) (hu : u₃ ∈ (U).grading 3) :
    mode ((U).Y u₃) 5 u₃ = cubicCentral D t k l • (U).vacuum :=
  cubic_fifth D t (ambient_vacuum_grading V W) H (left_fields V W A ra ha)
    (right_fields V W B rb hb) (tensor_commutes A B) hd hu

theorem diagonal_trans {x : M ⊗[ℂ] N} (hx : x ∈ (J).invariants) :
    mode ((U).Y ω) 0 x = (H).T x := by
  have e := coset_mode D V W A B ra rb hx (-1) le_rfl
  rw [neg_add_cancel] at e
  change _ = ambientL V W (-1) x
  exact e

theorem diagonal_grade {x : M ⊗[ℂ] N} (hx : x ∈ (J).invariants) {d : ℂ}
    (he : mode ((U).Y ω) 1 x = d • x) : x ∈ (U).grading d :=
  ambient_grading V W ((coset_mode D V W A B ra rb hx 0 (by decide)).symm.trans he)

theorem diagonal_product {x y : M ⊗[ℂ] N} {p q : ℂ}
    (hx : x ∈ piece U J p) (hy : y ∈ piece U J q) (n : ℤ) :
    mode ((U).Y x) n y ∈ piece U J (p + q - n - 1) :=
  ⟨(U).grading_mode _ hx.1 _ hy.1 n, mode_mem U J H (tensor_realized V W A B ra rb)
    (ambient_even V W) hx.2 hy.2 n⟩


theorem diagonal_pair {w : M ⊗[ℂ] N} {c : ℂ}
    (ht : ω ∈ (J).invariants) (hw : w ∈ (J).invariants)
    (hv : VirasoroModes U ω c) (hp : PrimaryThree U ω w) :
    Pair H ω w c :=
  ⟨ambient_even V W _, ambient_even V W _, hv, diagonal_trans D V W A B ra rb ht,
    diagonal_trans D V W A B ra rb hw, hp⟩

theorem diagonal_products {w : M ⊗[ℂ] N} {c : ℂ}
    (ht : ω ∈ (J).invariants) (hw : w ∈ (J).invariants)
    (P : Pair H ω w c) (hc : c ≠ 0) (hd : 22 + 5 * c ≠ 0)
    (hv : (U).vacuum ≠ 0) (h5 : mode ((U).Y w) 5 w = (c / 3) • (U).vacuum)
    (h1 : Module.finrank ℂ (piece U J 1) = 0)
    (h2 : Module.finrank ℂ (piece U J 2) ≤ 1)
    (h4 : Module.finrank ℂ (piece U J 4) ≤ 3) :
    Products H ω w c := by
  have hne : w ≠ 0 := by
    intro e
    rw [e, map_zero] at h5
    exact (smul_ne_zero (div_ne_zero hc (by norm_num)) hv) h5.symm
  have ht' : ω ≠ 0 := by
    intro e
    have h := P.stress_two
    rw [e, map_zero] at h
    exact (smul_ne_zero (div_ne_zero hc two_ne_zero) hv) h.symm
  have g : ω ∈ piece U J 2 :=
    ⟨diagonal_grade D V W A B ra rb ht P.stress_zero, ht⟩
  have b : w ∈ piece U J 3 :=
    ⟨diagonal_grade D V W A B ra rb hw P.primary.1, hw⟩
  have der {p : ℂ} {x : M ⊗[ℂ] N} (h : x ∈ piece U J p) :
      (H).T x ∈ piece U J (p + 1) := by
    have e := diagonal_product V W A B ra rb g h 0
    rw [diagonal_trans D V W A B ra rb h.2, show (2 : ℂ) + p - ↑(0 : ℤ) - 1 = p+1 by
      push_cast; ring] at e
    exact e
  let : FiniteDimensional ℂ (piece U J 4) := piece_finite U J 4
  let : FiniteDimensional ℂ (piece U J 2) := piece_finite U J 2
  let : FiniteDimensional ℂ (piece U J 1) := piece_finite U J 1
  refine P.recognize hc hd hv hne ?_ h5 ?_ ?_ (piece U J 4) h4 ?_ ?_ ?_ ?_
  · intro j hj
    have e := (U).grading_mode _ b.1 _ b.1 j
    rw [show (3 : ℂ) + 3 - ↑(j : ℤ) - 1 = ↑(5 - (j : ℤ)) by push_cast; ring] at e
    exact (ambient_vacuum_grading V W).negative (by omega) e
  · have e := diagonal_product V W A B ra rb b b 4
    rw [show (3 : ℂ) + 3 - ↑(4 : ℤ) - 1 = 1 by norm_num, Submodule.finrank_eq_zero.mp h1] at e
    exact e
  · have e := diagonal_product V W A B ra rb b b 3
    have eq : ℂ ∙ ω = piece U J 2 :=
      Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr g))
        (by rw [finrank_span_singleton ht']; exact h2)
    rw [show (3 : ℂ) + 3 - ↑(3 : ℤ) - 1 = 2 by norm_num, ← eq,
      Submodule.mem_span_singleton] at e
    exact e.imp fun _ r => r.symm
  · have e := diagonal_product V W A B ra rb g g (-1)
    rwa [show (2 : ℂ) + 2 - ↑(-1 : ℤ) - 1 = 4 by norm_num] at e
  · have e := der (der g)
    rwa [show (2 : ℂ)+1+1 = 4 by norm_num] at e
  · have e := der b
    rwa [show (3 : ℂ)+1 = 4 by norm_num] at e
  · have e := diagonal_product V W A B ra rb b b 1
    rwa [show (3 : ℂ) + 3 - ↑(1 : ℤ) - 1 = 4 by norm_num] at e

end
end VOA.AffineGeneral.VacuumCurrents
