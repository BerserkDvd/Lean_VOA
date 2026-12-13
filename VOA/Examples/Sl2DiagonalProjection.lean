/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.CurrentProjection
import VOA.Core.MomentQuotient
import VOA.Examples.Sl2CosetConcreteSimple
import VOA.Examples.Sl2CosetSubspace
import VOA.Examples.Sl2CosetTensor

/-!
# Diagonal projections for simple affine sl₂

The current-word spanning theorem and the current relations pass to the
simple quotient. This supplies separation for every noncritical first
level, with arbitrary operators on the other factor.
-/

namespace VOA.Sl2DiagonalProjection

open AffineVOA AffineVOA.Inst VacuumMoments DiagonalProjection QuotVOA
open scoped TensorProduct

noncomputable section
variable (k : ℂ) (hk : k + 2 ≠ 0)

theorem universal_cyclic : Cyclic (affineSl2VOA_closed k hk) (currentState k) := by
  unfold Cyclic
  rw [eq_top_iff, ← wordStateA_span k]
  apply Submodule.span_mono
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons ai l ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨(ai.1, -(ai.2 : ℤ) - 1) :: w, ?_⟩
    dsimp only at hw ⊢
    rw [act_cons, hw, smul_currentState_eq_J, wordStateA_cons]

theorem universal_zero_product (a b : Fin 3) :
    (affineSl2VOA_closed k hk).smul (currentState k a) 0 (currentState k b) =
      ∑ c, fabc a b c • currentState k c := by
  have h := smul_currentState_comm k hk a b 0 (-1) (affineSl2VOA_closed k hk).vacuum
  rw [PreVertexAlgebra.smul_vacuum_neg_one, PreVertexAlgebra.smul_vacuum_zero,
    PreVertexAlgebra.smul_zero_right, sub_zero, zero_add, ite_eq_right (by decide),
    add_zero] at h
  exact h

/-- Vacuum marks in the colour order of the affine current modes. -/
abbrev currents := quotientGen (affineSl2VOA_closed k hk) (currentState k)

theorem currents_weight (a : Fin 3) :
    currents k hk a ∈ (maxQuotientVOA (affineSl2VOA_closed k hk)).grading 1 :=
  Submodule.mem_map.mpr ⟨_, currentState_mem_grading k hk a, rfl⟩

theorem currents_closed (a b : Fin 3) :
    (maxQuotientVOA (affineSl2VOA_closed k hk)).smul (currents k hk a) 0 (currents k hk b)
      ∈ Submodule.span ℂ (Set.range (currents k hk)) := by
  have e := (isVOAHom_mkQ_max (affineSl2VOA_closed k hk)).map_smul (currentState k a) 0
    (currentState k b)
  rw [universal_zero_product, map_sum] at e
  rw [← show _ = (maxQuotientVOA (affineSl2VOA_closed k hk)).smul
      (currents k hk a) 0 (currents k hk b) from e]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

open AffineSl2GeneralRigidity Sl2CosetConcrete Sl2SemiInfinite Sl2Coset

theorem simple_separates :
    Separates (nonnegModes (simple k hk) (currents k hk))
      (bra (simple k hk) (simple_vacuum_ne_zero k hk)) :=
  separates_bra (simple_isSimple k hk) (universal_cyclic k hk).quotient
    (currents_weight k hk) (currents_closed k hk)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {T : SuperVertexAlgebra U} {l : ℂ} (B : AffineSl2Action T l)
  (hT : TensorVA.ParityCompatible T) (hG : TensorVA.TensorGradingHyp (simpleSVA k hk) T)

/-- The right action can have any level, including the critical level. -/
def rightModes (p : Fin 3 × ℕ) : Module.End ℂ U :=
  mode (T.Y (B.current p.1)) p.2

/-- The existing tensor current agrees with the diagonal operator on arbitrary tensors. -/
theorem diagonal_mode (a : Fin 3) (n : ℤ) :
    mode (TensorVA.tenY (simpleSVA k hk) T
      (tensorCurrentState (simpleAction k hk).toAffineSl2Action B a)) n =
      (mode ((simple k hk).Y (currents k hk a)) n).rTensor U +
      (mode (T.Y (B.current a)) n).lTensor _ := by
  apply TensorProduct.ext'
  exact tensorCurrentMode_tmul (simpleAction k hk).toAffineSl2Action B a n

theorem coset_eq_invariants :
    cosetSubspace (tensorAffineAction (simpleAction k hk).toAffineSl2Action B
      (simpleParityCompatible k hk) hT hG) =
    invariants (nonnegModes (simple k hk) (currents k hk)) (rightModes B) := by
  ext x
  rw [mem_iff]
  change (∀ a n, 0 ≤ n → mode (TensorVA.tenY (simpleSVA k hk) T
    (tensorCurrentState (simpleAction k hk).toAffineSl2Action B a)) n x = 0) ↔ _
  simp only [diagonal_mode, LinearMap.add_apply]
  constructor
  · rintro h ⟨a,n⟩
    exact h a n (Int.natCast_nonneg n)
  · intro h a n hn
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact h (a,j)

/-- The coset embeds linearly into the horizontal invariants of the second factor. -/
def projection :
    cosetSubspace (tensorAffineAction (simpleAction k hk).toAffineSl2Action B
      (simpleParityCompatible k hk) hT hG) →ₗ[ℂ] horizontal (rightModes B) :=
  ((project (bra (simple k hk) (simple_vacuum_ne_zero k hk))).comp
    (cosetSubspace (tensorAffineAction (simpleAction k hk).toAffineSl2Action B
      (simpleParityCompatible k hk) hT hG)).subtype).codRestrict _ fun x =>
    project_mem_horizontal _ (currents_weight k hk)
      ((coset_eq_invariants k hk B hT hG) ▸ x.property)

theorem projection_injective : Function.Injective (projection k hk B hT hG) := by
  intro x y h
  apply Subtype.ext
  apply injOn (simple_separates k hk) (rightModes B)
  · rw [SetLike.mem_coe, ← coset_eq_invariants k hk B hT hG]
    exact x.property
  · rw [SetLike.mem_coe, ← coset_eq_invariants k hk B hT hG]
    exact y.property
  · exact congrArg Subtype.val h

/-- Uniform graded bound on the diagonal coset, without a branching formula. -/
theorem coset_finrank_le (h : ℂ) :
    Module.finrank ℂ ↥(cosetSubspace (tensorAffineAction
      (simpleAction k hk).toAffineSl2Action B (simpleParityCompatible k hk) hT hG)
      ⊓ TensorVA.tenGrading (simpleSVA k hk) T h) ≤
    Module.finrank ℂ ↥(horizontal (rightModes B) ⊓ T.grading h) := by
  rw [coset_eq_invariants]
  exact current_finrank_le (simple_isSimple k hk) (universal_cyclic k hk).quotient
    (currents_weight k hk) (currents_closed k hk) T (rightModes B) h

end
end VOA.Sl2DiagonalProjection
