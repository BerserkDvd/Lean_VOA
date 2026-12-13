/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixGradeWeights

/-!
# Opposite weights in a diagonal invariant

A weight occurring among the right coefficients of an invariant tensor
has its negative on the left. A finite product of shifted diagonal
operators separates the desired weight from all the others.
-/

namespace VOA.TypeAWeyl
open DiagonalProjection
open scoped TensorProduct
noncomputable section

variable {n : ℕ} {M P : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup P] [Module ℂ P]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

def rightCoefficients (z : M ⊗[ℂ] P) : (M →ₗ[ℂ] ℂ) →ₗ[ℂ] P where
  toFun f := project f z
  map_add' f g := by simp [project, LinearMap.rTensor_add]
  map_smul' c f := by simp [project, LinearMap.rTensor_smul]

theorem opposite_action {A : Action n M} {B : Action n P} {z : M ⊗[ℂ] P}
    (h : ∀ i j, (A.E i j).rTensor P z = -(B.E i j).lTensor M z)
    (i j : I) (f : M →ₗ[ℂ] ℂ) :
    rightCoefficients z (f.comp (A.E i j)) = -B.E i j (rightCoefficients z f) := by
  have eq (t : M ⊗[ℂ] P) :
      project (f.comp (A.E i j)) t = project f ((A.E i j).rTensor P t) := by
    induction t with
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  change project _ z = -B.E i j (project f z)
  rw [eq, h, map_neg, project_lTensor]

theorem stable_coefficients {A : Action n M} {B : Action n P} {z : M ⊗[ℂ] P}
    (h : ∀ i j, (A.E i j).rTensor P z = -(B.E i j).lTensor M z) :
    B.Stable (LinearMap.range (rightCoefficients z)) := by
  rintro i j _ ⟨f,rfl⟩
  exact ⟨-(f.comp (A.E i j)), by rw [map_neg, opposite_action h, neg_neg]⟩

theorem paired_weight {A : Action n M} {B : Action n P} {G : Submodule ℂ M}
    [FiniteDimensional ℂ G] {H : Submodule ℂ P} {z : M ⊗[ℂ] P}
    (hg : A.Stable G) (hz : z ∈ TensorVA.tenSub G H)
    (h : ∀ i j, (A.E i j).rTensor P z = -(B.E i j).lTensor M z) {q : ℕ}
    (hs : G ≤ ⨆ u, ⨆ _ : WeightBound q u, A.space G u)
    {w : Fin n → ℤ} {y : P} (hy : y ∈ B.space (LinearMap.range (rightCoefficients z)) w)
    (hne : y ≠ 0) : WeightBound q w := by
  classical
  by_contra hw
  have aux (s : Finset Wt) : ∃ f : M →ₗ[ℂ] ℂ, rightCoefficients z f = y ∧
      ∀ u ∈ s, WeightBound q u → ∀ x ∈ A.space G u, f x = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨f,hf⟩ := hy.1
      exact ⟨f,hf,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨f,hf,he⟩ := ih
      by_cases ha : WeightBound q a
      · have hne' : -w ≠ a := fun e => hw (by simpa [← e] using ha.neg)
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hne'
        let c := -(w i : ℂ) - a i
        have hc : c ≠ 0 := sub_ne_zero.mpr (by simpa using
          ((Int.cast_injective (α := ℂ)).ne hi))
        let g := c⁻¹ • (f.comp (A.E i i) - (a i : ℂ) • f)
        refine ⟨g, ?_, ?_⟩
        · unfold g
          rw [map_smul, map_sub, map_smul, opposite_action h, hf, hy.2 i,
            ← neg_smul, ← sub_smul, inv_smul_smul₀ hc]
        intro u hu hb x hx
        simp only [g, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, hx.2 i,
          map_smul]
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simp
        simp [he u hu hb x hx]
      refine ⟨f,hf,fun u hu hb => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (ha hb).elim
      exact he u hu hb
  obtain ⟨f,hf,he⟩ := aux hg.finite_weights.toFinset
  have hl : G ≤ LinearMap.ker f := by
    refine hs.trans (iSup_le fun u => iSup_le fun hb => ?_)
    intro x hx
    by_cases e : x = 0
    · simp [e]
    exact he u (hg.finite_weights.mem_toFinset.mpr ⟨x,hx,e⟩) hb x hx
  apply hne
  rw [← hf]
  refine TensorVA.tenSub_induction (motive := fun t => project f t = 0)
    (map_zero _) ?_ ?_ ?_ hz
  · intro a b ha hb
    rw [map_add, ha, hb, zero_add]
  · intro c a ha
    rw [map_smul, ha, smul_zero]
  · intro a ha b _
    rw [project_tmul, show f a = 0 from hl ha, zero_smul]

end
end VOA.TypeAWeyl
