/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.BorcherdsIdentity

/-!
# Iterating a mode against a projection

If the projection annihilates all negative modes of a state on the
left, only the second half of the iterate formula can contribute.
Its cutoff is determined solely by the action on the input.
-/

namespace VOA.VertexOperatorAlgebra
noncomputable section

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (W : VertexOperatorAlgebra V)

/-- A finite version of the negative iterate with a test on the output. -/
theorem projected_iterate (p : V →ₗ[ℂ] U) (a b x : V) (l m : ℤ) (hl : l < 0) (d : ℕ)
    (hp : ∀ j : ℤ, j < 0 → ∀ y, p (W.smul a j y) = 0)
    (hx : ∀ i : ℕ, d < i → W.smul a i x = 0) :
    p (W.smul (W.smul a l b) m x) =
      ∑ i ∈ Finset.range (d+1), ((-1:ℂ)^i * gBinom l i) •
        (-((-1:ℂ)^l) • p (W.smul b (l+m-i) (W.smul a i x))) := by
  rw [W.mode_iterate, map_finsum _ ?_]
  · simp only [map_smul, map_sub]
    rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.range (d+1)) ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp _ (by omega), zero_sub, neg_smul]
    · intro i hi
      by_contra e
      have h : d < i := by
        rw [Finset.coe_range, Set.mem_Iio] at e
        omega
      exact hi (by dsimp only; rw [hp _ (by omega), hx i h, PreVertexAlgebra.smul_zero_right,
        map_zero, smul_zero, sub_zero, smul_zero])
  · obtain ⟨B,hB⟩ := W.isField_Y b x
    apply (Set.finite_Iic (d + (-m-B).toNat)).subset
    intro i hi
    by_contra e
    rw [Set.mem_Iic] at e
    have hm : W.smul b (m+i) x = 0 := hB _ (by omega)
    exact hi (by dsimp only; rw [hm, hx i (by omega), PreVertexAlgebra.smul_zero_right,
      PreVertexAlgebra.smul_zero_right, smul_zero, sub_zero, smul_zero])

end
end VOA.VertexOperatorAlgebra
