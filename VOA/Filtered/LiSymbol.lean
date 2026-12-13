/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Filtered.LiGeneratorWords
import VOA.Modules.FiniteGenerationProof

/-!
# Lifting linear independence from the Li associated graded

A symbol records membership in a fixed weight and depth together with
the image in the corresponding layer. It may be zero. This formulation
allows sums and products without hypotheses ruling out cancellation.
-/

namespace VOA

open scoped DirectSum

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- A homogeneous representative of a specified Li class. -/
def HasLiSymbol (W : VertexOperatorAlgebra V) (p N : ℕ) (x : V)
    (s : liAssociatedGraded W) : Prop :=
  ∃ h : x ∈ liWeightPiece W p N, liHomogeneousClass W p N ⟨x, h⟩ = s

namespace HasLiSymbol

variable {W : VertexOperatorAlgebra V} {p q N M : ℕ} {x y : V}
  {s t : liAssociatedGraded W}

theorem zero : HasLiSymbol W p N 0 0 :=
  ⟨Submodule.zero_mem _, liHomogeneousClass_zero W p N⟩

theorem vacuum : HasLiSymbol W 0 0 W.vacuum 1 :=
  ⟨by
    rw [liWeightPiece, Submodule.mem_inf, liFiltration_zero_eq_top]
    exact ⟨Submodule.mem_top, W.vacuum_mem_grading_zero⟩, liHomogeneousClass_vacuum W⟩

theorem add (hx : HasLiSymbol W p N x s) (hy : HasLiSymbol W p N y t) :
    HasLiSymbol W p N (x + y) (s + t) := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨Submodule.add_mem _ h g, liHomogeneousClass_add W p N ⟨x,h⟩ ⟨y,g⟩⟩

theorem sub (hx : HasLiSymbol W p N x s) (hy : HasLiSymbol W p N y t) :
    HasLiSymbol W p N (x - y) (s - t) := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨Submodule.sub_mem _ h g, map_sub (liHomogeneousClassLinear W p N) ⟨x,h⟩ ⟨y,g⟩⟩

theorem smul (c : ℂ) (hx : HasLiSymbol W p N x s) :
    HasLiSymbol W p N (c • x) (c • s) := by
  obtain ⟨h, rfl⟩ := hx
  exact ⟨Submodule.smul_mem _ c h, liHomogeneousClass_smul W p N c ⟨x,h⟩⟩

theorem mul (hx : HasLiSymbol W p N x s) (hy : HasLiSymbol W q M y t) :
    HasLiSymbol W (p+q) (N+M) (W.smul x (-1) y) (s * t) := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨liWeightPiece_smul_neg_one_mem W h g,
    (liHomogeneousClass_mul W p q N M ⟨x,h⟩ ⟨y,g⟩).symm⟩

theorem sum {u : Finset ι} {v : ι → V} {f : ι → liAssociatedGraded W}
    (h : ∀ i ∈ u, HasLiSymbol W p N (v i) (f i)) :
    HasLiSymbol W p N (∑ i ∈ u, v i) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (zero (W := W) (p := p) (N := N))
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem deeper (hx : HasLiSymbol W p N x s) (h : q < p) :
    HasLiSymbol W q N x 0 := by
  obtain ⟨hx, _⟩ := hx
  have hx' := liWeightPiece_antitone W N h.le hx
  refine ⟨hx', ?_⟩
  have e : ((liWeightPiece W (q+1) N).comap (liWeightPiece W q N).subtype).mkQ
      ⟨x,hx'⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (liWeightPiece_antitone W N h hx)
  rw [liHomogeneousClass, liHomogeneousClassLinear, LinearMap.comp_apply, e, map_zero]

theorem eq_zero (hx : HasLiSymbol W p N 0 s) : s = 0 := by
  obtain ⟨_, rfl⟩ := hx
  exact liHomogeneousClass_zero W p N

/-- The depths and conformal weights may both vary with the index. -/
theorem linearIndependent {v : ι → V} {f : ι → liAssociatedGraded W} {d w : ι → ℕ}
    (h : ∀ i, HasLiSymbol W (d i) (w i) (v i) (f i))
    (hf : LinearIndependent ℂ f) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff'] at hf ⊢
  intro u c he j hj
  by_contra hc
  let a := u.filter fun i => c i ≠ 0
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image a d ⟨j, Finset.mem_filter.mpr ⟨hj,hc⟩⟩
  let b := a.filter fun r => w r = w i ∧ d r = d i
  have ha : ∑ r ∈ a, c r • v r = 0 := by
    rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hne
    have hz : c r = 0 := by by_contra h'; exact hne (Finset.mem_filter.mpr ⟨hr,h'⟩)
    rw [hz, zero_smul]
  have hs : HasLiSymbol W (d i) (w i)
      (∑ r ∈ a, piHom W (w i) (c r • v r)) (∑ r ∈ b, c r • f r) := by
    unfold b
    rw [Finset.sum_filter (s := a)]
    apply sum
    intro r hr
    rw [map_smul]
    have hw : v r ∈ W.grading (w r) := (h r).choose.2
    by_cases hwi : w r = w i
    · rw [piHom_of_mem W (hwi ▸ hw : v r ∈ W.grading (w i))]
      have hr' := (h r).smul (c r)
      rw [hwi] at hr'
      by_cases hd : d r = d i
      · rw [ite_eq_left (And.intro hwi hd)]
        rwa [hd] at hr'
      · rw [ite_eq_right (by simp [hd])]
        exact hr'.deeper (lt_of_le_of_ne (hmin r hr) (Ne.symm hd))
    · rw [piHom_of_mem_ne W (by omega : (w r : ℤ) ≠ w i) hw, smul_zero,
        ite_eq_right (by simp [hwi])]
      exact zero
  rw [← map_sum, ha, map_zero] at hs
  exact (Finset.mem_filter.mp hi).2 (hf b c hs.eq_zero i (by simp [b, hi]))

end HasLiSymbol
end VOA
