/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.VirasoroMoments

/-!
# Recognition by the level-four vacuum relation

On the lowest new weight of a Virasoro-stable quotient, the zero mode of
the relation acts by 5h²+h. This excludes every positive integral lowest
weight. Applied to the vacuum submodule and to a proper ideal, the same
test proves generation and simplicity respectively.
-/
namespace VOA.LeeYangRecognition

open VacuumMoments VirasoroMoments VirModule VirSimple
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}

/-- The vacuum relation at the first nontrivial weight of the Lee–Yang ideal. -/
def Relation (W : VertexOperatorAlgebra V) : Prop :=
  (5 : ℂ) • W.L (-2) (W.L (-2) W.vacuum) = (3 : ℂ) • W.L (-4) W.vacuum

theorem fourth {M : Type*} [AddCommGroup M] [Module ℂ M] (W : VertexOperatorAlgebra M) :
    W.L (-1) (W.L (-1) W.conformalVector) = (2 : ℂ) • W.L (-4) W.vacuum := by
  have step (n : ℤ) : W.L (-1) (W.L n W.vacuum) =
      (-1 - (n : ℂ)) • W.L (-1+n) W.vacuum := by
    have e := congrArg (fun f : Module.End ℂ M => f W.vacuum) (W.L_virasoro (-1) n)
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      W.L_neg_one_vacuum, map_zero, sub_zero, Int.cast_neg, Int.cast_one,
      LinearMap.add_apply, LinearMap.smul_apply] at e
    rw [e]
    split <;> norm_num
  rw [← show W.L (-2) W.vacuum = W.conformalVector from W.smul_vacuum_neg_one _, step,
    map_smul, step]
  norm_num

private theorem mode_four (x : V) :
    W.smul (W.L (-4) W.vacuum) 3 x = (3 : ℂ) • W.L 0 x := by
  have h := congrArg (fun u => W.smul u 3 x) (fourth W)
  simp only [PreVertexAlgebra.smul_smul_left] at h
  have hh (a : V) (n : ℤ) :
      W.smul (W.L (-1) a) n x = (-(n : ℂ)) • W.smul a (n-1) x := by
    have he := DFunLike.congr_fun (W.mode_Y_T a n) x
    rw [W.T_eq_Lneg1, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ,
      Int.cast_neg] at he
    exact he
  rw [hh, hh] at h
  change W.smul (W.L (-4) W.vacuum) 3 x = (3 : ℂ) • W.smul W.conformalVector (3-1-1) x
  norm_num at h ⊢
  linear_combination (norm := module) (-1/2 : ℂ) • h

private theorem stress_zero (hr : Relation W) (x : V) :
    (5 : ℂ) • W.smul (W.smul W.conformalVector (-1) W.conformalVector) 3 x =
      (9 : ℂ) • W.L 0 x := by
  unfold Relation at hr
  rw [show W.L (-2) W.vacuum = W.conformalVector from W.smul_vacuum_neg_one _] at hr
  have h := congrArg (fun u => W.smul u 3 x) hr
  simp only [PreVertexAlgebra.smul_smul_left, mode_four] at h
  rw [smul_smul, show (3 : ℂ)*3 = 9 by norm_num] at h
  exact h

private theorem low_term (x : V) :
    W.smul W.conformalVector 2 (W.smul W.conformalVector 0 x) =
      W.smul W.conformalVector 0 (W.smul W.conformalVector 2 x) + (2 : ℂ) • W.L 0 x := by
  have e := DFunLike.congr_fun (W.L_virasoro 1 (-1)) x
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply] at e
  norm_num at e
  exact sub_eq_iff_eq_add'.mp e

private theorem square_mod {n : ℤ} {x : V} (hx : x ∈ W.grading n)
    (S : Submodule ℂ V) (stable : ∀ i v, v ∈ S → W.smul W.conformalVector i v ∈ S)
    (lower : ∀ i : ℤ, 2 ≤ i → W.smul W.conformalVector i x ∈ S) :
    W.smul (W.smul W.conformalVector (-1) W.conformalVector) 3 x -
      ((n : ℂ)^2 + 2*n) • x ∈ S := by
  let F (i : ℕ) := ((-1 : ℂ)^i * gBinom (-1) i) •
      (W.smul W.conformalVector (-1-i) (W.smul W.conformalVector (3+i) x) -
        ((-1 : ℂ)^(-1 : ℤ)) •
          W.smul W.conformalVector (-1+3-i) (W.smul W.conformalVector i x))
  have hs : Function.support F ⊆ ↑(Finset.range (n.toNat+2)) := by
    intro i hi
    by_contra h
    have hge : n.toNat+2 ≤ i := by simpa using h
    have hz (m : ℤ) (hm : i ≤ m) : W.smul W.conformalVector m x = 0 := by
      have e := W.smul_mem_grading W.conformal_mem hx m
      rwa [W.positivity _ (by omega), Submodule.mem_bot] at e
    exact hi (by simp only [F, hz (3+i) (by omega), hz i le_rfl,
      PreVertexAlgebra.smul_zero_right, smul_zero, sub_zero])
  rw [W.mode_iterate, finsum_eq_sum_of_support_subset F hs,
    Finset.sum_range_succ', Finset.sum_range_succ', add_assoc, add_sub_assoc]
  apply S.add_mem
  · refine S.sum_mem fun i _ => S.smul_mem _ (S.sub_mem (stable _ _ (lower _ (by omega)))
      (S.smul_mem _ (stable _ _ (lower _ (by omega)))))
  have e0 : W.smul W.conformalVector 1 x = (n : ℂ) • x := W.L_zero_grading x hx
  have e1 : F 1 = W.smul W.conformalVector (-2) (W.smul W.conformalVector 4 x) +
      ((n : ℂ)^2) • x := by
    norm_num [F, gBinom, e0, PreVertexAlgebra.smul_smul_right, smul_smul, pow_two]
  have e2 : F 0 = W.smul W.conformalVector (-1) (W.smul W.conformalVector 3 x) +
      (W.smul W.conformalVector 0 (W.smul W.conformalVector 2 x) + (2 : ℂ) • W.L 0 x) := by
    norm_num [F, gBinom, low_term]
  change F 1 + F 0 - _ ∈ S
  rw [e1, e2, W.L_zero_grading x hx]
  have hm := S.add_mem (stable (-2) _ (lower 4 (by decide)))
    (S.add_mem (stable (-1) _ (lower 3 (by decide))) (stable 0 _ (lower 2 le_rfl)))
  convert hm using 1
  module

/-- At a positive integral weight, the Lee–Yang polynomial has no root. -/
theorem lowest_mem (hr : Relation W) {n : ℤ} (hn : 0 < n)
    {x : V} (hx : x ∈ W.grading n) (S : Submodule ℂ V)
    (stable : ∀ i v, v ∈ S → W.smul W.conformalVector i v ∈ S)
    (lower : ∀ i : ℤ, 2 ≤ i → W.smul W.conformalVector i x ∈ S) : x ∈ S := by
  have h := S.smul_mem (-5 : ℂ) (square_mod hx S stable lower)
  have hp : ((n : ℂ) * (5*n + 1)) • x ∈ S := by
    convert h using 1
    have e := stress_zero hr x
    rw [W.L_zero_grading x hx] at e
    linear_combination (norm := module) e
  have hne : (n : ℂ) * (5*n + 1) ≠ 0 := by
    exact_mod_cast (show n * (5*n+1) ≠ 0 by positivity)
  exact (S.smul_mem_iff hne).mp hp

/-- Every positive-weight Virasoro primary vanishes. -/
theorem simple (hv : W.vacuum ≠ 0) (hr : Relation W) : W.IsSimple := by
  apply ModeCommutant.simple_of_lowering_modes (S := {W.conformalVector}) hv
  intro n hn x hx h
  exact lowest_mem hr hn hx ⊥
    (fun i v hv => by rw [Submodule.mem_bot] at hv; simp [hv])
    (h W.conformalVector (Set.mem_singleton _) 2 W.conformal_mem)

/-- A submodule containing the vacuum has no lowest new weight. -/
theorem generated (hr : Relation W) (S : Submodule ℂ V) (hv : W.vacuum ∈ S)
    (stable : ∀ i v, v ∈ S → W.smul W.conformalVector i v ∈ S) : S = ⊤ := by
  have all (k : ℕ) (n : ℤ) (hn : n ≤ k) (x : V) (hx : x ∈ W.grading n) : x ∈ S := by
    induction k using Nat.strongRecOn generalizing n x with
    | ind k ih =>
      rcases lt_trichotomy n 0 with hneg | rfl | hpos
      · rw [W.positivity _ hneg, Submodule.mem_bot] at hx
        rw [hx]
        exact S.zero_mem
      · rw [W.vacuum_grade] at hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact S.smul_mem a hv
      refine lowest_mem hr hpos hx S stable fun i hi => ?_
      exact ih (k-1) (by omega) (2+n-i-1) (by omega) _ (W.smul_mem_grading W.conformal_mem hx i)
  rw [eq_top_iff, ← W.isInternal.submodule_iSup_eq_top]
  exact iSup_le fun n x hx => all n.toNat n (by omega) x hx

theorem cyclic (hr : Relation W) : Cyclic W (mark W) := by
  unfold Cyclic
  refine generated hr _ ?_ ?_
  · exact Submodule.subset_span ⟨[], rfl⟩
  intro i v hv
  refine Submodule.span_induction (p := fun x _ => W.smul W.conformalVector i x ∈
    Submodule.span ℂ (Set.range fun w => act W (mark W) w W.vacuum)) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨((),i)::w, rfl⟩
  · rw [PreVertexAlgebra.smul_zero_right]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [PreVertexAlgebra.smul_add_right]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [PreVertexAlgebra.smul_smul_right]
    exact Submodule.smul_mem _ _ hx

/-- The level-four relation alone gives a unique conformal isomorphism to the
simple Virasoro algebra at the specified central charge. -/
theorem identify (hv : W.vacuum ≠ 0) (hr : Relation W) {c : ℂ} (hc : W.centralCharge = c) :
    ∃! e : V ≃ₗ[ℂ] (VirUniv c ⧸ maxIdealVir c),
      IsVOAHom W (virasoroSimple c) e.toLinearMap ∧
        e W.conformalVector = (virasoroSimple c).conformalVector := by
  obtain ⟨e, ⟨hh,he⟩, hu⟩ := reconstruct (cyclic hr) (simple_cyclic c)
    (simple hv hr) (virasoroSimple_isSimple c)
    (stress_moments _ _ (hc.trans (virasoroSimple_centralCharge c).symm))
  exact ⟨e, ⟨hh, he ()⟩, fun e' h => hu e' ⟨h.1, fun _ => h.2⟩⟩

end
end VOA.LeeYangRecognition
