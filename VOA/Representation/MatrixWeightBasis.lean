/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedCount
import VOA.Representation.MatrixCharacter

/-!
# A basis of weight vectors of an irreducible representation

Let `F` be an irreducible finite-dimensional representation of the matrix units `E_ij` of `𝔤𝔩_n`
with a highest weight vector `v` of weight `μ`.  The space `F` has a basis of weight vectors that
contains `v`; the height `∑_i i η_i` of the weight of every other vector of the basis is larger than
the height of `μ`; and every weight occurs as many times as the dimension of its weight space
(`Action.Irreducible.exists_weight_basis`).

The operators `E_ij`, `i < j`, lower the height, and they lead from any weight vector to a highest
weight vector, which is a multiple of `v` (`Action.Irreducible.weight_cone`).

## Main declarations

* `Action.iSupIndep_space` — the weight spaces are independent.
* `Action.Irreducible.weight_cone`, `Action.Irreducible.coval_le`.
* **`Action.Irreducible.exists_weight_basis`**, `Action.Irreducible.exists_smul_of_upper`.
-/

namespace VOA.TypeAWeyl.Action

open Finset
open Module (End finrank)

noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M}

/-- **The weight spaces are independent.** -/
theorem iSupIndep_space (A : Action n M) : iSupIndep fun w => A.space ⊤ w := by
  classical
  refine iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _ |>.mpr fun s t ht h0 w hw => ?_
  have h := component_mem (A := A) (G := ⊥) (fun i j v hv => by
    rw [(Submodule.mem_bot ℂ).mp hv, map_zero]
    exact Submodule.zero_mem _) w (s.erase w) (notMem_erase _ _)
    (fun a => if a ∈ s then t a else 0) (fun a => by
      split_ifs with ha
      · exact ht a ha
      · exact Submodule.zero_mem _) (by
      rw [Submodule.mem_bot, ← h0, ← add_sum_erase _ _ hw, ite_eq_left hw]
      congr 1
      exact sum_congr rfl fun a ha => ite_eq_left (mem_of_mem_erase ha))
  rw [ite_eq_left hw] at h
  exact (Submodule.mem_bot ℂ).mp h

variable {μ : Fin n → ℤ} {v : M}

variable [FiniteDimensional ℂ M]

/-- **The highest weight has the lowest height**, and its weight space is spanned by the highest
weight vector. -/
theorem Irreducible.weight_cone (hA : A.Irreducible) (hv : A.IsHighest μ v) (h0 : v ≠ 0)
    {η : Fin n → ℤ} {x : M} (hx : x ∈ A.space ⊤ η) (hx0 : x ≠ 0) :
    (η = μ ∧ ∃ c : ℂ, c • v = x) ∨ height μ < height η := by
  have htop : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  obtain ⟨a, y, hy, hy0, hya⟩ := exists_raised_highest htop hx hx0
  have hymem : y ∈ A.highest ⊤ a := ⟨Submodule.mem_top, hya⟩
  have ha : a = μ := by
    by_contra ha
    have h1 := hA.finrank_highest hv h0 a
    rw [ite_eq_right ha] at h1
    rw [Submodule.finrank_eq_zero.mp h1, Submodule.mem_bot] at hymem
    exact hy0 hymem
  subst ha
  rcases hy.cone.1 with ⟨h1, h2⟩ | h
  · refine Or.inl ⟨h1.symm, ?_⟩
    have h3 := hA.finrank_highest hv h0 a
    rw [ite_eq_left rfl] at h3
    have h4 : (⟨v, Submodule.mem_top, hv⟩ : A.highest ⊤ a) ≠ 0 := fun h =>
      h0 (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h4).mp h3 ⟨y, hymem⟩
    exact ⟨c, (congrArg Subtype.val hc).trans h2⟩
  · exact Or.inr h

/-- **The highest weight has the lowest value for every increasing coweight.** -/
theorem Irreducible.coval_le (hA : A.Irreducible) (hv : A.IsHighest μ v) (h0 : v ≠ 0)
    {η : Fin n → ℤ} {x : M} (hx : x ∈ A.space ⊤ η) (hx0 : x ≠ 0) {a : Fin n → ℤ}
    (ha : ∀ i j : Fin n, i < j → a i ≤ a j) : coval a μ ≤ coval a η := by
  have htop : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  obtain ⟨u, y, hy, hy0, hya⟩ := exists_raised_highest htop hx hx0
  have hymem : y ∈ A.highest ⊤ u := ⟨Submodule.mem_top, hya⟩
  have hu : u = μ := by
    by_contra hu
    have h1 := hA.finrank_highest hv h0 u
    rw [ite_eq_right hu] at h1
    rw [Submodule.finrank_eq_zero.mp h1, Submodule.mem_bot] at hymem
    exact hy0 hymem
  exact hu ▸ hy.coval_le ha

/-- **A basis of weight vectors** of an irreducible representation that contains a given highest
weight vector.  The heights of the other weights are larger, and every weight occurs as many times
as the dimension of its weight space. -/
theorem Irreducible.exists_weight_basis (hA : A.Irreducible) (hv : A.IsHighest μ v) (h0 : v ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (b : Module.Basis J ℂ M) (η : J → Fin n → ℤ) (j₀ : J),
      (∀ j, b j ∈ A.space ⊤ (η j)) ∧ b j₀ = v ∧ η j₀ = μ ∧
      (∀ j, j ≠ j₀ → height μ < height (η j)) ∧
      ∀ f : (Fin n → ℤ) → ℤ, ∑ j, f (η j) = ∑ᶠ w, (finrank ℂ (A.space ⊤ w) : ℤ) * f w := by
  classical
  have htop : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  have hΛ : {w | ∃ x ∈ A.space ⊤ w, x ≠ 0}.Finite := htop.finite_weights
  let Λ := {w | ∃ x ∈ A.space ⊤ w, x ≠ 0}
  have : Fintype Λ := hΛ.fintype
  let V : Λ → Submodule ℂ M := fun w => A.space ⊤ w.1
  have hbot : ∀ w, w ∉ Λ → A.space ⊤ w = ⊥ := fun w hw =>
    (Submodule.eq_bot_iff _).mpr fun x hx => by
      by_contra hx0
      exact hw ⟨x, hx, hx0⟩
  have hind : iSupIndep V := (iSupIndep_space A).comp Subtype.val_injective
  have hsup : iSup V = ⊤ := by
    refine top_unique ?_
    rw [← hA.integral hv h0]
    refine iSup_le fun w => ?_
    by_cases hw : w ∈ Λ
    · exact le_iSup V ⟨w, hw⟩
    · rw [hbot w hw]
      exact bot_le
  have hint : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  let b₀ := hint.collectedBasis fun w => Module.finBasis ℂ (V w)
  have hμ : μ ∈ Λ := ⟨v, ⟨Submodule.mem_top, hv.diag⟩, h0⟩
  have hspan : ∀ x ∈ A.space ⊤ μ, ∃ c : ℂ, c • v = x := fun x hx => by
    by_cases hx0 : x = 0
    · exact ⟨0, by rw [hx0, zero_smul]⟩
    · rcases hA.weight_cone hv h0 hx hx0 with h | h
      · exact h.2
      · exact absurd h (lt_irrefl _)
  have hone : finrank ℂ (V ⟨μ, hμ⟩) = 1 := by
    refine finrank_eq_one (⟨v, Submodule.mem_top, hv.diag⟩ : V ⟨μ, hμ⟩)
      (fun h => h0 (congrArg Subtype.val h)) fun x => ?_
    obtain ⟨c, hc⟩ := hspan x x.2
    exact ⟨c, Subtype.ext hc⟩
  let j₀ : Σ w : Λ, Fin (finrank ℂ (V w)) := ⟨⟨μ, hμ⟩, ⟨0, by omega⟩⟩
  have hmem : ∀ j, b₀ j ∈ A.space ⊤ j.1.1 := fun j => hint.collectedBasis_mem _ j
  obtain ⟨c, hc⟩ := hspan (b₀ j₀) (hmem j₀)
  have hc0 : c ≠ 0 := fun h => b₀.ne_zero j₀ (by rw [← hc, h, zero_smul])
  let u : (Σ w : Λ, Fin (finrank ℂ (V w))) → ℂˣ := fun j =>
    if j = j₀ then (Units.mk0 c hc0)⁻¹ else 1
  refine ⟨_, inferInstance, b₀.unitsSMul u, fun j => j.1.1, j₀, fun j => ?_, ?_, rfl,
    fun j hj => ?_,
    fun f => ?_⟩
  · rw [Module.Basis.unitsSMul_apply]
    exact Submodule.smul_mem _ _ (hmem j)
  · rw [Module.Basis.unitsSMul_apply]
    change (if j₀ = j₀ then (Units.mk0 c hc0)⁻¹ else 1 : ℂˣ) • b₀ j₀ = v
    rw [ite_eq_left rfl, ← hc]
    change (((Units.mk0 c hc0)⁻¹ : ℂˣ) : ℂ) • c • v = v
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rcases hA.weight_cone hv h0 (hmem j) (b₀.ne_zero j) with ⟨h, -⟩ | h
    · exfalso
      refine hj ?_
      obtain ⟨⟨w, hw⟩, i⟩ := j
      change w = μ at h
      subst h
      have hi : i.val = 0 := by
        have := i.isLt
        omega
      exact congrArg (Sigma.mk (β := fun w : Λ => Fin (finrank ℂ (V w))) ⟨w, hw⟩) (Fin.ext hi)
    · exact h
  · rw [Fintype.sum_sigma]
    have h1 : ∀ w : Λ, ∑ _i : Fin (finrank ℂ (V w)), f w.1 =
        (finrank ℂ (A.space ⊤ w.1) : ℤ) * f w.1 := fun w => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [finsum_eq_sum_of_support_subset (s := hΛ.toFinset)]
    · rw [Finset.sum_subtype hΛ.toFinset (p := fun w => w ∈ Λ) (fun w => hΛ.mem_toFinset)]
      exact Finset.sum_congr rfl fun w _ => h1 w
    · intro w hw
      rw [Set.Finite.coe_toFinset]
      by_contra hw'
      refine hw ?_
      change (finrank ℂ (A.space ⊤ w) : ℤ) * f w = 0
      rw [hbot w hw', finrank_bot, Nat.cast_zero, zero_mul]

omit [FiniteDimensional ℂ M] in
/-- **The vectors killed by the raising operators** of an irreducible representation are the
multiples of the highest weight vector. -/
theorem Irreducible.exists_smul_of_upper (hA : A.Irreducible) (hv : A.IsHighest μ v) (h0 : v ≠ 0)
    {f : M} (hf : ∀ i j, i < j → A.E i j f = 0) : ∃ c : ℂ, f = c • v := by
  have hst : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  have h1 : f ∈ ⨆ w, A.space ⊤ w := by
    rw [hA.integral hv h0]
    exact Submodule.mem_top
  obtain ⟨s, g, hg, rfl⟩ := GradedCount.exists_sum h1
  have h2 : ∀ i j, i < j → ∀ w ∈ s, A.E i j (g w) = 0 := fun i j hij => by
    have h3 := hf i j hij
    rw [map_sum] at h3
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero fun w => A.space ⊤ (w + root i j)).mp
      (A.iSupIndep_space.comp (add_left_injective (root i j))) s (fun w => A.E i j (g w))
        (fun w _ => hst.move i j (hg w)) h3
  have h3 : ∀ w ∈ s, ∃ c : ℂ, g w = c • v := fun w hw => by
    by_cases hw0 : g w = 0
    · exact ⟨0, by rw [hw0, zero_smul]⟩
    · exact (hA.highest_unique hv ⟨(hg w).2, fun i j hij => h2 i j hij w hw⟩ h0 hw0).2
  choose! c hc using h3
  exact ⟨∑ w ∈ s, c w, by rw [Finset.sum_smul]; exact Finset.sum_congr rfl hc⟩

end

end VOA.TypeAWeyl.Action
