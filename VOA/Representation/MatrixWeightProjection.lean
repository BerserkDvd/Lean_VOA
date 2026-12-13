/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixSpectrum

/-!
# Projectors and dual coordinates for finite matrix weight spaces

The operators act on the ambient module. They only need to isolate
weights on a specified finite-dimensional submodule.
-/

namespace VOA.TypeAWeyl
open Finset
noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

open Module
namespace Action
variable {A : Action n M} {G : Submodule ℂ M}

theorem Stable.project_weight [FiniteDimensional ℂ G] (h : A.Stable G) (w : Wt) :
    ∃ p : End ℂ M, (∀ x ∈ A.space G w, p x = x) ∧
      ∀ u, u ≠ w → ∀ x ∈ A.space G u, p x = 0 := by
  classical
  have aux (s : Finset Wt) :
      ∃ p : End ℂ M, (∀ x ∈ A.space G w, p x = x) ∧
        ∀ u ∈ s, u ≠ w → ∀ x ∈ A.space G u, p x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, fun _ _ => rfl, by simp⟩
    | @insert u s _ ih =>
      obtain ⟨p,hp,he⟩ := ih
      by_cases e : u = w
      · subst u
        refine ⟨p,hp,fun v hv hn => he v ?_ hn⟩
        exact (mem_insert.mp hv).resolve_left hn
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm e)
      let c := (w i : ℂ) - u i
      have hc : c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
      let r := c⁻¹ • (p.comp (A.E i i) - (u i : ℂ) • p)
      have ev (v : Wt) (x : M) (hx : x ∈ A.space G v) :
          r x = c⁻¹ • (((v i : ℂ) - u i) • p x) := by
        rw [sub_smul]
        simp only [r, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          hx.2 i, map_smul]
      refine ⟨r, fun x hx => (ev w x hx).trans ((inv_smul_smul₀ hc _).trans (hp x hx)), ?_⟩
      intro v hv hn x hx
      rw [ev v x hx]
      rcases mem_insert.mp hv with rfl | hvs
      · simp
      simp [he v hvs hn x hx]
  obtain ⟨p,hp,he⟩ := aux h.finite_weights.toFinset
  refine ⟨p,hp,fun u hu x hx => ?_⟩
  by_cases e : x = 0
  · rw [e,map_zero]
  exact he u (h.finite_weights.mem_toFinset.mpr ⟨x,hx,e⟩) hu x hx

private theorem coordinate {S : Submodule ℂ M} (hd : finrank ℂ S = 1) :
    ∃ f : M →ₗ[ℂ] ℂ, ∀ x ∈ S, x ≠ 0 → f x ≠ 0 := by
  classical
  obtain ⟨x,hx,hspan⟩ := finrank_eq_one_iff'.mp hd
  let b := Free.chooseBasis ℂ M
  obtain ⟨i,hi⟩ : ∃ i, b.coord i x.val ≠ 0 := by
    by_contra! e
    apply hx
    apply Subtype.ext
    apply b.repr.injective
    ext i
    change b.repr x.val i = b.repr 0 i
    rw [map_zero]
    exact e i
  refine ⟨b.coord i,fun y hy hn => ?_⟩
  obtain ⟨c,hc⟩ := hspan ⟨y,hy⟩
  have he : c • x.val = y := congrArg Subtype.val hc
  have hne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at he
    exact hn he.symm
  rw [← he,map_smul,smul_eq_mul]
  exact mul_ne_zero hne hi

theorem Integral.dual_weight [FiniteDimensional ℂ G] (hi : A.Integral) (h : A.Stable G)
    {w : Wt} (hd : finrank ℂ (A.space G w) = 1) :
    ∃ f : M →ₗ[ℂ] ℂ, (∀ x ∈ A.space G w, x ≠ 0 → f x ≠ 0) ∧
      ∀ i x, x ∈ G → f (A.E i i x) = (w i : ℂ) • f x := by
  obtain ⟨g,hg⟩ := coordinate hd
  obtain ⟨p,hp,he⟩ := h.project_weight w
  refine ⟨g.comp p,fun x hx hn => ?_,fun i x hx => ?_⟩
  · rw [LinearMap.comp_apply,hp x hx]
    exact hg x hx hn
  obtain ⟨v,hv,rfl⟩ := hi.decompose h hx
  rw [map_sum, map_sum, map_sum, Finset.smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [(hv u).2, map_smul]
  by_cases e : u = w
  · rw [e]
  rw [LinearMap.comp_apply, he u e _ (hv u), map_zero, smul_zero, smul_zero]

end Action

end
end VOA.TypeAWeyl
