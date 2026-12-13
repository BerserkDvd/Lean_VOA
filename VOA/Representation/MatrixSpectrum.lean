/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixCasimir
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Matrix Casimir spectrum on integrally weighted representations

The ambient space may be infinite. Diagonal weight decompositions
restrict to stable subspaces, so one can work with a single finite
eigenspace at a time.
-/

namespace VOA.TypeAWeyl.Action
open Finset
noncomputable section
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
variable {A : Action n M} {G : Submodule ℂ M} {v : M}

/-- The diagonal has integral weights and the simultaneous weight spaces span. -/
def Integral (A : Action n M) : Prop := (⨆ w, A.space ⊤ w) = ⊤

private theorem component (h : A.Stable G) (w : Wt) (s : Finset (Fin n → ℤ))
    (hw : w ∉ s) (f : (Fin n → ℤ) → M) (hf : ∀ a, f a ∈ A.space ⊤ a)
    (hx : f w + ∑ a ∈ s, f a ∈ G) : f w ∈ G := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using hx
  | @insert a s ha ih =>
    obtain ⟨hne,hw⟩ := not_or.mp (mt mem_insert.mpr hw)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    let g (b : Wt) := ((b i : ℂ) - a i) • f b
    have hg (b : Wt) : g b ∈ A.space ⊤ b := (A.space ⊤ b).smul_mem _ (hf b)
    have he (b : Wt) : A.E i i (f b) - (a i : ℂ) • f b = g b := by
      rw [(hf b).2, ← sub_smul]
    have e := G.sub_mem (h i i _ hx) (G.smul_mem (a i : ℂ) hx)
    rw [map_add, map_sum, smul_add, Finset.smul_sum, add_sub_add_comm,
      ← Finset.sum_sub_distrib] at e
    simp only [he, sum_insert ha, show g a = 0 by simp [g], zero_add] at e
    have hn : (w i : ℂ) - a i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
    exact (G.smul_mem_iff hn).mp (ih hw g hg e)

theorem Integral.decompose (hi : A.Integral) (h : A.Stable G) (hv : v ∈ G) :
    ∃ f : (Fin n → ℤ) →₀ M, (∀ w, f w ∈ A.space G w) ∧ (∑ w ∈ f.support, f w) = v := by
  classical
  have hu : v ∈ ⨆ w, A.space ⊤ w := hi.symm ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ M))
  obtain ⟨f,hf,hv'⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hu
  refine ⟨f, fun w => ⟨?_, (hf w).2⟩, hv'⟩
  by_cases hw : w ∈ f.support
  · apply component h w (f.support.erase w) (notMem_erase _ _) f hf
    rw [add_sum_erase _ _ hw]
    exact Eq.mpr (congrArg (· ∈ G) hv') hv
  rw [Finsupp.notMem_support_iff.mp hw]
  exact G.zero_mem

variable [FiniteDimensional ℂ G]

/-- Every Casimir eigenvalue in a finite stable space is a natural number. -/
theorem Integral.spectrum (hi : A.Integral) (h : A.Stable G)
    (hv : v ∈ G) (hn : v ≠ 0) {c : ℂ} (hc : A.cas v = c • v) :
    ∃ d : ℕ, c = d := by
  classical
  let P := G ⊓ LinearMap.ker (A.cas - c • LinearMap.id)
  have mem (x : M) : x ∈ P ↔ x ∈ G ∧ A.cas x = c • x := by
    simp [P, sub_eq_zero]
  have hp : A.Stable P := by
    intro i j x hx
    obtain ⟨hx,he⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨h i j _ hx, by rw [cas_comm, he, map_smul]⟩
  obtain ⟨f,hf,he⟩ := hi.decompose hp ((mem v).mpr ⟨hv,hc⟩)
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero (he.symm ▸ hn :
    ∑ w ∈ f.support, f w ≠ 0)
  have hs := hp.finite_weights
  obtain ⟨u,hu,hm⟩ := exists_max_image hs.toFinset normSq
    ⟨w, hs.mem_toFinset.mpr ⟨_,hf w,hw⟩⟩
  obtain ⟨x,hx,hne⟩ := hs.mem_toFinset.mp hu
  have ann (i j : I) (hij : i ≠ j) (hl : u j ≤ u i) : A.E i j x = 0 := by
    by_contra hne'
    have e := hm _ (hs.mem_toFinset.mpr ⟨_, hp.move i j hx, hne'⟩)
    rw [normSq_step u i j hij] at e
    omega
  let d := (∑ i, ∑ j ∈ Ioi i, |u i - u j|) + normSq u
  have hd : 0 ≤ d := add_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have e := ((mem x).mp hx.1).2.symm.trans (cas_at_max hx ann)
  refine ⟨d.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hd]
  exact smul_left_injective ℂ hne e

/-- There is no nilpotent part at zero. In fact even the generalized
zero eigenspace is killed by each matrix operator. -/
theorem Integral.fixed_of_square (hi : A.Integral) (h : A.Stable G)
    (hv : v ∈ G) (hz : A.cas (A.cas v) = 0) : v ∈ A.fixed G := by
  let P := G ⊓ LinearMap.ker (A.cas.comp A.cas)
  have hp : A.Stable P := by
    intro i j x hx
    have he : A.cas (A.cas x) = 0 := hx.2
    exact ⟨h i j _ hx.1, show A.cas (A.cas (A.E i j x)) = 0 by
      rw [cas_comm, cas_comm, he, map_zero]⟩
  obtain ⟨f,hf,e⟩ := hi.decompose hp (show v ∈ P from ⟨hv,hz⟩)
  rw [← e]
  apply Submodule.sum_mem
  intro w _
  have hw : f w ∈ A.space G w := ⟨(hf w).1.1, (hf w).2⟩
  have he : A.cas (A.cas (f w)) = 0 := (hf w).1.2
  by_cases hne : w = 0
  · subst w
    exact h.killed_of_fixed hw (h.killed_of_fixed (h.cas_mem hw)
      (by rw [he]; exact (A.fixed G).zero_mem))
  rw [h.cas_kernel hw hne (h.cas_kernel (h.cas_mem hw) hne he)]
  exact (A.fixed G).zero_mem

end
end VOA.TypeAWeyl.Action
