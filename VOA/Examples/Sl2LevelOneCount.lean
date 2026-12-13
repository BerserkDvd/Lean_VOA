/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2CartanPairs
import VOA.Examples.Sl2CosetBasis

/-!
# The level-one count and the universal diagonal coset basis

A neutral Cartan word either has a part of size one or is indexed by a
Virasoro partition. The first family contributes at most the dimension
of charge two, which cancels in the horizontal coinvariant bound.
This gives the full coset count without computing either Fock character.
-/

namespace VOA.Sl2LevelOneCartan

open AffineVOA Sl2SemiInfinite Sl2CosetConcrete Sl2DiagonalProjection Sl2Sugawara
open AffineSl2GeneralRigidity VirModule Module

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : VertexOperatorAlgebra M}
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper 1)

local notation "H" => Jop B 2

/-- Cartan words with all parts at least two. -/
def largeWord : List ℕ → M
  | [] => W.vacuum
  | i :: w => H (-((i : ℤ)+2)) (largeWord w)

private theorem commute (i j : ℤ) (hi : 0 < i) (hj : 0 < j) (x : M) :
    H (-i) (H (-j) x) = H (-j) (H (-i) x) := by
  rw [cartan_comm, ite_eq_right (by omega), zero_smul, add_zero]

theorem largeWord_perm {w v : List ℕ} (h : w.Perm v) :
    energyVir w = energyVir v ∧ largeWord B w = largeWord B v := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons i _ ih => simp only [energyVir, largeWord, ih.1, ih.2, and_self]
  | swap i j w =>
    simp only [energyVir, largeWord]
    exact ⟨by omega, commute B _ _ (by omega) (by omega) _⟩
  | trans _ _ ih ig => exact ⟨ih.1.trans ig.1, ih.2.trans ig.2⟩

/-- Separate off a single part of size one whenever one occurs. -/
private theorem split_word {x : M} (hx : IsIterProd W {B.current 2} x) :
    ∃ (d : ℤ) (y : M), Paired B d x y ∧
      ((∃ w, (energyVir w : ℤ) = d ∧ x = largeWord B w) ∨
        ∃ u v, Paired B (d-1) u v ∧ x = H (-1) u) := by
  induction hx with
  | vacuum => exact ⟨0, _, .vac, .inl ⟨[], by simp [energyVir], rfl⟩⟩
  | step s hs m hm x _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hs
    obtain ⟨d,y,h,hw⟩ := ih
    refine ⟨d+m, _, h.create m hm, ?_⟩
    by_cases he : m = 1
    · subst m
      exact .inr ⟨x,y,by simpa using h, rfl⟩
    rcases hw with ⟨w,hw,rfl⟩ | ⟨u,v,hu,rfl⟩
    · refine .inl ⟨(m-2).toNat :: w, ?_, ?_⟩
      · rw [energyVir]
        omega
      · rw [largeWord, show ((m-2).toNat : ℤ)+2 = m by omega]
        rfl
    · have ht := hu.create m hm
      rw [show d-1+m = d+m-1 by omega] at ht
      exact .inr ⟨_,_,ht,commute B m 1 hm (by decide) _⟩

variable (hv : W.vacuum ≠ 0)
  (hw : W.conformalVector = (1 / 4 : ℂ) • Jop B 2 (-1) (B.current 2))

include hw in
theorem neutral_le (n : ℕ) :
    chargeSpace W B n 0 ≤
      Submodule.span ℂ (Set.range fun w : SortedOfEnergy n => largeWord B w.val) ⊔
        withOne B n := by
  intro x hx
  obtain ⟨hg,hz⟩ := (mem_chargeSpace W B).mp hx
  rw [zero_smul] at hz
  have hs := neutral_span B hw n hg hz
  rw [← piHom_of_mem W hg]
  clear hx hg hz
  induction hs using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨d,y,h,hw⟩ := split_word B hx
    have hg := ((mem_chargeSpace W B).mp h.weights.1).1
    by_cases e : d = n
    · subst d
      rw [piHom_of_mem W hg]
      rcases hw with ⟨w,hw,rfl⟩ | ⟨u,v,hu,rfl⟩
      · apply Submodule.mem_sup_left
        have hp := List.mergeSort_perm w (fun a b => decide (a ≥ b))
        obtain ⟨he, hw'⟩ := largeWord_perm B hp
        exact Submodule.subset_span ⟨⟨_, List.pairwise_mergeSort' (· ≥ ·) w,
          he.trans (by exact_mod_cast hw)⟩, hw'⟩
      · exact Submodule.mem_sup_right (mem_withOne B hu)
    rw [piHom_of_mem_ne W e hg]
    exact Submodule.zero_mem _

include hv hw in
theorem charge_comparison (n : ℕ) :
    finrank ℂ (chargeSpace W B n 0) ≤
      Fintype.card (SortedOfEnergy n) + finrank ℂ (chargeSpace W B n 2) := by
  classical
  obtain ⟨hf,hb⟩ := withOne_bound B hv hw n
  have hs := Module.Finite.span_of_finite (R := ℂ)
    (Set.finite_range (fun w : SortedOfEnergy n => largeWord B w.val))
  refine (Submodule.finrank_mono (neutral_le B hw n)).trans ?_
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add (finrank_range_le_card (R := ℂ) _) hb)

/-- The required horizontal bound for the simple level-one vacuum algebra. -/
theorem partitionBound (h : (1 : ℂ) + 2 ≠ 0) :
    PartitionBound (simple 1 h) (simpleAction 1 h).toAffineSl2Action :=
  partitionBound_of_charges _ _ (universal_cyclic 1 h).quotient
    (charge_comparison _ (simpleVacuum_ne_zero 1 h) (conformalVector h))

end
end VOA.Sl2LevelOneCartan

namespace VOA.Sl2CosetDescent

open Sl2SemiInfinite Sl2Coset Sl2CosetConcrete Sl2Sugawara Sl2DiagonalQuotient
open AffineSl2GeneralRigidity VirModule

noncomputable section

variable (k : ℂ) (hk : k + 2 ≠ 0)

local notation "L" => simple 1 one_ne_critical
local notation "A₀" => TranslatedAffineSl2Action.toAffineSl2Action (universalAction k hk)
local notation "B" => TranslatedAffineSl2Action.toAffineSl2Action (simpleAction 1 one_ne_critical)
local notation "D₀" => diagonal (universal k hk) L A₀ B
local notation "C₀" => TranslatedAffineSl2Action.toAffineSl2Action D₀
local notation "T₀" => TranslatedAffineSl2Action.translation D₀

/-- Ordered coset descendants form a basis, indexed by the universal
Virasoro vacuum partitions, at every nonresonant diagonal level. -/
theorem levelOne_basis (hr : Nonresonant (k + 1)) :
    LinearIndependent ℂ (fun w : {w : List ℕ // SortedWord w} =>
      cosetWord k hk L B one_ne_critical hr.ne w.val) ∧
    Submodule.span ℂ (Set.range fun w : {w : List ℕ // SortedWord w} =>
      cosetWord k hk L B one_ne_critical hr.ne w.val) = ⊤ :=
  ⟨cosetWord_independent k hk L B one_ne_critical hr.ne
      (simpleVacuum_ne_zero 1 one_ne_critical) one_ne_zero,
    cosetWord_span k hk L B one_ne_critical hr.ne
      (simpleVacuum_ne_zero 1 one_ne_critical) one_ne_zero hr
      (Sl2LevelOneCartan.partitionBound one_ne_critical)⟩

/-- The graded dimension is the number of partitions with no part of size one. -/
theorem levelOne_character (hr : Nonresonant (k + 1)) (n : ℕ) :
    Module.finrank ℂ (cosetGradingC C₀ n) = Fintype.card (SortedOfEnergy n) := by
  have hb := Sl2LevelOneCartan.partitionBound one_ne_critical
  exact le_antisymm ((cosetGradingC_le_coinvariants k hk L B hr n).trans (hb n))
    (gradedCosetWord_independent k hk L B one_ne_critical hr.ne
      (simpleVacuum_ne_zero 1 one_ne_critical) one_ne_zero n).fintype_card_le_finrank

/-- The map matching ordered creation words is a linear bijection.
Its definition uses no products of the source at nonnegative indices. -/
theorem levelOne_bijective (hr : Nonresonant (k + 1)) (z : ℂ) :
    Function.Bijective (descendantMap k hk L B one_ne_critical hr.ne z) :=
  ⟨descendantMap_injective k hk L B one_ne_critical hr.ne
      (simpleVacuum_ne_zero 1 one_ne_critical) one_ne_zero z,
    descendantMap_surjective k hk L B one_ne_critical hr.ne
      (simpleVacuum_ne_zero 1 one_ne_critical) one_ne_zero hr
      (Sl2LevelOneCartan.partitionBound one_ne_critical) z⟩

/-- Any vacuum map intertwining the Virasoro creation modes is already
bijective. This includes every conformal realization of the coset. -/
theorem levelOne_bijective_of_modes (hr : Nonresonant (k + 1)) (z : ℂ)
    (f : VirUniv z →ₗ[ℂ] cosetSubspace C₀)
    (fv : f (virasoroVOA z).vacuum = cosetVacuum C₀)
    (fm : ∀ (n : ℕ) x,
      f ((virasoroVOA z).smul (virasoroVOA z).conformalVector (-(n : ℤ) - 1) x) =
        cosetMode C₀ T₀ (tensorCosetConformalState A₀ B hk one_ne_critical hr.ne
          (universalParityCompatible k hk) (simpleParityCompatible 1 one_ne_critical)
          (voaTensorGradingHyp (universal k hk) L)) (-(n : ℤ) - 1) (f x)) :
    Function.Bijective f := by
  rw [eq_descendantMap k hk L B one_ne_critical hr.ne z f fv fm]
  exact levelOne_bijective k hk hr z

end
end VOA.Sl2CosetDescent
