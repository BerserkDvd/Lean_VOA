/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GhostDetection

/-!
# Integral ghost grading on a superalgebra carrying charged fields

Field truncation leaves finitely many potential annihilators on any vector.
A CAR contraction removes one such mode at a time. This generates the space
over the joint kernel, with no irreducibility assumption.
-/

namespace VOA.ComplexFermion.Family
open Module (End)
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : SuperVertexAlgebra V} (F : Family ι W)

private abbrev Label (ι : Type*) := (ι × Fin 2) × ℕ

private def ann (r : Label ι) : End ℂ V := mode (W.Y (F.gen r.1.1 r.1.2)) r.2
private def cre (r : Label ι) : End ℂ V := mode (W.Y (F.gen r.1.1 (r.1.2+1))) (-↑r.2-1)

omit [Fintype ι] in
private theorem anticomm (r s : Label ι) (x : V) :
    F.ann r (F.ann s x) = -F.ann s (F.ann r x) := by
  have h := LinearMap.congr_fun (F.car r.1.1 s.1.1 r.1.2 s.1.2 r.2 s.2) x
  rw [ite_eq_right (by omega)] at h
  exact eq_neg_of_add_eq_zero_left h

omit [Fintype ι] in
private theorem pair (r s : Label ι) (x : V) :
    F.ann r (F.cre s x) + F.cre s (F.ann r x) = if r = s then x else 0 := by
  have h := LinearMap.congr_fun (F.car r.1.1 s.1.1 r.1.2 (s.1.2+1) r.2 (-↑s.2-1)) x
  have iff : r.1.1 = s.1.1 ∧ r.1.2 + 1 = s.1.2 + 1 ∧
      (r.2 : ℤ) + (-↑s.2-1) + 1 = 0 ↔ r = s := by
    simp only [Prod.ext_iff, add_left_inj, and_assoc,
      show (r.2 : ℤ) + (-↑s.2-1) + 1 = 0 ↔ r.2 = s.2 by omega]
  by_cases he : r = s
  · rw [ite_eq_left (iff.mpr he)] at h
    rw [ite_eq_left he]
    exact h
  · rw [ite_eq_right (mt iff.mp he)] at h
    rw [ite_eq_right he]
    exact h

omit [Fintype ι] in
/-- A submodule containing the ghost-free vectors and stable under creation
modes already contains the full ambient algebra. -/
theorem generate [Finite ι] (S : Submodule ℂ V)
    (h0 : ∀ x, (∀ i t m, 0 ≤ m → mode (W.Y (F.gen i t)) m x = 0) → x ∈ S)
    (hc : ∀ i t m, m < 0 → ∀ x ∈ S, mode (W.Y (F.gen i t)) m x ∈ S) : S = ⊤ := by
  let := Fintype.ofFinite ι
  have reduce (s : Finset (Label ι)) (x : V) (hx : ∀ r ∉ s, F.ann r x = 0) : x ∈ S := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      apply h0
      intro i t m hm
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact hx ((i,t), n) (Finset.notMem_empty _)
    | @insert r s hr ih =>
      have ha (u) (hu : u ∉ s) : F.ann u (F.ann r x) = 0 := by
        by_cases h : u = r
        · subst u
          have e := eq_neg_iff_add_eq_zero.mp (F.anticomm r r x)
          rw [← two_smul ℂ] at e
          exact (smul_eq_zero.mp e).resolve_left two_ne_zero
        · rw [F.anticomm, hx u (by simp [h, hu]), map_zero, neg_zero]
      have hcre : F.cre r (F.ann r x) ∈ S :=
        hc _ _ _ (by omega) _ (ih _ ha)
      have he : x - F.cre r (F.ann r x) ∈ S := by
        apply ih
        intro u hu
        have e := F.pair u r (F.ann r x)
        rw [ha u hu, map_zero, add_zero] at e
        rw [map_sub, e]
        by_cases h : u = r
        · rw [h, ite_eq_left rfl, sub_self]
        · rw [ite_eq_right h, hx u (by simp [h, hu]), sub_zero]
      exact (sub_add_cancel x _ ▸ S.add_mem he hcre : x ∈ S)
  apply top_unique
  intro x _
  choose N hN using fun p : ι × Fin 2 => W.regularity (F.gen p.1 p.2) x
  let s := Finset.univ.biUnion fun p => (Finset.range (N p).toNat).image (fun m => (p,m))
  apply reduce s
  rintro ⟨p,m⟩ hm
  apply hN p
  by_contra! hn
  exact hm (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩⟩)

def grading (j : ℤ) := F.number.eigenspace (j : ℂ)

theorem mem_grading (j : ℤ) (x : V) :
    x ∈ F.grading j ↔ F.number x = (j : ℂ) • x :=
  Module.End.mem_eigenspace_iff

theorem grading_internal : DirectSum.IsInternal F.grading := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(Module.End.eigenspaces_iSupIndep F.number).comp
    (Int.cast_injective (α := ℂ)), F.generate _ ?_ ?_⟩
  · intro x hx
    apply Submodule.mem_iSup_of_mem (0 : ℤ)
    rw [F.mem_grading, F.number_zero x (fun i => hx i 0) (fun i => hx i 1),
      Int.cast_zero, zero_smul]
  · intro i t m _ x hx
    suffices h : (⨆ j, F.grading j) ≤ (⨆ j, F.grading j).comap (mode (W.Y (F.gen i t)) m)
      from h hx
    refine iSup_le fun j y hy => ?_
    rw [F.mem_grading] at hy
    rw [Submodule.mem_comap]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · apply Submodule.mem_iSup_of_mem (j-1)
      rw [F.mem_grading, F.number_derivation (F.odd i 0), F.number_ψ, map_neg,
        mode_neg, LinearMap.neg_apply, hy, map_smul, Int.cast_sub, Int.cast_one]
      module
    · apply Submodule.mem_iSup_of_mem (j+1)
      rw [F.mem_grading, F.number_derivation (F.odd i 1), F.number_χ, hy, map_smul,
        Int.cast_add, Int.cast_one]
      module

end
end VOA.ComplexFermion.Family
