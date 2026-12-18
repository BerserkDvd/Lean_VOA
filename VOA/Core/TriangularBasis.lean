/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.WellFounded

/-!
# Families that agree with a linearly independent family up to lower terms

Let `e i` be a linearly independent family of vectors, with a rank `ρ i` in a linearly ordered
set, and let `v i` be a second family, with the same indices, such that

  `v i − e i`  is a combination of the `e j` with `ρ j < ρ i`.

Then the `v i` are linearly independent (`TriangularBasis.linearIndependent`).  If the order
of the ranks is well founded, the two families span the same subspace, rank by rank
(`span_image_le_eq`, `span_range_eq`).  In particular, if the `e i` are a basis, so are the
`v i` (`TriangularBasis.basis`).

## Main declarations

* `TriangularBasis.linearIndependent` — the second family is linearly independent.
* `TriangularBasis.mem_span_image`, `span_image_le_eq`, `span_range_eq` — the two families have
  the same span.
* `TriangularBasis.basis`, `basis_apply` — the second family as a basis.
-/

namespace VOA.TriangularBasis

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable {ι α : Type*} [LinearOrder α]

/-- **A family that agrees with a linearly independent family up to terms of lower rank is
linearly independent.** -/
theorem linearIndependent {e v : ι → M} {ρ : ι → α} (he : LinearIndependent ℂ e)
    (hv : ∀ i, v i - e i ∈ Submodule.span ℂ (e '' {j | ρ j < ρ i})) :
    LinearIndependent ℂ v := by
  classical
  choose d hd hde using fun i =>
    (Finsupp.mem_span_image_iff_linearCombination ℂ).mp (hv i)
  have hv' : ∀ i, v i = Finsupp.linearCombination ℂ e (Finsupp.single i 1 + d i) := by
    intro i
    rw [map_add, hde i, Finsupp.linearCombination_single, one_smul, add_sub_cancel]
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  obtain ⟨i1, hi1, hg1⟩ : ∃ i ∈ s, g i ≠ 0 := by
    by_contra h
    exact hne fun i hi => by_contra fun hg => h ⟨i, hi, hg⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (s.filter fun i => g i ≠ 0) ρ
    ⟨i1, Finset.mem_filter.mpr ⟨hi1, hg1⟩⟩
  have h0 : Finsupp.linearCombination ℂ e (∑ i ∈ s, g i • (Finsupp.single i 1 + d i)) = 0 := by
    rw [map_sum, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hv' i]
  have h1 : ∑ i ∈ s, g i • (Finsupp.single i 1 + d i) = 0 := linearIndependent_iff.mp he _ h0
  have h2 := DFunLike.congr_fun h1 i0
  rw [Finsupp.finsetSum_apply] at h2
  have hz : ∀ i ∈ s, (g i • (Finsupp.single i (1 : ℂ) + d i) : ι →₀ ℂ) i0 =
      if i = i0 then g i0 else 0 := by
    intro i hi
    have hd0 : g i * (d i) i0 = 0 := by
      by_cases hgi : g i = 0
      · rw [hgi, zero_mul]
      · have hle : ρ i ≤ ρ i0 := hmax i (Finset.mem_filter.mpr ⟨hi, hgi⟩)
        have : (d i) i0 = 0 := by
          by_contra hne0
          have hmem : i0 ∈ {j | ρ j < ρ i} :=
            (Finsupp.mem_supported ℂ (d i)).mp (hd i) (Finsupp.mem_support_iff.mpr hne0)
          exact absurd hmem (not_lt.mpr hle)
        rw [this, mul_zero]
    rw [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, mul_add, hd0, add_zero,
      Finsupp.single_apply]
    by_cases h : i = i0
    · rw [ite_eq_left h, ite_eq_left h, mul_one, h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl hz, Finset.sum_ite_eq' s i0,
    ite_eq_left (Finset.mem_filter.mp hi0).1] at h2
  exact (Finset.mem_filter.mp hi0).2 h2

variable [WellFoundedLT α]

/-- A vector of the first family is a combination of vectors of the second family of at most
its rank. -/
theorem mem_span_image {e v : ι → M} {ρ : ι → α}
    (hv : ∀ i, v i - e i ∈ Submodule.span ℂ (e '' {j | ρ j < ρ i})) (i : ι) :
    e i ∈ Submodule.span ℂ (v '' {j | ρ j ≤ ρ i}) := by
  suffices key : ∀ (r : α) (i : ι), ρ i = r → e i ∈ Submodule.span ℂ (v '' {j | ρ j ≤ ρ i}) from
    key (ρ i) i rfl
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro i hi
    have h1 : v i ∈ Submodule.span ℂ (v '' {j | ρ j ≤ ρ i}) :=
      Submodule.subset_span ⟨i, le_refl (ρ i), rfl⟩
    have h2 : v i - e i ∈ Submodule.span ℂ (v '' {j | ρ j ≤ ρ i}) := by
      refine Submodule.span_le.mpr ?_ (hv i)
      rintro _ ⟨j, hj, rfl⟩
      exact Submodule.span_mono (Set.image_mono fun k hk => le_trans hk (le_of_lt hj))
        (ih (ρ j) (hi ▸ hj) j rfl)
    have h3 := Submodule.sub_mem _ h1 h2
    rwa [sub_sub_cancel] at h3

/-- **The two families span the same subspace, rank by rank.** -/
theorem span_image_le_eq {e v : ι → M} {ρ : ι → α}
    (hv : ∀ i, v i - e i ∈ Submodule.span ℂ (e '' {j | ρ j < ρ i})) (r : α) :
    Submodule.span ℂ (v '' {j | ρ j ≤ r}) = Submodule.span ℂ (e '' {j | ρ j ≤ r}) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    have h1 : e i ∈ Submodule.span ℂ (e '' {j | ρ j ≤ r}) := Submodule.subset_span ⟨i, hi, rfl⟩
    have h2 : v i - e i ∈ Submodule.span ℂ (e '' {j | ρ j ≤ r}) :=
      Submodule.span_mono (Set.image_mono fun k hk => le_trans (le_of_lt hk) hi) (hv i)
    have h3 := Submodule.add_mem _ h2 h1
    rwa [sub_add_cancel] at h3
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.span_mono (Set.image_mono fun k hk => le_trans hk hi) (mem_span_image hv i)

/-- The two families span the same subspace. -/
theorem span_range_eq {e v : ι → M} {ρ : ι → α}
    (hv : ∀ i, v i - e i ∈ Submodule.span ℂ (e '' {j | ρ j < ρ i})) :
    Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range e) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h1 : e i ∈ Submodule.span ℂ (Set.range e) := Submodule.subset_span ⟨i, rfl⟩
    have h2 : v i - e i ∈ Submodule.span ℂ (Set.range e) :=
      Submodule.span_mono (Set.image_subset_range _ _) (hv i)
    have h3 := Submodule.add_mem _ h2 h1
    rwa [sub_add_cancel] at h3
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_mono (Set.image_subset_range _ _) (mem_span_image hv i)

/-- **A family that agrees with a basis up to terms of lower rank is a basis.** -/
noncomputable def basis (e : Module.Basis ι ℂ M) {v : ι → M} {ρ : ι → α}
    (hv : ∀ i, v i - e i ∈ Submodule.span ℂ (e '' {j | ρ j < ρ i})) : Module.Basis ι ℂ M :=
  Module.Basis.mk (linearIndependent e.linearIndependent hv) (by
    rw [span_range_eq hv, e.span_eq])

@[simp] theorem basis_apply (e : Module.Basis ι ℂ M) {v : ι → M} {ρ : ι → α}
    (hv : ∀ i, v i - e i ∈ Submodule.span ℂ (e '' {j | ρ j < ρ i})) (i : ι) :
    basis e hv i = v i := by
  rw [basis, Module.Basis.mk_apply]

end VOA.TriangularBasis
