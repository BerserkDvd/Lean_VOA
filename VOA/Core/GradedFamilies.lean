/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Finsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graded families of vectors: independence by counting

Let `u` be a linearly independent family of eigenvectors of an operator, with natural eigenvalues,
each of which occurs finitely often.  Let `v` be a second family of eigenvectors that spans the same
subspace, and suppose that in every degree it has at most as many members as `u`, in the form of an
injective map of the indices that preserves the degrees.  Then `v` is linearly independent
(`GradedFamilies.linearIndependent`).

The families in the applications are monomials in letters, whose degree is the sum of the degrees of
the letters.  If the letters have positive degrees and there are finitely many of each degree, there
are finitely many monomials of each degree (`GradedFamilies.finite_weight`).

## Main declarations

* `GradedFamilies.finite_weight` — monomials of a given degree.
* `GradedFamilies.finrank_inf_eigenspace` — the dimensions of the pieces of a space with a graded
  basis.
* **`GradedFamilies.linearIndependent`** — independence by counting.
-/

namespace VOA.GradedFamilies

open Module (End)

/-- **There are finitely many monomials of a given degree** in letters of positive degree, if there
are finitely many letters of each degree. -/
theorem finite_weight {Λ : Type*} {δ : Λ → ℕ} (hpos : ∀ x, 1 ≤ δ x)
    (hfin : ∀ h, {x | δ x ≤ h}.Finite) (h : ℕ) :
    {m : Λ →₀ ℕ | (m.sum fun x k => k * δ x) = h}.Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet
    (Finset.finsupp (hfin h).toFinset fun _ => Finset.range (h + 1))) ?_
  intro m hm
  have hm' : ∑ x ∈ m.support, m x * δ x = h := hm
  have key : ∀ x ∈ m.support, m x * δ x ≤ h := fun x hx => by
    rw [← hm']
    exact Finset.single_le_sum (f := fun x => m x * δ x) (fun _ _ => Nat.zero_le _) hx
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  constructor
  · intro x hx
    have h1 := key x hx
    have h2 : 1 ≤ m x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
    exact (hfin h).mem_toFinset.mpr (le_trans (by nlinarith : δ x ≤ m x * δ x) h1)
  · intro x _
    rw [Finset.mem_range]
    by_cases hx : x ∈ m.support
    · have h1 := key x hx
      have h2 := hpos x
      nlinarith
    · rw [Finsupp.notMem_support_iff.mp hx]
      omega

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The projection to the vectors of a degree, on the span of a graded family. -/
theorem exists_projection {I : Type*} {u : I → M} {A : End ℂ M} {d : I → ℕ}
    (hu : LinearIndependent ℂ u) (hAu : ∀ i, A (u i) = (d i : ℂ) • u i) (h : ℕ) :
    ∃ π : End ℂ M, ∀ x ∈ Submodule.span ℂ (Set.range u), ∀ c : ℕ, A x = (c : ℂ) • x →
      π x = if c = h then x else 0 := by
  classical
  obtain ⟨π, hπ'⟩ := LinearMap.exists_extend
    ((Module.Basis.span hu).constr ℂ fun i => if d i = h then u i else 0)
  have hπ : ∀ i, π (u i) = if d i = h then u i else 0 := fun i => by
    have h1 := congrArg (fun F => F (Module.Basis.span hu i)) hπ'
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis] at h1
    rw [← h1, Module.Basis.span_apply]
    rfl
  refine ⟨π, fun x hx c hc => ?_⟩
  obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
  have h1 : ∑ i ∈ a.support, (a i * ((d i : ℂ) - c)) • u i = 0 := by
    rw [Finsupp.sum, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hAu]
    module
  have h2 : ∀ i ∈ a.support, d i = c := fun i hi => by
    have h3 := (mul_eq_zero.mp (linearIndependent_iff'.mp hu a.support _ h1 i hi)).resolve_left
      (Finsupp.mem_support_iff.mp hi)
    exact_mod_cast sub_eq_zero.mp h3
  rw [Finsupp.sum, map_sum]
  split_ifs with hch
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, hπ, h2 i hi, ite_eq_left hch]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, hπ, h2 i hi, ite_eq_right hch, smul_zero]

/-- **Independence by counting**: a graded family that spans the same subspace as a linearly
independent graded family with finitely many members of each degree is linearly independent, if it
has at most as many members of each degree. -/
theorem linearIndependent {I I' : Type*} {u : I → M} {v : I' → M} {A : End ℂ M} {d : I → ℕ}
    {d' : I' → ℕ} (hu : LinearIndependent ℂ u) (hAu : ∀ i, A (u i) = (d i : ℂ) • u i)
    (hAv : ∀ i, A (v i) = (d' i : ℂ) • v i) {e : I' → I} (he : Function.Injective e)
    (hd : ∀ i, d (e i) = d' i) (hfin : ∀ h, {i | d i = h}.Finite)
    (huv : ∀ i, u i ∈ Submodule.span ℂ (Set.range v))
    (hvu : ∀ i, v i ∈ Submodule.span ℂ (Set.range u)) : LinearIndependent ℂ v := by
  classical
  have key : ∀ h : ℕ, LinearIndependent ℂ fun i : {i : I' // d' i = h} => v i := fun h => by
    obtain ⟨π, hπ⟩ := exists_projection hu hAu h
    have : Finite {i : I // d i = h} := (hfin h).to_subtype
    have hinj : Function.Injective fun i : {i : I' // d' i = h} =>
        (⟨e i, (hd i).trans i.2⟩ : {i : I // d i = h}) := fun i j hij =>
      Subtype.ext (he (congrArg Subtype.val hij))
    have : Finite {i : I' // d' i = h} := Finite.of_injective _ hinj
    have := Fintype.ofFinite {i : I // d i = h}
    have := Fintype.ofFinite {i : I' // d' i = h}
    rw [linearIndependent_iff_card_le_finrank_span]
    refine le_trans (Fintype.card_le_of_injective _ hinj) ?_
    have h1 : LinearIndependent ℂ fun i : {i : I // d i = h} => u i :=
      hu.comp _ Subtype.val_injective
    rw [← finrank_span_eq_card h1]
    have := FiniteDimensional.span_of_finite ℂ
      (Set.finite_range fun i : {i : I' // d' i = h} => v i)
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    have h2 : π (u i) = u i := by
      rw [hπ _ (Submodule.subset_span ⟨i, rfl⟩) (d i) (hAu i), ite_eq_left hi]
    change u i ∈ Submodule.span ℂ (Set.range fun i : {i : I' // d' i = h} => v i)
    rw [← h2]
    refine Submodule.span_induction (p := fun x _ => π x ∈
      Submodule.span ℂ (Set.range fun i : {i : I' // d' i = h} => v i)) ?_ ?_ ?_ ?_ (huv i)
    · rintro _ ⟨j, rfl⟩
      rw [hπ _ (hvu j) (d' j) (hAv j)]
      split_ifs with hj
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨π, hπ⟩ := exists_projection hu hAu (d' i)
  have h1 := congrArg π hg
  rw [map_sum, map_zero] at h1
  have h2 : ∑ j ∈ s.subtype fun j => d' j = d' i, g j • v j = 0 := by
    rw [← h1, Finset.sum_subtype_eq_sum_filter (f := fun j => g j • v j), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hπ _ (hvu j) (d' j) (hAv j)]
    split_ifs
    · rfl
    · rw [smul_zero]
  exact linearIndependent_iff'.mp (key (d' i)) _ (fun j => g j) h2 ⟨i, rfl⟩
    (Finset.mem_subtype.mpr hi)

/-- **The dimensions of the pieces of a space with a graded basis**: the number of members of the
degree. -/
theorem finrank_inf_eigenspace {I : Type*} {u : I → M} {A : End ℂ M} {d : I → ℕ}
    (hu : LinearIndependent ℂ u) (hAu : ∀ i, A (u i) = (d i : ℂ) • u i) {K : Submodule ℂ M}
    (hK : ∀ i, u i ∈ K) (hspan : ∀ z ∈ K, z ∈ Submodule.span ℂ (Set.range u)) (h : ℕ)
    (hfin : {i | d i = h}.Finite) :
    Module.Finite ℂ (K ⊓ End.eigenspace A (h : ℂ) : Submodule ℂ M) ∧
      Module.finrank ℂ (K ⊓ End.eigenspace A (h : ℂ) : Submodule ℂ M) =
        Nat.card {i // d i = h} := by
  classical
  have : Finite {i // d i = h} := hfin.to_subtype
  have := Fintype.ofFinite {i // d i = h}
  have e : K ⊓ End.eigenspace A (h : ℂ) =
      Submodule.span ℂ (Set.range fun i : {i // d i = h} => u i) := by
    refine le_antisymm (fun z hz => ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨π, hπ⟩ := exists_projection hu hAu h
      have h1 : π z = z := by
        rw [hπ z (hspan z hz.1) h (End.mem_eigenspace_iff.mp hz.2), ite_eq_left rfl]
      rw [← h1]
      refine Submodule.span_induction (p := fun x _ => π x ∈
        Submodule.span ℂ (Set.range fun i : {i // d i = h} => u i)) ?_ ?_ ?_ ?_ (hspan z hz.1)
      · rintro _ ⟨j, rfl⟩
        rw [hπ _ (Submodule.subset_span ⟨j, rfl⟩) (d j) (hAu j)]
        split_ifs with hj
        · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        · exact Submodule.zero_mem _
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [map_smul]
        exact Submodule.smul_mem _ _ hx
    · rintro _ ⟨⟨i, hi⟩, rfl⟩
      refine ⟨hK i, End.mem_eigenspace_iff.mpr ?_⟩
      change A (u i) = (h : ℂ) • u i
      rw [hAu, hi]
  rw [e]
  refine ⟨FiniteDimensional.span_of_finite ℂ (Set.finite_range _), ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (b := fun i : {i // d i = h} => u i)
    (hu.comp _ Subtype.val_injective)

end VOA.GradedFamilies
