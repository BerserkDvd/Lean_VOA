/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedCount
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.CompleteLattice.Lemmas

/-!
# The cohomology of a sum of two operators, by the top component

Let `A` be an operator with natural eigenvalues, the *depth*, and let `Q₀ + P` be an operator of
square zero, where `Q₀` preserves the depth and `P` raises it by one.  Then the component of highest
depth of a vector killed by `Q₀ + P` is killed by `P`.  If the cohomology of `P` is known, that of
`Q₀ + P` follows by induction on the depth:

* where `P` is exact, so is `Q₀ + P` (`DepthFiltration.exists_preimage`);
* every vector `k` of depth `d` killed by `P` is the leading part of a vector `k − y` killed by
  `Q₀ + P`, with `y` of lower depth (`DepthFiltration.exists_closed_lift`);
* if the vectors `k i` are a basis of the kernel of `P`, such vectors `k i − y i` are a basis of the
  kernel of `Q₀ + P` (`DepthFiltration.mem_span_lifts`, `DepthFiltration.lifts_li`).

## Main declarations

* `DepthFiltration.below`, `DepthFiltration.below_succ`, `DepthFiltration.top_killed`.
* **`DepthFiltration.exists_preimage`**, `DepthFiltration.exists_closed_lift`,
  `DepthFiltration.mem_span_lifts`, `DepthFiltration.lifts_li`.
-/

namespace VOA.DepthFiltration

open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-! ## §1  Sums of vectors of bounded depth -/

/-- The sums of eigenvectors of `A` in the subspace `U` with natural eigenvalues less than `B`. -/
def below (A : End ℂ M) (U : Submodule ℂ M) (B : ℕ) : Submodule ℂ M :=
  ⨆ d < B, U ⊓ End.eigenspace A (d : ℂ)

variable {A Q₀ P : End ℂ M} {U U' : Submodule ℂ M}

theorem below_zero : below A U 0 = ⊥ := by simp [below]

theorem below_succ (B : ℕ) : below A U (B + 1) = below A U B ⊔ (U ⊓ End.eigenspace A (B : ℂ)) :=
  Nat.iSup_lt_succ _ _

theorem mem_below {B d : ℕ} (h : d < B) {x : M} (hx : x ∈ U) (hA : A x = (d : ℂ) • x) :
    x ∈ below A U B :=
  Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem h ⟨hx, End.mem_eigenspace_iff.mpr hA⟩)

theorem below_mono {B B' : ℕ} (h : B ≤ B') : below A U B ≤ below A U B' :=
  iSup₂_le fun d hd => le_iSup₂_of_le d (lt_of_lt_of_le hd h) le_rfl

theorem below_le (B : ℕ) : below A U B ≤ U := iSup₂_le fun _ _ => inf_le_left

theorem below_le_top (B : ℕ) : below A U B ≤ below A ⊤ B :=
  iSup₂_mono fun _ _ => inf_le_inf_right _ le_top

/-- A linear map that takes the vectors of the depths `d < B` to a subspace takes their sums
there. -/
theorem map_below {B : ℕ} {T : End ℂ M} {K : Submodule ℂ M}
    (h : ∀ d < B, ∀ x ∈ U, A x = (d : ℂ) • x → T x ∈ K) {z : M} (hz : z ∈ below A U B) :
    T z ∈ K := by
  have h1 : below A U B ≤ K.comap T := iSup₂_le fun d hd x hx =>
    h d hd x hx.1 (End.mem_eigenspace_iff.mp hx.2)
  exact h1 hz

/-- A sum of eigenvectors of depths less than `B` that has the depth `B` vanishes. -/
theorem eq_zero_of_mem_below {B : ℕ} {x : M} (hx : x ∈ below A ⊤ B) (h : A x = (B : ℂ) • x) :
    x = 0 := by
  have hind := (End.eigenspaces_iSupIndep A).comp (Nat.cast_injective (R := ℂ))
  refine Submodule.disjoint_def.mp (hind B) x (End.mem_eigenspace_iff.mpr h) ?_
  have h1 : below A ⊤ B ≤ ⨆ (d : ℕ) (_ : d ≠ B), (End.eigenspace A ∘ Nat.cast) d :=
    iSup₂_le fun d hd => le_iSup₂_of_le d (ne_of_lt hd) inf_le_right
  exact h1 hx

/-- A vector of a subspace that is stable under `A`, which is a sum of eigenvectors with natural
eigenvalues, is such a sum with the terms in the subspace. -/
theorem exists_mem_below (hU : ∀ x ∈ U, A x ∈ U) {z : M} (hz : z ∈ U)
    (hsup : z ∈ ⨆ d : ℕ, End.eigenspace A (d : ℂ)) : ∃ B, z ∈ below A U B := by
  obtain ⟨t, g, hg, rfl⟩ := GradedCount.exists_sum hsup
  have hA : ∀ d, A (g d) = (d : ℂ) • g d := fun d => End.mem_eigenspace_iff.mp (hg d)
  have h1 := GradedCount.mem_of_sum_mem (c := fun d : ℕ => (d : ℂ)) Nat.cast_injective hU t g
    (fun d _ => hA d) hz
  refine ⟨t.sup id + 1, Submodule.sum_mem _ fun d hd => mem_below ?_ (h1 d hd) (hA d)⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)

section Top

variable (h₀ : ∀ x, A (Q₀ x) = Q₀ (A x)) (h₁ : ∀ x, A (P x) = P (A x) + P x)

include h₀ h₁

/-- **The component of highest depth**: if `Q₀ + P` kills the sum of a vector of depths less than
`B` and of a vector `u` of depth `B`, then `P` kills `u`. -/
theorem top_killed {B : ℕ} {z u : M} (hz : z ∈ below A ⊤ B) (hu : A u = (B : ℂ) • u)
    (h : (Q₀ + P) (z + u) = 0) : P u = 0 := by
  have e1 : ∀ (d : ℕ) (x : M), A x = (d : ℂ) • x → A (P x) = ((d + 1 : ℕ) : ℂ) • P x :=
    fun d x hx => by
      rw [h₁, hx, map_smul]
      push_cast
      rw [add_smul, one_smul]
  have e0 : ∀ (d : ℕ) (x : M), A x = (d : ℂ) • x → A (Q₀ x) = (d : ℂ) • Q₀ x :=
    fun d x hx => by rw [h₀, hx, map_smul]
  refine eq_zero_of_mem_below (A := A) (B := B + 1) ?_ (e1 B u hu)
  have h2 : P u = -(Q₀ z + P z + Q₀ u) := by
    rw [LinearMap.add_apply, map_add, map_add] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    abel
  rw [h2]
  refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
    (mem_below (Nat.lt_succ_self B) Submodule.mem_top (e0 B u hu)))
  · exact map_below (fun d hd x _ hx => mem_below (by omega) Submodule.mem_top (e0 d x hx)) hz
  · exact map_below (fun d hd x _ hx => mem_below (by omega) Submodule.mem_top (e1 d x hx)) hz

/-! ## §2  Exactness -/

/-- **Exactness.**  Let `P` be exact from `U'` to `U`, for vectors of a given depth, and let the
depths in `U'` be not `−1`.  Then `Q₀ + P` is exact from `U'` to `U`; the preimage of a vector of
depths less than `B` has depths less than `B − 1`. -/
theorem exists_preimage (hQ : ∀ y ∈ U', Q₀ y ∈ U)
    (hP : ∀ (d : ℕ), ∀ u ∈ U, A u = (d : ℂ) • u → P u = 0 →
      ∃ y ∈ U', P y = u ∧ A y = ((d : ℂ) - 1) • y)
    (hneg : ∀ y ∈ U', A y = (-1 : ℂ) • y → y = 0) (hsq : ∀ y, (Q₀ + P) ((Q₀ + P) y) = 0) :
    ∀ (B : ℕ) (z : M), z ∈ below A U B → (Q₀ + P) z = 0 →
      ∃ y ∈ below A U' (B - 1), (Q₀ + P) y = z := by
  intro B
  induction B with
  | zero =>
    intro z hz _
    rw [below_zero, Submodule.mem_bot] at hz
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hz]⟩
  | succ B ih =>
    intro z hz hQz
    rw [below_succ] at hz
    obtain ⟨z', hz', u, hu, rfl⟩ := Submodule.mem_sup.mp hz
    have hAu : A u = (B : ℂ) • u := End.mem_eigenspace_iff.mp hu.2
    have hPu := top_killed h₀ h₁ (below_le_top B hz') hAu hQz
    obtain ⟨y₀, hy₀, hPy, hAy⟩ := hP B u hu.1 hAu hPu
    cases B with
    | zero =>
      have h0 : y₀ = 0 := hneg y₀ hy₀ (by rw [hAy, Nat.cast_zero, zero_sub])
      rw [below_zero, Submodule.mem_bot] at hz'
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero, hz', ← hPy, h0, map_zero, zero_add]
    | succ b =>
      have hAy' : A y₀ = (b : ℂ) • y₀ := by
        rw [hAy]
        push_cast
        rw [add_sub_cancel_right]
      have e1 : z' - Q₀ y₀ = z' + u - (Q₀ + P) y₀ := by
        rw [LinearMap.add_apply, hPy]
        abel
      obtain ⟨y₁, hy₁, hQy₁⟩ := ih (z' - Q₀ y₀) (Submodule.sub_mem _ hz'
        (mem_below (Nat.lt_succ_self b) (hQ y₀ hy₀) (by rw [h₀, hAy', map_smul])))
        (by rw [e1, map_sub, hQz, hsq, sub_zero])
      refine ⟨y₀ + y₁, Submodule.add_mem _ (mem_below (Nat.lt_succ_self b) hy₀ hAy')
        (below_mono (by omega) hy₁), ?_⟩
      rw [map_add, hQy₁, e1]
      abel

/-- **Lifts of closed vectors**: a vector `k` of depth `d` killed by `P` is the leading part of a
vector killed by `Q₀ + P`, if `P` is exact where the image `Q₀ k` lies. -/
theorem exists_closed_lift (hQ : ∀ y ∈ U', Q₀ y ∈ U)
    (hP : ∀ (d : ℕ), ∀ u ∈ U, A u = (d : ℂ) • u → P u = 0 →
      ∃ y ∈ U', P y = u ∧ A y = ((d : ℂ) - 1) • y)
    (hneg : ∀ y ∈ U', A y = (-1 : ℂ) • y → y = 0) (hsq : ∀ y, (Q₀ + P) ((Q₀ + P) y) = 0)
    {k : M} {d : ℕ} (hk : k ∈ U') (hAk : A k = (d : ℂ) • k) (hPk : P k = 0) :
    ∃ y ∈ below A U' d, (Q₀ + P) (k - y) = 0 := by
  have e : (Q₀ + P) k = Q₀ k := by rw [LinearMap.add_apply, hPk, add_zero]
  obtain ⟨y, hy, hQy⟩ := exists_preimage h₀ h₁ hQ hP hneg hsq (d + 1) (Q₀ k)
    (mem_below (Nat.lt_succ_self d) (hQ k hk) (by rw [h₀, hAk, map_smul])) (by rw [← e, hsq])
  exact ⟨y, hy, by rw [map_sub, hQy, e, sub_self]⟩

end Top

/-! ## §3  Bases of the kernels -/

section Basis

variable {I : Type*} {k s : I → M} {d : I → ℕ}

/-- The vectors of a given depth in the span of a family of eigenvectors that is linearly
independent are combinations of the members of this depth. -/
theorem mem_span_depth (hk : LinearIndependent ℂ k) (hAk : ∀ i, A (k i) = (d i : ℂ) • k i) {u : M}
    (hu : u ∈ Submodule.span ℂ (Set.range k)) {B : ℕ} (h : A u = (B : ℂ) • u) :
    ∃ a : I →₀ ℂ, (∀ i ∈ a.support, d i = B) ∧ ∑ i ∈ a.support, a i • k i = u := by
  obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hu
  refine ⟨a, fun i hi => ?_, rfl⟩
  have h1 : ∑ i ∈ a.support, (a i * ((d i : ℂ) - B)) • k i = 0 := by
    rw [Finsupp.sum, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hAk]
    module
  have h3 := (mul_eq_zero.mp (linearIndependent_iff'.mp hk a.support _ h1 i hi)).resolve_left
    (Finsupp.mem_support_iff.mp hi)
  exact_mod_cast sub_eq_zero.mp h3

/-- **The kernel of `Q₀ + P` is spanned** by the lifts of a basis of the kernel of `P`. -/
theorem mem_span_lifts (h₀ : ∀ x, A (Q₀ x) = Q₀ (A x)) (h₁ : ∀ x, A (P x) = P (A x) + P x)
    (hk : LinearIndependent ℂ k) (hAk : ∀ i, A (k i) = (d i : ℂ) • k i)
    (hspan : ∀ u ∈ U, P u = 0 → u ∈ Submodule.span ℂ (Set.range k))
    (hs : ∀ i, k i - s i ∈ below A U (d i)) (hQs : ∀ i, (Q₀ + P) (s i) = 0) :
    ∀ (B : ℕ) (z : M), z ∈ below A U B → (Q₀ + P) z = 0 →
      z ∈ Submodule.span ℂ (Set.range s) := by
  intro B
  induction B with
  | zero =>
    intro z hz _
    rw [below_zero, Submodule.mem_bot] at hz
    rw [hz]
    exact Submodule.zero_mem _
  | succ B ih =>
    intro z hz hQz
    rw [below_succ] at hz
    obtain ⟨z', hz', u, hu, rfl⟩ := Submodule.mem_sup.mp hz
    have hAu : A u = (B : ℂ) • u := End.mem_eigenspace_iff.mp hu.2
    have hPu := top_killed h₀ h₁ (below_le_top B hz') hAu hQz
    obtain ⟨a, ha, hsum⟩ := mem_span_depth hk hAk (hspan u hu.1 hPu) hAu
    have hw : ∑ i ∈ a.support, a i • s i ∈ Submodule.span ℂ (Set.range s) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have e : z' + u - ∑ i ∈ a.support, a i • s i = z' + ∑ i ∈ a.support, a i • (k i - s i) := by
      rw [← hsum]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    have h1 := ih (z' + u - ∑ i ∈ a.support, a i • s i) (by
      rw [e]
      refine Submodule.add_mem _ hz' (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
      rw [← ha i hi]
      exact hs i) (by
      rw [map_sub, hQz, zero_sub, neg_eq_zero, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hQs, smul_zero])
    have h2 := Submodule.add_mem _ h1 hw
    rwa [sub_add_cancel] at h2

/-- **The lifts are linearly independent.** -/
theorem lifts_li (hk : LinearIndependent ℂ k) (hAk : ∀ i, A (k i) = (d i : ℂ) • k i)
    (hs : ∀ i, k i - s i ∈ below A U (d i)) : LinearIndependent ℂ s := by
  classical
  have key : ∀ (B : ℕ) (t : Finset I) (a : I → ℂ), (∀ i ∈ t, B ≤ d i → a i = 0) →
      ∑ i ∈ t, a i • s i = 0 → ∀ i ∈ t, a i = 0 := by
    intro B
    induction B with
    | zero => exact fun t a h _ i hi => h i hi (Nat.zero_le _)
    | succ B ih =>
      intro t a h hsum
      refine ih t a (fun i hi hB => ?_) hsum
      rcases Nat.lt_or_ge (d i) (B + 1) with h1 | h1
      · have hd : d i = B := by omega
        have h2 : ∑ i ∈ t.filter fun i => d i = B, a i • k i =
            ∑ i ∈ t.filter fun i => d i = B, a i • (k i - s i) -
              ∑ i ∈ t.filter fun i => ¬ d i = B, a i • s i := by
          have h3 := Finset.sum_filter_add_sum_filter_not t (fun i => d i = B) fun i => a i • s i
          rw [hsum] at h3
          simp only [smul_sub, Finset.sum_sub_distrib]
          rw [eq_neg_of_add_eq_zero_left h3]
          abel
        have h4 : ∑ i ∈ t.filter fun i => d i = B, a i • k i ∈ below A ⊤ B := by
          rw [h2]
          refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
            (Submodule.sum_mem _ fun i hi => ?_)
          · have h5 := hs i
            rw [(Finset.mem_filter.mp hi).2] at h5
            exact below_le_top B h5
          · obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hi
            by_cases h6 : B + 1 ≤ d i
            · rw [h i hi h6, zero_smul]
              exact Submodule.zero_mem _
            · have h7 : s i = k i - (k i - s i) := by abel
              rw [h7]
              refine Submodule.smul_mem _ _ (Submodule.sub_mem _
                (mem_below (by omega) Submodule.mem_top (hAk i))
                (below_mono (by omega) (below_le_top _ (hs i))))
        have h5 := eq_zero_of_mem_below h4 (by
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [map_smul, hAk, (Finset.mem_filter.mp hi).2, smul_comm])
        exact linearIndependent_iff'.mp hk _ a h5 i (Finset.mem_filter.mpr ⟨hi, hd⟩)
      · exact h i hi h1
  rw [linearIndependent_iff']
  intro t a hsum i hi
  refine key (t.sup d + 1) t a (fun i hi h => ?_) hsum i hi
  have := Finset.le_sup (f := d) hi
  omega

end Basis

end VOA.DepthFiltration
