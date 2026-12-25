/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MatrixIrreducible

/-!
# Highest weight vectors of matrix units

Let operators `E_ij` with the relations of the matrix units act on a space with integral weights
(`TypeAWeyl.Action`), and let `G` be a finite-dimensional stable subspace.

* If `G ≠ 0`, it contains a highest weight vector (`exists_isHighest`); its weight is dominant
  (`IsHighest.dominant`).
* A finite-dimensional irreducible representation has only one highest weight vector, up to
  multiples (`Irreducible.highest_unique`).
* **The Casimir operator detects highest weight vectors** (`isHighest_of_cas`): a vector of `G` of
  dominant weight `w` in the generalized eigenspace of the Casimir operator for the Casimir scalar
  of `w` is a highest weight vector.  Otherwise the raising operators would lead to a highest weight
  vector with the same Casimir scalar and a larger weight, but the Casimir scalar grows
  (`highCas_lt`).

## Main declarations

* `Action.exists_isLowest`, **`Action.exists_isHighest`**, `Action.IsHighest.dominant`.
* `Action.eq_component`, `Action.Irreducible.lowest_unique`,
  **`Action.Irreducible.highest_unique`**.
* `Action.highCas_eq`, `Action.highCas_lt`, **`Action.isHighest_of_cas`**.
* `Action.quotient`, `Action.Integral.quotient` — quotients by stable subspaces.
-/

namespace VOA.TypeAWeyl.Action

open Finset
open Module (End)

noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M} {G : Submodule ℂ M}

/-! ## §1  Existence, dominance, uniqueness -/

/-- **A nonzero finite-dimensional stable subspace contains a lowest weight vector.** -/
theorem exists_isLowest [FiniteDimensional ℂ G] (hi : A.Integral) (h : A.Stable G) (hG : G ≠ ⊥) :
    ∃ (w : Fin n → ℤ) (v : M), v ∈ G ∧ v ≠ 0 ∧ A.IsLowest w v := by
  classical
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG
  obtain ⟨f, hf, hfz⟩ := hi.decompose h hz
  obtain ⟨a₀, _, ha₀⟩ := exists_ne_zero_of_sum_ne_zero (s := f.support) (f := f) fun h0 =>
    hz0 (hfz.symm.trans h0)
  have hfin := h.finite_weights
  obtain ⟨u, hu, hmax⟩ := exists_max_image hfin.toFinset height
    ⟨a₀, hfin.mem_toFinset.mpr ⟨f a₀, hf a₀, ha₀⟩⟩
  obtain ⟨y, hy, hy0⟩ := hfin.mem_toFinset.mp hu
  refine ⟨u, y, hy.1, hy0, hy.2, fun i j hij => ?_⟩
  by_contra h0
  have h1 := hmax (u + root i j) (hfin.mem_toFinset.mpr ⟨_, h.move i j hy, h0⟩)
  rw [height_add, height_root] at h1
  have : (j.val : ℤ) < i.val := by exact_mod_cast hij
  omega

theorem reverse_space (w : Fin n → ℤ) : A.reverse.space G (w ∘ Fin.rev) = A.space G w := by
  ext v
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => h i.rev⟩
  have := h i.rev
  rwa [reverse_E, Fin.rev_rev, Function.comp_apply, Fin.rev_rev] at this

theorem Integral.reverse (hi : A.Integral) : A.reverse.Integral := by
  refine eq_top_iff.mpr (hi.ge.trans (iSup_le fun w => ?_))
  rw [← reverse_space]
  exact le_iSup (fun w => A.reverse.space ⊤ w) (w ∘ Fin.rev)

theorem isHighest_of_reverse {w : Fin n → ℤ} {v : M} (h : A.reverse.IsLowest w v) :
    A.IsHighest (w ∘ Fin.rev) v where
  diag i := by
    have := h.diag i.rev
    rwa [reverse_E, Fin.rev_rev] at this
  upper i j hij := by
    have := h.lower i.rev j.rev (Fin.rev_lt_rev.mpr hij)
    rwa [reverse_E, Fin.rev_rev, Fin.rev_rev] at this

/-- **A nonzero finite-dimensional stable subspace contains a highest weight vector.** -/
theorem exists_isHighest [FiniteDimensional ℂ G] (hi : A.Integral) (h : A.Stable G) (hG : G ≠ ⊥) :
    ∃ (w : Fin n → ℤ) (v : M), v ∈ G ∧ v ≠ 0 ∧ A.IsHighest w v := by
  obtain ⟨w, v, hv, hv0, hw⟩ := exists_isLowest hi.reverse h.reverse hG
  exact ⟨_, v, hv, hv0, isHighest_of_reverse hw⟩

/-- **The weight of a highest weight vector is dominant**, in a finite-dimensional stable
subspace. -/
theorem IsHighest.dominant [FiniteDimensional ℂ G] {w : Fin n → ℤ} {v : M} (hv : A.IsHighest w v)
    (h : A.Stable G) (hG : v ∈ G) (hv0 : v ≠ 0) {i j : Fin n} (hij : i < j) : w j ≤ w i := by
  have := hv.reverse.antidominant h.reverse hG hv0 (Fin.rev_lt_rev.mpr hij)
  rwa [Function.comp_apply, Function.comp_apply, Fin.rev_rev, Fin.rev_rev] at this

/-- The components of a vector of a given weight in a sum of vectors of different weights. -/
theorem eq_component {w : Fin n → ℤ} {y : M} (hy : y ∈ A.space ⊤ w) (f : (Fin n → ℤ) →₀ M)
    (hf : ∀ a, f a ∈ A.space ⊤ a) (h : ∑ a ∈ f.support, f a = y) : f w = y := by
  classical
  have hst : A.Stable (⊥ : Submodule ℂ M) := fun i j v hv => by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  let g : (Fin n → ℤ) → M := fun a => if a = w then f w - y else f a
  have hg : ∀ a, g a ∈ A.space ⊤ a := fun a => by
    by_cases ha : a = w
    · subst ha
      change (if a = a then _ else _) ∈ _
      rw [ite_eq_left rfl]
      exact Submodule.sub_mem _ (hf a) hy
    · change (if a = w then _ else _) ∈ _
      rw [ite_eq_right ha]
      exact hf a
  have h1 : g w + ∑ a ∈ f.support.erase w, g a = 0 := by
    have h2 : ∑ a ∈ f.support.erase w, g a = ∑ a ∈ f.support.erase w, f a :=
      sum_congr rfl fun a ha => ite_eq_right (ne_of_mem_erase ha)
    have h3 : f w + ∑ a ∈ f.support.erase w, f a = y := by
      by_cases hw : w ∈ f.support
      · rw [add_sum_erase _ _ hw, h]
      · rw [Finsupp.notMem_support_iff.mp hw, erase_eq_of_notMem hw, zero_add, h]
    have h4 : g w = f w - y := ite_eq_left rfl
    rw [h2, h4, sub_add_eq_add_sub, h3, sub_self]
  have h5 := component_mem hst w (f.support.erase w) (notMem_erase _ _) g hg
    (by rw [h1]; exact Submodule.zero_mem _)
  have h6 : g w = f w - y := ite_eq_left rfl
  rw [Submodule.mem_bot, h6, sub_eq_zero] at h5
  exact h5

/-- **Lowest weight vectors are unique**: two nonzero lowest weight vectors of an irreducible
finite-dimensional representation have the same weight and are proportional. -/
theorem Irreducible.lowest_unique (hA : A.Irreducible) {w w' : Fin n → ℤ} {x y : M}
    (hx : A.IsLowest w x) (hy : A.IsLowest w' y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    w' = w ∧ ∃ c : ℂ, y = c • x := by
  classical
  have key : ∀ {w w' : Fin n → ℤ} {x y : M}, A.IsLowest w x → A.IsLowest w' y → x ≠ 0 →
      y ∈ A.raised w x w' := fun {w w' x y} hx hy hx0 => by
    have h1 : ⨆ u, A.raised w x u = ⊤ := (hA.2 _ (stable_iSup_raised hx)).resolve_left
      fun h => hx0 (by
      have : x ∈ ⨆ u, A.raised w x u :=
        Submodule.mem_iSup_of_mem w (Submodule.subset_span Raised.base)
      rwa [h, Submodule.mem_bot] at this)
    have h2 : y ∈ ⨆ u, A.raised w x u := h1 ▸ Submodule.mem_top
    obtain ⟨f, hf, hfy⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h2
    have h3 := eq_component ⟨Submodule.mem_top, hy.diag⟩ f
      (fun a => raised_le_space hx a (hf a)) hfy
    exact h3 ▸ hf w'
  have hht : ∀ {w w' : Fin n → ℤ} {x y : M}, y ∈ A.raised w x w' → y ≠ 0 →
      height w' ≤ height w := fun {w w' x y} hy hy0 => by
    by_contra hlt
    refine hy0 ?_
    have h1 : {x' | A.Raised w x w' x'} = ∅ := by
      ext x'
      simpa using fun hx' : A.Raised w x w' x' => hlt hx'.cone.2.1
    rw [raised, h1, Submodule.span_empty] at hy
    exact (Submodule.mem_bot ℂ).mp hy
  have h1 := key hx hy hx0
  have h2 := hht h1 hy0
  have h3 := hht (key hy hx hy0) hx0
  have h4 : ∀ x', A.Raised w x w' x' → w' = w ∧ x' = x := fun x' hx' =>
    hx'.cone.1.resolve_right (by omega)
  have h5 : A.raised w x w' ≤ Submodule.span ℂ {x} := Submodule.span_mono fun x' hx'
    => (h4 x' hx').2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h5 h1)
  refine ⟨?_, c, hc.symm⟩
  by_contra hne
  have h6 : {x' | A.Raised w x w' x'} = ∅ := by
    ext x'
    simpa using fun hx' : A.Raised w x w' x' => hne (h4 x' hx').1
  rw [raised, h6, Submodule.span_empty] at h1
  exact hy0 ((Submodule.mem_bot ℂ).mp h1)

/-- **Highest weight vectors are unique**, in the same sense. -/
theorem Irreducible.highest_unique (hA : A.Irreducible) {w w' : Fin n → ℤ} {x y : M}
    (hx : A.IsHighest w x) (hy : A.IsHighest w' y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    w' = w ∧ ∃ c : ℂ, y = c • x := by
  have hA' : A.reverse.Irreducible := ⟨hA.1, fun G hG => hA.2 G fun i j v hv => by
    have := hG i.rev j.rev v hv
    rwa [reverse_E, Fin.rev_rev, Fin.rev_rev] at this⟩
  obtain ⟨h1, h2⟩ := hA'.lowest_unique hx.reverse hy.reverse hx0 hy0
  refine ⟨funext fun i => ?_, h2⟩
  have := congrFun h1 i.rev
  rwa [Function.comp_apply, Function.comp_apply, Fin.rev_rev] at this

/-! ## §2  The Casimir operator detects highest weight vectors -/

theorem highCas_eq (w : Fin n → ℤ) :
    highCas w = normSq w - 2 * height w + ((n : ℤ) - 1) * ∑ i, w i := by
  have h1 := sum_pairs_eq w
  have h2 : ∑ i, ∑ j ∈ Ioi i, (w i - w j) = -∑ i, ∑ j ∈ Iio i, (w i - w j) := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun j => Iio j) (by simp), ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [highCas, h2, h1]
  ring

/-- **The Casimir scalar grows** at the weights obtained from a dominant weight by adding positive
roots. -/
theorem highCas_lt {u w : Fin n → ℤ} (hw : ∀ i j : Fin n, i < j → w j ≤ w i)
    (hsum : ∑ i, u i = ∑ i, w i)
    (hle : ∀ a : Fin n → ℤ, (∀ i j, i < j → a i ≤ a j) → ∑ i, u i * a i ≤ ∑ i, w i * a i)
    (hht : height u < height w) : highCas w < highCas u := by
  have h1 := hle (fun i => -w i) fun i j hij => neg_le_neg (hw i j hij)
  have h2 : 0 ≤ ∑ i, (u i - w i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h3 : ∑ i, (u i - w i) ^ 2 = normSq u - 2 * ∑ i, u i * w i + normSq w := by
    rw [normSq, normSq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, u i * -w i = -∑ i, u i * w i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h5 : ∑ i, w i * -w i = -normSq w := by
    rw [normSq, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h4, h5] at h1
  rw [highCas_eq, highCas_eq, hsum]
  linarith

theorem Raised.mem_space (h : A.Stable G) {w u : Fin n → ℤ} {v x : M} (hv : v ∈ A.space G w)
    (hx : A.Raised w v u x) : x ∈ A.space G u := by
  induction hx with
  | base => exact hv
  | step i j _ _ ih => exact h.move i j ih

/-- A polynomial in the Casimir operator that kills a vector kills the raised vectors. -/
theorem Raised.cas_pow {w u : Fin n → ℤ} {v x : M} {c : ℂ} {N : ℕ}
    (hv : ((A.cas - c • 1) ^ N) v = 0) (hx : A.Raised w v u x) : ((A.cas - c • 1) ^ N) x = 0 := by
  induction hx with
  | base => exact hv
  | @step u x i j _ _ ih =>
    have h1 : ∀ (m : ℕ) (y : M), ((A.cas - c • 1) ^ m) (A.E i j y) =
        A.E i j (((A.cas - c • 1) ^ m) y) := fun m => by
      induction m with
      | zero => exact fun y => rfl
      | succ m ih =>
        intro y
        rw [pow_succ', End.mul_apply, End.mul_apply, ih, LinearMap.sub_apply, LinearMap.sub_apply,
          cas_comm, map_sub, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, End.one_apply,
          End.one_apply]
    rw [h1, ih, map_zero]

/-- **A weight vector of dominant weight in the generalized eigenspace of the Casimir operator for
the scalar of this weight is a highest weight vector.** -/
theorem isHighest_of_cas [FiniteDimensional ℂ G] (h : A.Stable G) {w : Fin n → ℤ} {v : M}
    (hv : v ∈ A.space G w) (hw : ∀ i j : Fin n, i < j → w j ≤ w i) {N : ℕ}
    (hN : ((A.cas - (highCas w : ℂ) • 1) ^ N) v = 0) : A.IsHighest w v := by
  classical
  refine ⟨hv.2, fun i j hij => ?_⟩
  by_contra h0
  have hfin : Set.Finite {a | ∃ x, A.Raised w v a x ∧ x ≠ 0 ∧ height a < height w} :=
    h.finite_weights.subset fun a ⟨x, hx, hx0, _⟩ => ⟨x, hx.mem_space h hv, hx0⟩
  have hlt : height (w + root i j) < height w := by
    rw [height_add, height_root]
    have : (i.val : ℤ) < j.val := by exact_mod_cast hij
    omega
  obtain ⟨a, ha, hmin⟩ := exists_min_image hfin.toFinset height
    ⟨w + root i j, hfin.mem_toFinset.mpr ⟨_, Raised.step i j hij Raised.base, h0, hlt⟩⟩
  obtain ⟨x, hx, hx0, hxw⟩ := hfin.mem_toFinset.mp ha
  have hxs := hx.mem_space h hv
  have hhigh : A.IsHighest a x := ⟨hxs.2, fun k l hkl => by
    by_contra h1
    have h2 : height (a + root k l) < height a := by
      rw [height_add, height_root]
      have : (k.val : ℤ) < l.val := by exact_mod_cast hkl
      omega
    exact absurd (hmin _ (hfin.mem_toFinset.mpr
      ⟨_, Raised.step k l hkl hx, h1, h2.trans hxw⟩)) (not_le.mpr h2)⟩
  have hcas := cas_of_highest hhigh.diag hhigh.upper
  have h3 : ∀ m : ℕ, ((A.cas - (highCas w : ℂ) • 1) ^ m) x =
      (((highCas a : ℂ) - highCas w) ^ m) • x := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul, End.one_apply]
    | succ m ih =>
      rw [pow_succ', End.mul_apply, ih, map_smul, LinearMap.sub_apply, hcas, LinearMap.smul_apply,
        End.one_apply, ← sub_smul, smul_smul, pow_succ]
  have h4 := hx.cas_pow hN
  rw [h3] at h4
  have h5 : (highCas a : ℂ) - highCas w = 0 := by
    by_contra hne
    exact pow_ne_zero N hne ((smul_eq_zero.mp h4).resolve_right hx0)
  have h6 : highCas a = highCas w := by exact_mod_cast sub_eq_zero.mp h5
  exact (highCas_lt hw hx.cone.2.2.1 hx.cone.2.2.2 hxw).ne' h6

/-! ## §3  Quotients -/

/-- The action on the quotient by a stable subspace. -/
def quotient {P : Submodule ℂ M} (hP : A.Stable P) : Action n (M ⧸ P) where
  E i j := P.mapQ P (A.E i j) fun v hv => hP i j v hv
  comm i j k l v := by
    obtain ⟨v, rfl⟩ := P.mkQ_surjective v
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [A.comm]
    split_ifs <;> simp

theorem quotient_E {P : Submodule ℂ M} (hP : A.Stable P) (i j : Fin n) (v : M) :
    (quotient hP).E i j (P.mkQ v) = P.mkQ (A.E i j v) := rfl

theorem Stable.map_mkQ (h : A.Stable G) {P : Submodule ℂ M} (hP : A.Stable P) :
    (quotient hP).Stable (G.map P.mkQ) := by
  rintro i j _ ⟨v, hv, rfl⟩
  exact ⟨_, h i j v hv, rfl⟩

theorem Integral.quotient (hi : A.Integral) {P : Submodule ℂ M} (hP : A.Stable P) :
    (quotient hP).Integral := by
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨v, rfl⟩ := P.mkQ_surjective v
  have hv : v ∈ ⨆ w, A.space ⊤ w := hi.ge Submodule.mem_top
  refine Submodule.iSup_induction (fun w => A.space ⊤ w)
    (motive := fun v => P.mkQ v ∈ ⨆ w, (Action.quotient hP).space ⊤ w) hv (fun w y hy => ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb
  refine Submodule.mem_iSup_of_mem w ⟨Submodule.mem_top, fun i => ?_⟩
  rw [quotient_E, hy.2 i, map_smul]

end

end VOA.TypeAWeyl.Action
