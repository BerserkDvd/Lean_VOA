/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MatrixHighest
import VOA.Representation.MatrixLowest
import Mathlib.Algebra.Lie.Sl2

/-!
# Irreducible representations of matrix units

For operators `E_ij` with the relations of the matrix units of `𝔤𝔩_n` (`TypeAWeyl.Action`):

* on a finite-dimensional irreducible representation the weights are integral after a constant is
  added to the diagonal matrix units (`Action.Irreducible.exists_integral`), and the Casimir
  operator is a scalar (`Action.Irreducible.exists_cas`);
* highest weight vectors of the same weight are related by an intertwiner
  (`Action.IsHighest.exists_intertwiner`), from the statement for lowest weight vectors of
  `Representation.MatrixLowest`.

For the first statement, the diagonal matrix units have a common eigenvector (`Action.exists_diag`);
the differences of its weights are integers by the representation theory of `𝔰𝔩₂`
(`Action.weight_sub_int`); and the span of the vectors with integral weights is stable.

## Main declarations

* `Action.reverse`, `Action.IsHighest`, **`Action.IsHighest.exists_intertwiner`**.
* `Action.Irreducible`, `Action.exists_diag`, `Action.weight_sub_int`.
* **`Action.Irreducible.exists_integral`**, `Action.Irreducible.integral`,
  `Action.Irreducible.exists_cas`.
-/

namespace VOA.TypeAWeyl.Action

open Module (End)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-! ## §1  Highest weight vectors -/

/-- The action with the order of the indices reversed. -/
def reverse (A : Action n M) : Action n M where
  E i j := A.E i.rev j.rev
  comm i j k l v := by
    rw [A.comm]
    simp only [Fin.rev_inj]

theorem reverse_E (A : Action n M) (i j : Fin n) : A.reverse.E i j = A.E i.rev j.rev := rfl

/-- **A highest weight vector** of weight `w`: a weight vector killed by the operators `E_ij`,
`i < j`. -/
structure IsHighest (A : Action n M) (w : Fin n → ℤ) (v : M) : Prop where
  diag : ∀ i, A.E i i v = (w i : ℂ) • v
  upper : ∀ i j, i < j → A.E i j v = 0

variable {A : Action n M} {w : Fin n → ℤ} {v : M} {G : Submodule ℂ M}

theorem IsHighest.reverse (h : A.IsHighest w v) : A.reverse.IsLowest (w ∘ Fin.rev) v where
  diag := fun i => h.diag i.rev
  lower := fun _ _ hij => h.upper _ _ (Fin.rev_lt_rev.mpr hij)

theorem Stable.reverse (h : A.Stable G) : A.reverse.Stable G :=
  fun i j => h i.rev j.rev

/-- **Highest weight vectors of the same weight are related by an intertwiner.** -/
theorem IsHighest.exists_intertwiner {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {B : Action n M'}
    {G' : Submodule ℂ M'} [FiniteDimensional ℂ G] [FiniteDimensional ℂ G'] (hG : A.Stable G)
    (hG' : B.Stable G') {x : M} {y : M'} (hx : A.IsHighest w x) (hy : B.IsHighest w y) (hxG : x ∈ G)
    (hyG : y ∈ G') (hne : x ≠ 0) :
    ∃ (F : Submodule ℂ M) (φ : M →ₗ[ℂ] M'), A.Stable F ∧ F ≤ G ∧ x ∈ F ∧ φ x = y ∧
      ∀ i j, ∀ f ∈ F, φ (A.E i j f) = B.E i j (φ f) := by
  obtain ⟨F, φ, hF, hle, hxF, hφ, h⟩ :=
    hx.reverse.exists_intertwiner hG.reverse hG'.reverse hy.reverse hxG hyG hne
  refine ⟨F, φ, fun i j f hf => ?_, hle, hxF, hφ, fun i j f hf => ?_⟩
  · have := hF i.rev j.rev f hf
    rwa [reverse_E, Fin.rev_rev, Fin.rev_rev] at this
  · have := h i.rev j.rev f hf
    rwa [reverse_E, reverse_E, Fin.rev_rev, Fin.rev_rev] at this

/-! ## §2  Irreducible representations -/

/-- **Irreducibility**: the space is not zero, and has no stable subspaces except zero and
itself. -/
def Irreducible (A : Action n M) : Prop :=
  Nontrivial M ∧ ∀ G : Submodule ℂ M, A.Stable G → G = ⊥ ∨ G = ⊤

variable (A)

/-- **The diagonal matrix units have a common eigenvector** on a finite-dimensional space. -/
theorem exists_diag [FiniteDimensional ℂ M] [Nontrivial M] :
    ∃ (w : Fin n → ℂ) (v : M), v ≠ 0 ∧ ∀ i, A.E i i v = w i • v := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ (w : Fin n → ℂ) (v : M), v ≠ 0 ∧
      ∀ i ∈ s, A.E i i v = w i • v by
    obtain ⟨w, v, hv, h⟩ := h Finset.univ
    exact ⟨w, v, hv, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    exact ⟨0, v, hv, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨w, v, hv, h⟩ := ih
    let P : Submodule ℂ M := ⨅ i ∈ s, End.eigenspace (A.E i i) (w i)
    have hP : ∀ x, x ∈ P ↔ ∀ i ∈ s, A.E i i x = w i • x := fun x => by
      simp only [P, Submodule.mem_iInf, End.mem_eigenspace_iff]
    have hcomm : ∀ (i : Fin n) (x : M), A.E i i (A.E a a x) = A.E a a (A.E i i x) := fun i x => by
      rw [A.comm i i a a x]
      by_cases e : i = a
      · subst e
        rw [ite_eq_left rfl, sub_self, add_zero]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), sub_self, add_zero]
    have hst : ∀ x ∈ P, A.E a a x ∈ P := fun x hx => (hP _).mpr fun i hi => by
      rw [hcomm, (hP x).mp hx i hi, map_smul]
    have : Nontrivial P := ⟨⟨v, (hP v).mpr h⟩, 0, fun e => hv (congrArg Subtype.val e)⟩
    obtain ⟨c, hc⟩ := End.exists_eigenvalue ((A.E a a).restrict hst)
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    refine ⟨Function.update w a c, u.1, fun e => hu.2 (Subtype.ext e), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Function.update_self]
      exact congrArg Subtype.val (End.mem_eigenspace_iff.mp hu.1)
    · have hne : i ≠ a := fun e => ha (by rwa [e] at hi)
      rw [Function.update_of_ne hne]
      exact (hP u.1).mp u.2 i hi

/-- **The differences of the weights are integers** on a finite-dimensional space. -/
theorem weight_sub_int [FiniteDimensional ℂ M] {w : Fin n → ℂ} (hv : v ≠ 0)
    (h : ∀ i, A.E i i v = w i • v) (i j : Fin n) : ∃ m : ℤ, w i - w j = m := by
  by_cases hij : i = j
  · exact ⟨0, by rw [hij, sub_self, Int.cast_zero]⟩
  let H : End ℂ M := A.E i i - A.E j j
  have hH : ∀ x, H x = A.E i i x - A.E j j x := fun _ => rfl
  by_cases hH0 : H = 0
  · refine ⟨0, ?_⟩
    have h1 := hH v
    rw [hH0, LinearMap.zero_apply, h, h, ← sub_smul] at h1
    rw [Int.cast_zero]
    exact (smul_eq_zero.mp h1.symm).resolve_right hv
  have hne : j ≠ i := Ne.symm hij
  have hHe : ∀ x, H (A.E i j x) = A.E i j (H x) + (2 : ℂ) • A.E i j x := fun x => by
    rw [hH, hH, A.comm i i i j x, A.comm j j i j x, map_sub, ite_eq_left rfl, ite_eq_right hne,
      ite_eq_right hne, ite_eq_left rfl]
    module
  have t : IsSl2Triple H (A.E i j) (A.E j i) := by
    refine ⟨hH0, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
    · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hH,
        A.comm i j j i x, ite_eq_left rfl, ite_eq_left rfl]
      abel
    · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hHe,
        LinearMap.smul_apply, two_smul, two_smul]
      abel
    · rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hH, hH,
        A.comm i i j i x, A.comm j j j i x, map_sub, ite_eq_left rfl, ite_eq_right hij,
        ite_eq_right hij, ite_eq_left rfl, LinearMap.neg_apply, LinearMap.smul_apply, two_smul]
      abel
  -- a power of the raising operator kills the vector
  have hpow : ∀ m : ℕ, H (((A.E i j) ^ m) v) = (w i - w j + 2 * m) • ((A.E i j) ^ m) v
    := fun m => by
    induction m with
    | zero =>
      rw [pow_zero, Module.End.one_apply, hH, h, h, Nat.cast_zero, mul_zero, add_zero, sub_smul]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, hHe, ih, map_smul]
      push_cast
      module
  have hex : ∃ m : ℕ, ((A.E i j) ^ m) v = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective fun m : ℕ => w i - w j + 2 * (m : ℂ) := fun m m' e => by
      have e' : (2 : ℂ) * m = 2 * m' := add_left_cancel e
      exact Nat.cast_injective (mul_left_cancel₀ two_ne_zero e')
    refine Set.infinite_range_of_injective hinj ((End.finite_hasEigenvalue H).subset ?_)
    rintro _ ⟨m, rfl⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (hpow m), hno m⟩
  obtain ⟨m, hm, hm'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m : ℕ =>
    ((A.E i j) ^ m) v = 0) hv hex
  have P : t.HasPrimitiveVectorWith (((A.E i j) ^ m) v) (w i - w j + 2 * (m : ℂ)) :=
    ⟨hm, hpow m, by rw [pow_succ', Module.End.mul_apply] at hm'; exact hm'⟩
  obtain ⟨p, hp⟩ := P.exists_nat
  refine ⟨p - 2 * m, ?_⟩
  push_cast
  linear_combination hp

variable {A}

/-- **The weights of an irreducible finite-dimensional representation are integral**, after a
constant is added to the diagonal matrix units. -/
theorem Irreducible.exists_integral [FiniteDimensional ℂ M] (hA : A.Irreducible) :
    ∃ c : ℂ, (A.shift c).Integral := by
  have := hA.1
  obtain ⟨w, v, hv, h⟩ := A.exists_diag
  choose m hm using A.weight_sub_int hv h
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_⟩
    refine (hA.2 _ fun i => i.elim0).resolve_left fun e => hv ?_
    have : v ∈ ⨆ u, (A.shift 0).space ⊤ u :=
      Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_top, fun i => i.elim0⟩
    rwa [e, Submodule.mem_bot] at this
  have : NeZero n := ⟨hn⟩
  refine ⟨-w 0, ?_⟩
  have hst : (A.shift (-w 0)).Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  refine (hA.2 _ fun i j x hx => ?_).resolve_left fun e => hv ?_
  · refine Submodule.iSup_induction (fun u => (A.shift (-w 0)).space ⊤ u)
      (motive := fun x => A.E i j x ∈ ⨆ u, (A.shift (-w 0)).space ⊤ u) hx (fun u y hy => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb
    have h1 := hst.move i j hy
    rw [shift_E] at h1
    have h2 := Submodule.mem_iSup_of_mem (p := fun u => (A.shift (-w 0)).space ⊤ u) _ h1
    have h3 := Submodule.mem_iSup_of_mem (p := fun u => (A.shift (-w 0)).space ⊤ u) _ hy
    exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h3)).mp h2
  · have : v ∈ ⨆ u, (A.shift (-w 0)).space ⊤ u := by
      refine Submodule.mem_iSup_of_mem (fun i => m i 0) ⟨Submodule.mem_top, fun i => ?_⟩
      rw [shift_E, h, ite_eq_left rfl, ← add_smul, ← hm]
      rfl
    rwa [e, Submodule.mem_bot] at this

/-- An irreducible representation with an integral highest weight has integral weights. -/
theorem Irreducible.integral {μ : Fin n → ℤ} {v : M} (hA : A.Irreducible)
    (hv : A.IsHighest μ v) (h0 : v ≠ 0) : A.Integral := by
  have htop : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  have hst : A.Stable (⨆ w, A.space ⊤ w) := fun i j x hx => by
    refine Submodule.iSup_induction _ (motive := fun x => A.E i j x ∈ ⨆ w, A.space ⊤ w) hx
      (fun w y hy => Submodule.mem_iSup_of_mem _ (htop.move i j hy))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz
  rcases hA.2 _ hst with h | h
  · exfalso
    have h1 : v ∈ ⨆ w, A.space ⊤ w := Submodule.mem_iSup_of_mem μ ⟨Submodule.mem_top, hv.diag⟩
    rw [h, Submodule.mem_bot] at h1
    exact h0 h1
  · exact h

/-- **The Casimir operator of an irreducible finite-dimensional representation is a scalar.** -/
theorem Irreducible.exists_cas [FiniteDimensional ℂ M] (hA : A.Irreducible) :
    ∃ c : ℂ, ∀ x, A.cas x = c • x := by
  have := hA.1
  obtain ⟨c, hc⟩ := End.exists_eigenvalue A.cas
  refine ⟨c, fun x => ?_⟩
  have h := (hA.2 (End.eigenspace A.cas c) fun i j y hy => ?_).resolve_left hc
  · have hx : x ∈ End.eigenspace A.cas c := by
      rw [h]
      exact Submodule.mem_top
    exact End.mem_eigenspace_iff.mp hx
  · rw [End.mem_eigenspace_iff] at hy ⊢
    rw [A.cas_comm, hy, map_smul]

end

end VOA.TypeAWeyl.Action
