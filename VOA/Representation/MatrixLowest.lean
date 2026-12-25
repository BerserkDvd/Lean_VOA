/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Representation.MatrixSpectrum

/-!
# Lowest weight vectors of matrix operators

Let the matrix units `E_ij` act on a space with integral weights, all vectors lying in
finite-dimensional stable subspaces (`TypeAWeyl.Action`).  Two facts of the finite-dimensional
representation theory of `𝔤𝔩_n` are proved here, with the Casimir operator and without a
decomposition into irreducible representations.

* **Invariants lift** (`Action.exists_fixed_sub_mem`): if the matrix units take `τ` into a stable
  subspace `K`, then `τ` is congruent modulo `K` to an invariant vector.
* **Lowest weight vectors of the same weight are related by an intertwiner**
  (`Action.IsLowest.exists_intertwiner`): if `x ≠ 0` and `y` are lowest weight vectors of the same
  weight, there are a stable subspace `F` that contains `x` and a linear map `φ` with `φ x = y` that
  commutes with the matrix units on `F`.

For the second one let `P` be the span of the vectors obtained from `(x, y)` with the raising
operators `E_ij`, `i < j`.  It is stable, and the Casimir operator is a scalar on it.  If `P`
contained a vector `(0, y') ≠ 0`, it would contain a lowest weight vector of this form; its weight
would be `w + δ` for a sum `δ` of positive roots, and the Casimir scalar of such a weight is smaller
than that of `w` unless `δ = 0`, but the only vectors of weight `w` in `P` are the multiples of
`(x, y)`.

## Main declarations

* `Action.exists_fixed_sub_mem`.
* `Action.IsLowest`, `IsLowest.antidominant`, `IsLowest.cas`.
* **`Action.IsLowest.exists_intertwiner`.**
-/

namespace VOA.TypeAWeyl.Action

open Finset

noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

/-! ## §1  Invariants lift through stable subspaces -/

variable {A : Action n M} {G : Submodule ℂ M}

/-- **Invariants lift**: a vector `τ` of a finite-dimensional stable subspace whose images under
the matrix units lie in a stable subspace `K` is the sum of an invariant vector and a vector of
`K`. -/
theorem exists_fixed_sub_mem [FiniteDimensional ℂ G] (hi : A.Integral) (h : A.Stable G)
    {K : Submodule ℂ M} (hK : A.Stable K) {τ : M} (hτ : τ ∈ G) (hE : ∀ i j, A.E i j τ ∈ K) :
    ∃ s ∈ A.fixed G, τ - s ∈ K := by
  have hcG : ∀ x ∈ G, A.cas x ∈ G := fun x hx => by
    rw [cas_apply]
    exact G.sum_mem fun i _ => G.sum_mem fun j _ => h i j _ (h j i _ hx)
  have hcK : ∀ x ∈ K, A.cas x ∈ K := fun x hx => by
    rw [cas_apply]
    exact K.sum_mem fun i _ => K.sum_mem fun j _ => hK i j _ (hK j i _ hx)
  -- the Casimir operator on `G`, its kernel and its range
  let c : Module.End ℂ G := A.cas.restrict hcG
  have hdisj : Disjoint (LinearMap.ker c) (LinearMap.range c) := by
    rw [Submodule.disjoint_def]
    rintro _ hx ⟨y, rfl⟩
    have h1 : A.cas (A.cas (y : M)) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have h2 := hi.fixed_of_square h y.2 h1
    exact Subtype.ext (fixed_cas h2)
  have hcompl : IsCompl (LinearMap.ker c) (LinearMap.range c) := by
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker c) (LinearMap.range c)
    rw [hdisj.eq_bot, finrank_bot, add_zero, add_comm,
      LinearMap.finrank_range_add_finrank_ker] at h1
    exact h1
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ Submodule.mem_top : (⟨τ, hτ⟩ : G) ∈ LinearMap.ker c ⊔ LinearMap.range c)
  have hs0 : A.cas (s : M) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hs)
  refine ⟨s, hi.fixed_of_square h s.2 (by rw [hs0, map_zero]), ?_⟩
  -- the Casimir operator is bijective on the part of its range that lies in `K`
  let R : Submodule ℂ G := LinearMap.range c ⊓ K.comap G.subtype
  have hR : ∀ x ∈ R, c x ∈ R := fun x hx => ⟨⟨x, rfl⟩, hcK _ hx.2⟩
  have hinj : Function.Injective (c.restrict hR) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext ((Submodule.disjoint_def.mp hdisj) x.1
      (LinearMap.mem_ker.mpr (congrArg Subtype.val hx)) x.2.1)
  have hct : c t ∈ R := by
    refine ⟨⟨t, rfl⟩, ?_⟩
    have h1 : A.cas (t : M) = A.cas τ := by
      have h2 : (s : M) + t = τ := congrArg Subtype.val hst
      rw [← h2, map_add, hs0, zero_add]
    change A.cas (t : M) ∈ K
    rw [h1, cas_apply]
    exact K.sum_mem fun i _ => K.sum_mem fun j _ => hK i j _ (hE j i)
  obtain ⟨t', ht'⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨c t, hct⟩
  have h3 : t = t'.1 := by
    have h4 : c (t - t'.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (congrArg Subtype.val ht').symm
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hdisj) _ (LinearMap.mem_ker.mpr h4)
      (Submodule.sub_mem _ ht t'.2.1))
  have h5 : τ - s = t := by
    have h6 : (s : M) + t = τ := congrArg Subtype.val hst
    rw [← h6, add_sub_cancel_left]
  rw [h5, h3]
  exact t'.2.2

/-! ## §2  Lowest weight vectors -/

/-- **A lowest weight vector** of weight `w`: a weight vector killed by the lowering operators
`E_ij`, `i > j`. -/
structure IsLowest (A : Action n M) (w : Fin n → ℤ) (v : M) : Prop where
  diag : ∀ i, A.E i i v = (w i : ℂ) • v
  lower : ∀ i j, j < i → A.E i j v = 0

variable {w : Fin n → ℤ} {v : M}

/-- The powers of a raising operator on a lowest weight vector have the shifted weights. -/
theorem IsLowest.pow_mem (h : A.Stable G) (hv : A.IsLowest w v) (hG : v ∈ G) (i j : I) (m : ℕ) :
    ((A.E i j) ^ m) v ∈ A.space G (w + (m : ℤ) • root i j) := by
  induction m with
  | zero => simpa using ⟨hG, hv.diag⟩
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h1 := h.move i j ih
    rwa [add_assoc, show (m : ℤ) • root i j + root i j = ((m + 1 : ℕ) : ℤ) • root i j by
      push_cast
      rw [add_smul, one_smul]] at h1

/-- `E_ji E_ij^{m+1} v = −(m + 1)(w_i − w_j + m) E_ij^m v`, for a lowest weight vector `v` and
`i < j`. -/
theorem IsLowest.lower_pow (h : A.Stable G) (hv : A.IsLowest w v) (hG : v ∈ G) {i j : I}
    (hij : i < j) (m : ℕ) :
    A.E j i (((A.E i j) ^ (m + 1)) v) =
      (-(((m : ℂ) + 1) * ((w i : ℂ) - w j + m))) • ((A.E i j) ^ m) v := by
  have hne : i ≠ j := hij.ne
  have hroot : ∀ m : ℕ, ((w + (m : ℤ) • root i j) i : ℂ) - ((w + (m : ℤ) • root i j) j : ℂ) =
      (w i : ℂ) - w j + 2 * m := by
    intro m
    have h1 : (w + (m : ℤ) • root i j) i - (w + (m : ℤ) • root i j) j = w i - w j + 2 * m := by
      simp only [Pi.add_apply, Pi.smul_apply, root, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm, smul_eq_mul]
      ring
    rw [← Int.cast_sub, h1]
    push_cast
    ring
  induction m with
  | zero =>
    rw [zero_add, pow_one, A.comm, hv.lower j i hij, map_zero, zero_add, ite_eq_left rfl,
      ite_eq_left rfl, hv.diag, hv.diag, pow_zero, Module.End.one_apply, ← sub_smul]
    congr 1
    push_cast
    ring
  | succ m ih =>
    have h1 := hv.pow_mem h hG i j (m + 1)
    rw [pow_succ', Module.End.mul_apply, A.comm, ih, ite_eq_left rfl, ite_eq_left rfl, h1.2, h1.2,
      ← sub_smul, map_smul, ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    have h2 := hroot (m + 1)
    push_cast at h2 ⊢
    linear_combination -h2

/-- **The weight of a nonzero lowest weight vector is antidominant**, in a finite-dimensional
stable subspace. -/
theorem IsLowest.antidominant [FiniteDimensional ℂ G] (h : A.Stable G) (hv : A.IsLowest w v)
    (hG : v ∈ G) (hne : v ≠ 0) {i j : I} (hij : i < j) : w i ≤ w j := by
  by_contra hlt
  have hlt' : w j < w i := not_le.mp hlt
  -- all powers of the raising operator would be nonzero
  have hpow : ∀ m : ℕ, ((A.E i j) ^ m) v ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using hne
    | succ m ih =>
      intro h0
      have h1 := hv.lower_pow h hG hij m
      rw [h0, map_zero] at h1
      rcases smul_eq_zero.mp h1.symm with h2 | h2
      · have h3 : ((m : ℂ) + 1) * ((w i : ℂ) - w j + m) = 0 := by simpa using h2
        have h4 : (((m : ℤ) + 1) * (w i - w j + m) : ℤ) = 0 := by exact_mod_cast h3
        rcases mul_eq_zero.mp h4 with h5 | h5 <;> omega
      · exact ih h2
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => w + (m : ℤ) • root i j) ?_
    (fun m => ⟨_, hv.pow_mem h hG i j m, hpow m⟩) :
      Set.Infinite {w | ∃ v ∈ A.space G w, v ≠ 0}) h.finite_weights
  intro a b hab
  have h1 := congrFun hab i
  simp only [Pi.add_apply, Pi.smul_apply, root, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hij.ne, add_right_inj] at h1
  simpa using h1

/-- The Casimir scalar of a lowest weight. -/
def lowCas (w : Fin n → ℤ) : ℤ := normSq w + ∑ i, ∑ j ∈ Iio i, (w i - w j)

/-- **The Casimir operator on a lowest weight vector.** -/
theorem IsLowest.cas (hv : A.IsLowest w v) : A.cas v = (lowCas w : ℂ) • v := by
  have h1 : ∀ i j : I, A.E i j (A.E j i v) =
      (if j < i then ((w i : ℂ) - w j) • v else 0) + if i = j then ((w i : ℂ) ^ 2) • v else 0 := by
    intro i j
    rcases lt_trichotomy j i with hij | hij | hij
    · rw [ite_eq_left hij, ite_eq_right hij.ne', add_zero, A.comm, hv.lower i j hij, map_zero,
        zero_add, ite_eq_left rfl, ite_eq_left rfl, hv.diag, hv.diag, sub_smul]
    · subst hij
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add, hv.diag, map_smul, hv.diag,
        smul_smul, sq]
    · rw [ite_eq_right (not_lt.mpr hij.le), ite_eq_right hij.ne, add_zero, hv.lower j i hij,
        map_zero]
  rw [cas_apply]
  simp only [h1, sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [lowCas, normSq]
  push_cast
  rw [add_smul, add_comm, Finset.sum_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun j _ => rfl

/-! ## §3  Raising a lowest weight vector -/

/-- The vectors obtained from the vector `v` of weight `w` with the raising operators `E_ij`,
`i < j`, with their weights. -/
inductive Raised (A : Action n M) (w : Fin n → ℤ) (v : M) : (Fin n → ℤ) → M → Prop
  | base : Raised A w v w v
  | step {u : Fin n → ℤ} {x : M} (i j : Fin n) (hij : i < j) :
      Raised A w v u x → Raised A w v (u + root i j) (A.E i j x)

/-- The span of the raised vectors of a given weight. -/
def raised (A : Action n M) (w : Fin n → ℤ) (v : M) (u : Fin n → ℤ) : Submodule ℂ M :=
  Submodule.span ℂ {x | A.Raised w v u x}

/-- The height of a weight; it drops under the raising operators. -/
def height (w : Fin n → ℤ) : ℤ := ∑ i, (i.val : ℤ) * w i

theorem height_add (u w : Fin n → ℤ) : height (u + w) = height u + height w := by
  simp only [height, Pi.add_apply, mul_add, sum_add_distrib]

theorem height_root (i j : I) : height (root i j) = i.val - j.val := by
  simp [height, root, mul_sub, sum_sub_distrib, Pi.single_apply]

theorem raised_le_space (hv : A.IsLowest w v) (u : Fin n → ℤ) :
    A.raised w v u ≤ A.space ⊤ u := by
  refine Submodule.span_le.mpr fun x hx => ?_
  induction hx with
  | base => exact ⟨Submodule.mem_top, hv.diag⟩
  | step i j _ _ ih =>
    exact Stable.move (A := A) (G := ⊤) (fun _ _ _ _ => Submodule.mem_top) i j ih

/-- A raising operator maps the raised vectors to raised vectors. -/
theorem raise_mem {i j : I} (hij : i < j) {u : Fin n → ℤ} {x : M} (hx : x ∈ A.raised w v u) :
    A.E i j x ∈ A.raised w v (u + root i j) := by
  have h1 : A.raised w v u ≤ (A.raised w v (u + root i j)).comap (A.E i j) :=
    Submodule.span_le.mpr fun x hx => Submodule.subset_span (Raised.step i j hij hx)
  exact h1 hx

/-- **The raised vectors of a lowest weight vector are stable** under all matrix units, compatibly
with the weights. -/
theorem E_mem_raised (hv : A.IsLowest w v) (i j : I) {u : Fin n → ℤ} {x : M}
    (hx : x ∈ A.raised w v u) : A.E i j x ∈ A.raised w v (u + root i j) := by
  have key : ∀ {u : Fin n → ℤ} {x : M}, A.Raised w v u x → ∀ i j : I,
      A.E i j x ∈ A.raised w v (u + root i j) := by
    intro u x hx
    induction hx with
    | base =>
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · exact raise_mem h (Submodule.subset_span Raised.base)
      · subst h
        rw [hv.diag, show w + root i i = w by simp [root]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span Raised.base)
      · rw [hv.lower i j h]
        exact Submodule.zero_mem _
    | @step u x k l hkl _ ih =>
      intro i j
      rw [A.comm]
      refine Submodule.add_mem _ ?_ (Submodule.sub_mem _ ?_ ?_)
      · rw [add_right_comm]
        exact raise_mem hkl (ih i j)
      · split_ifs with h
        · subst h
          have h1 := ih i l
          rwa [show u + root i l = u + root j l + root i j by
            rw [root, root, root]; abel] at h1
        · exact Submodule.zero_mem _
      · split_ifs with h
        · subst h
          have h1 := ih k j
          rwa [show u + root k j = u + root k l + root l j by
            rw [root, root, root]; abel] at h1
        · exact Submodule.zero_mem _
  have h1 : A.raised w v u ≤ (A.raised w v (u + root i j)).comap (A.E i j) :=
    Submodule.span_le.mpr fun x hx => key hx i j
  exact h1 hx

/-- The Casimir operator is a scalar on the raised vectors. -/
theorem cas_raised (hv : A.IsLowest w v) {u : Fin n → ℤ} {x : M} (hx : x ∈ A.raised w v u) :
    A.cas x = (lowCas w : ℂ) • x := by
  have h1 : A.raised w v u ≤ LinearMap.ker (A.cas - (lowCas w : ℂ) • LinearMap.id) := by
    clear hx
    refine Submodule.span_le.mpr fun x hx => ?_
    change (A.cas - (lowCas w : ℂ) • LinearMap.id : Module.End ℂ M) x = 0
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    induction hx with
    | base => exact hv.cas
    | step i j _ _ ih => rw [cas_comm, ih, map_smul]
  have h2 := h1 hx
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2

/-- The weights of the raised vectors: only `v` itself has the weight `w`, the others have a smaller
height, and the difference pairs nonpositively with antidominant weights. -/
theorem Raised.cone {u : Fin n → ℤ} {x : M} (hx : A.Raised w v u x) :
    ((u = w ∧ x = v) ∨ height u < height w) ∧ height u ≤ height w ∧ ∑ i, u i = ∑ i, w i ∧
      ∀ a : Fin n → ℤ, (∀ i j, i < j → a i ≤ a j) → ∑ i, u i * a i ≤ ∑ i, w i * a i := by
  induction hx with
  | base => exact ⟨Or.inl ⟨rfl, rfl⟩, le_rfl, rfl, fun _ _ => le_rfl⟩
  | @step u x i j hij _ ih =>
    obtain ⟨_, h2, h3, h4⟩ := ih
    have h5 : height (u + root i j) < height w := by
      rw [height_add, height_root]
      have : (i.val : ℤ) < j.val := by exact_mod_cast hij
      omega
    refine ⟨Or.inr h5, h5.le, ?_, fun a ha => ?_⟩
    · rw [← h3]
      simp [root, sum_add_distrib, sum_sub_distrib]
    · have h6 : ∑ k, (u + root i j) k * a k = ∑ k, u k * a k + (a i - a j) := by
        simp [root, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Pi.single_apply]
      rw [h6]
      have := h4 a ha
      have := ha i j hij
      omega

theorem sum_pairs_eq (d : Fin n → ℤ) :
    ∑ i, ∑ j ∈ Iio i, (d i - d j) = 2 * height d - ((n : ℤ) - 1) * ∑ i, d i := by
  have h1 : ∑ i, ∑ j ∈ Iio i, d i = height d := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_const, Fin.card_Iio, nsmul_eq_mul]
  have h2 : ∑ i, ∑ j ∈ Iio i, d j = ∑ j, ((n : ℤ) - 1 - j.val) * d j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Ioi j) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := j.isLt
    rw [sum_const, Fin.card_Ioi, nsmul_eq_mul,
      show ((n - 1 - j.val : ℕ) : ℤ) = (n : ℤ) - 1 - j.val by omega]
  simp only [sum_sub_distrib, h1, h2, sub_mul, ← Finset.mul_sum]
  rw [height]
  ring

/-- **The Casimir scalar drops** at the antidominant weights obtained by adding positive roots. -/
theorem lowCas_lt {u : Fin n → ℤ} (hu : ∀ i j : I, i < j → u i ≤ u j)
    (hw : ∀ i j : I, i < j → w i ≤ w j) (hsum : ∑ i, u i = ∑ i, w i)
    (hle : ∀ a : Fin n → ℤ, (∀ i j, i < j → a i ≤ a j) → ∑ i, u i * a i ≤ ∑ i, w i * a i)
    (hht : height u < height w) : lowCas u < lowCas w := by
  have h1 := hle u hu
  have h2 := hle w hw
  have h3 : ∑ i, w i * u i = ∑ i, u i * w i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h4 : ∀ a : Fin n → ℤ, normSq a = ∑ i, a i * a i := fun a =>
    Finset.sum_congr rfl fun i _ => sq _
  rw [lowCas, lowCas, sum_pairs_eq, sum_pairs_eq, h4, h4, hsum]
  omega

/-! ## §4  Intertwiners between lowest weight vectors -/

/-- The components of different weights of a vector of a stable subspace lie in the subspace. -/
theorem component_mem (h : A.Stable G) (w : Fin n → ℤ) (s : Finset (Fin n → ℤ))
    (hw : w ∉ s) (f : (Fin n → ℤ) → M) (hf : ∀ a, f a ∈ A.space ⊤ a)
    (hx : f w + ∑ a ∈ s, f a ∈ G) : f w ∈ G := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using hx
  | @insert a s ha ih =>
    obtain ⟨hne, hw⟩ := not_or.mp (mt mem_insert.mpr hw)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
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

/-- **A nonzero stable subspace of the span of the raised vectors contains the lowest weight
vector**, in finite dimension. -/
theorem IsLowest.mem_of_stable (hv : A.IsLowest w v) (hne : v ≠ 0) [FiniteDimensional ℂ G]
    (hG : A.Stable G) (hvG : v ∈ G) {S : Submodule ℂ M} (hS : A.Stable S) (hSG : S ≤ G)
    (hle : S ≤ ⨆ u, A.raised w v u) (hS0 : S ≠ ⊥) : v ∈ S := by
  classical
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSG
  -- a vector of `S` in one of the spaces of raised vectors
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  obtain ⟨f, hf, hfz⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hle hz)
  have hfS : ∀ a, f a ∈ S := by
    intro a
    by_cases ha : a ∈ f.support
    · refine component_mem hS a (f.support.erase a) (notMem_erase _ _) f
        (fun a => raised_le_space hv a (hf a)) ?_
      rw [add_sum_erase _ _ ha]
      exact Eq.mpr (congrArg (· ∈ S) hfz) hz
    · rw [Finsupp.notMem_support_iff.mp ha]
      exact S.zero_mem
  obtain ⟨a₀, _, ha₀⟩ := exists_ne_zero_of_sum_ne_zero (s := f.support) (f := f) (by
    intro h0
    exact hz0 (hfz.symm.trans h0))
  -- choose the height maximal
  have hfin : Set.Finite {a | ∃ y ∈ A.raised w v a ⊓ S, y ≠ 0} := by
    refine hS.finite_weights.subset ?_
    rintro a ⟨y, hy, hy0⟩
    exact ⟨y, ⟨hy.2, (raised_le_space hv a hy.1).2⟩, hy0⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image hfin.toFinset height
    ⟨a₀, hfin.mem_toFinset.mpr ⟨f a₀, ⟨hf a₀, hfS a₀⟩, ha₀⟩⟩
  obtain ⟨y, hy, hy0⟩ := hfin.mem_toFinset.mp hu
  have hylow : A.IsLowest u y := by
    refine ⟨(raised_le_space hv u hy.1).2, fun i j hij => ?_⟩
    by_contra h0
    have h1 := hmax (u + root i j) (hfin.mem_toFinset.mpr
      ⟨_, ⟨E_mem_raised hv i j hy.1, hS i j _ hy.2⟩, h0⟩)
    rw [height_add, height_root] at h1
    have : (j.val : ℤ) < i.val := by exact_mod_cast hij
    omega
  -- compare the Casimir scalars
  have hcas : lowCas u = lowCas w := by
    have h1 := hylow.cas.symm.trans (cas_raised hv hy.1)
    exact_mod_cast smul_left_injective ℂ hy0 h1
  obtain ⟨x, hx⟩ : ∃ x, A.Raised w v u x := by
    by_contra h0
    refine hy0 ?_
    have h1 := hy.1
    rw [raised, show {x | A.Raised w v u x} = ∅ by
      ext x; simpa using fun hx => h0 ⟨x, hx⟩, Submodule.span_empty] at h1
    simpa using h1
  obtain ⟨h2, _, h4, h5⟩ := hx.cone
  have hu' : ¬ height u < height w := fun h =>
    (lowCas_lt (fun i j hij => hylow.antidominant hS hy.2 hy0 hij)
      (fun i j hij => hv.antidominant hG hvG hne hij) h4 h5 h).ne hcas
  obtain ⟨rfl, _⟩ := h2.resolve_right hu'
  -- the vectors of weight `w` are the multiples of `v`
  have h6 : A.raised u v u ≤ ℂ ∙ v := by
    refine Submodule.span_le.mpr fun x hx => ?_
    rcases hx.cone.1 with h | h
    · rw [h.2]
      exact Submodule.mem_span_singleton_self v
    · exact absurd h (lt_irrefl _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (h6 hy.1)
  have hc : c ≠ 0 := fun h => hy0 (by rw [h, zero_smul])
  exact (S.smul_mem_iff hc).mp hy.2

/-- The span of the raised vectors is stable. -/
theorem stable_iSup_raised (hv : A.IsLowest w v) : A.Stable (⨆ u, A.raised w v u) := by
  intro i j x hx
  induction hx using Submodule.iSup_induction' with
  | mem u x hx => exact Submodule.mem_iSup_of_mem _ (E_mem_raised hv i j hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- The span of the raised vectors lies in every stable subspace that contains the vector. -/
theorem iSup_raised_le (hG : A.Stable G) (hvG : v ∈ G) : ⨆ u, A.raised w v u ≤ G := by
  refine iSup_le fun u => Submodule.span_le.mpr fun x hx => ?_
  induction hx with
  | base => exact hvG
  | step i j _ _ ih => exact hG i j _ ih

/-- The action on a product. -/
def prod {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (A : Action n M) (B : Action n M') :
    Action n (M × M') where
  E i j := (A.E i j).prodMap (B.E i j)
  comm i j k l v := by
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.prodMap_apply, A.comm i j k l v.1, Prod.fst_add, Prod.fst_sub]
      split_ifs <;> rfl
    · simp only [LinearMap.prodMap_apply, B.comm i j k l v.2, Prod.snd_add, Prod.snd_sub]
      split_ifs <;> rfl

/-- **Lowest weight vectors of the same weight are related by an intertwiner**: for lowest weight
vectors `x ≠ 0` and `y` of the same weight, in finite-dimensional stable subspaces, there are a
stable subspace `F` that contains `x` and a linear map with `φ x = y` that commutes with the matrix
units on `F`. -/
theorem IsLowest.exists_intertwiner {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {B : Action n M'}
    {G' : Submodule ℂ M'} [FiniteDimensional ℂ G] [FiniteDimensional ℂ G'] (hG : A.Stable G)
    (hG' : B.Stable G') {x : M} {y : M'} (hx : A.IsLowest w x) (hy : B.IsLowest w y) (hxG : x ∈ G)
    (hyG : y ∈ G') (hne : x ≠ 0) :
    ∃ (F : Submodule ℂ M) (φ : M →ₗ[ℂ] M'), A.Stable F ∧ F ≤ G ∧ x ∈ F ∧ φ x = y ∧
      ∀ i j, ∀ f ∈ F, φ (A.E i j f) = B.E i j (φ f) := by
  -- the span of the raised vectors of the pair
  have hz : (A.prod B).IsLowest w (x, y) := by
    refine ⟨fun i => Prod.ext (hx.diag i) (hy.diag i), fun i j hij => ?_⟩
    exact Prod.ext (hx.lower i j hij) (hy.lower i j hij)
  have hzne : ((x, y) : M × M') ≠ 0 := fun h => hne (congrArg Prod.fst h)
  set P : Submodule ℂ (M × M') := ⨆ u, (A.prod B).raised w (x, y) u with hP
  have hPst : (A.prod B).Stable P := stable_iSup_raised hz
  have hGG : (A.prod B).Stable (G.prod G') := fun i j v hv => ⟨hG i j _ hv.1, hG' i j _ hv.2⟩
  have hPG : P ≤ G.prod G' := iSup_raised_le hGG ⟨hxG, hyG⟩
  have : FiniteDimensional ℂ (G.prod G' : Submodule ℂ (M × M')) := by
    refine Module.Finite.of_injective
      ((LinearMap.fst ℂ M M').restrict (p := G.prod G') (q := G) (fun _ h => h.1) |>.prod
        ((LinearMap.snd ℂ M M').restrict (p := G.prod G') (q := G') (fun _ h => h.2))) ?_
    intro a b hab
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun p : G × G' => (p.1 : M)) hab
    · exact congrArg (fun p : G × G' => (p.2 : M')) hab
  -- the first projection is injective on it
  have hzP : ((x, y) : M × M') ∈ P := Submodule.mem_iSup_of_mem w
    (Submodule.subset_span Raised.base)
  have hinj : ∀ p ∈ P, p.1 = 0 → p = 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨p, hpP, hp1, hp0⟩ := h0
    have h1 := hz.mem_of_stable hzne hGG ⟨hxG, hyG⟩
      (S := P ⊓ LinearMap.ker (LinearMap.fst ℂ M M'))
      (fun i j v hv => ⟨hPst i j _ hv.1, by
        have h2 : v.1 = 0 := hv.2
        change A.E i j v.1 = 0
        rw [h2, map_zero]⟩)
      (fun v hv => hPG hv.1) (fun v hv => hv.1) (fun h => hp0 (by
        have h2 : p ∈ P ⊓ LinearMap.ker (LinearMap.fst ℂ M M') := ⟨hpP, hp1⟩
        rwa [h, Submodule.mem_bot] at h2))
    exact hne h1.2
  let e : P →ₗ[ℂ] M := (LinearMap.fst ℂ M M').comp P.subtype
  have he : LinearMap.ker e = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun p hp => Subtype.ext (hinj p.1 p.2 hp)
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective he
  have hφ : ∀ p ∈ P, ((LinearMap.snd ℂ M M').comp (P.subtype.comp g)) p.1 = p.2 := by
    intro p hp
    have h1 := LinearMap.congr_fun hg ⟨p, hp⟩
    change ((g (e ⟨p, hp⟩) : P) : M × M').2 = p.2
    rw [LinearMap.comp_apply] at h1
    rw [h1]
    rfl
  refine ⟨P.map (LinearMap.fst ℂ M M'), (LinearMap.snd ℂ M M').comp (P.subtype.comp g), ?_, ?_,
    ⟨_, hzP, rfl⟩, hφ _ hzP, ?_⟩
  · rintro i j _ ⟨p, hp, rfl⟩
    exact ⟨_, hPst i j p hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hPG hp).1
  · rintro i j _ ⟨p, hp, rfl⟩
    have h1 := hφ _ (hPst i j p hp)
    have h2 := hφ p hp
    change _ = B.E i j p.2 at h1
    exact h1.trans (congrArg (B.E i j) h2.symm)

end

end VOA.TypeAWeyl.Action
