/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Foundations.KoszulPermutation
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Homogeneous operators acting on one of several insertions

Let `𝒱` be a space with a parity grading `P` and let `f` be an operator of parity `p`.  Acting on
the `j`-th entry of a row `(w₀, …, w_{n-1})`, it first passes the entries `w₀, …, w_{j-1}`, and
each of them contributes its Koszul sign, that is, the operator `P.koszulOp p`:

  `P.actAt p f j w = (koszulOp p w₀, …, koszulOp p w_{j-1}, f w_j, w_{j+1}, …, w_{n-1})`.

This is the only sign rule needed for correlation functions of a vertex superalgebra: the modes of
a field, a BRST charge and the operator product of a system of correlation functions all act on an
insertion in this way.  `f` is a plain function, not a linear map, because an operator product is
only linear up to vectors that no correlation function sees.

## Main declarations

* `ParityGrading.linearMap_ext`, `ParityGrading.multilinearMap_ext` — linear and multilinear maps
  are determined by their values on homogeneous vectors.
* `ParityGrading.koszulOp_add`, `koszulOp_koszulOp`, `koszulOp_apply_comm` — the Koszul operators
  form a representation of `ℤ/2`, and pass a homogeneous operator with its Koszul sign.
* `ParityGrading.actAt`, with `actAt_lt`, `actAt_self`, `actAt_gt`, `actAt_cons_zero`,
  `actAt_cons_succ`, `actAt_update`, `actAt_actAt_self`.
* `ParityGrading.map_actAt_homog` — on homogeneous vectors the signs can be collected in front of
  a multilinear map.
* `ParityGrading.map_actAt_perm` — operators on an insertion are compatible with permutations.
* `ParityGrading.map_actAt_actAt` — **homogeneous operators on different insertions of a
  multilinear map commute up to their Koszul sign.**
-/

namespace VOA.ParityGrading

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] (P : ParityGrading 𝒱)

/-! ## The Koszul operators -/

/-- Linear maps that agree on the homogeneous vectors are equal. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : 𝒱 →ₗ[ℂ] M}
    (h : ∀ p, ∀ x ∈ P.parity p, f x = g x) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := P.exists_parity_decomp x
  rw [map_add, map_add, h 0 x₀ h₀, h 1 x₁ h₁]

@[simp] theorem koszulOp_zero_apply (x : 𝒱) : P.koszulOp 0 x = x := by
  simp [koszulOp]

/-- The Koszul operators preserve the parity. -/
theorem koszulOp_mem (p : ZMod 2) {q : ZMod 2} {x : 𝒱} (hx : x ∈ P.parity q) :
    P.koszulOp p x ∈ P.parity q := by
  rw [P.koszulOp_homog p hx]
  exact Submodule.smul_mem _ _ hx

theorem koszulOp_add (p q : ZMod 2) (x : 𝒱) :
    P.koszulOp (p + q) x = P.koszulOp p (P.koszulOp q x) := by
  have h : P.koszulOp (p + q) = P.koszulOp p * P.koszulOp q :=
    P.linearMap_ext fun r y hy => by
      rw [Module.End.mul_apply, P.koszulOp_homog q hy, map_smul, P.koszulOp_homog p hy,
        P.koszulOp_homog _ hy, koszul_add_left, smul_smul, mul_comm]
  rw [h, Module.End.mul_apply]

theorem koszulOp_comm (p q : ZMod 2) (x : 𝒱) :
    P.koszulOp p (P.koszulOp q x) = P.koszulOp q (P.koszulOp p x) := by
  rw [← koszulOp_add, add_comm, koszulOp_add]

@[simp] theorem koszulOp_koszulOp (p : ZMod 2) (x : 𝒱) :
    P.koszulOp p (P.koszulOp p x) = x := by
  rw [← koszulOp_add, CharTwo.add_self_eq_zero, koszulOp_zero_apply]

/-- A Koszul operator passes an operator of parity `p` with the Koszul sign. -/
theorem koszulOp_apply_comm {p : ZMod 2} {f : Module.End ℂ 𝒱}
    (hf : ∀ q, ∀ x ∈ P.parity q, f x ∈ P.parity (p + q)) (r : ZMod 2) (x : 𝒱) :
    P.koszulOp r (f x) = koszul r p • f (P.koszulOp r x) := by
  have h : P.koszulOp r * f = koszul r p • (f * P.koszulOp r) :=
    P.linearMap_ext fun q y hy => by
      rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
        P.koszulOp_homog r (hf q y hy), P.koszulOp_homog r hy, map_smul, smul_smul,
        koszul_add_right]
  exact LinearMap.congr_fun h x

/-- Multilinear maps that agree on all rows of homogeneous vectors are equal. -/
theorem multilinearMap_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    {F G : MultilinearMap ℂ (fun _ : Fin n => 𝒱) M}
    (h : ∀ (q : Fin n → ZMod 2) (w : Fin n → 𝒱), (∀ i, w i ∈ P.parity (q i)) → F w = G w) :
    F = G := by
  refine MultilinearMap.ext fun w => ?_
  choose x₀ h₀ x₁ h₁ hw using fun i => P.exists_parity_decomp (w i)
  have hsum : w = fun i => ∑ r : ZMod 2, if r = 0 then x₀ i else x₁ i := by
    funext i
    rw [← hw i]
    exact (Fin.sum_univ_two fun r : ZMod 2 => if r = 0 then x₀ i else x₁ i).symm
  rw [hsum, F.map_sum, G.map_sum]
  refine Finset.sum_congr rfl fun r _ => h r _ fun i => ?_
  rcases zmod2_cases (r i) with hr | hr
  · simpa [hr] using h₀ i
  · simpa [hr] using h₁ i

/-! ## Operators acting on an insertion -/

/-- An operator `f` of parity `p` acting on the `j`-th entry of a row; the earlier entries
contribute their Koszul signs. -/
noncomputable def actAt (p : ZMod 2) (f : 𝒱 → 𝒱) {n : ℕ} (j : Fin n) (w : Fin n → 𝒱) :
    Fin n → 𝒱 :=
  fun i => if i < j then P.koszulOp p (w i) else if i = j then f (w j) else w i

section

variable (p : ZMod 2) (f : 𝒱 → 𝒱) {n : ℕ}

theorem actAt_lt {i j : Fin n} (h : i < j) (w : Fin n → 𝒱) :
    P.actAt p f j w i = P.koszulOp p (w i) := by
  simp [actAt, h]

@[simp] theorem actAt_self (j : Fin n) (w : Fin n → 𝒱) : P.actAt p f j w j = f (w j) := by
  simp [actAt]

theorem actAt_gt {i j : Fin n} (h : j < i) (w : Fin n → 𝒱) : P.actAt p f j w i = w i := by
  simp [actAt, h.not_gt, h.ne']

/-- Only the `j`-th entry depends on the operator. -/
theorem actAt_eq_update (g : 𝒱 → 𝒱) (j : Fin n) (w : Fin n → 𝒱) :
    P.actAt p f j w = Function.update (P.actAt p g j w) j (f (w j)) := by
  funext i
  rcases lt_trichotomy i j with h | rfl | h
  · rw [P.actAt_lt p f h, Function.update_of_ne h.ne, P.actAt_lt p g h]
  · rw [actAt_self, Function.update_self]
  · rw [P.actAt_gt p f h, Function.update_of_ne h.ne', P.actAt_gt p g h]

/-- An even operator changes the `j`-th entry and nothing else. -/
theorem actAt_zero (j : Fin n) (w : Fin n → 𝒱) :
    P.actAt 0 f j w = Function.update w j (f (w j)) := by
  funext i
  rcases lt_trichotomy i j with h | rfl | h
  · rw [P.actAt_lt 0 f h, Function.update_of_ne h.ne, koszulOp_zero_apply]
  · rw [actAt_self, Function.update_self]
  · rw [P.actAt_gt 0 f h, Function.update_of_ne h.ne']

/-- The dependence on one entry of the row. -/
theorem actAt_update (j i : Fin n) (w : Fin n → 𝒱) (x : 𝒱) :
    P.actAt p f j (Function.update w i x) =
      Function.update (P.actAt p f j w) i
        (if i < j then P.koszulOp p x else if i = j then f x else x) := by
  funext k
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self, actAt, Function.update_self]
    split_ifs with h1 h2
    · rfl
    · subst h2; rw [Function.update_self]
    · rfl
  · rw [Function.update_of_ne hki, actAt, actAt, Function.update_of_ne hki]
    split_ifs with h1 h2
    · rfl
    · subst h2; rw [Function.update_of_ne hki]
    · rfl

@[simp] theorem actAt_cons_zero (x : 𝒱) (w : Fin n → 𝒱) :
    P.actAt p f 0 (Fin.cons x w) = Fin.cons (f x) w := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => rw [P.actAt_gt p f (Fin.succ_pos i), Fin.cons_succ, Fin.cons_succ]

@[simp] theorem actAt_cons_succ (j : Fin n) (x : 𝒱) (w : Fin n → 𝒱) :
    P.actAt p f j.succ (Fin.cons x w) = Fin.cons (P.koszulOp p x) (P.actAt p f j w) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [P.actAt_lt p f (Fin.succ_pos j), Fin.cons_zero, Fin.cons_zero]
  | succ i => simp [actAt]

/-- Two operators acting on the same entry. -/
theorem actAt_actAt_self (q : ZMod 2) (g : 𝒱 → 𝒱) (j : Fin n) (w : Fin n → 𝒱) :
    P.actAt q g j (P.actAt p f j w) = P.actAt (p + q) (fun x => g (f x)) j w := by
  funext i
  rcases lt_trichotomy i j with h | rfl | h
  · rw [P.actAt_lt q g h, P.actAt_lt p f h, P.actAt_lt (p + q) _ h, P.koszulOp_add,
      P.koszulOp_comm]
  · rw [actAt_self, actAt_self, actAt_self]
  · rw [P.actAt_gt q g h, P.actAt_gt p f h, P.actAt_gt (p + q) _ h]

end

/-- Homogeneous vectors stay homogeneous: the parity of the `j`-th entry changes by that of the
operator. -/
theorem actAt_mem {p : ZMod 2} {f : 𝒱 → 𝒱} (hf : ∀ q, ∀ x ∈ P.parity q, f x ∈ P.parity (p + q))
    {n : ℕ} (j : Fin n) {q : Fin n → ZMod 2} {w : Fin n → 𝒱} (hw : ∀ i, w i ∈ P.parity (q i))
    (i : Fin n) : P.actAt p f j w i ∈ P.parity (Function.update q j (p + q j) i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [P.actAt_lt p f h, Function.update_of_ne h.ne]
    exact P.koszulOp_mem p (hw i)
  · rw [actAt_self, Function.update_self]
    exact hf _ _ (hw i)
  · rw [P.actAt_gt p f h, Function.update_of_ne h.ne']
    exact hw i

/-! ## Rows with an operator in a multilinear map -/

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}

/-- On homogeneous vectors the Koszul signs can be collected in front of a multilinear map. -/
theorem map_actAt_homog (F : MultilinearMap ℂ (fun _ : Fin n => 𝒱) M) (p : ZMod 2) (f : 𝒱 → 𝒱)
    (j : Fin n) {q : Fin n → ZMod 2} {w : Fin n → 𝒱} (hw : ∀ i, w i ∈ P.parity (q i)) :
    F (P.actAt p f j w) =
      (∏ i ∈ Finset.Iio j, koszul p (q i)) • F (Function.update w j (f (w j))) := by
  have h : P.actAt p f j w = (Finset.Iio j).piecewise
      (fun i => koszul p (q i) • Function.update w j (f (w j)) i)
      (Function.update w j (f (w j))) := by
    funext i
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [P.actAt_lt p f hij, Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_Iio.mpr hij),
        Function.update_of_ne hij.ne, P.koszulOp_homog p (hw i)]
    · rw [actAt_self, Finset.piecewise_eq_of_notMem _ _ _ (by simp), Function.update_self]
    · rw [P.actAt_gt p f hij, Finset.piecewise_eq_of_notMem _ _ _ (by simp [hij.le]),
        Function.update_of_ne hij.ne']
  rw [h, F.map_piecewise_smul]

/-- **Operators on an insertion and permutations.**  Let `F` be the multilinear map obtained from
`G` by the permutation `σ` of the entries, up to the Koszul sign.  Then the same holds for the rows
in which an operator has acted on one entry. -/
theorem map_actAt_perm {F G : MultilinearMap ℂ (fun _ : Fin n => 𝒱) M} {σ : Equiv.Perm (Fin n)}
    (h : ∀ (q : Fin n → ZMod 2) (w : Fin n → 𝒱), (∀ i, w i ∈ P.parity (q i)) →
      F (w ∘ σ) = koszulPerm σ q • G w)
    {p : ZMod 2} {f : 𝒱 → 𝒱} (hf : ∀ r, ∀ x ∈ P.parity r, f x ∈ P.parity (p + r)) (j : Fin n)
    {q : Fin n → ZMod 2} {w : Fin n → 𝒱} (hw : ∀ i, w i ∈ P.parity (q i)) :
    F (P.actAt p f j (w ∘ σ)) = koszulPerm σ q • G (P.actAt p f (σ j) w) := by
  have hw' (i) : Function.update w (σ j) (f (w (σ j))) i ∈
      P.parity (Function.update q (σ j) (p + q (σ j)) i) := by
    rcases eq_or_ne i (σ j) with rfl | hi
    · rw [Function.update_self, Function.update_self]
      exact hf _ _ (hw _)
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact hw i
  rw [P.map_actAt_homog F p f j (q := q ∘ σ) (w := w ∘ σ) fun i => hw (σ i),
    P.map_actAt_homog G p f (σ j) hw, Function.comp_apply,
    ← Function.update_comp_eq_of_injective w σ.injective, h _ _ hw', smul_smul, smul_smul,
    mul_comm]
  exact congrArg (· • _) (koszulPerm_update σ q p j)

/-- **Homogeneous operators on different insertions of a multilinear map commute up to their
Koszul sign.** -/
theorem map_actAt_actAt (F : MultilinearMap ℂ (fun _ : Fin n => 𝒱) M) {p q : ZMod 2}
    {f g : Module.End ℂ 𝒱}
    (hf : ∀ r, ∀ x ∈ P.parity r, f x ∈ P.parity (p + r))
    (hg : ∀ r, ∀ x ∈ P.parity r, g x ∈ P.parity (q + r)) {k l : Fin n} (hkl : k ≠ l)
    (w : Fin n → 𝒱) :
    F (P.actAt q g l (P.actAt p f k w)) = koszul p q • F (P.actAt p f k (P.actAt q g l w)) := by
  -- It is enough to treat the case in which the first operator acts on the earlier entry.
  suffices key : ∀ {p q : ZMod 2} {f g : Module.End ℂ 𝒱}
      (_ : ∀ r, ∀ x ∈ P.parity r, f x ∈ P.parity (p + r)) {k l : Fin n} (_ : k < l),
      F (P.actAt q g l (P.actAt p f k w)) = koszul p q • F (P.actAt p f k (P.actAt q g l w)) by
    rcases lt_or_gt_of_ne hkl with h | h
    · exact key hf h
    · rw [key hg h, smul_smul, koszul_comm q p, koszul_mul_self, one_smul]
  intro p q f g hf k l h
  have hrow : P.actAt q g l (P.actAt p f k w) =
      Function.update (P.actAt p f k (P.actAt q g l w)) k
        (koszul p q • P.actAt p f k (P.actAt q g l w) k) := by
    funext i
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [Function.update_of_ne hi.ne, P.actAt_lt q g (hi.trans h), P.actAt_lt p f hi,
        P.actAt_lt p f hi, P.actAt_lt q g (hi.trans h), P.koszulOp_comm]
    · rw [Function.update_self, P.actAt_lt q g h, actAt_self, actAt_self, P.actAt_lt q g h,
        P.koszulOp_apply_comm hf, koszul_comm]
    · rw [Function.update_of_ne hi.ne', P.actAt_gt p f hi]
      rcases lt_trichotomy i l with hil | rfl | hil
      · rw [P.actAt_lt q g hil, P.actAt_lt q g hil, P.actAt_gt p f hi]
      · rw [actAt_self, actAt_self, P.actAt_gt p f hi]
      · rw [P.actAt_gt q g hil, P.actAt_gt q g hil, P.actAt_gt p f hi]
  rw [hrow, F.map_update_smul, Function.update_eq_self]

end VOA.ParityGrading
