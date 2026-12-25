/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import VOA.Examples.MatrixHighestVectors

/-!
# Weyl's formula for the multiplicities of highest weights

Let operators `E_ij` with the relations of the matrix units of `𝔤𝔩_n` act on a finite-dimensional
space `G`, and let `m_w` be the dimension of the space of the vectors of weight `w ∈ ℤⁿ`.  For a
dominant weight `μ`, `μ_i ≥ μ_{i+1}`, the space of the highest weight vectors of weight `μ` has the
dimension

  `∑_σ sgn(σ) m_{μ − (1 − σ)·ρ}`,  `((1 − σ)·ρ)_i = i − σ(i)`,

the sum over the permutations of the indices (`Action.Stable.finrank_highest`); there is the same
statement for lowest weight vectors (`Action.Stable.finrank_lowest`).

## The proof

The alternating sum over `σ` of the traces of the Casimir operator, times an operator `Z` that
commutes with the matrix units, at the weights `μ + (i − σ(i))` can be computed in two ways, by the
cyclicity of the trace; so the Casimir operator may be replaced by its value on a lowest weight
vector of weight `μ` (`Action.alt_commTrace`).  Take for `Z` the operator with
`1 − P = Z (C − c)`, where `P` is the projection to the generalized eigenspace of the Casimir
operator `C` for this value `c`: only the part `P G` contributes.  In `P G` the weights
`μ + (i − σ(i))`, `σ ≠ 1`, do not occur, and the vectors of weight `μ` are lowest weight vectors,
because raising operators lead from any weight vector to a highest weight vector, and the Casimir
operator tells the weights apart (`Action.eq_zero_of_shift`, `Action.isLowest_of_cas`).

## Main declarations

* `trace_shift`, `Action.alt_commTrace`.
* `Action.exists_raised_highest`, `Action.eq_zero_of_shift`, `Action.isLowest_of_cas`.
* `Action.exists_projection` — the projection to a generalized eigenspace, as a polynomial.
* `Action.lowest`, **`Action.Stable.finrank_lowest`**, `Action.highest`,
  **`Action.Stable.finrank_highest`**.
-/

namespace VOA.TypeAWeyl

open Finset Equiv MvPolynomial
open Module (End finrank)

noncomputable section

variable {n : ℕ}

/-! ## §1  The alternating trace of the Casimir operator at a shifted weight -/

theorem sum_weight_mul (σ : Perm (Fin n)) (μ : Fin n → ℤ) :
    ∑ i, ((weight σ i + μ i) ^ 2 + 2 * ((σ i).val : ℤ) * (weight σ i + μ i)) =
      normSq μ + 2 * Action.height μ := by
  have h1 : ∑ i, ((weight σ i) ^ 2 + 2 * ((σ i).val : ℤ) * weight σ i) = 0 := by
    have h := weight_square σ
    exact_mod_cast h
  have h2 : ∀ i, (weight σ i + μ i) ^ 2 + 2 * ((σ i).val : ℤ) * (weight σ i + μ i) =
      ((weight σ i) ^ 2 + 2 * ((σ i).val : ℤ) * weight σ i) + (μ i ^ 2 + 2 * ((i.val : ℤ) * μ i)) :=
    fun i => by
      rw [weight]
      ring
  rw [sum_congr rfl fun i _ => h2 i, sum_add_distrib, h1, zero_add, sum_add_distrib, normSq,
    Action.height, mul_sum]

/-- **The alternating trace of the Casimir operator at a shifted weight.** -/
theorem trace_shift (μ : Fin n → ℤ) (a : Fin n → Fin n → (Fin n → ℤ) → ℂ) (t : (Fin n → ℤ) → ℂ)
    (diag : ∀ i w, a i i w = ((w i + μ i : ℤ) : ℂ) ^ 2 * t w)
    (step : ∀ i j w, a i j w - a i j (w + root i j) =
      ((w i + μ i : ℤ) : ℂ) * t w - ((w j + μ j : ℤ) : ℂ) * t w) :
    alt (fun w => ∑ i, ∑ j, a i j w) = (Action.lowCas μ : ℂ) * alt t := by
  let b (i : Fin n) (w : Fin n → ℤ) := ((w i + μ i : ℤ) : ℂ) * t w
  have hb : (∑ i, alt (b i)) = ((∑ i, μ i : ℤ) : ℂ) * alt t := by
    rw [alt_sum, alt, alt, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [b, ← sum_mul, ← Int.cast_sum, sum_add_distrib, weight_sum, zero_add]
    ring
  have h := radial_identity a b step
  simp only [pair_disc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← Finset.smul_sum,
    hb] at h
  have h1 : alt (fun w => ∑ i, ∑ j, a i j w) = ∑ i, ∑ j, alt (a i j) := by simp_rw [alt_sum]
  have h2 : (∑ i, alt (a i i)) + 2 * radial (fun i => pair (b i)) (disc n) 1 =
      ((normSq μ + 2 * Action.height μ : ℤ) : ℂ) * alt t := by
    rw [radial_disc, alt_sum]
    unfold alt
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_weight_mul σ μ]
    simp only [b, diag, mul_sum, ← sum_add_distrib, sum_mul, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have h3 : (Action.lowCas μ : ℂ) = ((normSq μ + 2 * Action.height μ : ℤ) : ℂ) -
      ((n : ℂ) - 1) * ((∑ i, μ i : ℤ) : ℂ) := by
    rw [Action.lowCas, Action.sum_pairs_eq]
    push_cast
    ring
  rw [h1, h3, sub_mul, ← h2]
  rw [nsmul_eq_mul] at h
  linear_combination h

/-! ## §2  Traces of operators that commute with the matrix units -/

namespace Action

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M} {G : Submodule ℂ M}

section Trace

variable {Z : End ℂ M}

theorem mem_space_of_comm (hZ : ∀ i j x, Z (A.E i j x) = A.E i j (Z x)) (hG : ∀ x ∈ G, Z x ∈ G)
    (w : Fin n → ℤ) : ∀ x ∈ A.space G w, Z x ∈ A.space G w := fun x hx =>
  ⟨hG x hx.1, fun i => by rw [← hZ, hx.2, map_smul]⟩

variable (h : A.Stable G) (hZ : ∀ i j x, Z (A.E i j x) = A.E i j (Z x)) (hG : ∀ x ∈ G, Z x ∈ G)

include h hZ hG in
theorem entry_mem (i j : Fin n) (w : Fin n → ℤ) :
    ∀ x ∈ A.space G w, (Z * A.E i j * A.E j i) x ∈ A.space G w := fun x hx => by
  have e := h.move i j (h.move j i hx)
  rw [root, root, add_assoc, sub_add_sub_cancel, sub_self, add_zero] at e
  exact mem_space_of_comm hZ hG w _ e

/-- The trace of a commuting operator times a product of opposite matrix units, on a weight
space. -/
def commEntry (i j : Fin n) (w : Fin n → ℤ) : ℂ :=
  LinearMap.trace ℂ (A.space G w) ((Z * A.E i j * A.E j i).restrict (entry_mem h hZ hG i j w))

/-- The trace of a commuting operator on a weight space. -/
def commTrace (w : Fin n → ℤ) : ℂ :=
  LinearMap.trace ℂ (A.space G w) (Z.restrict (mem_space_of_comm hZ hG w))

variable [FiniteDimensional ℂ G]

theorem commEntry_cycle (i j : Fin n) (w : Fin n → ℤ) :
    commEntry h hZ hG i j (w + root i j) = commEntry h hZ hG j i w := by
  have e : w = w + root i j + root j i := by
    rw [root, root, add_assoc, sub_add_sub_cancel, sub_self, add_zero]
  let f : A.space G w →ₗ[ℂ] A.space G (w + root i j) := (A.E i j).restrict fun _ hx => h.move i j hx
  let g : A.space G (w + root i j) →ₗ[ℂ] A.space G w := (Z * A.E j i).restrict fun x hx =>
    mem_space_of_comm hZ hG w _ (e.symm ▸ h.move j i hx)
  have h1 : LinearMap.trace ℂ (A.space G (w + root i j)) (f ∘ₗ g) =
      LinearMap.trace ℂ (A.space G w) (g ∘ₗ f) := (LinearMap.trace_comp_comm' f g).symm
  have h2 : (Z * A.E i j * A.E j i).restrict (entry_mem h hZ hG i j (w + root i j)) = f ∘ₗ g :=
    LinearMap.ext fun x => Subtype.ext (hZ i j _)
  have h3 : (Z * A.E j i * A.E i j).restrict (entry_mem h hZ hG j i w) = g ∘ₗ f :=
    LinearMap.ext fun x => Subtype.ext rfl
  rw [commEntry, commEntry, h2, h3, h1]

theorem commEntry_step (i j : Fin n) (w : Fin n → ℤ) :
    commEntry h hZ hG i j w - commEntry h hZ hG i j (w + root i j) =
      (w i : ℂ) * commTrace hZ hG w - (w j : ℂ) * commTrace hZ hG w := by
  have e : (w i : ℂ) * commTrace hZ hG w - (w j : ℂ) * commTrace hZ hG w =
      ((w i : ℂ) - w j) • commTrace hZ hG w := by rw [smul_eq_mul, sub_mul]
  rw [commEntry_cycle, e, commEntry, commEntry, commTrace, ← map_sub, ← map_smul]
  refine congrArg _ (LinearMap.ext fun x => Subtype.ext ?_)
  have hx := x.2.2
  change Z (A.E i j (A.E j i x.1)) - Z (A.E j i (A.E i j x.1)) = ((w i : ℂ) - w j) • Z x.1
  rw [← map_sub, A.comm i j j i, ite_eq_left rfl, ite_eq_left rfl, hx, hx, add_sub_cancel_left,
    ← sub_smul, map_smul]

omit [FiniteDimensional ℂ G] in
theorem commEntry_diag (i : Fin n) (w : Fin n → ℤ) :
    commEntry h hZ hG i i w = (w i : ℂ) ^ 2 * commTrace hZ hG w := by
  have e : (w i : ℂ) ^ 2 * commTrace hZ hG w = ((w i : ℂ) ^ 2) • commTrace hZ hG w := rfl
  rw [e, commEntry, commTrace, ← map_smul]
  refine congrArg _ (LinearMap.ext fun x => Subtype.ext ?_)
  have hx := x.2.2
  change Z (A.E i i (A.E i i x.1)) = ((w i : ℂ) ^ 2) • Z x.1
  rw [hx, map_smul, hx, smul_smul, map_smul, sq]

include h hZ hG in
/-- **The alternating trace of the Casimir operator**, times a commuting operator, at a shifted
weight: the Casimir operator may be replaced by its value on a lowest weight vector. -/
theorem alt_commTrace (μ : Fin n → ℤ) {Y : End ℂ M} (hY : ∀ i j x, Y (A.E i j x) = A.E i j (Y x))
    (hYG : ∀ x ∈ G, Y x ∈ G) (hYZ : ∀ x ∈ G, Y x = Z (A.cas x - (lowCas μ : ℂ) • x)) :
    alt (fun w => commTrace hY hYG (w + μ)) = 0 := by
  have h1 := trace_shift μ (fun i j w => commEntry h hZ hG i j (w + μ))
    (fun w => commTrace hZ hG (w + μ)) (fun i w => by
      rw [commEntry_diag]
      rfl) fun i j w => by
      rw [show w + root i j + μ = w + μ + root i j by abel, commEntry_step]
      rfl
  have h2 : ∀ w : Fin n → ℤ, commTrace hY hYG w =
      (∑ i, ∑ j, commEntry h hZ hG i j w) - (lowCas μ : ℂ) * commTrace hZ hG w := fun w => by
    have e : (lowCas μ : ℂ) * commTrace hZ hG w = (lowCas μ : ℂ) • commTrace hZ hG w := rfl
    rw [e]
    simp only [commEntry, commTrace, ← map_sum]
    rw [← map_smul, ← map_sub]
    refine congrArg _ (LinearMap.ext fun x => Subtype.ext ?_)
    rw [LinearMap.sub_apply, LinearMap.sum_apply, Submodule.coe_sub, Submodule.coe_sum]
    simp only [LinearMap.sum_apply, Submodule.coe_sum]
    change Y x.1 = ∑ i, ∑ j, Z (A.E i j (A.E j i x.1)) - (lowCas μ : ℂ) • Z x.1
    rw [hYZ x.1 x.2.1, map_sub, map_smul, cas_apply]
    simp only [map_sum]
  simp only [h2]
  unfold alt at h1 ⊢
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, mul_sum, sub_eq_zero]
  exact sum_congr rfl fun σ _ => by ring

end Trace

/-! ## §3  Weights in the direction of the lowest weight -/

theorem normSq_weight (σ : Perm (Fin n)) : normSq (weight σ) = 2 * height (weight σ) := by
  have h : ∑ i, ((weight σ i) ^ 2 + 2 * ((σ i).val : ℤ) * weight σ i) = 0 := by
    have h := weight_square σ
    exact_mod_cast h
  have h2 : ∀ i : Fin n, 2 * ((i.val : ℤ) * weight σ i) = (weight σ i) ^ 2 +
      ((weight σ i) ^ 2 + 2 * ((σ i).val : ℤ) * weight σ i) := fun i => by
    have : (i.val : ℤ) = weight σ i + (σ i).val := by rw [weight]; ring
    rw [this]
    ring
  rw [height, mul_sum, sum_congr rfl fun i _ => h2 i, sum_add_distrib, h, add_zero, normSq]

theorem weight_ne_zero {σ : Perm (Fin n)} (hσ : σ ≠ 1) : weight σ ≠ 0 := fun e => hσ (by
  ext i
  have hi := congrFun e i
  rw [weight, Pi.zero_apply, sub_eq_zero] at hi
  exact_mod_cast hi.symm)

theorem weight_one : weight (1 : Perm (Fin n)) = 0 := by
  ext i
  simp [weight]

theorem height_weight_pos {σ : Perm (Fin n)} (hσ : σ ≠ 1) : 0 < height (weight σ) := by
  have h1 := normSq_pos (weight_ne_zero hσ)
  rw [normSq_weight] at h1
  omega

/-- The weights `i − σ(i)` pair nonnegatively with the increasing weights. -/
theorem sum_mul_weight_nonneg {x : Fin n → ℤ} (hx : ∀ i j : Fin n, i < j → x i ≤ x j)
    (σ : Perm (Fin n)) : 0 ≤ ∑ i, x i * weight σ i := by
  have hm : Monovary x fun i : Fin n => (i.val : ℤ) := fun i j hij => by
    have hij' : (i.val : ℤ) < j.val := hij
    exact hx i j (by exact_mod_cast hij')
  have h := Monovary.sum_mul_comp_perm_le_sum_mul (σ := σ) hm
  simp only [weight, mul_sub, sum_sub_distrib]
  exact sub_nonneg.mpr h

theorem height_rev (w : Fin n → ℤ) :
    height (w ∘ Fin.rev) = ((n : ℤ) - 1) * ∑ i, w i - height w := by
  have h1 : height (w ∘ Fin.rev) = ∑ i : Fin n, ((Fin.rev i).val : ℤ) * w i := by
    rw [height, ← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun i _ => by
      simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev]
  rw [h1, height, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h2 : ((Fin.rev i).val : ℤ) = (n : ℤ) - 1 - i.val := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  rw [h2]
  ring

theorem sum_rev (w : Fin n → ℤ) : ∑ i, (w ∘ Fin.rev) i = ∑ i, w i :=
  Equiv.sum_comp Fin.revPerm w

theorem normSq_rev (w : Fin n → ℤ) : normSq (w ∘ Fin.rev) = normSq w :=
  Equiv.sum_comp Fin.revPerm fun i => w i ^ 2

theorem lowCas_eq (w : Fin n → ℤ) :
    lowCas w = normSq w + 2 * height w - ((n : ℤ) - 1) * ∑ i, w i := by
  rw [lowCas, sum_pairs_eq]
  ring

theorem highCas_rev (w : Fin n → ℤ) : highCas (w ∘ Fin.rev) = lowCas w := by
  rw [highCas_eq, lowCas_eq, height_rev, sum_rev, normSq_rev]
  ring

theorem reverse_cas (A : Action n M) : A.reverse.cas = A.cas := by
  rw [cas, cas, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  exact sum_congr rfl fun j _ => by simp only [reverse_E, Fin.revPerm_apply, Fin.rev_rev]

/-- **The raising operators lead from a weight vector to a highest weight vector**, in a
finite-dimensional stable subspace. -/
theorem exists_raised_highest [FiniteDimensional ℂ G] (h : A.Stable G) {w : Fin n → ℤ} {v : M}
    (hv : v ∈ A.space G w) (h0 : v ≠ 0) :
    ∃ (a : Fin n → ℤ) (x : M), A.Raised w v a x ∧ x ≠ 0 ∧ A.IsHighest a x := by
  have hfin : Set.Finite {a | ∃ x, A.Raised w v a x ∧ x ≠ 0} :=
    h.finite_weights.subset fun a ⟨x, hx, hx0⟩ => ⟨x, hx.mem_space h hv, hx0⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image hfin.toFinset height
    ⟨w, hfin.mem_toFinset.mpr ⟨v, Raised.base, h0⟩⟩
  obtain ⟨x, hx, hx0⟩ := hfin.mem_toFinset.mp ha
  refine ⟨a, x, hx, hx0, (hx.mem_space h hv).2, fun k l hkl => ?_⟩
  by_contra h1
  have h2 : height (a + root k l) < height a := by
    rw [height_add, height_root]
    have : (k.val : ℤ) < l.val := by exact_mod_cast hkl
    omega
  exact absurd (hmin _ (hfin.mem_toFinset.mpr ⟨_, Raised.step k l hkl hx, h1⟩)) (not_le.mpr h2)

theorem cas_pow_highest {a : Fin n → ℤ} {x : M} (hx : A.IsHighest a x) (c : ℂ) (m : ℕ) :
    ((A.cas - c • 1) ^ m) x = (((highCas a : ℂ) - c) ^ m) • x := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_smul, End.one_apply]
  | succ m ih =>
    rw [pow_succ', End.mul_apply, ih, map_smul, LinearMap.sub_apply,
      cas_of_highest hx.diag hx.upper, LinearMap.smul_apply, End.one_apply, ← sub_smul, smul_smul,
      pow_succ]

/-- **The generalized eigenspace of the Casimir operator for a lowest weight** `μ` does not have the
weights `μ + (i − σ(i))`, `σ ≠ 1`. -/
theorem eq_zero_of_shift [FiniteDimensional ℂ G] (h : A.Stable G) {μ : Fin n → ℤ}
    (hμ : ∀ i j : Fin n, i < j → μ i ≤ μ j) {σ : Perm (Fin n)} (hσ : σ ≠ 1) {v : M}
    (hv : v ∈ A.space G (weight σ + μ)) {N : ℕ}
    (hN : ((A.cas - (lowCas μ : ℂ) • 1) ^ N) v = 0) : v = 0 := by
  by_contra h0
  rw [← reverse_space] at hv
  obtain ⟨a, x, hx, hx0, hhigh⟩ := exists_raised_highest h.reverse hv h0
  rw [← reverse_cas] at hN
  have h1 := hx.cas_pow hN
  rw [cas_pow_highest hhigh] at h1
  have h2 : highCas a = lowCas μ := by
    have h3 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h1).resolve_right hx0)
    exact_mod_cast sub_eq_zero.mp h3
  let b := a ∘ Fin.rev
  have hab : a = b ∘ Fin.rev := funext fun i => by
    change a i = a (Fin.rev (Fin.rev i))
    rw [Fin.rev_rev]
  have hcone := hx.cone.2.2.2
  have hsum : ∑ i, b i = ∑ i, μ i := by
    have h3 := hx.cone.2.2.1
    rw [sum_rev, sum_congr rfl fun i _ => Pi.add_apply (weight σ) μ i, sum_add_distrib, weight_sum,
      zero_add] at h3
    exact (sum_rev a).trans h3
  have key : ∀ y : Fin n → ℤ, (∀ i j : Fin n, i < j → y i ≤ y j) →
      ∑ i, μ i * y i + ∑ i, y i * weight σ i ≤ ∑ i, b i * y i := fun y hy => by
    have h3 := hcone (fun i => -y (Fin.rev i)) fun i j hij =>
      neg_le_neg (hy _ _ (Fin.rev_lt_rev.mpr hij))
    have h4 : ∑ i, a i * -y (Fin.rev i) = -∑ i, b i * y i := by
      rw [← sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
      exact sum_congr rfl fun i _ => by
        simp only [Fin.revPerm_apply, Fin.rev_rev, b, Function.comp_apply]
        ring
    have h5 : ∑ i, ((weight σ + μ) ∘ Fin.rev) i * -y (Fin.rev i) =
        -(∑ i, μ i * y i + ∑ i, y i * weight σ i) := by
      rw [← sum_add_distrib, ← sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
      exact sum_congr rfl fun i _ => by
        simp only [Fin.revPerm_apply, Fin.rev_rev, Function.comp_apply, Pi.add_apply]
        ring
    rw [h4, h5] at h3
    linarith
  have hid : ∀ i j : Fin n, i < j → (i.val : ℤ) ≤ j.val := fun i j hij => by
    exact_mod_cast (Fin.lt_def.mp hij).le
  have k1 := key (fun i => μ i + i.val) fun i j hij => add_le_add (hμ i j hij) (hid i j hij)
  have k2 := sum_mul_weight_nonneg (x := fun i => μ i + i.val)
    (fun i j hij => add_le_add (hμ i j hij) (hid i j hij)) σ
  have k3 := key (fun i => (i.val : ℤ)) hid
  have h3 : lowCas b = lowCas μ := by rw [← h2, hab, highCas_rev]
  rw [lowCas_eq, lowCas_eq, hsum] at h3
  have h4 : ∑ i, (b i - μ i) ^ 2 = normSq b - 2 * ∑ i, b i * μ i + normSq μ := by
    rw [normSq, normSq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h5 : ∑ i, μ i * (μ i + i.val) = normSq μ + height μ := by
    rw [normSq, height, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h6 : ∑ i, b i * (μ i + i.val) = ∑ i, b i * μ i + height b := by
    rw [height, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h5, h6] at k1
  have h7 : ∑ i, (b i - μ i) ^ 2 ≤ 0 := by linarith
  have h8 : b = μ := funext fun i => by
    have h9 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i - μ i)).mp
      (le_antisymm h7 (sum_nonneg fun i _ => sq_nonneg _)) i (mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h9)
  have h9 : ∑ i : Fin n, (i.val : ℤ) * weight σ i = height (weight σ) := rfl
  rw [h8, h9] at k3
  exact absurd (height_weight_pos hσ) (by linarith)

/-- **The Casimir operator detects lowest weight vectors.** -/
theorem isLowest_of_cas [FiniteDimensional ℂ G] (h : A.Stable G) {w : Fin n → ℤ} {v : M}
    (hv : v ∈ A.space G w) (hw : ∀ i j : Fin n, i < j → w i ≤ w j) {N : ℕ}
    (hN : ((A.cas - (lowCas w : ℂ) • 1) ^ N) v = 0) : A.IsLowest w v := by
  rw [← reverse_space] at hv
  rw [← reverse_cas, ← highCas_rev] at hN
  have h1 := isHighest_of_cas h.reverse hv
    (fun i j hij => hw _ _ (Fin.rev_lt_rev.mpr hij)) hN
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h2 := h1.diag i.rev
    rwa [reverse_E, Fin.rev_rev, Function.comp_apply, Fin.rev_rev] at h2
  · have h2 := h1.upper i.rev j.rev (Fin.rev_lt_rev.mpr hij)
    rwa [reverse_E, Fin.rev_rev, Fin.rev_rev] at h2

/-! ## §4  Weyl's formula -/

/-- A map that intertwines two operators intertwines the polynomials in them. -/
theorem aeval_intertwine {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {f : End ℂ X} {g : End ℂ Y} (φ : X →ₗ[ℂ] Y) (h : ∀ x, φ (f x) = g (φ x)) (p : Polynomial ℂ)
    (x : X) : φ (Polynomial.aeval f p x) = Polynomial.aeval g p (φ x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    have hk : ∀ k : ℕ, φ ((f ^ k) x) = (g ^ k) (φ x) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, h, ih]
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, End.mul_apply, End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, hk]

/-- **The projection to a generalized eigenspace of the Casimir operator** on a finite-dimensional
stable subspace, as a polynomial in the Casimir operator. -/
theorem exists_projection [FiniteDimensional ℂ G] (h : A.Stable G) (c : ℂ) :
    ∃ (P Z : End ℂ M) (r : ℕ), (∀ i j x, P (A.E i j x) = A.E i j (P x)) ∧
      (∀ i j x, Z (A.E i j x) = A.E i j (Z x)) ∧ (∀ x ∈ G, P x ∈ G) ∧ (∀ x ∈ G, Z x ∈ G) ∧
      (∀ x, P x = x - Z (A.cas x - c • x)) ∧
      (∀ x ∈ G, ((A.cas - c • 1) ^ (r + 1)) (P x) = 0) ∧
      ∀ x, ((A.cas - c • 1) ^ (r + 1)) x = 0 → P x = x := by
  have hG : ∀ x ∈ G, A.cas x ∈ G := fun x hx => by
    rw [cas_apply]
    exact G.sum_mem fun i _ => G.sum_mem fun j _ => h i j _ (h j i _ hx)
  let T : End ℂ G := A.cas.restrict hG
  have hT : ∀ (p : Polynomial ℂ) (x : G), ((Polynomial.aeval T p x : G) : M) =
      Polynomial.aeval A.cas p x := aeval_intertwine G.subtype fun x => rfl
  have hcomm : ∀ (p : Polynomial ℂ) (i j : Fin n) (x : M),
      Polynomial.aeval A.cas p (A.E i j x) = A.E i j (Polynomial.aeval A.cas p x) :=
    fun p i j x => (aeval_intertwine (A.E i j) (fun x => (A.cas_comm i j x).symm) p x).symm
  have hmem : ∀ (p : Polynomial ℂ), ∀ x ∈ G, Polynomial.aeval A.cas p x ∈ G := fun p x hx => by
    rw [← hT p ⟨x, hx⟩]
    exact Subtype.property _
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly ℂ T)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)) c
  set r := Polynomial.rootMultiplicity c (minpoly ℂ T)
  have hco : IsCoprime ((Polynomial.X - Polynomial.C c) ^ (r + 1)) q :=
    ((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hdvd).pow_left
  obtain ⟨u, v, huv⟩ := hco
  have hX : Polynomial.aeval A.cas (Polynomial.X - Polynomial.C c) = A.cas - c • 1 := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hP : ∀ x, Polynomial.aeval A.cas (v * q) x =
      x - Polynomial.aeval A.cas u (((A.cas - c • 1) ^ (r + 1)) x) := fun x => by
    have h1 : v * q = 1 - u * (Polynomial.X - Polynomial.C c) ^ (r + 1) := by rw [← huv]; ring
    rw [h1, map_sub, map_one, map_mul, map_pow, hX, LinearMap.sub_apply, End.one_apply,
      End.mul_apply]
  refine ⟨Polynomial.aeval A.cas (v * q),
    Polynomial.aeval A.cas (u * (Polynomial.X - Polynomial.C c) ^ r), r, hcomm _, hcomm _, hmem _,
    hmem _, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hP, map_mul, map_pow, hX, pow_succ, End.mul_apply, End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, End.one_apply]
  · rw [← hX, ← map_pow, ← End.mul_apply, ← map_mul]
    have h1 : (Polynomial.X - Polynomial.C c) ^ (r + 1) * (v * q) =
        (v * (Polynomial.X - Polynomial.C c)) * minpoly ℂ T := by rw [hq]; ring
    rw [h1, map_mul, End.mul_apply, ← hT _ ⟨x, hx⟩, minpoly.aeval, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, map_zero]
  · rw [hP, hx, map_zero, sub_zero]

/-- **The lowest weight vectors** of a weight in a stable subspace. -/
def lowest (A : Action n M) (G : Submodule ℂ M) (w : Fin n → ℤ) : Submodule ℂ M where
  carrier := {v | v ∈ G ∧ A.IsLowest w v}
  zero_mem' := ⟨G.zero_mem, ⟨fun i => by rw [map_zero, smul_zero], fun i j _ => map_zero _⟩⟩
  add_mem' hx hy := ⟨G.add_mem hx.1 hy.1,
    ⟨fun i => by rw [map_add, hx.2.diag, hy.2.diag, smul_add],
      fun i j hij => by rw [map_add, hx.2.lower i j hij, hy.2.lower i j hij, add_zero]⟩⟩
  smul_mem' c _ hx := ⟨G.smul_mem c hx.1, ⟨fun i => by rw [map_smul, hx.2.diag, smul_comm],
    fun i j hij => by rw [map_smul, hx.2.lower i j hij, smul_zero]⟩⟩

theorem lowest_le_space (w : Fin n → ℤ) : A.lowest G w ≤ A.space G w :=
  fun _ hv => ⟨hv.1, hv.2.diag⟩

/-- **Weyl's formula for the multiplicity of a lowest weight** in a finite-dimensional stable
subspace: the alternating sum of the dimensions of the weight spaces. -/
theorem Stable.finrank_lowest [FiniteDimensional ℂ G] (h : A.Stable G) {μ : Fin n → ℤ}
    (hμ : ∀ i j : Fin n, i < j → μ i ≤ μ j) :
    (finrank ℂ (A.lowest G μ) : ℤ) = ∑ σ : Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
      (finrank ℂ (A.space G (weight σ + μ)) : ℤ) := by
  obtain ⟨P, Z, r, hP, hZ, hPG, hZG, hPZ, hker, hid⟩ := exists_projection h (lowCas μ : ℂ)
  let Y : End ℂ M := 1 - P
  have hY : ∀ i j x, Y (A.E i j x) = A.E i j (Y x) := fun i j x => by
    change A.E i j x - P (A.E i j x) = A.E i j (x - P x)
    rw [hP, map_sub]
  have hYG : ∀ x ∈ G, Y x ∈ G := fun x hx => G.sub_mem hx (hPG x hx)
  have h1 := alt_commTrace h hZ hZG μ hY hYG fun x _ => by
    change x - P x = _
    rw [hPZ, sub_sub_cancel]
  have h2 : ∀ w, commTrace hY hYG w = (finrank ℂ (A.space G w) : ℂ) - commTrace hP hPG w :=
    fun w => by
      rw [commTrace, commTrace, ← LinearMap.trace_id, ← map_sub]
      exact congrArg _ (LinearMap.ext fun x => Subtype.ext rfl)
  have h3 : ∀ σ : Perm (Fin n), commTrace hP hPG (weight σ + μ) =
      if σ = 1 then (finrank ℂ (A.lowest G μ) : ℂ) else 0 := fun σ => by
    split_ifs with hσ
    · subst hσ
      rw [weight_one, zero_add]
      have hle := lowest_le_space (A := A) (G := G) μ
      have hproj : LinearMap.IsProj ((A.lowest G μ).submoduleOf (A.space G μ))
          (P.restrict (mem_space_of_comm hP hPG μ)) := by
        refine ⟨fun x => ?_, fun x hx => Subtype.ext ?_⟩
        · exact ⟨hPG _ x.2.1, isLowest_of_cas h (mem_space_of_comm hP hPG μ _ x.2) hμ
            (hker _ x.2.1)⟩
        · have hx' : A.IsLowest μ x.1 := hx.2
          have h4 : ((A.cas - (lowCas μ : ℂ) • 1) ^ (r + 1)) x.1 = 0 := by
            rw [pow_succ, End.mul_apply, LinearMap.sub_apply, hx'.cas, LinearMap.smul_apply,
              End.one_apply, sub_self, map_zero]
          exact hid _ h4
      rw [commTrace, hproj.trace, (Submodule.submoduleOfEquivOfLe hle).finrank_eq]
    · have h0 : P.restrict (mem_space_of_comm hP hPG (weight σ + μ)) = 0 :=
        LinearMap.ext fun x => Subtype.ext (eq_zero_of_shift h hμ hσ
          (mem_space_of_comm hP hPG _ _ x.2) (hker _ x.2.1))
      rw [commTrace, h0, map_zero]
  simp only [h2, alt, mul_sub, sum_sub_distrib, h3, mul_ite, mul_zero] at h1
  rw [sum_ite_eq' univ (1 : Perm (Fin n)), ite_eq_left (mem_univ _), Perm.sign_one] at h1
  apply Int.cast_injective (α := ℂ)
  push_cast
  push_cast at h1
  rw [one_mul, sub_eq_zero] at h1
  exact h1.symm

/-- **The highest weight vectors** of a weight in a stable subspace. -/
def highest (A : Action n M) (G : Submodule ℂ M) (w : Fin n → ℤ) : Submodule ℂ M where
  carrier := {v | v ∈ G ∧ A.IsHighest w v}
  zero_mem' := ⟨G.zero_mem, ⟨fun i => by rw [map_zero, smul_zero], fun i j _ => map_zero _⟩⟩
  add_mem' hx hy := ⟨G.add_mem hx.1 hy.1,
    ⟨fun i => by rw [map_add, hx.2.diag, hy.2.diag, smul_add],
      fun i j hij => by rw [map_add, hx.2.upper i j hij, hy.2.upper i j hij, add_zero]⟩⟩
  smul_mem' c _ hx := ⟨G.smul_mem c hx.1, ⟨fun i => by rw [map_smul, hx.2.diag, smul_comm],
    fun i j hij => by rw [map_smul, hx.2.upper i j hij, smul_zero]⟩⟩

theorem reverse_lowest (w : Fin n → ℤ) : A.reverse.lowest G (w ∘ Fin.rev) = A.highest G w := by
  ext v
  refine and_congr_right fun _ => ⟨fun hv => ?_, fun hv => hv.reverse⟩
  have h1 := isHighest_of_reverse hv
  rwa [show (w ∘ Fin.rev) ∘ Fin.rev = w from funext fun i => congrArg w (Fin.rev_rev i)] at h1

theorem weight_conj_rev (σ : Perm (Fin n)) (i : Fin n) :
    weight (MulAut.conj (Fin.revPerm (n := n)) σ) i = -weight σ (Fin.rev i) := by
  have h1 : (MulAut.conj (Fin.revPerm (n := n)) σ) i = Fin.rev (σ (Fin.rev i)) := rfl
  rw [weight, weight, h1, Fin.val_rev, Fin.val_rev]
  have h2 := i.isLt
  have h3 := (σ (Fin.rev i)).isLt
  omega

/-- **Weyl's formula for the multiplicity of a highest weight** in a finite-dimensional stable
subspace: the alternating sum of the dimensions of the weight spaces. -/
theorem Stable.finrank_highest [FiniteDimensional ℂ G] (h : A.Stable G) {μ : Fin n → ℤ}
    (hμ : ∀ i j : Fin n, i < j → μ j ≤ μ i) :
    (finrank ℂ (A.highest G μ) : ℤ) = ∑ σ : Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
      (finrank ℂ (A.space G (μ - weight σ)) : ℤ) := by
  rw [← reverse_lowest, h.reverse.finrank_lowest (μ := μ ∘ Fin.rev)
    fun i j hij => hμ _ _ (Fin.rev_lt_rev.mpr hij)]
  refine Fintype.sum_equiv (MulAut.conj (Fin.revPerm (n := n))).toEquiv _ _ fun σ => ?_
  have h1 : Perm.sign ((MulAut.conj (Fin.revPerm (n := n))).toEquiv σ) = Perm.sign σ := by
    change Perm.sign (Fin.revPerm * σ * Fin.revPerm⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have h2 : weight σ + μ ∘ Fin.rev =
      (μ - weight ((MulAut.conj (Fin.revPerm (n := n))).toEquiv σ)) ∘ Fin.rev := funext fun i => by
    have h3 := weight_conj_rev σ (Fin.rev i)
    rw [Fin.rev_rev] at h3
    change weight σ i + μ (Fin.rev i) =
      μ (Fin.rev i) - weight (MulAut.conj (Fin.revPerm (n := n)) σ) (Fin.rev i)
    rw [h3]
    ring
  rw [h1, h2, reverse_space]

end Action

end

end VOA.TypeAWeyl
