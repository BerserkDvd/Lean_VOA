/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.Data.Fin.Tuple.Sort
import VOA.Representation.MatrixWeylMultiplicity
import VOA.Representation.MatrixWeylSymmetry

/-!
# Weyl's character formula for `𝔤𝔩_n`

Let `F` be an irreducible finite-dimensional representation of the matrix units `E_ij` of `𝔤𝔩_n`
with the highest weight `μ`, and let `m_η` be the dimension of the space of the vectors of weight
`η`.  For every function `g` of the weights

  `∑_σ sgn(σ) ∑_η m_η g(η + (1 − σ)·ρ) = ∑_τ sgn(τ) g((μ − ρ)∘τ + ρ)`,

`ρ = (0, 1, …, n − 1)`, `((1 − σ)·ρ)_i = i − σ(i)` (`Action.Irreducible.sum_character_fun`).  This
is Weyl's formula `ch F · ∑_σ sgn(σ) e^{(1−σ)·ρ} = ∑_τ sgn(τ) e^{(μ−ρ)∘τ+ρ}`, tested on `g`.  The
case of a function of the value of an integral coweight, for example the *height* `∑_i i η_i`, is
`Action.Irreducible.sum_character`; it gives the specializations of the character.

The proof: the function `m` is symmetric (`Representation.MatrixWeylSymmetry`), so its alternating
sums over the translates by the weights `(1 − σ)·ρ` are antisymmetric, and by Weyl's formula for the
multiplicities (`Representation.MatrixWeylMultiplicity`) they are `1` at `μ` and `0` at the other
dominant weights; an antisymmetric function is determined by its values on the strictly decreasing
weights (`altSum_eq_orbitSum`).

## Main declarations

* `stair`, `altSum`, `orbitSum`, `altSum_eq_orbitSum`.
* `Action.coval`, `Action.Raised.coval_le`, `sum_test_fun_eq`, `sum_test_eq`.
* `Action.Irreducible.finrank_highest` — the highest weight vectors of an irreducible
  representation.
* **`Action.Irreducible.sum_character_fun`**, `Action.Irreducible.sum_character`.
-/

namespace VOA.TypeAWeyl

open Finset Equiv
open Module (End finrank)

noncomputable section

variable {n : ℕ}

/-! ## §1  Alternating functions on the weights -/

/-- The weight `(0, 1, …, n − 1)`. -/
def stair (n : ℕ) : Fin n → ℤ := fun i => i.val

theorem add_stair_sub_weight (ξ : Fin n → ℤ) (σ : Perm (Fin n)) :
    ξ + stair n - weight σ = ξ + stair n ∘ σ := funext fun i => by
  change ξ i + (i.val : ℤ) - ((i.val : ℤ) - (σ i).val) = ξ i + (σ i).val
  ring

/-- The alternating sum of the translates of a function by the weights `i − σ(i)`. -/
def altSum (m : (Fin n → ℤ) → ℤ) (ξ : Fin n → ℤ) : ℤ :=
  ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * m (ξ + stair n ∘ σ)

/-- **The alternating sum of a symmetric function is antisymmetric.** -/
theorem altSum_perm {m : (Fin n → ℤ) → ℤ} (hm : ∀ w (σ : Perm (Fin n)), m (w ∘ σ) = m w)
    (ξ : Fin n → ℤ) (τ : Perm (Fin n)) :
    altSum m (ξ ∘ τ) = (Perm.sign τ : ℤ) * altSum m ξ := by
  rw [altSum, altSum, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  have h1 : ξ ∘ τ + stair n ∘ σ = (ξ + stair n ∘ (σ * τ⁻¹ : Perm (Fin n))) ∘ τ := funext fun i => by
    simp [Function.comp_apply]
  have h2 : (Perm.sign τ : ℤ) * (Perm.sign τ : ℤ) = 1 := by
    rw [← Units.val_mul, ← pow_two, Int.units_sq, Units.val_one]
  rw [h1, hm, Equiv.coe_mulRight, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul]
  linear_combination (-(Perm.sign σ : ℤ) * m (ξ + stair n ∘ (σ * τ⁻¹ : Perm (Fin n)))) * h2

theorem altSum_eq_zero {m : (Fin n → ℤ) → ℤ} (hm : ∀ w (σ : Perm (Fin n)), m (w ∘ σ) = m w)
    {ξ : Fin n → ℤ} (h : ¬ Function.Injective ξ) : altSum m ξ = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, ξ i = ξ j ∧ i ≠ j := by
    simpa [Function.Injective] using h
  have h1 := altSum_perm hm ξ (swap i j)
  have h2 : ξ ∘ swap i j = ξ := funext fun k => by
    rw [Function.comp_apply]
    by_cases hi : k = i
    · rw [hi, swap_apply_left, hij]
    · by_cases hj : k = j
      · rw [hj, swap_apply_right, hij]
      · rw [swap_apply_of_ne_of_ne hi hj]
  rw [h2, Perm.sign_swap hne] at h1
  simp at h1
  omega

/-- The alternating sum of the indicators of the permutations of a weight. -/
def orbitSum (Λ ξ : Fin n → ℤ) : ℤ :=
  ∑ τ : Perm (Fin n), if ξ = Λ ∘ τ then (Perm.sign τ : ℤ) else 0

theorem orbitSum_perm (Λ ξ : Fin n → ℤ) (τ : Perm (Fin n)) :
    orbitSum Λ (ξ ∘ τ) = (Perm.sign τ : ℤ) * orbitSum Λ ξ := by
  rw [orbitSum, orbitSum, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  have h1 : ξ ∘ τ = Λ ∘ σ ↔ ξ = Λ ∘ (σ * τ⁻¹ : Perm (Fin n)) := by
    rw [Perm.coe_mul, ← Function.comp_assoc, Perm.coe_inv, Equiv.eq_comp_symm]
  have h2 : (Perm.sign τ : ℤ) * (Perm.sign τ : ℤ) = 1 := by
    rw [← Units.val_mul, ← pow_two, Int.units_sq, Units.val_one]
  rw [Equiv.coe_mulRight, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul]
  by_cases h : ξ ∘ τ = Λ ∘ σ
  · rw [ite_eq_left h, ite_eq_left (h1.mp h)]
    linear_combination (-(Perm.sign σ : ℤ)) * h2
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.mpr h'), mul_zero]

theorem orbitSum_of_strictAnti {Λ ξ : Fin n → ℤ} (hΛ : StrictAnti Λ) (hξ : StrictAnti ξ) :
    orbitSum Λ ξ = if ξ = Λ then 1 else 0 := by
  rw [orbitSum, sum_eq_single (1 : Perm (Fin n))]
  · simp
  · intro τ _ hτ
    refine ite_eq_right fun h => hτ ?_
    have h1 : Monotone ((fun i => -Λ i) ∘ τ) := fun i j hij => neg_le_neg (by
      have := hξ.antitone hij
      rwa [h] at this)
    have h2 : Monotone ((fun i => -Λ i) ∘ (1 : Perm (Fin n))) := fun i j hij =>
      neg_le_neg (hΛ.antitone hij)
    have h3 := Tuple.unique_monotone h1 h2
    refine Equiv.ext fun i => hΛ.injective ?_
    exact neg_injective (congrFun h3 i)
  · exact fun h => absurd (mem_univ _) h

/-- **An alternating function is determined by its values on the decreasing weights.** -/
theorem altSum_eq_orbitSum {m : (Fin n → ℤ) → ℤ}
    (hm : ∀ w (σ : Perm (Fin n)), m (w ∘ σ) = m w) {Λ : Fin n → ℤ} (hΛ : StrictAnti Λ)
    (h : ∀ ξ : Fin n → ℤ, StrictAnti ξ → altSum m ξ = if ξ = Λ then 1 else 0) (ξ : Fin n → ℤ) :
    altSum m ξ = orbitSum Λ ξ := by
  by_cases hξ : Function.Injective ξ
  · let τ := Tuple.sort fun i => -ξ i
    have h1 : StrictAnti (ξ ∘ τ) := by
      have h2 : Monotone ((fun i => -ξ i) ∘ τ) := Tuple.monotone_sort _
      have h3 : Antitone (ξ ∘ τ) := fun i j hij => neg_le_neg_iff.mp (h2 hij)
      exact h3.strictAnti_of_injective (hξ.comp τ.injective)
    have h2 := altSum_perm hm ξ τ
    have h3 := orbitSum_perm Λ ξ τ
    rw [h _ h1] at h2
    rw [orbitSum_of_strictAnti hΛ h1, h2] at h3
    exact mul_left_cancel₀ (Units.ne_zero _) h3
  · rw [altSum_eq_zero hm hξ, orbitSum]
    refine (sum_eq_zero fun τ _ => ite_eq_right fun e => hξ ?_).symm
    rw [e]
    exact hΛ.injective.comp τ.injective

namespace Action

/-- The value of a coweight on a weight.  The height is the value of the coweight
`(0, 1, …, n − 1)`. -/
def coval (a w : Fin n → ℤ) : ℤ := ∑ i, a i * w i

theorem height_eq_coval (w : Fin n → ℤ) : height w = coval (stair n) w := rfl

theorem coval_add (a u w : Fin n → ℤ) : coval a (u + w) = coval a u + coval a w := by
  simp only [coval, Pi.add_apply, mul_add, sum_add_distrib]

theorem coval_root (a : Fin n → ℤ) (i j : Fin n) : coval a (root i j) = a i - a j := by
  simp [coval, root, mul_sub, sum_sub_distrib, Pi.single_apply]

/-- The raising operators lower the value of an increasing coweight. -/
theorem Raised.coval_le {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M} {a : Fin n → ℤ}
    (ha : ∀ i j : Fin n, i < j → a i ≤ a j) {w u : Fin n → ℤ} {v x : M} (hx : A.Raised w v u x) :
    coval a u ≤ coval a w := by
  induction hx with
  | base => exact le_rfl
  | step i j hij _ ih =>
    rw [coval_add, coval_root]
    have := ha i j hij
    omega

end Action

/-- **The alternating sums of a symmetric function** with finite support, tested on a function of
the weights. -/
theorem sum_test_fun_eq {m : (Fin n → ℤ) → ℤ} (hf : (Function.support m).Finite)
    (hm : ∀ w (σ : Perm (Fin n)), m (w ∘ σ) = m w) {Λ : Fin n → ℤ} (hΛ : StrictAnti Λ)
    (h : ∀ ξ : Fin n → ℤ, StrictAnti ξ → altSum m ξ = if ξ = Λ then 1 else 0)
      (g : (Fin n → ℤ) → ℤ) :
    ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * ∑ᶠ η, m η * g (η + weight σ) =
      ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) * g (Λ ∘ τ + stair n) := by
  let G : (Fin n → ℤ) → ℤ := fun ξ => g (ξ + stair n)
  have hs : ∀ σ : Perm (Fin n),
      (Function.support fun ξ => (Perm.sign σ : ℤ) * m (ξ + stair n ∘ σ) * G ξ).Finite
        := fun σ => by
    refine ((hf.preimage (Equiv.addRight (stair n ∘ σ)).injective.injOn)).subset fun ξ hξ => ?_
    intro h0
    refine hξ ?_
    change (Perm.sign σ : ℤ) * m (ξ + stair n ∘ σ) * G ξ = 0
    rw [show m (ξ + stair n ∘ σ) = 0 from h0, mul_zero, zero_mul]
  have h1 : ∀ σ : Perm (Fin n), (Perm.sign σ : ℤ) * ∑ᶠ η, m η * g (η + weight σ) =
        ∑ᶠ ξ, (Perm.sign σ : ℤ) * m (ξ + stair n ∘ σ) * G ξ := fun σ => by
    rw [← finsum_comp_equiv (Equiv.addRight (stair n ∘ σ)), mul_finsum]
    refine finsum_congr fun ξ => ?_
    have e : Equiv.addRight (stair n ∘ σ) ξ + weight σ = ξ + stair n := funext fun i => by
      change ξ i + ((σ i).val : ℤ) + ((i.val : ℤ) - (σ i).val) = ξ i + i.val
      ring
    rw [e, Equiv.coe_addRight, mul_assoc]
  have h2 : ∀ ξ, ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * m (ξ + stair n ∘ σ) * G ξ =
      ∑ τ : Perm (Fin n), (if ξ = Λ ∘ τ then (Perm.sign τ : ℤ) else 0) * G ξ := fun ξ => by
    rw [← sum_mul, ← sum_mul]
    exact congrArg (· * G ξ) (altSum_eq_orbitSum hm hΛ h ξ)
  rw [sum_congr rfl fun σ _ => h1 σ, ← finsum_sum_comm _ _ fun σ _ => hs σ, finsum_congr h2,
    finsum_sum_comm]
  · refine sum_congr rfl fun τ _ => ?_
    rw [finsum_eq_single _ (Λ ∘ τ) fun ξ hξ => by rw [ite_eq_right hξ, zero_mul], ite_eq_left rfl]
  · refine fun τ _ => (Set.finite_singleton (Λ ∘ τ)).subset fun ξ hξ => ?_
    by_contra h0
    refine hξ ?_
    change (if ξ = Λ ∘ τ then (Perm.sign τ : ℤ) else 0) * G ξ = 0
    rw [ite_eq_right (fun e : ξ = Λ ∘ τ => h0 e), zero_mul]

/-- **The alternating sums of a symmetric function** with finite support, tested on a function of
the value of a coweight. -/
theorem sum_test_eq {m : (Fin n → ℤ) → ℤ} (hf : (Function.support m).Finite)
    (hm : ∀ w (σ : Perm (Fin n)), m (w ∘ σ) = m w) {Λ : Fin n → ℤ} (hΛ : StrictAnti Λ)
    (h : ∀ ξ : Fin n → ℤ, StrictAnti ξ → altSum m ξ = if ξ = Λ then 1 else 0)
      (a : Fin n → ℤ) (g : ℤ → ℤ) :
    ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) *
        ∑ᶠ η, m η * g (Action.coval a η + Action.coval a (weight σ)) =
      ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) * g (Action.coval a (Λ ∘ τ + stair n)) := by
  have h1 := sum_test_fun_eq hf hm hΛ h fun ξ => g (Action.coval a ξ)
  simpa only [Action.coval_add] using h1

/-! ## §2  The character of an irreducible representation -/

theorem strictAnti_add_stair {ξ : Fin n → ℤ} (h : StrictAnti ξ) {i j : Fin n} (hij : i < j) :
    (ξ + stair n) j ≤ (ξ + stair n) i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have key : ∀ (k : ℕ) (hk : i + k < n), ξ ⟨i + k, hk⟩ + ((i + k : ℕ) : ℤ) ≤ ξ ⟨i, hi⟩
    + (i : ℤ) := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : ξ ⟨i + (k + 1), hk⟩ < ξ ⟨i + k, by omega⟩ :=
        h (Fin.lt_def.mpr (by simp only; omega))
      push_cast at h1 ⊢
      omega
  have hlt : i < j := hij
  have h1 := key (j - i) (by omega)
  simp only [show i + (j - i) = j by omega] at h1
  exact h1

theorem strictAnti_sub_stair {μ : Fin n → ℤ} (h : ∀ i j : Fin n, i < j → μ j ≤ μ i) :
    StrictAnti (μ - stair n) := fun i j hij => by
  have h1 := h i j hij
  have h2 : (i.val : ℤ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
  change μ j - (j.val : ℤ) < μ i - i.val
  omega

namespace Action

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M}

theorem Irreducible.finrank_highest (hA : A.Irreducible) {μ : Fin n → ℤ} {v : M}
    (hv : A.IsHighest μ v) (h0 : v ≠ 0) (ζ : Fin n → ℤ) :
    finrank ℂ (A.highest ⊤ ζ) = if ζ = μ then 1 else 0 := by
  split_ifs with h
  · subst h
    have h1 : A.highest ⊤ ζ = Submodule.span ℂ {v} := by
      refine le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ⟨Submodule.mem_top, hv⟩)
      by_cases hy0 : y = 0
      · rw [hy0]
        exact Submodule.zero_mem _
      · obtain ⟨-, c, hc⟩ := hA.highest_unique hv hy.2 h0 hy0
        exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    rw [h1, finrank_span_singleton h0]
  · have h1 : A.highest ⊤ ζ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
      by_contra hy0
      exact h (hA.highest_unique hv hy.2 h0 hy0).1
    rw [h1, finrank_bot]

/-- **The character of an irreducible representation** of highest weight `μ`, tested on a function
of the weights. -/
theorem Irreducible.sum_character_fun [FiniteDimensional ℂ M] (hA : A.Irreducible) {μ : Fin n → ℤ}
    {v : M} (hv : A.IsHighest μ v) (h0 : v ≠ 0) (g : (Fin n → ℤ) → ℤ) :
    ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) *
        ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) * g (η + weight σ) =
      ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) * g ((μ - stair n) ∘ τ + stair n) := by
  have htop : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  have hdom : ∀ i j : Fin n, i < j → μ j ≤ μ i := fun i j hij =>
    hv.dominant htop Submodule.mem_top h0 hij
  refine sum_test_fun_eq (m := fun η => (finrank ℂ (A.space ⊤ η) : ℤ)) ?_ (fun w σ => ?_)
    (strictAnti_sub_stair hdom) (fun ξ hξ => ?_) g
  · refine htop.finite_weights.subset fun η hη => ?_
    by_contra h1
    refine hη ?_
    have h2 : A.space ⊤ η = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => by
      by_contra hx0
      exact h1 ⟨x, hx, hx0⟩
    change ((finrank ℂ (A.space ⊤ η) : ℕ) : ℤ) = 0
    rw [h2, finrank_bot, Nat.cast_zero]
  · exact congrArg Nat.cast (htop.finrank_space_perm w σ)
  · have h1 := htop.finrank_highest (μ := ξ + stair n) fun i j hij => strictAnti_add_stair hξ hij
    rw [hA.finrank_highest hv h0] at h1
    have h3 : altSum (fun η => (finrank ℂ (A.space ⊤ η) : ℤ)) ξ = ∑ σ : Perm (Fin n),
        (Perm.sign σ : ℤ) * (finrank ℂ (A.space ⊤ (ξ + stair n - weight σ)) : ℤ) :=
      sum_congr rfl fun σ _ => by rw [add_stair_sub_weight]
    rw [h3, ← h1]
    by_cases h2 : ξ = μ - stair n
    · rw [ite_eq_left h2, ite_eq_left (by rw [h2, sub_add_cancel]), Nat.cast_one]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (by rw [← h3, add_sub_cancel_right]),
        Nat.cast_zero]

/-- **The character of an irreducible representation** of highest weight `μ`, tested on a function
of the value of a coweight. -/
theorem Irreducible.sum_character [FiniteDimensional ℂ M] (hA : A.Irreducible) {μ : Fin n → ℤ}
    {v : M} (hv : A.IsHighest μ v) (h0 : v ≠ 0) (a : Fin n → ℤ) (g : ℤ → ℤ) :
    ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) *
        ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) * g (coval a η + coval a (weight σ)) =
      ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) * g (coval a ((μ - stair n) ∘ τ + stair n)) := by
  have h1 := hA.sum_character_fun hv h0 fun ξ => g (coval a ξ)
  simpa only [coval_add] using h1

end Action

end

end VOA.TypeAWeyl
