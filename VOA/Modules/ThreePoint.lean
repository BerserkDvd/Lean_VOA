/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.FieldProductIterate
import VOA.Modules.WeakIntertwiner

/-!
# Three-point functions with a vector of a module

Let `Φ` be an intertwining operator of type `(B; P, A)`, `x` a vector of `A` and `π` a functional on
`B`.  The *three-point function* is the functional `f(b) = π(b(1)x) = ∑_n π(b₍ₙ₎x)` on `P`
(`WeakIntertwiner.block`).  Assume that `π` vanishes on the vectors `u₍ⱼ₎b₍ₙ₎x` for the modes `u₍ⱼ₎`
that raise the degree, and on the vectors `b₍ₙ₎u₍ⱼ₎x` for the modes that lower it.  Then for every
state `u` of weight `s ≥ 1` and every `k ≥ 1` the Jacobi identity gives

* `∑_i C(s − 1 + k, i) f(u₍ᵢ₋ₖ₎b) = χ f(b)`, if `u₍ₛ₋₁₎` acts on `π` by `χ`
  (`WeakIntertwiner.block_left`);
* `∑_i C(s − 1, i) f(u₍ᵢ₋ₖ₎b) = −(−1)^k χ f(b)`, if `u₍ₛ₋₁₎` acts on `x` by `χ`
  (`WeakIntertwiner.block_right`).

These are the Jacobi identities for the functions `z^{s−1+k}(z − 1)^{−k}` and `z^{s−1}(z − 1)^{−k}`.

**The solutions.**  A functional with the first relations, or with the second ones, is determined by
its values on vectors that span `P` modulo the products `u₍₋ₖ₎b`, `s, k ≥ 1`
(`WeakModule.C1Span.eq_zero`).  So if there are as many independent solutions as such vectors, every
solution is a combination of them (`WeakModule.C1Span.mem_span`).  Solutions with different weights
for the other relation are independent (`linearIndependent_of_characters`).  Together they give the
**selection rule**: the weight of a solution for the other relation is one of the weights of the
given solutions (`WeakModule.C1Span.selection`).

## Main declarations

* `WeakModule.Rel` — the relations, for the two rules `leftRule` and `rightRule`.
* `WeakModule.C1Span`, **`WeakModule.C1Span.eq_zero`**, `WeakModule.C1Span.mem_span`,
  **`WeakModule.C1Span.selection`**.
* `linearIndependent_of_characters`, `exists_character_eq`.
* `WeakIntertwiner.finite_support`, `WeakIntertwiner.block`, **`WeakIntertwiner.block_left`**,
  **`WeakIntertwiner.block_right`**.
-/

namespace VOA

open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  Simultaneous eigenvectors -/

/-- **Simultaneous eigenvectors with different characters are independent.** -/
theorem linearIndependent_of_characters {V X ι : Type*} [AddCommGroup V] [Module ℂ V]
    {O : X → End ℂ V} {F : ι → V} {χ : ι → X → ℂ} (h0 : ∀ S, F S ≠ 0)
    (hO : ∀ S x, O x (F S) = χ S x • F S) (hχ : Function.Injective χ) : LinearIndependent ℂ F := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ S hS => absurd hS (Finset.notMem_empty S)
  | insert a s ha ih =>
    intro c hc
    have h1 : ∀ S ∈ s, c S = 0 := by
      intro S hS
      obtain ⟨x, hx⟩ : ∃ x, χ S x ≠ χ a x := by
        by_contra h
        push Not at h
        exact ha (hχ (funext h) ▸ hS)
      have h2 : ∑ R ∈ s, (c R * (χ R x - χ a x)) • F R = 0 := by
        have h3 := congrArg (fun v => O x v - χ a x • v) hc
        simp only [Finset.sum_insert ha, map_add, map_smul, map_sum, hO, map_zero, smul_zero,
          sub_zero, smul_add, Finset.smul_sum] at h3
        rw [show c a • χ a x • F a = χ a x • c a • F a from smul_comm _ _ _,
          add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [mul_sub, sub_smul, mul_smul, mul_comm (c R) (χ a x), mul_smul]
      exact (mul_eq_zero.mp (ih _ h2 S hS)).resolve_right (sub_ne_zero.mpr hx)
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · rw [Finset.sum_insert ha, Finset.sum_eq_zero fun R hR => by rw [h1 R hR, zero_smul],
        add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (h0 S)
    · exact h1 S hS

/-- An eigenvector in the span of independent eigenvectors has one of their eigenvalues. -/
theorem exists_character_eq {V ι : Type*} [AddCommGroup V] [Module ℂ V] {O : End ℂ V} {F : ι → V}
    {χ : ι → ℂ} (hO : ∀ S, O (F S) = χ S • F S) (hF : LinearIndependent ℂ F) {f : V}
    (hf : f ∈ Submodule.span ℂ (Set.range F)) (h0 : f ≠ 0) {c : ℂ} (hc : O f = c • f) :
    ∃ S, χ S = c := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  by_contra h
  push Not at h
  refine h0 ?_
  have h1 : ∑ S ∈ a.support, (a S * (χ S - c)) • F S = 0 := by
    have h2 := sub_eq_zero.mpr hc
    rw [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, hO, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have h3 := linearIndependent_iff'.mp hF a.support _ h1
  refine Finset.sum_eq_zero fun S hS => ?_
  change a S • F S = 0
  rw [(mul_eq_zero.mp (h3 S hS)).resolve_right (sub_ne_zero.mpr (h S)), zero_smul]

variable {𝒱 ℬ M N : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup ℬ] [Module ℂ ℬ]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {W : VertexOperatorAlgebra 𝒱}

/-! ## §2  The relations and their solutions -/

/-- The rule for a fixed weight at infinity: the exponent `s − 1 + k`, and the factor `1`. -/
def leftRule : (ℕ → ℕ → ℕ) × (ℕ → ℂ) := (fun s k => s - 1 + k, fun _ => 1)

/-- The rule for a fixed weight at zero: the exponent `s − 1`, and the factor `−(−1)^k`. -/
def rightRule : (ℕ → ℕ → ℕ) × (ℕ → ℂ) := (fun s _ => s - 1, fun k => -(-1) ^ k)

namespace WeakModule

variable (P : WeakModule W ℬ)

/-- The operator `b ↦ ∑_i C(r, i) u₍ᵢ₋ₖ₎b`. -/
def binMode (r k : ℕ) (u : 𝒱) : End ℂ ℬ :=
  ∑ i ∈ range (r + 1), ((r.choose i : ℕ) : ℂ) • mode (P.YM u) (-(k : ℤ) + i)

theorem binMode_apply (r k : ℕ) (u : 𝒱) (b : ℬ) : P.binMode r k u b =
    ∑ i ∈ range (r + 1), ((r.choose i : ℕ) : ℂ) • mode (P.YM u) (-(k : ℤ) + i) b := by
  rw [binMode, LinearMap.sum_apply]
  rfl

/-- **The relations** of a three-point function with the weight `χ`, for one of the two rules and
the homogeneous states of a set `G`. -/
def Rel (G : Set 𝒱) (ρ : (ℕ → ℕ → ℕ) × (ℕ → ℂ)) (χ : 𝒱 → ℂ) (f : ℬ →ₗ[ℂ] ℂ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ u ∈ W.grading s, u ∈ G → ∀ k : ℕ, 1 ≤ k → ∀ b : ℬ,
    f (P.binMode (ρ.1 s k) k u b) = ρ.2 k * χ u * f b

/-- The solutions form a space. -/
def relSpace (G : Set 𝒱) (ρ : (ℕ → ℕ → ℕ) × (ℕ → ℂ)) (χ : 𝒱 → ℂ) : Submodule ℂ (ℬ →ₗ[ℂ] ℂ) where
  carrier := {f | P.Rel G ρ χ f}
  zero_mem' _ _ _ _ _ _ _ _ := by simp
  add_mem' hf hg s hs u hu hG k hk b := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf s hs u hu hG k hk b, hg s hs u hu hG k hk b,
      mul_add]
  smul_mem' c f hf s hs u hu hG k hk b := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf s hs u hu hG k hk b,
      smul_eq_mul, smul_eq_mul]
    ring

/-- **Vectors that span a graded module modulo the products** `u₍₋ₖ₎b` with homogeneous states
`u ∈ G` of positive weight, `k ≥ 1`. -/
structure C1Span (G : Set 𝒱) {J : Type*} (g : ℤ → Submodule ℂ ℬ) (v : J → ℬ) : Prop where
  shift : ∀ (s : ℤ), ∀ u ∈ W.grading s, ∀ (n d : ℤ), ∀ b ∈ g d,
    mode (P.YM u) n b ∈ g (d + s - n - 1)
  neg : ∀ d < 0, g d = ⊥
  top : ⨆ d, g d = ⊤
  span : ∀ d, g d ≤ Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ {y | ∃ s : ℕ, 1 ≤ s ∧
    ∃ u ∈ W.grading s, u ∈ G ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ d' : ℤ, d' + s + k - 1 = d ∧ ∃ b ∈ g d',
      mode (P.YM u) (-(k : ℤ)) b = y}

namespace C1Span

variable {P} {G : Set 𝒱} {J : Type*} {g : ℤ → Submodule ℂ ℬ} {v : J → ℬ} (hC : P.C1Span G g v)
  {ρ : (ℕ → ℕ → ℕ) × (ℕ → ℂ)} {χ : 𝒱 → ℂ}

include hC

/-- **A solution of the relations is determined by its values on the given vectors.** -/
theorem eq_zero {f : ℬ →ₗ[ℂ] ℂ} (hf : P.Rel G ρ χ f) (h0 : ∀ j, f (v j) = 0) : f = 0 := by
  have key : ∀ (e : ℕ), ∀ b ∈ g e, f b = 0 := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
    have ih' : ∀ d : ℤ, d < e → ∀ b ∈ g d, f b = 0 := by
      intro d hd b hb
      rcases lt_or_ge d 0 with h | h
      · rw [hC.neg d h, Submodule.mem_bot] at hb
        rw [hb, map_zero]
      · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h
        exact ih d (by exact_mod_cast hd) b hb
    have hle : g e ≤ LinearMap.ker f := by
      refine (hC.span e).trans (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
      · rintro _ ⟨j, rfl⟩
        exact h0 j
      · rintro _ ⟨s, hs, u, hu, hG, k, hk, d', hd, b, hb, rfl⟩
        have h1 := hf s hs u hu hG k hk b
        rw [ih' d' (by omega) b hb, mul_zero, binMode_apply, map_sum, Finset.sum_range_succ',
          Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.cast_zero, add_zero,
          Finset.sum_eq_zero fun i _ => ?_, zero_add] at h1
        · exact h1
        · rw [map_smul, ih' (d' + s - (-(k : ℤ) + (i + 1 : ℕ)) - 1) (by push_cast; omega) _
            (hC.shift s u hu _ d' b hb), smul_zero]
    exact fun b hb => hle hb
  refine LinearMap.ext fun b => ?_
  have hb : b ∈ ⨆ d, g d := hC.top ▸ Submodule.mem_top
  induction hb using Submodule.iSup_induction' with
  | mem d b hb =>
    rcases lt_or_ge d 0 with h | h
    · rw [hC.neg d h, Submodule.mem_bot] at hb
      rw [hb, map_zero, map_zero]
    · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact key d b hb
  | zero => rw [map_zero, map_zero]
  | add b c _ _ hb hc => rw [map_add, map_add, hb, hc]

/-- **Every solution is a combination of given independent solutions**, if there are as many of them
as vectors that span the module modulo the products. -/
theorem mem_span [Finite J] {ι : Type*} [Finite ι] {F : ι → ℬ →ₗ[ℂ] ℂ}
    (hF : ∀ S, P.Rel G ρ χ (F S)) (hli : LinearIndependent ℂ F) (hcard : Nat.card J ≤ Nat.card ι)
    {f : ℬ →ₗ[ℂ] ℂ} (hf : P.Rel G ρ χ f) : f ∈ Submodule.span ℂ (Set.range F) := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite ι
  let R := P.relSpace G ρ χ
  let ev : R →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun f j => f.1 (v j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    exact Subtype.ext (hC.eq_zero f.2 fun j => congrFun hf j)
  have hfin : FiniteDimensional ℂ R := Module.Finite.of_injective ev hev
  let F' : ι → R := fun S => ⟨F S, hF S⟩
  have hli' : LinearIndependent ℂ F' := LinearIndependent.of_comp R.subtype hli
  have h1 : Fintype.card ι ≤ Module.finrank ℂ R := hli'.fintype_card_le_finrank
  have h2 : Module.finrank ℂ R ≤ Fintype.card J := by
    refine (LinearMap.finrank_le_finrank_of_injective hev).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have h3 := hli'.span_eq_top_of_card_eq_finrank' (by omega)
  have h4 : (⟨f, hf⟩ : R) ∈ Submodule.span ℂ (Set.range F') := h3 ▸ Submodule.mem_top
  have h5 := Submodule.mem_map_of_mem (f := R.subtype) h4
  rw [Submodule.map_span, ← Set.range_comp] at h5
  exact h5

/-- **The selection rule.**  Let as many solutions `F_S` of the relations for one rule be given as
there are vectors that span the module modulo the products, and let `F_S` satisfy the relations for
the other rule with the weights `χ'_S`, which are different.  If a solution `f ≠ 0` is an
eigenvector of the operator of one state `u` for the other rule, its eigenvalue is `χ'_S(u)` for one
of the `S`. -/
theorem selection [Finite J] {ι : Type*} [Finite ι] {F : ι → ℬ →ₗ[ℂ] ℂ}
    (hF : ∀ S, P.Rel G ρ χ (F S)) (h0 : ∀ S, F S ≠ 0) {ρ' : (ℕ → ℕ → ℕ) × (ℕ → ℂ)}
    (hρ' : ρ'.2 1 ≠ 0) {χ' : ι → 𝒱 → ℂ} (hF' : ∀ S, P.Rel Set.univ ρ' (χ' S) (F S))
    (hχ' : ∀ S S', (∀ s : ℕ, 1 ≤ s → ∀ u ∈ W.grading s, χ' S u = χ' S' u) → S = S')
    (hcard : Nat.card J ≤ Nat.card ι) {f : ℬ →ₗ[ℂ] ℂ} (hf : P.Rel G ρ χ f) (hf0 : f ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {u : 𝒱} (hu : u ∈ W.grading s) {c : ℂ}
    (hc : ∀ b, f (P.binMode (ρ'.1 s 1) 1 u b) = ρ'.2 1 * c * f b) : ∃ S, χ' S u = c := by
  have hO : ∀ (S : ι) (x : {x : ℕ × 𝒱 // 1 ≤ x.1 ∧ x.2 ∈ W.grading x.1}),
      (P.binMode (ρ'.1 x.1.1 1) 1 x.1.2).dualMap (F S) = (ρ'.2 1 * χ' S x.1.2) • F S :=
    fun S x => LinearMap.ext fun b => hF' S x.1.1 x.2.1 x.1.2 x.2.2 trivial 1 le_rfl b
  have hli : LinearIndependent ℂ F := linearIndependent_of_characters
    (O := fun x : {x : ℕ × 𝒱 // 1 ≤ x.1 ∧ x.2 ∈ W.grading x.1} =>
      (P.binMode (ρ'.1 x.1.1 1) 1 x.1.2).dualMap)
    (χ := fun S x => ρ'.2 1 * χ' S x.1.2) h0 hO fun S S' h => hχ' S S' fun s hs u hu =>
      mul_left_cancel₀ hρ' (congrFun h ⟨(s, u), hs, hu⟩)
  obtain ⟨S, hS⟩ := exists_character_eq (fun S => hO S ⟨(s, u), hs, hu⟩) hli
    (hC.mem_span hF hli hcard hf) hf0 (c := ρ'.2 1 * c) (LinearMap.ext hc)
  exact ⟨S, mul_left_cancel₀ hρ' hS⟩

end C1Span

end WeakModule

/-! ## §3  Three-point functions -/

namespace WeakIntertwiner

variable {P : WeakModule W ℬ} {A : WeakModule W M} {B : WeakModule W N} (Φ : WeakIntertwiner P A B)
  (π : N →ₗ[ℂ] ℂ) (x : M)

/-- **The three-point function** `b ↦ ∑_n π(b₍ₙ₎x)`, if only finitely many terms are different from
zero. -/
def block (hfin : ∀ b, (Function.support fun n : ℤ => π (Φ.act b n x)).Finite) : ℬ →ₗ[ℂ] ℂ where
  toFun b := ∑ᶠ n : ℤ, π (Φ.act b n x)
  map_add' b c := by
    rw [← finsum_add_distrib (hfin b) (hfin c)]
    refine finsum_congr fun n => ?_
    rw [map_add, Pi.add_apply, LinearMap.add_apply, map_add]
  map_smul' c b := by
    rw [RingHom.id_apply, smul_finsum' _ (hfin b)]
    refine finsum_congr fun n => ?_
    rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, map_smul]

/-- If for every homogeneous vector the functional sees only one of its modes, the three-point
function is defined. -/
theorem finite_support {g : ℤ → Submodule ℂ ℬ} (htop : ⨆ d, g d = ⊤)
    (h : ∀ d, ∀ b ∈ g d, ∃ k₀ : ℤ, ∀ k ≠ k₀, π (Φ.act b k x) = 0) (b : ℬ) :
    (Function.support fun k : ℤ => π (Φ.act b k x)).Finite := by
  have hb : b ∈ ⨆ d, g d := htop ▸ Submodule.mem_top
  induction hb using Submodule.iSup_induction' with
  | mem d b hb =>
    obtain ⟨k₀, hk⟩ := h d b hb
    exact (Set.finite_singleton k₀).subset fun k hk' => by_contra fun h0 => hk' (hk k h0)
  | zero => simp
  | add b c _ _ hb hc =>
    refine (hb.union hc).subset fun k hk => ?_
    by_contra h0
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h0
    refine hk ?_
    change π (Φ.act (b + c) k x) = 0
    rw [map_add, Pi.add_apply, LinearMap.add_apply, map_add, h0.1, h0.2, add_zero]

variable {Φ π x} (hfin : ∀ b, (Function.support fun n : ℤ => π (Φ.act b n x)).Finite)

/-- The three-point function of a vector of which the functional sees only one mode. -/
theorem block_of_unique {b : ℬ} (k₀ : ℤ) (h : ∀ k ≠ k₀, π (Φ.act b k x) = 0) :
    Φ.block π x hfin b = π (Φ.act b k₀ x) := finsum_eq_single _ k₀ h

theorem block_apply (b : ℬ) : Φ.block π x hfin b = ∑ᶠ n : ℤ, π (Φ.act b n x) := rfl

/-- The sum of the three-point functions of the vectors `u₍ᵢ₋ₖ₎b`. -/
theorem block_binMode (r k : ℕ) (u : 𝒱) (b : ℬ) (c : ℤ) :
    Φ.block π x hfin (P.binMode r k u b) = ∑ᶠ n : ℤ, ∑ i ∈ range (r + 1),
      ((r.choose i : ℕ) : ℂ) * π (Φ.act (mode (P.YM u) (-(k : ℤ) + i) b) (n + c - i) x) := by
  have h1 : ∀ i ∈ range (r + 1), (Function.support fun n : ℤ => ((r.choose i : ℕ) : ℂ) *
      π (Φ.act (mode (P.YM u) (-(k : ℤ) + i) b) (n + c - i) x)).Finite := fun i _ => by
    refine ((hfin (mode (P.YM u) (-(k : ℤ) + i) b)).preimage
      ((Equiv.addRight (c - i : ℤ)).injective.injOn)).subset fun n hn h0 => hn ?_
    have h0' : π (Φ.act (mode (P.YM u) (-(k : ℤ) + i) b) (n + (c - i)) x) = 0 := h0
    change _ * π (Φ.act (mode (P.YM u) (-(k : ℤ) + i) b) (n + c - i) x) = 0
    rw [add_sub_assoc, h0', mul_zero]
  rw [finsum_sum_comm _ _ h1, P.binMode_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_finsum, block_apply]
  congr 1
  refine (finsum_comp_equiv (Equiv.addRight (c - i : ℤ))).symm.trans (finsum_congr fun n => ?_)
  rw [Equiv.coe_addRight, add_sub_assoc]

/-- The Jacobi identity for the function `z^r (z − 1)^{−k}`, under a functional: the sum over the
binomial coefficients is a finite sum of products with the modes of the state. -/
theorem jacobi_pow (Φ : WeakIntertwiner P A B) (π : N →ₗ[ℂ] ℂ) (x : M) (r k : ℕ) (u : 𝒱) (b : ℬ)
    (n : ℤ) : ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I →
      ∑ i ∈ range (r + 1), ((r.choose i : ℕ) : ℂ) *
        π (Φ.act (mode (P.YM u) (-(k : ℤ) + i) b) (n + r - i) x) =
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz (-(k : ℤ)) i) *
        (π (mode (B.YM u) (-(k : ℤ) + r - i) (Φ.act b (n + i) x)) -
          (-1) ^ k * π (Φ.act b (-(k : ℤ) + n - i) (mode (A.YM u) (r + i) x))) := by
  obtain ⟨I₀, h⟩ := Φ.jacobi u b x (-(k : ℤ)) r n
  refine ⟨I₀, fun I hI => ?_⟩
  have h1 := congrArg π (h I hI (max I₀ (r + 1)) (le_max_left _ _))
  rw [map_sum, map_sum] at h1
  have hk : negOnePow (-(k : ℤ)) = (-1 : ℂ) ^ k := by
    rw [← negOnePow_natCast, negOnePow, negOnePow]
    simp only [even_neg]
  refine Eq.trans ?_ (h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  · refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_subset
      (Finset.range_mono (le_max_right I₀ (r + 1))) fun i _ hi => ?_)
    · rw [map_smul, smul_eq_mul, cbz_apply_nonneg _ (Int.natCast_nonneg i), Int.toNat_natCast,
        gBinom_natCast_eq_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), add_comm n]
    · rw [cbz_apply_nonneg _ (Int.natCast_nonneg i), Int.toNat_natCast,
        FieldProductIterate.gBinom_natCast_eq_zero (by simpa using hi), zero_smul, map_zero]
  · rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, hk]

variable {s : ℕ} {u : 𝒱} {c : ℂ}
  (h1 : ∀ j : ℤ, j < s - 1 → ∀ (b : ℬ) (n : ℤ), π (mode (B.YM u) j (Φ.act b n x)) = 0)
  (h2 : ∀ j : ℤ, s ≤ j → ∀ (b : ℬ) (n : ℤ), π (Φ.act b n (mode (A.YM u) j x)) = 0)

include h1 h2

/-- **The relations with a fixed weight at infinity**: let the state `u` of weight `s` act on `π` by
the scalar `c`. -/
theorem block_left (hs : 1 ≤ s) (h3 : ∀ (b : ℬ) (n : ℤ),
    π (mode (B.YM u) (s - 1) (Φ.act b n x)) = c * π (Φ.act b n x)) (k : ℕ) (hk : 1 ≤ k) (b : ℬ) :
    Φ.block π x hfin (P.binMode (leftRule.1 s k) k u b) =
      leftRule.2 k * c * Φ.block π x hfin b := by
  change Φ.block π x hfin (P.binMode (s - 1 + k) k u b) = 1 * c * _
  rw [block_binMode hfin _ _ _ _ ((s - 1 + k : ℕ) : ℤ), one_mul, block_apply, mul_finsum]
  refine finsum_congr fun n => ?_
  obtain ⟨I₀, h⟩ := jacobi_pow Φ π x (s - 1 + k) k u b n
  rw [h (I₀ + 1) (Nat.le_succ _), Finset.sum_eq_single 0 (fun i _ hi => ?_)
    fun hn => absurd (Finset.mem_range.mpr (Nat.succ_pos I₀)) hn]
  · rw [h2 _ (by push_cast [Nat.cast_sub hs]; omega), Nat.cast_zero, cbz_zero, pow_zero, one_mul,
      one_mul, mul_zero, sub_zero, add_zero, sub_zero,
      show -(k : ℤ) + ((s - 1 + k : ℕ) : ℤ) = s - 1 by push_cast [Nat.cast_sub hs]; ring, h3]
  · rw [h1 _ (by push_cast [Nat.cast_sub hs]; omega), h2 _ (by push_cast [Nat.cast_sub hs]; omega),
      mul_zero, sub_zero, mul_zero]

/-- **The relations with a fixed weight at zero**: let the state `u` of weight `s` act on `x` by the
scalar `c`. -/
theorem block_right (hs : 1 ≤ s) (h3 : ∀ (b : ℬ) (n : ℤ),
    π (Φ.act b n (mode (A.YM u) (s - 1) x)) = c * π (Φ.act b n x)) (k : ℕ) (hk : 1 ≤ k) (b : ℬ) :
    Φ.block π x hfin (P.binMode (rightRule.1 s k) k u b) =
      rightRule.2 k * c * Φ.block π x hfin b := by
  change Φ.block π x hfin (P.binMode (s - 1) k u b) = -(-1) ^ k * c * _
  rw [block_binMode hfin _ _ _ _ ((s - 1 : ℕ) : ℤ), block_apply, mul_finsum]
  refine Eq.trans (finsum_congr fun n => ?_) (finsum_comp_equiv (Equiv.addRight (-(k : ℤ)))
    (f := fun n => -(-1) ^ k * c * π (Φ.act b n x)))
  obtain ⟨I₀, h⟩ := jacobi_pow Φ π x (s - 1) k u b n
  rw [h (I₀ + 1) (Nat.le_succ _), Finset.sum_eq_single 0 (fun i _ hi => ?_)
    fun hn => absurd (Finset.mem_range.mpr (Nat.succ_pos I₀)) hn]
  · rw [h1 _ (by push_cast [Nat.cast_sub hs]; omega), Nat.cast_zero, cbz_zero, pow_zero,
      one_mul, one_mul, add_zero, sub_zero, zero_sub, Equiv.coe_addRight,
      show ((s - 1 : ℕ) : ℤ) = s - 1 by push_cast [Nat.cast_sub hs]; ring, h3,
        add_comm (-(k : ℤ)) n]
    ring
  · rw [h1 _ (by push_cast [Nat.cast_sub hs]; omega), h2 _ (by push_cast [Nat.cast_sub hs]; omega),
      mul_zero, sub_zero, mul_zero]

end WeakIntertwiner

end

end VOA
