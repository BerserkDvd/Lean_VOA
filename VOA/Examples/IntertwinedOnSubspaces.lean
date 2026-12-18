/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.Sl2SemiInfiniteNormalOrder
import VOA.Examples.Sl2CosetConcreteTranslation

/-!
# States whose modes are intertwined on a graded family of subspaces

Let `V` and `V'` be super vertex algebras with translation operators, let `f` be a linear map
from the space of `V` to the space of `V'`, and let `B k`, `k ∈ ℤ`, be subspaces of the space
of `V`.  A state `a` of `V` is *intertwined of weight `d`* if, for every `n` and `k`,

  `a₍ₙ₎ (B k) ⊆ B (k + d − n − 1)`  and  `f (a₍ₙ₎x) = (f a)₍ₙ₎(f x)` for `x ∈ B k`.

Nothing is assumed about `f` outside the `B k`, and the `B k` need not be a grading: the
statement is used for a map that is compatible with the products only on a subalgebra.

The intertwined states of weight `d` form a subspace (`intertwinedOn`).  The vacuum is
intertwined of weight zero (`vacuum_mem`).  If the vacuum lies in some `B k₀` and `f` preserves
the vacuum, the translate of an intertwined state of weight `d` is intertwined of weight `d + 1`
(`T_mem`), by the formula for the modes of a translated state.  If moreover `a` is even with
even image, the normal ordered product `a₍₋₁₎b` of intertwined states of weights `d` and `e` is
intertwined of weight `d + e` (`normal_mem`), by the formula for the modes of a normal ordered
product, a locally finite sum of products of two modes.  Hence so is every state `a₍₋ⱼ₋₁₎b`, of
weight `d + e + j` (`neg_mode_mem`).  So the words in the creation modes of even intertwined
states, applied to the vacuum, are intertwined.

## Main declarations

* `GradedIntertwined.intertwinedOn` — the subspace of the intertwined states of a weight.
* `GradedIntertwined.vacuum_mem`, `T_mem`, `normal_mem`, `neg_mode_mem` — its closure
  properties.
* `GradedIntertwined.mem_of_mem`, `map_T` — an intertwined state lies in the family, and `f`
  commutes with the translations on the intertwined states.
-/

namespace VOA.GradedIntertwined

open Sl2SemiInfinite
open Module (End)

universe u v
variable {𝒱 : Type u} {𝒱' : Type v} [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup 𝒱']
  [Module ℂ 𝒱']

theorem coeff_eq_mode (A : FormalDist (End ℂ 𝒱)) (k : ℤ) : A k = mode A (-k - 1) := by
  rw [mode_apply, show -(-k - 1) - 1 = k by ring]

theorem finsum_mem_of {ι X : Type*} [AddCommGroup X] [Module ℂ X] (p : Submodule ℂ X)
    (F : ι → X) (hF : ∀ i, F i ∈ p) : (∑ᶠ i, F i) ∈ p := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    exact Submodule.sum_mem _ fun i _ => hF i
  · rw [finsum_of_infinite_support h]
    exact Submodule.zero_mem _

variable (V : SuperVertexAlgebra 𝒱) (V' : SuperVertexAlgebra 𝒱') (f : 𝒱 →ₗ[ℂ] 𝒱')
  (B : ℤ → Submodule ℂ 𝒱)

/-- **The intertwined states of weight `d`**: the states `a` whose modes `a₍ₙ₎` take `B k` to
`B (k + d − n − 1)` and are intertwined by `f` on the `B k`. -/
def intertwinedOn (d : ℤ) : Submodule ℂ 𝒱 where
  carrier := {a | ∀ (n k : ℤ) (x : 𝒱), x ∈ B k → mode (V.Y a) n x ∈ B (k + d - n - 1) ∧
    f (mode (V.Y a) n x) = mode (V'.Y (f a)) n (f x)}
  add_mem' := by
    intro a b ha hb n k x hx
    obtain ⟨h1, h2⟩ := ha n k x hx
    obtain ⟨h3, h4⟩ := hb n k x hx
    simp only [map_add, mode_add, LinearMap.add_apply]
    exact ⟨Submodule.add_mem _ h1 h3, by rw [h2, h4]⟩
  zero_mem' := by
    intro n k x _
    simp only [map_zero, mode_zero, LinearMap.zero_apply]
    exact ⟨Submodule.zero_mem _, trivial⟩
  smul_mem' := by
    intro c a ha n k x hx
    obtain ⟨h1, h2⟩ := ha n k x hx
    simp only [map_smul, mode_smul, LinearMap.smul_apply]
    exact ⟨Submodule.smul_mem _ c h1, by rw [h2]⟩

variable {V V' f B}

theorem mem_intertwinedOn {d : ℤ} {a : 𝒱} : a ∈ intertwinedOn V V' f B d ↔
    ∀ (n k : ℤ) (x : 𝒱), x ∈ B k → mode (V.Y a) n x ∈ B (k + d - n - 1) ∧
      f (mode (V.Y a) n x) = mode (V'.Y (f a)) n (f x) := Iff.rfl

/-- The vacuum is intertwined, of weight zero. -/
theorem vacuum_mem (hvac : f V.vacuum = V'.vacuum) : V.vacuum ∈ intertwinedOn V V' f B 0 := by
  intro n k x hx
  rw [hvac, mode_apply, mode_apply, DSMor.Y_vacuum_applySVA, DSMor.Y_vacuum_applySVA]
  by_cases h : -n - 1 = 0
  · rw [ite_eq_left h, ite_eq_left h, show k + 0 - n - 1 = k by omega]
    exact ⟨hx, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h, map_zero]
    exact ⟨Submodule.zero_mem _, rfl⟩

/-- An intertwined state of weight `d` lies in `B (k₀ + d)`, if the vacuum lies in `B k₀`. -/
theorem mem_of_mem {k₀ : ℤ} (hB : V.vacuum ∈ B k₀) {d : ℤ} {a : 𝒱}
    (ha : a ∈ intertwinedOn V V' f B d) : a ∈ B (k₀ + d) := by
  have h := (ha (-1) k₀ V.vacuum hB).1
  rwa [(V.creation a).1, show k₀ + d - -1 - 1 = k₀ + d by ring] at h

/-- The map commutes with the translations on the intertwined states. -/
theorem map_T (H : TranslationCovariant V) (H' : TranslationCovariant V') {k₀ : ℤ}
    (hB : V.vacuum ∈ B k₀) (hvac : f V.vacuum = V'.vacuum) {d : ℤ} {a : 𝒱}
    (ha : a ∈ intertwinedOn V V' f B d) : f (H.T a) = H'.T (f a) := by
  have h := (ha (-2) k₀ V.vacuum hB).2
  rw [mode_apply, mode_apply, hvac, show -(-2 : ℤ) - 1 = 1 by norm_num] at h
  rw [Sl2CosetConcrete.translation_vacuum_coefficient H a,
    Sl2CosetConcrete.translation_vacuum_coefficient H' (f a)]
  exact h

/-- **The translate of an intertwined state** is intertwined, of weight one more. -/
theorem T_mem (H : TranslationCovariant V) (H' : TranslationCovariant V') {k₀ : ℤ}
    (hB : V.vacuum ∈ B k₀) (hvac : f V.vacuum = V'.vacuum) {d : ℤ} {a : 𝒱}
    (ha : a ∈ intertwinedOn V V' f B d) : H.T a ∈ intertwinedOn V V' f B (d + 1) := by
  intro n k x hx
  obtain ⟨h1, h2⟩ := ha (n - 1) k x hx
  rw [map_T H H' hB hvac ha, Sl2CosetConcrete.translation_mode H a n,
    Sl2CosetConcrete.translation_mode H' (f a) n, LinearMap.smul_apply, LinearMap.smul_apply,
    map_zsmul, h2, show k + (d + 1) - n - 1 = k + d - (n - 1) - 1 by ring]
  exact ⟨zsmul_mem h1 _, rfl⟩

/-- **The normal ordered product of two intertwined states**, the first of them even with
even image, is intertwined, and the weights add. -/
theorem normal_mem (H : TranslationCovariant V) (H' : TranslationCovariant V') {k₀ : ℤ}
    (hB : V.vacuum ∈ B k₀) {d e : ℤ} {a b : 𝒱}
    (ha : a ∈ intertwinedOn V V' f B d) (hb : b ∈ intertwinedOn V V' f B e)
    (hpa : a ∈ V.parity 0) {q : ZMod 2} (hpb : b ∈ V.parity q) (hfa : f a ∈ V'.parity 0)
    {q' : ZMod 2} (hfb : f b ∈ V'.parity q') :
    mode (V.Y a) (-1) b ∈ intertwinedOn V V' f B (d + e) := by
  have hbB : b ∈ B (k₀ + e) := mem_of_mem hB hb
  have hab : f (mode (V.Y a) (-1) b) = mode (V'.Y (f a)) (-1) (f b) := (ha (-1) _ b hbB).2
  intro n k x hx
  rw [hab, TranslationCovariant.normal_product_mode H hpa hpb n x,
    TranslationCovariant.normal_product_mode H' hfa hfb n (f x), koszul_zero_left,
    koszul_zero_left]
  have key : ∀ m : ℤ, normalOrderedε 1 (V.Y a) (V.Y b) m (-n - 1 - m) x ∈ B (k + (d + e) - n - 1) ∧
      f (normalOrderedε 1 (V.Y a) (V.Y b) m (-n - 1 - m) x) =
        normalOrderedε 1 (V'.Y (f a)) (V'.Y (f b)) m (-n - 1 - m) (f x) := by
    intro m
    rw [normalOrderedε_apply, normalOrderedε_apply]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm, ite_eq_left hm, Module.End.mul_apply, Module.End.mul_apply,
        coeff_eq_mode (V.Y a) m, coeff_eq_mode (V.Y b) (-n - 1 - m),
        coeff_eq_mode (V'.Y (f a)) m, coeff_eq_mode (V'.Y (f b)) (-n - 1 - m)]
      obtain ⟨h1, h2⟩ := hb (-(-n - 1 - m) - 1) k x hx
      obtain ⟨h3, h4⟩ := ha (-m - 1) _ _ h1
      rw [h4, h2]
      refine ⟨?_, rfl⟩
      rwa [show k + e - (-(-n - 1 - m) - 1) - 1 + d - (-m - 1) - 1 = k + (d + e) - n - 1 by ring]
        at h3
    · rw [ite_eq_right hm, ite_eq_right hm, one_smul, one_smul, Module.End.mul_apply,
        Module.End.mul_apply, coeff_eq_mode (V.Y a) m, coeff_eq_mode (V.Y b) (-n - 1 - m),
        coeff_eq_mode (V'.Y (f a)) m, coeff_eq_mode (V'.Y (f b)) (-n - 1 - m)]
      obtain ⟨h1, h2⟩ := ha (-m - 1) k x hx
      obtain ⟨h3, h4⟩ := hb (-(-n - 1 - m) - 1) _ _ h1
      rw [h4, h2]
      refine ⟨?_, rfl⟩
      rwa [show k + d - (-m - 1) - 1 + e - (-(-n - 1 - m) - 1) - 1 = k + (d + e) - n - 1 by ring]
        at h3
  refine ⟨finsum_mem_of _ _ fun m => (key m).1, ?_⟩
  rw [map_finsum f (normalOrderedε_diag_support_finite 1 (TensorVA.isField_superY V a)
    (TensorVA.isField_superY V b) (-n - 1) x)]
  exact finsum_congr fun m => (key m).2

/-- **A creation mode of an intertwined state on an intertwined state**: the state
`a₍₋ⱼ₋₁₎b` is intertwined, of weight `d + e + j`. -/
theorem neg_mode_mem (H : TranslationCovariant V) (H' : TranslationCovariant V') {k₀ : ℤ}
    (hB : V.vacuum ∈ B k₀) (hvac : f V.vacuum = V'.vacuum) {e : ℤ}
    {b : 𝒱} (hb : b ∈ intertwinedOn V V' f B e) {q : ZMod 2} (hpb : b ∈ V.parity q)
    {q' : ZMod 2} (hfb : f b ∈ V'.parity q') : ∀ (j : ℕ) {d : ℤ} {a : 𝒱},
    a ∈ intertwinedOn V V' f B d → a ∈ V.parity 0 → f a ∈ V'.parity 0 →
      mode (V.Y a) (-(j : ℤ) - 1) b ∈ intertwinedOn V V' f B (d + e + j)
  | 0, d, a, ha, hpa, hfa => by
    rw [Nat.cast_zero, neg_zero, zero_sub, add_zero]
    exact normal_mem H H' hB ha hb hpa hpb hfa hfb
  | j + 1, d, a, ha, hpa, hfa => by
    have hTa := T_mem H H' hB hvac ha
    have hfT : f (H.T a) ∈ V'.parity 0 := by
      rw [map_T H H' hB hvac ha]
      exact H'.T_mem_parity hfa
    have ih := neg_mode_mem H H' hB hvac hb hpb hfb j hTa (H.T_mem_parity hpa) hfT
    rw [Sl2CosetConcrete.translation_mode H a, LinearMap.smul_apply] at ih
    have e1 : (-(-(j : ℤ) - 1)) • mode (V.Y a) (-(j : ℤ) - 1 - 1) b =
        ((j : ℂ) + 1) • mode (V.Y a) (-((j + 1 : ℕ) : ℤ) - 1) b := by
      rw [show -(-(j : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show -(j : ℤ) - 1 - 1 = -((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
        ← Int.cast_smul_eq_zsmul ℂ]
      push_cast
      rfl
    rw [e1] at ih
    have hne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h2 := Submodule.smul_mem _ ((j : ℂ) + 1)⁻¹ ih
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
    rwa [show d + 1 + e + (j : ℤ) = d + e + ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h2

end VOA.GradedIntertwined
