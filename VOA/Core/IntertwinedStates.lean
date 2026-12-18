/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.Borcherds
import VOA.Core.SuperBorcherds

/-!
# States intertwined by a linear map from a VOA into a super near-VOA

Let `V` be a VOA on `X`, let `W` be a super near-VOA on `Y`, and let `f : X →ₗ[ℂ] Y` be a
linear map.  A state `a` of `V` is *intertwined* by `f` if

  `f (a₍ₙ₎x) = (f a)₍ₙ₎(f x)`  for all `n : ℤ` and `x : X`.

The intertwined states form a subspace, `SuperNearVOA.intertwinedStates V W f`.  If `f a` is
even, the Jacobi identities of `V` and of `W` show that every product `a₍ₗ₎b` of two intertwined
states is intertwined (`intertwinedStates_product`).  So a linear map with even image that
preserves the vacuum and intertwines the modes of a generating family of states preserves all
products (`intertwinedStates_eq_top`).

This is the version with a super near-VOA target of `LeeYangShortcut.intertwinedStates_product`
of `Examples.LeeYangShortcutVirasoro`, whose target is a VOA.

## Main declarations

* `VertexOperatorAlgebra.smul_smul_eq_finsum`, `SuperNearVOA.smul_smul_eq_finsum` — the iterate
  formula, the `m = 0` case of the Jacobi identity.
* `SuperNearVOA.intertwinedStates` — the subspace of intertwined states.
* `SuperNearVOA.intertwinedStates_product` — it is closed under products.
* `SuperNearVOA.intertwinedStates_eq_top` — the generators criterion.
-/

namespace VOA

universe u v

variable {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-! ## §1  The iterate formula -/

/-- **The iterate formula** of a VOA, the `m = 0` case of the Jacobi identity:
`(a₍ₗ₎b)₍ₙ₎x = ∑ᵢ (−1)ⁱ C(l, i) (a₍ₗ₋ᵢ₎(b₍ₙ₊ᵢ₎x) − (−1)ˡ b₍ₗ₊ₙ₋ᵢ₎(a₍ᵢ₎x))`. -/
theorem VertexOperatorAlgebra.smul_smul_eq_finsum (V : VertexOperatorAlgebra X) (a b x : X)
    (l n : ℤ) :
    V.smul (V.smul a l b) n x = ∑ᶠ i : ℤ, (negOnePow i * cbz l i) •
      (V.smul a (l - i) (V.smul b (n + i) x)
        - negOnePow l • V.smul b (l + n - i) (V.smul a i x)) := by
  have h := V.jacobi a b x l 0 n
  conv_rhs at h =>
    rw [finsum_eq_single _ (0 : ℤ)
      (fun i hi => by rw [cbz_zero_left, ite_eq_right hi, zero_smul])]
  simp only [cbz_zero_left, ite_true, one_smul, add_zero, zero_add, sub_zero] at h
  exact h.symm

/-- The terms of the iterate formula of a VOA have finite support. -/
theorem VertexOperatorAlgebra.iterate_hasFiniteSupport (V : VertexOperatorAlgebra X) (a b x : X)
    (l n : ℤ) :
    (Function.support fun i : ℤ => (negOnePow i * cbz l i) •
      (V.smul a (l - i) (V.smul b (n + i) x)
        - negOnePow l • V.smul b (l + n - i) (V.smul a i x))).Finite := by
  obtain ⟨N0, h0⟩ := V.toPreVertexAlgebra.smul_eventually_zero b x
  obtain ⟨N1, h1⟩ := V.toPreVertexAlgebra.smul_eventually_zero a x
  refine (Set.finite_Icc 0 (max (N0 - n) N1)).subset ?_
  intro i hi
  rw [Function.mem_support] at hi
  refine ⟨not_lt.mp fun h => hi ?_, not_lt.mp fun h => hi ?_⟩
  · rw [cbz_apply_neg l h, mul_zero, zero_smul]
  · rw [h0 (n + i) (by omega), h1 i (by omega), PreVertexAlgebra.smul_zero_right,
      PreVertexAlgebra.smul_zero_right, smul_zero, sub_zero, smul_zero]

namespace SuperNearVOA

/-- Mode products of a super near-VOA are additive in the state. -/
theorem smul_add_leftε (W : SuperNearVOA Y) (a b : Y) (n : ℤ) (y : Y) :
    W.smul (a + b) n y = W.smul a n y + W.smul b n y := by
  simp only [SuperVertexAlgebra.smul_def, map_add, mode_add, LinearMap.add_apply]

/-- Mode products of a super near-VOA are homogeneous in the state. -/
theorem smul_smul_leftε (W : SuperNearVOA Y) (c : ℂ) (a : Y) (n : ℤ) (y : Y) :
    W.smul (c • a) n y = c • W.smul a n y := by
  simp only [SuperVertexAlgebra.smul_def, map_smul, mode_smul, LinearMap.smul_apply]

/-- The vertex operator of the vacuum of a super near-VOA. -/
theorem smul_vacuum_leftε (W : SuperNearVOA Y) (n : ℤ) (y : Y) :
    W.smul W.vacuum n y = if n = -1 then y else 0 := by
  rw [SuperVertexAlgebra.smul_def, W.vacuum_Y, mode_one]
  split_ifs
  · rw [Module.End.one_apply]
  · rw [LinearMap.zero_apply]

/-- **The iterate formula** of a super near-VOA for an even first state, the `m = 0` case of
the Jacobi identity. -/
theorem smul_smul_eq_finsum (W : SuperNearVOA Y) {a b : Y} (ha : a ∈ W.parity 0) {q : ZMod 2}
    (hb : b ∈ W.parity q) (y : Y) (l n : ℤ) :
    W.smul (W.smul a l b) n y = ∑ᶠ i : ℤ, (negOnePow i * cbz l i) •
      (W.smul a (l - i) (W.smul b (n + i) y)
        - negOnePow l • W.smul b (l + n - i) (W.smul a i y)) := by
  have h := superJacobi_even_left W ha hb y l 0 n
  conv_rhs at h =>
    rw [finsum_eq_single _ (0 : ℤ)
      (fun i hi => by rw [cbz_zero_left, ite_eq_right hi, zero_smul])]
  simp only [cbz_zero_left, ite_true, one_smul, add_zero, zero_add, sub_zero] at h
  exact h.symm

/-! ## §2  Intertwined states -/

/-- **The states intertwined by `f`**: the states `a` of the VOA `V` with
`f (a₍ₙ₎x) = (f a)₍ₙ₎(f x)` in the super near-VOA `W`, for all `n` and `x`. -/
def intertwinedStates (V : VertexOperatorAlgebra X) (W : SuperNearVOA Y) (f : X →ₗ[ℂ] Y) :
    Submodule ℂ X where
  carrier := {a | ∀ n x, f (V.smul a n x) = W.smul (f a) n (f x)}
  zero_mem' := by
    intro n x
    rw [PreVertexAlgebra.smul_zero_left, map_zero, smul_zero_leftε]
  add_mem' := by
    intro a b ha hb n x
    rw [PreVertexAlgebra.smul_add_left, map_add, map_add, smul_add_leftε, ha n x, hb n x]
  smul_mem' := by
    intro c a ha n x
    rw [PreVertexAlgebra.smul_smul_left, map_smul, map_smul, smul_smul_leftε, ha n x]

variable (V : VertexOperatorAlgebra X) (W : SuperNearVOA Y) (f : X →ₗ[ℂ] Y)

theorem mem_intertwinedStates {a : X} :
    a ∈ intertwinedStates V W f ↔ ∀ n x, f (V.smul a n x) = W.smul (f a) n (f x) := Iff.rfl

/-- A map that preserves the vacuum intertwines the vacuum. -/
theorem vacuum_mem_intertwinedStates (hvac : f V.vacuum = W.vacuum) :
    V.vacuum ∈ intertwinedStates V W f := by
  intro n x
  rw [PreVertexAlgebra.smul_vacuum_left, hvac, smul_vacuum_leftε]
  split_ifs
  · rfl
  · exact map_zero f

/-- **Products of intertwined states are intertwined**, if the image of the first state is
even.  The iterate formula writes `(a₍ₗ₎b)₍ₙ₎` through the modes of `a` and of `b`, in `V` and
in `W` alike. -/
theorem intertwinedStates_product {a b : X} (ha : a ∈ intertwinedStates V W f)
    (hb : b ∈ intertwinedStates V W f) (hfa : f a ∈ W.parity 0) {q : ZMod 2}
    (hfb : f b ∈ W.parity q) (l : ℤ) : V.smul a l b ∈ intertwinedStates V W f := by
  intro n x
  rw [ha l b, V.smul_smul_eq_finsum, W.smul_smul_eq_finsum hfa hfb,
    map_finsum f (V.iterate_hasFiniteSupport a b x l n)]
  refine finsum_congr fun i => ?_
  rw [map_smul, map_sub, map_smul, ha, hb, hb, ha]

/-- **The generators criterion.**  Let `f` preserve the vacuum and have even image, and let
`g` be a family of intertwined states that generates `V`: the only subspace that contains the
vacuum and is stable under all modes of the `g i` is the whole space.  Then every state is
intertwined, that is, `f` preserves all products. -/
theorem intertwinedStates_eq_top (hvac : f V.vacuum = W.vacuum) (heven : ∀ x, f x ∈ W.parity 0)
    {ι : Type*} (g : ι → X) (hg : ∀ i, g i ∈ intertwinedStates V W f)
    (hgen : ∀ M : Submodule ℂ X, V.vacuum ∈ M →
      (∀ i n x, x ∈ M → V.smul (g i) n x ∈ M) → M = ⊤) :
    intertwinedStates V W f = ⊤ :=
  hgen _ (vacuum_mem_intertwinedStates V W f hvac) fun i n _ hx =>
    intertwinedStates_product V W f (hg i) hx (heven _) (heven _) n

/-- The conclusion of the generators criterion, unfolded. -/
theorem map_smul_of_generators (hvac : f V.vacuum = W.vacuum) (heven : ∀ x, f x ∈ W.parity 0)
    {ι : Type*} (g : ι → X) (hg : ∀ i n x, f (V.smul (g i) n x) = W.smul (f (g i)) n (f x))
    (hgen : ∀ M : Submodule ℂ X, V.vacuum ∈ M →
      (∀ i n x, x ∈ M → V.smul (g i) n x ∈ M) → M = ⊤) (u : X) (n : ℤ) (x : X) :
    f (V.smul u n x) = W.smul (f u) n (f x) := by
  have hu : u ∈ intertwinedStates V W f := by
    rw [intertwinedStates_eq_top V W f hvac heven g hg hgen]
    trivial
  exact hu n x

end SuperNearVOA

end VOA
