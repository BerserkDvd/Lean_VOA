/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.NormalProductCalculus
import VOA.Modules.ModuleMaps

/-!
# Actions of the states of a vertex superalgebra by modes

Let `V` be a vertex superalgebra with a translation operator `T`, and `S` a subspace of its states,
stable under `T`.  An *action by modes* of `S` on a space `X` (`ModeAction`) gives an operator
`a₍ₙ₎` on `X` for every state `a` and every `n ∈ ℤ`, such that for the states of `S`

* `(T a)₍ₙ₎ = −n a₍ₙ₋₁₎`;
* `(a₍₋₁₎b)₍ₙ₎ = ∑_{j ≥ 0} a₍₋₁₋ⱼ₎ b₍ₙ₊ⱼ₎ ± ∑_{j ≥ 0} b₍ₙ₋₁₋ⱼ₎ a₍ⱼ₎`, a finite sum on every vector.

This holds for the action of `V` on itself, for its pullback along a homomorphism, and for the weak
modules of a vertex operator algebra.

Let `g : X₁ → X₂` be a linear map between two such spaces and `P ⊆ X₁` a subspace.  The states `a`
whose modes preserve `P` and are intertwined by `g` on `P` (`Intertwined`) are closed under the
translation and under the products `a₍₋ₙ₋₁₎b`, `n ≥ 0` (`Intertwined.neg_mode`).  So it is enough to
check generators.

## Main declarations

* `ModeAction`, `ModeAction.ofHom`, `ModeAction.ofWeakModule`.
* `ModeAction.Intertwined`, `Intertwined.T`, `Intertwined.nprod`, **`Intertwined.neg_mode`**.
-/

namespace VOA

open Sl2SemiInfinite
open Module (End)
open Finset (range)

noncomputable section

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperVertexAlgebra 𝒱}

/-! ## §1  Actions by modes -/

/-- **An action by modes** of a subspace `S` of the states of a vertex superalgebra on a space. -/
structure ModeAction (H : TranslationCovariant V) (S : Submodule ℂ 𝒱) (X : Type*) [AddCommGroup X]
    [Module ℂ X] where
  /-- The mode `a₍ₙ₎` of a state. -/
  act : 𝒱 →ₗ[ℂ] ℤ → End ℂ X
  T_mem : ∀ a ∈ S, H.T a ∈ S
  T_mode : ∀ a ∈ S, ∀ (n : ℤ) (x : X), act (H.T a) n x = (-(n : ℂ)) • act a (n - 1) x
  nprod : ∀ {p q : ZMod 2} {a b : 𝒱}, a ∈ S → b ∈ S → a ∈ V.parity p → b ∈ V.parity q →
    ∀ (n : ℤ) (x : X), ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → act (mode (V.Y a) (-1) b) n x =
      ∑ j ∈ range K, act a (-1 - j) (act b (n + j) x) +
        koszul p q • ∑ j ∈ range K, act b (n - 1 - j) (act a j x)

namespace ModeAction

variable {H : TranslationCovariant V} {S : Submodule ℂ 𝒱}

/-- **The action through a homomorphism** of vertex superalgebras. -/
def ofHom {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲] {W : SuperVertexAlgebra 𝒲}
    (H : TranslationCovariant V) (H' : TranslationCovariant W) (f : 𝒱 →ₗ[ℂ] 𝒲)
    (hvac : f V.vacuum = W.vacuum)
    (hf : ∀ a n b, f (mode (V.Y a) n b) = mode (W.Y (f a)) n (f b))
    (hp : ∀ p, ∀ a ∈ V.parity p, f a ∈ W.parity p) : ModeAction H ⊤ 𝒲 where
  act :=
    { toFun := fun a n => mode (W.Y (f a)) n
      map_add' := fun a b => funext fun n => by rw [map_add, map_add, mode_add]; rfl
      map_smul' := fun c a => funext fun n => by rw [map_smul, map_smul, mode_smul]; rfl }
  T_mem _ _ := Submodule.mem_top
  T_mode a _ n x := by
    have h : f (H.T a) = H'.T (f a) := by rw [NPCalc.T_eq, NPCalc.T_eq, hf, hvac]
    change mode (W.Y (f (H.T a))) n x = (-(n : ℂ)) • mode (W.Y (f a)) (n - 1) x
    rw [h, NPCalc.mode_Y_T, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg]
  nprod {p q a b} _ _ ha hb n x := by
    obtain ⟨N₁, h₁⟩ := W.regularity (f b) x
    obtain ⟨N₂, h₂⟩ := W.regularity (f a) x
    refine ⟨max (N₁ - n).toNat N₂.toNat, fun K hK => ?_⟩
    change mode (W.Y (f (mode (V.Y a) (-1) b))) n x = _
    rw [hf]
    exact NPCalc.nprod_apply H' (hp p a ha) (hp q b hb) n x K K
      (fun j hj => h₁ _ (by omega)) fun j hj => h₂ _ (by omega)

@[simp] theorem ofHom_act {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲] {W : SuperVertexAlgebra 𝒲}
    (H : TranslationCovariant V) (H' : TranslationCovariant W) (f : 𝒱 →ₗ[ℂ] 𝒲)
    (hvac : f V.vacuum = W.vacuum)
    (hf : ∀ a n b, f (mode (V.Y a) n b) = mode (W.Y (f a)) n (f b))
    (hp : ∀ p, ∀ a ∈ V.parity p, f a ∈ W.parity p) (a : 𝒱) (n : ℤ) :
    (ofHom H H' f hvac hf hp).act a n = mode (W.Y (f a)) n := rfl

/-- **The action on a weak module** of a vertex operator algebra, through a map of states that
preserves the products and the translation on the even states of `S`. -/
def ofWeakModule {𝒲 X : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲] [AddCommGroup X] [Module ℂ X]
    {W : VertexOperatorAlgebra 𝒲} (A : WeakModule W X) (f : 𝒱 →ₗ[ℂ] 𝒲)
    (hS : ∀ a ∈ S, H.T a ∈ S) (hT : ∀ a ∈ S, f (H.T a) = W.L (-1) (f a))
    (hf : ∀ a ∈ S, ∀ b ∈ S, f (mode (V.Y a) (-1) b) = mode (W.Y (f a)) (-1) (f b))
    (hp : S ≤ V.parity 0) : ModeAction H S X where
  act :=
    { toFun := fun a n => mode (A.YM (f a)) n
      map_add' := fun a b => funext fun n => by rw [map_add, map_add, mode_add]; rfl
      map_smul' := fun c a => funext fun n => by rw [map_smul, map_smul, mode_smul]; rfl }
  T_mem := hS
  T_mode a ha n x := by
    change mode (A.YM (f (H.T a))) n x = _
    rw [hT a ha, A.mode_T]
    rfl
  nprod {p q a b} haS hbS ha hb n x := by
    have h0 : ∀ {c : 𝒱}, c ∈ V.parity 0 → c ∈ V.parity 1 → c = 0 := fun {c} h h' => by
      have h1 := BRST.sgn_homog (V := V) h
      rw [BRST.sgn_homog (V := V) h', parSign_zero, parSign_one, one_smul, neg_one_smul] at h1
      have h2 : (2 : ℂ) • c = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel c
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hk : koszul p q = 1 ∨ a = 0 := by
      fin_cases p
      · exact Or.inl (koszul_zero_left q)
      · exact Or.inr (h0 (hp haS) ha)
    obtain ⟨N₁, h₁⟩ := A.truncation (f b) x
    obtain ⟨N₂, h₂⟩ := A.truncation (f a) x
    refine ⟨max (N₁ - n).toNat N₂.toNat, fun K hK => ?_⟩
    change mode (A.YM (f (mode (V.Y a) (-1) b))) n x =
      ∑ j ∈ range K, mode (A.YM (f a)) (-1 - j) (mode (A.YM (f b)) (n + j) x) +
        koszul p q • ∑ j ∈ range K, mode (A.YM (f b)) (n - 1 - j) (mode (A.YM (f a)) j x)
    rcases hk with hk | hk
    · rw [hf a haS b hbS, A.product_mode_of_bound (f a) (f b) x (-1) n K
        (fun i hi => h₁ _ (by omega)) (fun i hi => h₂ _ (by omega)), hk, one_smul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : (-1 : ℂ) ^ i * cbz (-1) i = 1 := by
        have h4 : cbz (-1) (i : ℤ) = gBinom (-1) i := by simp [cbz]
        rw [h4, gBinom_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [h3, one_smul, show negOnePow (-1) = -1 by simp [negOnePow], neg_one_smul, sub_neg_eq_add,
        show (-1 : ℤ) + n - i = n - 1 - i by ring]
    · subst hk
      simp only [map_zero, mode_zero, LinearMap.zero_apply, Finset.sum_const_zero, smul_zero,
        add_zero]

/-! ## §2  Intertwined states -/

variable {X₁ X₂ : Type*} [AddCommGroup X₁] [Module ℂ X₁] [AddCommGroup X₂] [Module ℂ X₂]
  (A₁ : ModeAction H S X₁) (A₂ : ModeAction H S X₂) (P : Submodule ℂ X₁) (g : X₁ →ₗ[ℂ] X₂)

/-- **The intertwined states**: the states of `S` whose modes preserve the subspace `P` and are
intertwined on it by the map `g`. -/
def Intertwined : Submodule ℂ 𝒱 where
  carrier := {a | a ∈ S ∧ ∀ (n : ℤ), ∀ x ∈ P, A₁.act a n x ∈ P ∧ g (A₁.act a n x) =
    A₂.act a n (g x)}
  zero_mem' := ⟨S.zero_mem, fun n x _ => by
    rw [map_zero, map_zero]
    exact ⟨P.zero_mem, map_zero g⟩⟩
  add_mem' {a b} ha hb := ⟨S.add_mem ha.1 hb.1, fun n x hx => by
    obtain ⟨h1, h2⟩ := ha.2 n x hx
    obtain ⟨h3, h4⟩ := hb.2 n x hx
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      map_add, h2, h4]
    exact ⟨P.add_mem h1 h3, rfl⟩⟩
  smul_mem' c a ha := ⟨S.smul_mem c ha.1, fun n x hx => by
    obtain ⟨h1, h2⟩ := ha.2 n x hx
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, h2]
    exact ⟨P.smul_mem c h1, rfl⟩⟩

variable {A₁ A₂ P g}

theorem Intertwined.T {a : 𝒱} (ha : a ∈ Intertwined A₁ A₂ P g) : H.T a ∈ Intertwined A₁ A₂ P g := by
  refine ⟨A₁.T_mem a ha.1, fun n x hx => ?_⟩
  obtain ⟨h1, h2⟩ := ha.2 (n - 1) x hx
  rw [A₁.T_mode a ha.1, A₂.T_mode a ha.1, map_smul, h2]
  exact ⟨P.smul_mem _ h1, rfl⟩

/-- **The normally ordered product of two intertwined states is intertwined.** -/
theorem Intertwined.nprod {p q : ZMod 2} {a b : 𝒱} (ha : a ∈ Intertwined A₁ A₂ P g)
    (hb : b ∈ Intertwined A₁ A₂ P g) (hp : a ∈ V.parity p) (hq : b ∈ V.parity q)
    (hS : mode (V.Y a) (-1) b ∈ S) : mode (V.Y a) (-1) b ∈ Intertwined A₁ A₂ P g := by
  refine ⟨hS, fun n x hx => ?_⟩
  obtain ⟨K₁, h₁⟩ := A₁.nprod ha.1 hb.1 hp hq n x
  obtain ⟨K₂, h₂⟩ := A₂.nprod ha.1 hb.1 hp hq n (g x)
  rw [h₁ _ (le_max_left K₁ K₂), h₂ _ (le_max_right K₁ K₂)]
  constructor
  · refine P.add_mem (P.sum_mem fun j _ => ?_) (P.smul_mem _ (P.sum_mem fun j _ => ?_))
    · exact (ha.2 _ _ (hb.2 _ x hx).1).1
    · exact (hb.2 _ _ (ha.2 _ x hx).1).1
  · rw [map_add, map_smul, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [(ha.2 _ _ (hb.2 _ x hx).1).2, (hb.2 _ x hx).2]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hb.2 _ _ (ha.2 _ x hx).1).2, (ha.2 _ x hx).2]

/-- **The products by the creation modes** of intertwined states are intertwined. -/
theorem Intertwined.neg_mode {p q : ZMod 2} {b : 𝒱} (hb : b ∈ Intertwined A₁ A₂ P g)
    (hq : b ∈ V.parity q)
    (hS : ∀ a ∈ S, a ∈ V.parity p → ∀ n : ℕ, mode (V.Y a) (-(n : ℤ) - 1) b ∈ S) :
    ∀ (n : ℕ) {a : 𝒱}, a ∈ Intertwined A₁ A₂ P g → a ∈ V.parity p →
      mode (V.Y a) (-(n : ℤ) - 1) b ∈ Intertwined A₁ A₂ P g := by
  intro n
  induction n with
  | zero =>
    intro a ha hp
    have h1 := hS a ha.1 hp 0
    rw [Nat.cast_zero, neg_zero, zero_sub] at h1 ⊢
    exact Intertwined.nprod ha hb hp hq h1
  | succ n ih =>
    intro a ha hp
    have h1 := ih (Intertwined.T ha) (H.T_mem_parity hp)
    rw [NPCalc.mode_Y_T, show -(-(n : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show -(n : ℤ) - 1 - 1 = -((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      ← Int.cast_smul_eq_zsmul ℂ, Int.cast_natCast] at h1
    have hc : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 := Submodule.smul_mem _ (((n + 1 : ℕ) : ℂ))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2

end ModeAction

end

end VOA
