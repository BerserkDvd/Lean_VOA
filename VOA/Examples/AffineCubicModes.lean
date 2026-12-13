/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.InvariantCubic

/-!
# Current modes on cubic descendants

Compute the first two diagonal modes directly on the vacuum. The two
creation operators in the first slots are from the same factor. The
third can be from that factor or a commuting one.
-/

namespace VOA.AffineGeneral.InvariantCubic

open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  (D : LieData κ ι) (t : InvariantCubic 𝔤)
  (F G : 𝔤 →ₗ[ℂ] End ℂ M) (v : M)

def cube : M := eval D t (fun a b c => F a (F b (G c v)))

def pair (x : 𝔤) : M := eval D t (fun a b c => κ x a • F b (G c v))

theorem pair_comm (h : ∀ a b y, G b (F a y) = F a (G b y)) (x : 𝔤) :
    pair D t G F v x = pair D t F G v x := by
  unfold pair
  rw [← eval_flip D t (fun a b c => κ x a • G b (F c v))]
  simp only [h]

theorem cube_zero (p : End ℂ M) (x : 𝔤) (hv : p v = 0)
    (hf : ∀ a y, p (F a y) = F a (p y) + F ⁅x, a⁆ y)
    (hg : ∀ a y, p (G a y) = G a (p y) + G ⁅x, a⁆ y) :
    p (cube D t F G v) = 0 := by
  have h := eval_invariant D t x (fun a b c => F a (F b (G c v)))
    (by intros; constructor <;> intros <;> simp)
    (by intros; constructor <;> intros <;> simp)
    (by intros; constructor <;> intros <;> simp)
  rw [cube, map_eval]
  simp only [hf, hg, hv, map_zero, zero_add, map_add, eval_add]
  rw [← h]
  abel

private theorem contract_left (x : 𝔤) :
    eval D t (fun a b c => F ⁅⁅x, a⁆,b⁆ (G c v)) = D.h • pair D t F G v x :=
  eval_double D t x (fun u w => F u (G w v))
    (by intros; constructor <;> intros <;> simp)

private theorem contract_right (x : 𝔤) :
    eval D t (fun a b c => F b (G ⁅⁅x, a⁆,c⁆ v)) = D.h • pair D t F G v x := by
  rw [← eval_flip D t (fun a b c => F b (G ⁅⁅x, a⁆,c⁆ v))]
  have h := eval_double D t x (fun u w => F w (G u v))
    (by intros; constructor <;> intros <;> simp)
  exact h.trans (congrArg (D.h • ·) (eval_flip D t (fun a b c => κ x a • F b (G c v))))

private theorem contract_last (x : 𝔤) :
    eval D t (fun a b c => F a (G ⁅⁅x, b⁆,c⁆ v)) = D.h • pair D t F G v x := by
  rw [← eval_swap D t (fun a b c => F a (G ⁅⁅x, b⁆,c⁆ v))]
  exact contract_right D t F G v x

private theorem middle (x : 𝔤) :
    eval D t (fun a b c => κ x b • F a (G c v)) = pair D t F G v x :=
  eval_swap D t (fun a b c => κ x a • F b (G c v))

private theorem last (x : 𝔤) :
    eval D t (fun a b c => κ x c • F a (F b v)) = pair D t F F v x := by
  rw [← eval_flip D t (fun a b c => κ x c • F a (F b v))]
  exact middle D t F F v x

/-- The term s is one for three operators from a single factor and zero
for a mixed word. Each same-factor pair contributes one copy of h. -/
theorem cube_one (p : End ℂ M) (z : 𝔤 → End ℂ M) (x : 𝔤) (k l s : ℂ)
    (hf : ∀ a y, p (F a y) = F a (p y) + z ⁅x, a⁆ y + (k * κ x a) • y)
    (hg : ∀ c, p (G c v) = (l * κ x c) • v)
    (hff : ∀ a b y, z a (F b y) = F b (z a y) + F ⁅a, b⁆ y)
    (hfg : ∀ a c, z a (G c v) = s • G ⁅a, c⁆ v) :
    p (cube D t F G v) = (2 * k + D.h + 2 * s * D.h) • pair D t F G v x +
      l • pair D t F F v x := by
  rw [cube, map_eval]
  simp only [hf, hg, hff, hfg, map_add, map_smul, mul_smul, eval_add]
  simp only [eval_smul, contract_left, contract_right, contract_last, middle, last]
  unfold pair
  module

end
end VOA.AffineGeneral.InvariantCubic
