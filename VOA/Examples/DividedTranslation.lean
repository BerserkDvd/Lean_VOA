/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2SemiInfiniteTranslation

/-!
# Divided translations and products

The coefficient of a translated normal product is the convolution of
the creation modes with the translated second state. Translation
covariance and the creation axiom suffice, without a conformal vector.
-/

namespace VOA.Sl2SemiInfinite.TranslationCovariant
open Module (End)
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (W : SuperVertexAlgebra V)

/-- The creation mode with zero-based index. -/
def create (x : V) (r : ℕ) := mode (W.Y x) (-(r:ℤ)-1)

/-- The coefficient of degree d of the translated state. -/
def divided (d : ℕ) : End ℂ V where
  toFun x := create W x d W.vacuum
  map_add' := by intros; simp only [create, map_add, mode_add, LinearMap.add_apply]
  map_smul' := by
    intros
    simp only [create, map_smul, mode_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem divided_apply (d : ℕ) (x : V) : divided W d x = create W x d W.vacuum := rfl

@[simp] theorem create_zero (x : V) : create W x 0 = mode (W.Y x) (-1) := rfl

@[simp] theorem divided_zero (x : V) : divided W 0 x = x := (W.creation x).1

variable {W} (H : TranslationCovariant W)
include H

theorem T_create (x v : V) (r : ℕ) :
    H.T (create W x r v) =
      create W x r (H.T v) + ((r:ℂ)+1) • create W x (r+1) v := by
  have h := LinearMap.congr_fun (H.covariant x r) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
  unfold create
  simp only [mode_apply, neg_sub, Nat.cast_add, Nat.cast_one]
  rw [show 1 - -(r:ℤ) - 1 = r by omega,
    show 1 - -((r:ℤ) + 1) - 1 = r + 1 by omega]
  rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_add, Int.cast_natCast, Int.cast_one] at h
  exact sub_eq_iff_eq_add'.mp h

theorem T_divided (x : V) (d : ℕ) :
    H.T (divided W d x) = ((d:ℂ)+1) • divided W (d+1) x := by
  rw [divided_apply, H.T_create, H.vacuum_zero, map_zero, zero_add]
  rfl

theorem divided_eq (x : V) (f : ℕ → V) (h0 : f 0 = x)
    (h : ∀ d : ℕ, H.T (f d) = ((d:ℂ)+1) • f (d+1)) (d : ℕ) :
    divided W d x = f d := by
  induction d with
  | zero => exact (divided_zero W x).trans h0.symm
  | succ d ih =>
    have hn : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    apply smul_right_injective V hn
    dsimp only
    rw [← H.T_divided, ih, h]

theorem divided_one (x : V) (d : ℕ) :
    divided W d (divided W 1 x) = ((d:ℂ)+1) • divided W (d+1) x := by
  apply H.divided_eq _ (fun j => ((j:ℂ)+1) • divided W (j+1) x)
  · simp
  · intro j
    rw [map_smul, H.T_divided]

/-- Divided Leibniz rule for a normal product. -/
theorem divided_product (x y : V) (d : ℕ) :
    divided W d (mode (W.Y x) (-1) y) =
      ∑ r ∈ Finset.range (d+1), create W x r (divided W (d-r) y) := by
  apply H.divided_eq _ (fun n => ∑ r ∈ Finset.range (n+1),
    create W x r (divided W (n-r) y))
  · simp
  intro n
  let f (r : ℕ) := create W x r (divided W (n+1-r) y)
  have split (r : ℕ) (hr : r ∈ Finset.range (n+1)) :
      H.T (create W x r (divided W (n-r) y)) =
        ((n:ℂ)+1-r) • f r + ((r:ℂ)+1) • f (r+1) := by
    have le : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [H.T_create, H.T_divided, map_smul, Nat.cast_sub le,
      show (n:ℂ) - r + 1 = n + 1 - r by ring,
      show n-r+1 = n+1-r by omega]
    simp only [f, Nat.add_sub_add_right]
  change H.T _ = ((n:ℂ)+1) • ∑ r ∈ Finset.range (n+1+1), f r
  rw [map_sum, Finset.sum_congr rfl split, Finset.sum_add_distrib]
  have a : ∑ r ∈ Finset.range (n+1+1), ((n:ℂ)+1-r) • f r =
      ∑ r ∈ Finset.range (n+1), ((n:ℂ)+1-r) • f r := by
    rw [Finset.sum_range_succ]
    simp
  have b : ∑ r ∈ Finset.range (n+1+1), (r:ℂ) • f r =
      ∑ r ∈ Finset.range (n+1), ((r:ℂ)+1) • f (r+1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [← a, ← b, ← Finset.sum_add_distrib, Finset.smul_sum]
  simp only [← add_smul, sub_add_cancel]

end
end VOA.Sl2SemiInfinite.TranslationCovariant
