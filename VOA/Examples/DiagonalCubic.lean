/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.AffineCubicModes
import VOA.Examples.AffineVacuumCurrents

/-!
# A cubic diagonal invariant

Four distributions of three creation operators over the two factors
give a polynomial formula without inverses of shifted levels.
-/

namespace VOA.AffineGeneral.VacuumCurrents

open InvariantCubic
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {k l : ℂ} {v : M}
  (D : LieData κ ι) (t : InvariantCubic 𝔤)
  (A : VacuumCurrents κ k v) (C : VacuumCurrents κ l v) (h : A.Commutes C)

local notation "F" => A.op (-1)
local notation "G" => C.op (-1)
local notation "Jd" => VacuumCurrents.op (diagonal A C h)

theorem zero_create (x a : 𝔤) (u : M) :
    A.op 0 x (F a u) = F a (A.op 0 x u) + F ⁅x, a⁆ u := by
  rw [A.comm 0 (-1)]
  simp

theorem one_create (x a : 𝔤) (u : M) :
    A.op 1 x (F a u) = F a (A.op 1 x u) + A.op 0 ⁅x, a⁆ u + (k * κ x a) • u := by
  rw [A.comm 1 (-1)]
  simp

theorem one_create_vac (x a : 𝔤) :
    A.op 1 x (F a v) = (k * κ x a) • v := by
  simp [one_create, A.vacuum 0 le_rfl, A.vacuum 1 (by decide)]

theorem diagonal_symm (n : ℤ) (x : 𝔤) :
    Jd n x = (diagonal C A (Commutes.symm A C h)).op n x :=
  add_comm (A.op n x) (C.op n x)

theorem diagonal_zero_create (x a : 𝔤) (u : M) :
    Jd 0 x (F a u) = F a (Jd 0 x u) + F ⁅x, a⁆ u := by
  change A.op 0 x (F a u) + C.op 0 x (F a u) =
    F a (A.op 0 x u + C.op 0 x u) + _
  rw [zero_create, h (-1) 0, map_add]
  abel

theorem diagonal_one_create (x a : 𝔤) (u : M) :
    Jd 1 x (F a u) = F a (Jd 1 x u) + A.op 0 ⁅x, a⁆ u + (k * κ x a) • u := by
  change A.op 1 x (F a u) + C.op 1 x (F a u) =
    F a (A.op 1 x u + C.op 1 x u) + _ + _
  rw [one_create, h (-1) 1, map_add]
  abel

theorem diagonal_one_create_vac (x a : 𝔤) :
    Jd 1 x (F a v) = (k * κ x a) • v := by
  rw [diagonal_one_create, (diagonal A C h).vacuum 1 (by decide),
    A.vacuum 0 le_rfl, map_zero, zero_add, zero_add]

theorem zero_pure (x : 𝔤) :
    Jd 0 x (cube D t F F v) = 0 :=
  cube_zero D t F F v _ x ((diagonal A C h).vacuum 0 le_rfl x)
    (diagonal_zero_create A C h x) (diagonal_zero_create A C h x)

theorem zero_mixed (x : 𝔤) :
    Jd 0 x (cube D t F G v) = 0 := by
  apply cube_zero D t F G v _ x ((diagonal A C h).vacuum 0 le_rfl x)
    (diagonal_zero_create A C h x)
  rw [diagonal_symm]
  exact diagonal_zero_create C A _ x

theorem one_pure (x : 𝔤) :
    Jd 1 x (cube D t F F v) = (3 * (k + D.h)) • pair D t F F v x := by
  rw [cube_one D t F F v _ (A.op 0) x k k 1 (diagonal_one_create A C h x)
    (diagonal_one_create_vac A C h x) (zero_create A) (by
      intros; simp [zero_create, A.vacuum 0 le_rfl])]
  module

theorem one_mixed (x : 𝔤) :
    Jd 1 x (cube D t F G v) =
      (2 * k + D.h) • pair D t F G v x + l • pair D t F F v x := by
  rw [cube_one D t F G v _ (A.op 0) x k l 0 (diagonal_one_create A C h x)
    (by rw [diagonal_symm]; exact diagonal_one_create_vac C A _ x)
    (zero_create A) (by
      intro a c; rw [← h 0 (-1), A.vacuum 0 le_rfl, map_zero, zero_smul])]
  simp


/-- Cubic vacuum descendant for two commuting current algebras. -/
def cubic : M :=
  (l * (2 * l + D.h) * (l + D.h)) • cube D t F F v -
  (3 * (k + D.h) * (2 * l + D.h) * (l + D.h)) • cube D t F G v +
  (3 * (k + D.h) * (2 * k + D.h) * (l + D.h)) • cube D t G F v -
  (k * (k + D.h) * (2 * k + D.h)) • cube D t G G v

theorem cubic_mem (hd : D.h ≠ 0) :
    cubic D t A C ∈ (diagonal A C h).invariants := by
  rw [mem_iff _ D hd]
  constructor <;> intro x <;>
    simp only [cubic, map_add, map_sub, map_smul]
  · rw [zero_pure, zero_mixed, diagonal_symm, zero_mixed, zero_pure]
    simp
  · rw [one_pure, one_mixed, diagonal_symm, one_mixed, one_pure,
      pair_comm D t F G v (h (-1) (-1))]
    module

end
end VOA.AffineGeneral.VacuumCurrents
