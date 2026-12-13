/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.AffineVacuumCurrents
import VOA.Foundations.PBWTheorem.VacuumBasis
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Length coordinates in a universal affine vacuum module

Read a homogeneous component of the PBW expansion against arbitrary
commuting jet values. Swapping two creation modes costs one unit of
length, so the top component can be evaluated before sorting.
-/

namespace VOA.AffineGeneral.CurrentLength
open VacuumCurrents
open Module (End)
open scoped TensorProduct
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [LinearOrder ι]
  (D : LieData κ ι) (k : ℂ)
  {R : Type*} [CommRing R] [Algebra ℂ R] (J : 𝔤 →ₗ[ℂ] PowerSeries R)

local notation "Letter" => ι ×ₗ ℕ
local notation "A" => universal D k

/-- The negative current operator associated to a basis letter and a depth. -/
def create (i : Letter) : End ℂ (Vacuum D k) :=
  (A).op (-((ofLex i).2 : ℤ) - 1) (D.basis (ofLex i).1)

def operators : List (Letter) → End ℂ (Vacuum D k)
  | [] => LinearMap.id
  | i :: l => create D k i * operators l

def word (l : List (Letter)) : Vacuum D k := operators D k l (vacuumA D k)

@[simp] theorem word_nil : word D k [] = vacuumA D k := rfl

theorem word_cons (i : Letter) (l : List (Letter)) :
    word D k (i :: l) = create D k i (word D k l) := rfl

theorem word_append (p l : List (Letter)) :
    word D k (p ++ l) = operators D k p (word D k l) := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [List.cons_append, word_cons, ih]; rfl

private theorem word_eq (l : List (Letter)) :
    word D k l = AffineLie.negWord κ D.invariant k (l.map (VacuumBasis.letter D.basis)) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [word_cons, ih]; rfl

def value (i : Letter) : R :=
  PowerSeries.coeff (ofLex i).2 (J (D.basis (ofLex i).1))

def read (n : ℕ) : Vacuum D k →ₗ[ℂ] R :=
  (Finsupp.linearCombination ℂ (fun m : Multiset (Letter) =>
    if m.card = n then (m.map (value D J)).prod else 0)).comp
      (VacuumBasis.Φ κ D.invariant D.basis k)

private theorem read_sorted (n : ℕ) (l : List (Letter)) (h : l.Pairwise (· ≤ ·)) :
    read D k J n (word D k l) = if l.length = n then (l.map (value D J)).prod else 0 := by
  rw [read, LinearMap.comp_apply, word_eq, VacuumBasis.Φ_negWord_sorted _ _ _ _ _ h,
    Finsupp.linearCombination_single, one_smul, Multiset.coe_card, Multiset.map_coe]
  rfl

private theorem swap (i j : Letter) (p l : List (Letter))
    (φ : Vacuum D k →ₗ[ℂ] R)
    (h : ∀ a, a.length < (p ++ i :: j :: l).length → φ (word D k a) = 0) :
    φ (word D k (p ++ i :: j :: l)) = φ (word D k (p ++ j :: i :: l)) := by
  let r := (ofLex i).2 + (ofLex j).2 + 1
  have hz (x : 𝔤) :
      φ (operators D k p ((A).op (-(r : ℤ) - 1) x (word D k l))) = 0 := by
    rw [← D.reconstruct x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_eq_zero
    intro a _
    have e := h (p ++ toLex (a, r) :: l) (by simp)
    rw [word_append, word_cons] at e
    exact (congrArg (D.coordinates x a • ·) e).trans (smul_zero _)
  rw [word_append, word_append, word_cons, word_cons, word_cons, word_cons,
    create, create, (A).comm, ite_eq_right (by omega), zero_smul, add_zero, map_add, map_add,
    show -((ofLex i).2 : ℤ) - 1 + (-((ofLex j).2 : ℤ) - 1) = -(r : ℤ) - 1 by
      dsimp [r]; omega, hz, add_zero]

private theorem perm_aux {l l' : List (Letter)} (e : l.Perm l')
    (φ : Vacuum D k →ₗ[ℂ] R) (p : List (Letter))
    (h : ∀ a, a.length < (p ++ l).length → φ (word D k a) = 0) :
    φ (word D k (p ++ l)) = φ (word D k (p ++ l')) := by
  induction e generalizing p with
  | nil => rfl
  | cons i _ ih => simpa using ih (p ++ [i]) (by simpa using h)
  | swap i j l => exact swap D k j i p l φ h
  | trans e _ ih ih' =>
    refine (ih p h).trans (ih' p ?_)
    simpa only [List.length_append, e.length_eq] using h

/-- In the top permitted length, a word is evaluated by commutative
multiplication, in any order. Shorter words have zero component. -/
theorem read_word (n : ℕ) (l : List (Letter)) (hl : l.length ≤ n) :
    read D k J n (word D k l) = if l.length = n then (l.map (value D J)).prod else 0 := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    let m := (l : Multiset (Letter))
    let s := m.sort (· ≤ ·)
    have e : l.Perm s := Multiset.coe_eq_coe.mp (Multiset.sort_eq m _).symm
    have p := perm_aux D k e (read D k J n) [] (by
      intro a ha
      change a.length < l.length at ha
      rw [ih a ha (by omega), ite_eq_right (by omega)])
    rw [List.nil_append, List.nil_append] at p
    rw [p, read_sorted D k J n s (Multiset.pairwise_sort _ _),
      e.length_eq, (e.map (value D J)).prod_eq]

end
end VOA.AffineGeneral.CurrentLength
