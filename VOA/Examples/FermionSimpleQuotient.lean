/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.FermionComparison
import VOA.Examples.AffineCyclicComparison

/-!
# From the fermion current module to the simple affine factor

At level one, the cyclic submodule of the fermion vacuum maps onto
the simple affine module. The images of the corrected bilinears are
exactly the distinguished currents of the diagonal coset.
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear
open scoped Matrix TensorProduct
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {k : ℂ} {v : V} (J : VacuumCurrents (form ι) k v)

local notation "M" => Matrix ι ι ℂ
local notation "N" => (Fintype.card ι : ℂ)

variable {U : Type*} [AddCommGroup U] [Module ℂ U] {u : U}
  (B : VacuumCurrents (form ι) k u)

/-- The same negative-current polynomial in the two modules. -/
theorem paired_companion (hk : Regular ι k) (d : ℕ) (X : M) :
    J.Paired B (companion J d X) (companion B d X) := by
  induction d using Nat.strong_induction_on generalizing X with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      rw [companion_apply, companion_apply, lift_zero, lift_zero]
      exact .smul _ .vacuum
    obtain ⟨a,b⟩ := hk d (by omega)
    obtain ⟨Y,rfl⟩ : ∃ Y, shift (d * (k+N)) Y = X := ⟨_, shift_unshift a b X⟩
    rw [companion_equation J hk, companion_equation B hk]
    exact .sum _ _ _ fun r _ => .sum _ _ _ fun p _ =>
      .create _ (by omega) _ (ih (d-(r+1)) (by omega) _)

theorem map_coefficient {T : Type*} [AddCommGroup T] [Module ℂ T] {t : T} {l : ℂ}
    (A : VacuumCurrents (form ι) l t) (hk : Regular ι k) (P : V →ₗ[ℂ] U)
    (hP : VacuumCurrents.Compares J B P) (d : ℕ) :
    P.lTensor T (coefficient A (companion J) d) = coefficient A (companion B) d := by
  simp only [coefficient, pair, map_smul, map_sum, LinearMap.lTensor_tmul,
    hP (paired_companion J B hk _ _)]

end
end VOA.AffineGeneral.MatrixCurrent

namespace VOA.SuperVertexAlgebra
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (W : SuperVertexAlgebra V)

/-- The full degree-zero projection. Its image may contain several ground states. -/
def groundProjection : V →ₗ[ℂ] V :=
  letI : DirectSum.Decomposition W.grading := W.isInternal.chooseDecomposition
  (W.grading 0).subtype.comp ((DirectSum.component ℂ ℂ (fun i => W.grading i) 0).comp
    (DirectSum.decomposeLinearEquiv W.grading).toLinearMap)

theorem ground_vacuum : W.groundProjection W.vacuum = W.vacuum := by
  let : DirectSum.Decomposition W.grading := W.isInternal.chooseDecomposition
  exact DirectSum.decompose_of_mem_same W.grading W.vacuum_mem

theorem ground_creation (hs : DSMor.NatSupported W.grading)
    {x : V} (hx : x ∈ W.grading 1) (m : ℤ) (hm : m < 0) (v : V) :
    W.groundProjection (mode (W.Y x) m v) = 0 := by
  classical
  let : DirectSum.Decomposition W.grading := W.isInternal.chooseDecomposition
  rw [← DirectSum.sum_support_decompose W.grading v, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (DirectSum.decompose W.grading v i).property
  by_cases e : ∃ n : ℕ, (n:ℂ) = i
  · obtain ⟨n,rfl⟩ := e
    have hn : (1:ℂ) + n - (m:ℂ) - 1 ≠ 0 := by
      intro h
      have : (n:ℤ) = m := by
        exact_mod_cast (show (n:ℂ) = m by linear_combination h)
      omega
    exact DirectSum.decompose_of_mem_ne W.grading (W.grading_mode _ hx _ hi m) hn
  · have hz : (DirectSum.decompose W.grading v i : V) = 0 := by
      have ht : (DirectSum.decompose W.grading v i : V) ∈ (⊥ : Submodule ℂ V) := by
        rw [← hs i e]
        exact hi
      exact ht
    rw [hz, map_zero, map_zero]

end
end VOA.SuperVertexAlgebra

namespace VOA.ComplexFermion.Family
open AffineGeneral AffineGeneral.MatrixCurrent LieAlgebra.SpecialLinear
open Sl2SemiInfinite Sl2CosetConcrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : SuperVertexAlgebra V} (F : Family ι W)

local notation "M" => Matrix ι ι ℂ
local notation "S" => sl ι ℂ
local notation "N" => (Fintype.card ι : ℂ)
local notation "tr" => Matrix.trace

open VacuumCurrents
open scoped TensorProduct
variable [Fintype ι] [Nontrivial ι]

local notation "D" => data ι
local notation "Y" => simple D 1 (levelOne_shift ι)

theorem stripped_cyclic (d : ℕ) (X : M) : F.stripped d X ∈ F.affine.cyclic := by
  rw [F.stripped_eq_companion]
  exact (paired_companion F.affine Y (levelOne_regular ι) d X).left

/-- The comparison is onto already on the current-generated submodule. -/
theorem simple_comparison (hv : W.vacuum ≠ 0) (hs : DSMor.NatSupported W.grading) :
    ∃ P, Compares F.affine Y P ∧ F.affine.cyclic.map P = ⊤ := by
  refine to_simple D (levelOne_shift ι) F.affine W.groundProjection hv W.ground_vacuum ?_
  intro m hm x v
  have h : F.state x.val ∈ W.grading 1 := by
    have h := F.bare_grade 1 x.val
    rw [Nat.cast_one] at h
    exact h
  exact W.ground_creation hs h m hm v

theorem sends_neutral {P} (hP : Compares F.affine Y P)
    (k : ℂ) (hr : Regular ι k) (d : ℕ) :
    P.lTensor _ (coefficient (universal D k) F.stripped d) =
      (MatrixCurrent.current ι k hr d).val := by
  rw [F.stripped_eq_companion]
  exact map_coefficient F.affine Y _ (levelOne_regular ι) P hP d

/-- One comparison on the fermion factor, simultaneously for all
admissible left levels and all weights. -/
def ModelsCoset : Prop :=
  ∃ P, Compares F.affine Y P ∧ F.affine.cyclic.map P = ⊤ ∧
    ∀ (k : ℂ) (hr : Regular ι k) (d : ℕ),
      P.lTensor _ (coefficient (universal D k) F.stripped d) =
        (MatrixCurrent.current ι k hr d).val

theorem models_coset (hv : W.vacuum ≠ 0) (hs : DSMor.NatSupported W.grading) :
    F.ModelsCoset := by
  obtain ⟨P,hP,h⟩ := F.simple_comparison hv hs
  exact ⟨P,hP,h,F.sends_neutral hP⟩

theorem fock_to_coset (n : ℕ) : (fock (n+1)).fields.ModelsCoset :=
  (fock (n+1)).fields.models_coset (fock (n+1)).nonzero (fock (n+1)).supported

end
end VOA.ComplexFermion.Family
