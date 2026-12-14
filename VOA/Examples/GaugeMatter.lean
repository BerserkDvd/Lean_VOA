/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Davide Gaiotto
-/
import VOA.Examples.GaugeRelative

/-!
# BRST on ghost-free matter

On the joint nonnegative kernel of the charged fields the cubic correction
vanishes. What remains is the locally finite action of nonnegative matter
currents. In particular the vacuum inclusion needs no cohomology hypothesis.
-/

namespace VOA.AffineGeneral
open ComplexFermion Sl2SemiInfinite
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
  {D : LieData κ ι} {F : Family ι W}
namespace Gauge
variable (A : Gauge D F)
local notation "b" => F.ψ
local notation "c" => F.χ
local notation "J" => D.adjointGhost F
local notation "f" => D.structureConstant
local notation "Y" => W.Y


/-- A vector independent of the ghost oscillators and zero modes. -/
def Bare (F : Family ι W) (x : V) : Prop :=
  ∀ i t m, 0 ≤ m → mode (W.Y (F.gen i t)) m x = 0

variable {x : V}

theorem Bare.neutral (hx : Bare F x) : F.number x = 0 :=
  F.number_zero _ (fun i => hx i 0) (fun i => hx i 1)

omit [Fintype ι] in
private theorem bilinear_bare (hx : Bare F x) (i j : ι) (m : ℤ) (hm : -1 ≤ m) :
    mode (Y (mode (Y (b i)) (-1) (c j))) m x =
      if m = -1 then mode (Y (b i)) (-1) (mode (Y (c j)) (-1) x) else 0 := by
  rw [F.translation.normal_product_mode (F.odd i 0) (F.odd j 1), finsum_eq_single _ 0]
  · rw [normalOrderedε_apply, ite_eq_left le_rfl, Module.End.mul_apply]
    split
    · subst m
      rfl
    · have h := hx j 1 m (by omega)
      rw [mode_apply] at h
      rw [sub_zero, h, map_zero]
  · intro n hn
    rw [normalOrderedε_apply]
    split
    · have h := hx j 1 (m+n) (by omega)
      rw [mode_apply, show -(m+n)-1 = -m-1-n by omega] at h
      rw [Module.End.mul_apply, h, map_zero]
    · have h := hx i 0 (-n-1) (by omega)
      rw [mode_apply, show -(-n-1)-1 = n by omega] at h
      rw [LinearMap.smul_apply, Module.End.mul_apply, h, map_zero, smul_zero]

theorem Bare.adjoint (hx : Bare F x) (D : LieData κ ι) (a : ι) (m : ℤ) (hm : -1 ≤ m) :
    mode (Y (D.adjointGhost F a)) m x = if m = -1 then
      ∑ i, ∑ j, D.structureConstant a j i • mode (Y (b i)) (-1) (mode (Y (c j)) (-1) x)
      else 0 := by
  change mode (Y (∑ i, ∑ j, D.structureConstant a j i • mode (Y (b i)) (-1) (c j))) m x = _
  simp only [Family.mode_sum, map_smul, mode_smul, LinearMap.smul_apply,
    bilinear_bare hx _ _ m hm]
  split <;> simp_all only [smul_zero, Finset.sum_const_zero]

theorem total_bare (hx : Bare F x) (a : ι) (m : ℤ) (hm : 0 ≤ m) :
    mode (Y (A.total a)) m x = mode (Y (A.K a)) m x := by
  rw [total, map_add, mode_add, LinearMap.add_apply, hx.adjoint D a m (by omega),
    ite_eq_right (by omega), add_zero]

theorem relative_bare (hx : Bare F x) (h : ∀ a, mode (Y (A.K a)) 0 x = 0) :
    x ∈ A.relative :=
  (A.mem_relative _).mpr ⟨fun i => hx i 0 0 le_rfl,
    fun a => (A.total_bare hx a 0 le_rfl).trans (h a)⟩

/-- The residue of one summand, before multiplying by one half. -/
theorem residue_bare (hx : Bare F x) (a : ι) :
    mode (Y (mode (Y (c a)) (-1) (A.K a + A.total a))) 0 x =
    ∑ᶠ m : ℤ, if 0 ≤ m then
      (2 : ℂ) • mode (Y (c a)) (-m-1) (mode (Y (A.K a)) m x) else 0 := by
  rw [F.translation.normal_product_mode (F.odd a 1)
    (Submodule.add_mem _ (A.even a) (A.total_even a))]
  apply finsum_congr
  intro m
  rw [normalOrderedε_apply]
  split
  · rename_i hm
    rw [Module.End.mul_apply, show -(0 : ℤ)-1-m = -m-1 by omega]
    change Y (c a) m (mode (Y (A.K a + A.total a)) m x) = _
    rw [map_add, mode_add, LinearMap.add_apply, A.total_bare hx a m hm,
      map_add, two_smul, mode_apply (Y (c a)), show -(-m-1)-1 = m by omega]
  · have e := hx a 1 (-m-1) (by omega)
    rw [mode_apply, show -(-m-1)-1 = m by omega] at e
    rw [LinearMap.smul_apply, Module.End.mul_apply, e, map_zero, smul_zero]

theorem Q_closed (hx : Bare F x) (h : ∀ a m, 0 ≤ m → mode (Y (A.K a)) m x = 0) :
    A.Q x = 0 := by
  rw [Q, q, map_smul, mode_smul, LinearMap.smul_apply, Family.mode_sum]
  suffices e : (∑ a, mode (Y (mode (Y (c a)) (-1) (A.K a + A.total a))) 0 x) = 0 by
    rw [e, smul_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [A.residue_bare hx a]
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  split
  · rename_i hm
    rw [h a m hm, map_zero, smul_zero]
  · rfl

theorem Q_current (hx : Bare F x) (hw : x ∈ W.grading 1) :
    A.Q x = ∑ a, (mode (Y (c a)) (-1) (mode (Y (A.K a)) 0 x) +
      mode (Y (c a)) (-2) (mode (Y (A.K a)) 1 x)) := by
  rw [Q, q, map_smul, mode_smul, LinearMap.smul_apply, Family.mode_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [A.residue_bare hx a, finsum_eq_sum_of_support_subset _ (s := ({0,1} : Finset ℤ))]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton, ite_eq_left le_rfl,
      ite_eq_left (by omega), neg_zero, zero_sub, show (-1-1 : ℤ) = -2 by omega]
    module
  · intro m hm
    by_contra h
    change m ∉ ({0,1} : Finset ℤ) at h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    change _ ≠ 0 at hm
    apply hm
    dsimp only
    split
    · rw [high A.nat (A.wt a) hw m (by omega), map_zero, smul_zero]
    · rfl

end Gauge
end
end VOA.AffineGeneral
