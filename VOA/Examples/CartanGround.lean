/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CartanStress

/-!
# Ground spaces at level one

An affine root mode at the difference of the two ground energies gives
an isomorphism between the ground spaces. Each integral zero-sum weight
can be reduced to zero by strictly decreasing its squared norm.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl
noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "I" => Fin n
local notation "S" => sl (Fin n) ℂ
local notation "Wt" => Fin n → ℤ

variable (W : VertexOperatorAlgebra V) (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
local notation "U" => W.toPreVertexAlgebra.toSuper

namespace CartanModel
variable {W B} (C : CartanModel W B)
  {w : Fin n → ℤ} {d : ℤ} {v : V}
include C

omit C [NeZero n] in
private theorem components (w : Wt) (i j : I) (hne : i ≠ j) :
    (w + root i j) i = w i + 1 ∧ (w + root i j) j = w j - 1 := by
  simp [root, hne, Ne.symm hne, sub_eq_add_neg]

theorem ground_step (w : Wt) (i j : I) (hne : i ≠ j) :
    Module.finrank ℂ (sector W B (w + root i j) (groundEnergy (w + root i j))) =
      Module.finrank ℂ (sector W B w (groundEnergy w)) := by
  let u := w + root i j
  let m := w j - w i - 1
  let L := sector W B w (groundEnergy w)
  let R := sector W B u (groundEnergy u)
  have eu : groundEnergy u = groundEnergy w - m := by
    unfold u m
    rw [groundEnergy_step _ _ _ hne]
    omega
  have ei : u i = w i + 1 := (components w i j hne).1
  have ej : u j = w j - 1 := (components w i j hne).2
  have fx (v : V) (h : v ∈ L) : B.op m (matrixRoot i j) v ∈ R := by
    unfold R
    rw [eu]
    exact C.root_shift i j m h
  have fy (v : V) (h : v ∈ R) : B.op (-m) (matrixRoot j i) v ∈ L := by
    have e := C.root_shift j i (-m) h
    rw [show u + root j i = w by
      unfold u root
      abel, eu, sub_neg_eq_add, sub_add_cancel] at e
    exact e
  have comm (z : Wt) (d : ℤ) (v : V) (h : v ∈ sector W B z d) :
      B.op m (matrixRoot i j) (B.op (-m) (matrixRoot j i) v) =
        B.op (-m) (matrixRoot j i) (B.op m (matrixRoot i j) v) +
          (↑(z i - z j + m) : ℂ) • v := by
    rw [B.comm, add_neg_cancel, matrixRoot_lie, ite_eq_left rfl, ite_eq_left rfl, root_pair hne,
      ite_eq_left rfl, map_sub, LinearMap.sub_apply]
    have hx (k : I) : B.op 0 (matrixRoot k k) v = (z k : ℂ) • v := h.2 k
    rw [hx, hx, Int.cast_add, Int.cast_sub (z i), add_smul, sub_smul, mul_one, mul_one, add_assoc]
  let f : L →ₗ[ℂ] R := (B.op m (matrixRoot i j)).restrict fx
  let g : R →ₗ[ℂ] L := (B.op (-m) (matrixRoot j i)).restrict fy
  refine (LinearEquiv.ofLinearMap f g ?_ ?_).finrank_eq.symm
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change B.op m (matrixRoot i j) (B.op (-m) (matrixRoot j i) x.val) = x.val
    have hz := C.below (C.root_shift i j m x.property) (by
      rw [groundEnergy_step u i j hne, ei, ej]
      unfold m
      omega)
    rw [comm _ _ _ x.property, hz, map_zero, zero_add,
      show u i - u j + m = 1 by unfold m; omega, Int.cast_one, one_smul]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change B.op (-m) (matrixRoot j i) (B.op m (matrixRoot i j) x.val) = x.val
    have hz := C.below (C.root_shift j i (-m) x.property) (by
      rw [groundEnergy_step _ _ _ hne.symm]
      unfold m
      omega)
    have e := comm _ _ _ x.property
    rw [hz, map_zero, show w i - w j + m = -1 by unfold m; omega, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e.symm

theorem ground_zero : Module.finrank ℂ (sector W B 0 (groundEnergy (0 : Wt))) = 1 := by
  have h : sector W B 0 (groundEnergy (0 : Wt)) = Submodule.span ℂ {W.vacuum} := by
    rw [show groundEnergy (0 : Wt) = 0 by simp [groundEnergy, normSq]]
    refine le_antisymm (fun _ hv => ?_) (Submodule.span_le.mpr ?_)
    · rw [← W.vacuum_grade]
      exact hv.1
    · rintro _ (rfl : _ = W.vacuum)
      change W.vacuum ∈ sector W B 0 0
      rw [sector_mem, W.vacuum_grade]
      exact ⟨Submodule.mem_span_singleton_self _, by simp [B.vacuum 0 le_rfl]⟩
  rw [h, finrank_span_singleton C.nonzero]

theorem ground (w : Wt) (hw : ∑ i, w i = 0) :
    Module.finrank ℂ (sector W B w (groundEnergy w)) = 1 := by
  by_cases hz : w = 0
  · subst w; exact C.ground_zero
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  change w k ≠ 0 at hk
  obtain ⟨i, hi⟩ : ∃ i, w i < 0 := by
    by_contra! h
    exact hw.symm.not_lt (Finset.sum_pos' (fun j _ => h j) ⟨k, Finset.mem_univ k,
      lt_of_le_of_ne (h k) hk.symm⟩)
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! h
    exact hw.not_lt (Finset.sum_neg' (fun k _ => h k) ⟨i, Finset.mem_univ i, hi⟩)
  have ne : i ≠ j := by rintro rfl; omega
  have hw' : ∑ k, (w + root i j) k = 0 := by
    simp [root, Pi.single_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw]
  rw [← C.ground_step w i j ne]
  exact ground (w + root i j) hw'
termination_by (normSq w).toNat
decreasing_by
  rw [normSq_step _ _ _ ne]
  have := normSq_pos hz
  omega

end CartanModel

end
end VOA.AffineGeneral.MatrixCurrent
