/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.DiagonalMatrixEnergy

/-!
# Bounding the full current kernel by horizontal singlets

Modulo the range of the diagonal energy one can move every negative
mode to the second factor. The horizontal Casimir then removes the
nonsinglet part without changing the class or the ambient weight.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl Sl2SemiInfinite Sl2CosetConcrete
open Module (End)
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n]
  {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
  {k l : ℂ}
local notation "I" => Fin n
local notation "L" => sl (Fin n) ℂ
local notation "N" => (Fintype.card (Fin n) : ℂ)
variable (V : VertexOperatorAlgebra M) (W : VertexOperatorAlgebra P)
  (X : VacuumCurrents (form (Fin n)) k V.vacuum)
  (Y : VacuumCurrents (form (Fin n)) l W.vacuum)
local notation "T" => ambient V W
local notation "J" => X.tensor Y
variable {E : End ℂ (M ⊗[ℂ] P)}
  (h : CurrentEnergy (ambient V W) (X.tensor Y) E)
  (hg : NegativeGenerated X)
local notation "R" => LinearMap.range E
local notation "Q" => Submodule.mkQ R
local notation "ι" => TensorProduct.mk ℂ M P V.vacuum
local notation "G" => TensorVA.tenGrading V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
local notation "H" => W.toPreVertexAlgebra.toSuper.grading

include h in
theorem transfer (m : ℤ) (hm : m ≤ 0) (a : L) (x : M) (y : P) :
    Q (X.op m a x ⊗ₜ[ℂ] y) = Q (x ⊗ₜ[ℂ] (-Y.op m a y)) := by
  apply (Submodule.Quotient.eq R).mpr
  rw [TensorProduct.tmul_neg, sub_neg_eq_add]
  exact h.mode_range m hm a (x ⊗ₜ[ℂ] y)

include h hg in
theorem vacuum_representative (z : M ⊗[ℂ] P) : ∃ y, Q z = Q (ι y) := by
  let S := LinearMap.range ((Q).comp ι)
  suffices hz : Q z ∈ S by
    obtain ⟨y,hy⟩ := hz
    exact ⟨y,hy.symm⟩
  let F : Submodule ℂ M :=
    { carrier := {x | ∀ y : P, Q (x ⊗ₜ[ℂ] y) ∈ S}
      zero_mem' := by intro; simp
      add_mem' := by
        intro a b ha hb y
        rw [TensorProduct.add_tmul, map_add]
        exact S.add_mem (ha y) (hb y)
      smul_mem' := by
        intro c a ha y
        rw [← TensorProduct.smul_tmul', map_smul]
        exact S.smul_mem c (ha y) }
  have he : F = ⊤ := by
    apply hg F (fun y => ⟨y,rfl⟩)
    intro m hm a x hx y
    rw [transfer V W X Y h m hm.le]
    exact hx _
  induction z with
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | tmul a b =>
    have ha : a ∈ F := by rw [he]; trivial
    exact ha b

omit [NeZero n] in
private theorem projection_map {B C : Type*} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] (B' : ℂ → Submodule ℂ B) (C' : ℂ → Submodule ℂ C)
    [DirectSum.Decomposition B'] [DirectSum.Decomposition C']
    (f : B →ₗ[ℂ] C) (hf : ∀ d x, x ∈ B' d → f x ∈ C' d) (d : ℂ) (x : B) :
    homogProj C' d (f x) = f (homogProj B' d x) := by
  obtain ⟨s,hs,hs0⟩ := exists_sum_homogProj B' x
  have eq : f x = ∑ i ∈ s, f (homogProj B' i x) := by rw [← map_sum, hs]
  rw [eq, map_sum, Finset.sum_eq_single d]
  · exact homogProj_of_mem C' (hf _ _ (homogProj_mem B' d x))
  · exact fun i _ hi => homogProj_of_mem_ne C' hi (hf i _ (homogProj_mem B' i x))
  · intro hi
    rw [hs0 d hi, map_zero, map_zero]

include h hg in
theorem graded_representative (d : ℂ) {z : M ⊗[ℂ] P} (hz : z ∈ G d) :
    ∃ y ∈ H d, Q z = Q (ι y) := by
  let : DirectSum.Decomposition G := (T).isInternal.chooseDecomposition G
  let : DirectSum.Decomposition H :=
    W.toPreVertexAlgebra.toSuper.isInternal.chooseDecomposition H
  have hu (i : ℂ) (y : P) (hy : y ∈ H i) : ι y ∈ G i := by
    have e := tmul_mem_tenGrading_add V.toPreVertexAlgebra.toSuper W.toPreVertexAlgebra.toSuper
      (k := i) V.toPreVertexAlgebra.toSuper.vacuum_mem hy
    rw [zero_add] at e
    exact e
  obtain ⟨y,hy⟩ := vacuum_representative V W X Y h hg z
  have he := BRST.homogProj_mem_range G (e := Equiv.refl ℂ) h.grade d
    ((Submodule.Quotient.eq R).mp hy)
  rw [map_sub, homogProj_of_mem G hz, projection_map H G ι hu] at he
  exact ⟨_, homogProj_mem H d y, (Submodule.Quotient.eq R).mpr he⟩

include h in
theorem horizontal_zero (a : L) (y : P) : Q (ι (Y.op 0 a y)) = 0 := by
  have e := h.mode_range 0 le_rfl a (V.vacuum ⊗ₜ[ℂ] y)
  erw [tensor_tmul X Y 0 a V.vacuum y, X.vacuum 0 le_rfl, TensorProduct.zero_tmul, zero_add] at e
  exact (Submodule.Quotient.mk_eq_zero R).mpr e

variable (hr : Realized W.toPreVertexAlgebra.toSuper Y)
  (hw : WeightOne W Y) (hi : (matrixAction Y).Integral)

include hr hw hi in
theorem split_horizontal {d : ℕ} {x : P} (hx : x ∈ H d) :
    ∃ y ∈ horizontal W Y d, ∃ z, x = y + (matrixAction Y).cas z := by
  let := W.toPreVertexAlgebra.toSuper.finrank d
  have hs : (matrixAction Y).Stable (H d) := by
    intro i j y hy
    have e := current_shift W Y hr hw 0 (matrixRoot i j) d y hy
    rw [Int.cast_zero, sub_zero] at e
    exact e
  have hc (y : P) (hy : y ∈ H d) : (matrixAction Y).cas y ∈ H d := by
    rw [Action.cas_apply]
    exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ fun j _ => hs i j _ (hs j i y hy))
  have hz (y : P) (hy : y ∈ H d) (he : (matrixAction Y).cas ((matrixAction Y).cas y) = 0) :=
    Action.fixed_cas (hi.fixed_of_square hs hy he)
  obtain ⟨y,hy,he,g⟩ := split_zero _ _ hc hz hx
  have hf := hi.fixed_of_square hs hy (by rw [he, map_zero])
  rw [matrixAction_fixed] at hf
  exact ⟨y,hf,g⟩

include h hg hr hw hi in
theorem singlet_representative (d : ℕ) {z : M ⊗[ℂ] P} (hz : z ∈ G d) :
    ∃ y ∈ horizontal W Y d, Q z = Q (ι y) := by
  obtain ⟨x,hx,eq⟩ := graded_representative V W X Y h hg d hz
  obtain ⟨y,hy,u,rfl⟩ := split_horizontal W Y hr hw hi hx
  refine ⟨y,hy,?_⟩
  rw [eq, map_add, map_add, add_eq_left, Action.cas_apply, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ => horizontal_zero V W X Y h (matrixRoot i j) _

include h hg hr hw hi in
theorem piece_upper_bound (d : ℕ) :
    Module.finrank ℂ (piece T J d) ≤ Module.finrank ℂ (horizontal W Y d) := by
  let F := ((Q).comp ι).comp (horizontal W Y d).subtype
  have hf (z : piece T J d) : Q z.val ∈ LinearMap.range F := by
    obtain ⟨y,hy,e⟩ := singlet_representative V W X Y h hg hr hw hi d z.property.1
    exact ⟨⟨y,hy⟩,e.symm⟩
  let f := ((Q).comp (piece T J d).subtype).codRestrict (LinearMap.range F) hf
  refine le_trans (LinearMap.finrank_le_finrank_of_injective (f := f) ?_)
    (LinearMap.finrank_range_le F)
  intro x y e
  exact Subtype.ext (h.quotient_injOn x.property.2 y.property.2 (congrArg Subtype.val e))

end
end VOA.AffineGeneral.MatrixCurrent
