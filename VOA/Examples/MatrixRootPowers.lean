/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixRootCurrents
import VOA.Examples.SimpleCurrentProjection

/-!
# Powers of a long root current

The double bracket with a matrix root gives the singular power at
every nonnegative integral level. Separation by nonnegative modes
then gives the relation in the simple quotient.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl DiagonalProjection
open scoped TensorProduct
noncomputable section

variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ
local notation "D" => data I

open VacuumMoments
local notation "L" => sl (Fin n) ℂ

variable {i j : Fin n}

theorem matrixRoot_val (h : i ≠ j) : (matrixRoot i j).val = Matrix.single i j 1 := by
  simp [matrixRoot, proj_val, unit, h]

theorem root_isotropic (h : i ≠ j) : form I (matrixRoot i j) (matrixRoot i j) = 0 := by
  rw [form_apply, matrixRoot_val h, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  simp

theorem root_twice (h : i ≠ j) (a : L) :
    ⁅⁅a, matrixRoot i j⁆, matrixRoot i j⁆ =
      (-2 * form I a (matrixRoot i j)) • matrixRoot i j := by
  let E : Matrix I I ℂ := Matrix.single i j 1
  have hs : E * E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  have he : E * a.val * E = a.val j i • E := by
    ext b c
    by_cases hc : c = j
    · subst c
      by_cases hb : b = i
      · subst b
        simp [E]
      simp [E, hb, Ne.symm hb]
    simp [E, hc, Ne.symm hc]
  apply Subtype.ext
  rw [sl_bracket, sl_bracket, Submodule.coe_smul_of_tower, form_apply, matrixRoot_val h]
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]
  change (a.val * E - E * a.val) * E - E * (a.val * E - E * a.val) = _
  rw [sub_mul, mul_sub, mul_assoc a.val, ← mul_assoc E a.val, ← mul_assoc E E,
    hs, he, mul_zero, zero_mul]
  change _ = (-2 * a.val j i) • E
  module

section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {b : LinearMap.BilinForm ℂ 𝔤}
  {v : M} {k : ℂ} (A : VacuumCurrents b k v) (e : 𝔤)
  (ht : ∀ a, ⁅⁅a, e⁆, e⁆ = (-2 * b a e) • e)

def rootPower : ℕ → M
  | 0 => v
  | q + 1 => A.op (-1) e (rootPower q)

include ht in
theorem rootPower_zero (a : 𝔤) (q : ℕ) :
    A.op 0 ⁅a, e⁆ (rootPower A e q) =
      (-2 * q * b a e : ℂ) • rootPower A e q := by
  induction q with
  | zero => simp [rootPower, A.vacuum 0 le_rfl]
  | succ q ih =>
    rw [rootPower, A.comm, ih, ht, zero_add, map_smul, map_smul, LinearMap.smul_apply]
    simp only [neg_eq_zero, one_ne_zero, ite_false, zero_smul, add_zero]
    rw [← add_smul, Nat.cast_succ]
    congr 1
    ring

include ht in
theorem rootPower_one (a : 𝔤) (q : ℕ) :
    A.op 1 a (rootPower A e (q + 1)) =
      (((q : ℂ) + 1) * (k - q) * b a e) • rootPower A e q := by
  induction q with
  | zero =>
    simp [rootPower, A.comm, A.vacuum 0 le_rfl, A.vacuum 1 (by decide)]
  | succ q ih =>
    rw [rootPower.eq_2 A e (q + 1), A.comm, ih, add_neg_cancel,
      rootPower_zero A e ht, map_smul, rootPower.eq_2 A e q]
    rw [ite_eq_left rfl, Int.cast_one, ← add_smul, ← add_smul, Nat.cast_succ]
    congr 1
    ring

end

section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {b : LinearMap.BilinForm ℂ 𝔤}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (T : LieData b ι)
  {k : ℂ} (V : VertexOperatorAlgebra M) (A : VacuumCurrents b k V.vacuum)
  (hr : Realized V.toPreVertexAlgebra.toSuper A) (hw : WeightOne V A)
  (hv : V.vacuum ≠ 0)
  (sep : Separates (fun p : 𝔤 × ℕ => A.op p.2 p.1) (bra V hv))

include hr hw sep in
theorem primary_vanishes {q : ℕ} (hq : 0 < q)
    {x : M} (hx : x ∈ V.toPreVertexAlgebra.toSuper.grading q)
    (hp : ∀ m : ℤ, 0 < m → ∀ a, A.op m a x = 0) : x = 0 := by
  let S := V.toPreVertexAlgebra.toSuper.grading q ⊓
    ⨅ m : ℤ, ⨅ _ : 0 < m, ⨅ a, LinearMap.ker (A.op m a)
  have mem (y : M) : y ∈ S ↔ y ∈ V.toPreVertexAlgebra.toSuper.grading q ∧
      ∀ m : ℤ, 0 < m → ∀ a, A.op m a y = 0 := by simp only [S, Submodule.mem_inf,
        Submodule.mem_iInf, LinearMap.mem_ker]
  have he : S = ⊥ := by
    apply sep S
    · rintro ⟨a,m⟩ y hy
      obtain ⟨hy,ha⟩ := (mem _).mp hy
      change A.op (m : ℤ) a y ∈ S
      by_cases hm : m = 0
      · subst m
        rw [Nat.cast_zero]
        apply (mem _).mpr
        refine ⟨?_,fun r hr' c => ?_⟩
        · simpa only [Int.cast_zero, sub_zero] using current_shift V A hr hw 0 a q y hy
        rw [A.comm, add_zero, ha r hr', ha r hr', map_zero, ite_eq_right hr'.ne', zero_smul,
          zero_add, zero_add]
      rw [ha _ (by omega)]
      exact S.zero_mem
    intro y hy
    apply bra_vanish V hv (show (q : ℤ) ≠ 0 by omega)
    rw [← V.toPreVertexAlgebra.gradingC_intCast, Int.cast_natCast]
    exact hy.1
  simpa only [he, Submodule.mem_bot] using (mem x).mpr ⟨hx,hp⟩

include hr hw sep in
theorem power_vanishes (hd : T.h ≠ 0) {q : ℕ} (hk : k = q)
    (e : 𝔤) (ht : ∀ a, ⁅⁅a, e⁆, e⁆ = (-2 * b a e) • e) :
    rootPower A e (q + 1) = 0 := by
  have grade (r : ℕ) : rootPower A e r ∈ V.toPreVertexAlgebra.toSuper.grading r := by
    induction r with
    | zero => rw [Nat.cast_zero, rootPower]; exact V.toPreVertexAlgebra.toSuper.vacuum_mem
    | succ r ih =>
      simpa only [Nat.cast_succ, rootPower, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
        using current_shift V A hr hw (-1) e r _ ih
  apply primary_vanishes V A hr hw hv sep (Nat.succ_pos q) (grade _)
  apply positive_of_one A T hd
  intro a
  rw [rootPower_one A e ht, sub_eq_zero.mpr hk, mul_zero, zero_mul, zero_smul]

theorem simple_power [FiniteDimensional ℂ 𝔤] (hd : T.h ≠ 0) (hs : k + T.h ≠ 0)
    {q : ℕ} (hk : k = q) (e : 𝔤) (ht : ∀ a, ⁅⁅a, e⁆, e⁆ = (-2 * b a e) • e) :
    rootPower (simple T k hs) e (q + 1) = 0 :=
  power_vanishes T (simpleVOA T k hs) (simple T k hs) (simple_realized T k hs)
    (simple_weightOne T k hs) (simpleVOA_isSimple T k hs).vacuum_ne_zero
    (simple_separates T k hs) hd hk e ht

end


end
end VOA.AffineGeneral.MatrixCurrent
