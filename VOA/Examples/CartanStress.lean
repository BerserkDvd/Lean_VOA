/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.MatrixRootCurrents

/-!
# The Cartan conformal vector from a diagonal recursion

The second coefficient of the matrix trace computes the full Sugawara
vector. The same coefficient in the diagonal recursion gives the
Cartan quadratic, since the sum of the diagonal currents vanishes.
-/

namespace VOA.AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl
noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "I" => Fin n
local notation "S" => sl (Fin n) ℂ
local notation "Wt" => Fin n → ℤ

theorem axis_sum : ∑ i : Fin n, axis i = 0 := by
  rw [show (∑ i : Fin n, axis i) = proj (∑ i : Fin n, unit (i,i)) by rw [map_sum]; rfl,
    ComplexFermion.Family.diagonal_units, proj_one]

variable (W : VertexOperatorAlgebra V) (B : VacuumCurrents (form (Fin n)) 1 W.vacuum)
local notation "U" => W.toPreVertexAlgebra.toSuper

def cartanState : V :=
  (2:ℂ)⁻¹ • ∑ i, B.op (-1) (axis i) (B.op (-1) (axis i) W.vacuum)

theorem diagonal_second (he : DiagonalRecursion B) :
    companion B 2 1 = cartanState W B := by
  have e (i : I) : (2:ℂ) • companion B 2 (unit (i,i)) =
      B.op (-1) (axis i) (B.op (-1) (axis i) W.vacuum) +
        B.op (-2) (axis i) W.vacuum := by
    have e0 : companion B 0 (unit (i,i)) = W.vacuum := by
      rw [companion_apply, lift_zero, Matrix.trace_transpose]
      simp [unit]
    have e1 := companion_first B (levelOne_regular _) (unit (i,i))
    rw [inv_one, one_smul] at e1
    have t := he i 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, show 2-(0+1:ℕ) = 1 from rfl,
      show 2-(1+1:ℕ) = 0 from rfl, e0, e1] at t
    norm_num [axis] at t ⊢
    exact t
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
  rw [← Finset.smul_sum, ← map_sum, ComplexFermion.Family.diagonal_units,
    Finset.sum_add_distrib, ← LinearMap.sum_apply, ← map_sum, axis_sum, map_zero,
    LinearMap.zero_apply, add_zero] at t
  rw [cartanState, ← t, inv_smul_smul₀ two_ne_zero]

theorem cartan_stress {α : Type*} [Fintype α] [DecidableEq α]
    (D : LieData (form I) α) (hd : D.h = (Fintype.card I : ℂ))
    (hs : W.conformalVector = sugawara D B) (he : DiagonalRecursion B) :
    W.conformalVector = cartanState W B := by
  rw [hs, sugawara_square, hd, ← diagonal_second W B he, companion_second B (levelOne_regular _),
    mul_one]

/-- Assumptions for the level-one Cartan counting argument. -/
structure CartanModel : Prop where
  real : Realized U B
  one : WeightOne W B
  stress : W.conformalVector = cartanState W B
  nonzero : W.vacuum ≠ 0

def groundEnergy (w : Wt) : ℤ := normSq w / 2

omit [NeZero n] in
theorem groundEnergy_step (w : Wt) (i j : I) (h : i ≠ j) :
    groundEnergy (w + root i j) = groundEnergy w + (w i - w j + 1) := by
  rw [groundEnergy, groundEnergy, normSq_step w i j h]
  omega

namespace CartanModel
variable {W B} (C : CartanModel W B)
  {w : Fin n → ℤ} {d : ℤ} {v : V}
include C

theorem primary (h : v ∈ sector W B w d)
    (ha : ∀ i, ∀ m : ℤ, 0 < m → B.op m (axis i) v = 0) (hv : v ≠ 0) :
    2 * d = normSq w := by
  let f : V →ₗ[ℂ] V :=
    { toFun := fun x => mode ((U).Y x) 1 v
      map_add' := by intros; rw [map_add, mode_add, LinearMap.add_apply]
      map_smul' := by intros; rw [map_smul, mode_smul, LinearMap.smul_apply]; rfl }
  have p (i : I) : f (B.op (-1) (axis i) (B.op (-1) (axis i) W.vacuum)) =
      ((w i : ℂ)^2) • v := by
    have e := quadratic_primary_pair U (Sl2CosetConcrete.voaTranslation W)
      (DSMor.mem_parity_zero_toSuper _) B C.real (axis i) (axis i) (ha i) (ha i)
    have hi : B.op 0 (axis i) v = (w i : ℂ) • v := h.2 i
    rw [hi, map_smul, hi,
      smul_smul, ← sq] at e
    exact e
  have e : (d : ℂ) • v = f W.conformalVector := by
    rw [← W.L_zero_grading _ h.1, VertexOperatorAlgebra.L_def, zero_add]
    rfl
  rw [C.stress, cartanState, map_smul, map_sum] at e
  simp only [p, ← Finset.sum_smul, ← Int.cast_pow, ← Int.cast_sum] at e
  rw [smul_smul] at e
  have t : (d : ℂ) = (2:ℂ)⁻¹ * (↑(∑ i, (w i)^2) : ℂ) := smul_left_injective ℂ hv e
  have r : (2:ℂ) * (d:ℂ) = ↑(∑ i, (w i)^2) := by rw [t, mul_inv_cancel_left₀ two_ne_zero]
  unfold normSq
  exact_mod_cast r

theorem root_shift (i j : I) (m : ℤ) (hv : v ∈ sector W B w d) :
    B.op m (matrixRoot i j) v ∈ sector W B (w + root i j) (d - m) := by
  apply (sector_mem W B).mpr
  refine ⟨grade_shift W B C.real C.one _ _ hv.1, fun k => ?_⟩
  rw [B.comm, ((sector_mem W B).mp hv).2, axis_root]
  simp only [Int.cast_zero, zero_mul, ite_self, zero_smul, add_zero, zero_add,
    map_smul, LinearMap.smul_apply, Pi.add_apply, Int.cast_add, add_smul]

theorem neutral_shift (x : S) (m : ℤ) (hx : ∀ i : I, ⁅axis i,x⁆ = 0)
    (hv : v ∈ sector W B w d) :
    B.op m x v ∈ sector W B w (d - m) := by
  apply (sector_mem W B).mpr
  refine ⟨grade_shift W B C.real C.one _ _ hv.1, fun k => ?_⟩
  rw [B.comm, ((sector_mem W B).mp hv).2, hx]
  simp

theorem below {d : ℤ} {v : V} (h : v ∈ sector W B w d) (lt : d < groundEnergy w) : v = 0 := by
  by_cases hd : d < 0
  · have hv := h.1
    rwa [W.positivity d hd, Submodule.mem_bot] at hv
  by_contra hv
  have ann (i : I) (m : ℤ) (hm : 0 < m) : B.op m (axis i) v = 0 :=
    below (C.neutral_shift _ m (fun j => axis_comm j i) h) (by omega)
  have e := C.primary h ann hv
  unfold groundEnergy at lt
  omega
termination_by (d+1).toNat
decreasing_by omega

end CartanModel

end
end VOA.AffineGeneral.MatrixCurrent
