/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneFlow
import VOA.Modules.SquareZero

/-!
# The level-one modules of `𝔰𝔩_N`, and the extension of `L₁(𝔰𝔩_N)` by them

Let `W` be a vertex operator algebra with currents `B` of `𝔰𝔩_n` at level one whose conformal vector
is the Cartan quadratic (`CartanModel`), and let `M_w` be the spectral flow of `W` by the Cartan
current of a weight `w` (`MatrixCurrent.flowModule`): a module on the space of `W` in which a vector
of weight `u` of `W` has the weight `u + w`, up to the common constant `−(∑_i w_i)/n`.

* The energy `L₀ + h₍₀₎` of a spectral flow has the commutators of a grading with the modes
  (`WeakModule.flowEnergy_mode`).  For `M_w` its eigenvalues are integers, with finite-dimensional
  eigenspaces, and bounded below; with a shift this makes `M_w` a graded module
  (`MatrixCurrent.flowGraded`).
* So the square-zero extension `W ⋉ M_w` is a vertex algebra (`MatrixCurrent.flowExt`), with
  currents of `𝔰𝔩_n` at level one (`extCur`), whose modes on `M_w` are `flowCur`.

## Main declarations

* `WeakModule.Graded.ofOperator`.
* `MatrixCurrent.flow_L0` — the energy of the spectral flow.
* `MatrixCurrent.flowGraded`, `flowGraded_eq_bot`, **`flowExt`**.
* `MatrixCurrent.flowCur`, `flowCur_root`, `flowCur_axis`, `extCur`, `extCur_realized`.
-/

namespace VOA

open Module (End)
open Finset (range)

universe u v

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}

/-! ## §1  Gradings from an energy operator -/

namespace WeakModule

variable {M : Type v} [AddCommGroup M] [Module ℂ M] (A : WeakModule W M)

/-- **A grading from an operator** with the commutators of an energy, whose eigenvalues are integers
and whose eigenspaces are finite-dimensional. -/
def Graded.ofOperator (D : End ℂ M)
    (hD : ∀ (u : 𝒱) (n : ℤ) (x : M), D (mode (A.YM u) n x) =
      mode (A.YM u) n (D x) + mode (A.YM (W.L 0 u)) n x - ((n : ℂ) + 1) • mode (A.YM u) n x)
    (hfin : ∀ d : ℤ, FiniteDimensional ℂ (End.eigenspace D (d : ℂ)))
    (hspan : ⨆ d : ℤ, End.eigenspace D (d : ℂ) = ⊤) : A.Graded where
  piece d := End.eigenspace D (d : ℂ)
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((End.eigenspaces_iSupIndep D).comp Int.cast_injective) hspan
  finite := hfin
  mode_mem := by
    intro k l u hu x hx n
    rw [End.mem_eigenspace_iff] at hx ⊢
    rw [hD, hx, W.L_zero_grading u hu, map_smul, map_smul, mode_smul, LinearMap.smul_apply]
    push_cast
    module

end WeakModule

/-! ## §2  Currents on a module and on the extension -/

namespace AffineGeneral.VacuumCurrents

open WeakModule

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ}
  {M : Type v} [AddCommGroup M] [Module ℂ M]
  (B : VacuumCurrents κ k W.vacuum) (hr : Realized W.toPreVertexAlgebra.toSuper B)
  (A : WeakModule W M)

/-- **The currents on a module**: the modes of the fields of the currents.  The module need not
contain a vacuum vector; the structure is used with the zero vector. -/
def onModule : VacuumCurrents κ k (0 : M) where
  op m :=
    { toFun := fun x => mode (A.YM (B.op (-1) x W.vacuum)) m
      map_add' := fun x y => by rw [map_add, LinearMap.add_apply, map_add, mode_add]
      map_smul' := fun c x => by
        rw [map_smul, LinearMap.smul_apply, map_smul, mode_smul, RingHom.id_apply] }
  vacuum _ _ _ := map_zero _
  comm m n x y u := by
    have hreal : ∀ i : ℤ, mode (W.Y (B.op (-1) x W.vacuum)) i = B.op i x := fun i => hr i x
    have h0 : ∀ i : ℕ, mode (W.Y (B.op (-1) x W.vacuum)) i (B.op (-1) y W.vacuum) =
        if i = 0 then B.op (-1) ⁅x, y⁆ W.vacuum else if i = 1 then (k * κ x y) •
          W.vacuum else 0 := by
      intro i
      rw [hreal, B.comm, B.vacuum i (Int.natCast_nonneg i), map_zero, zero_add]
      rcases Nat.lt_trichotomy i 1 with h | h | h
      · obtain rfl : i = 0 := by omega
        rw [ite_eq_left rfl, ite_eq_right (show ¬ (((0 : ℕ) : ℤ) + -1 = 0) by norm_num), zero_smul,
          add_zero, Nat.cast_zero, zero_add]
      · subst h
        rw [ite_eq_right (show ¬ ((1 : ℕ) = 0) by norm_num), ite_eq_left (rfl : (1 : ℕ) = 1),
          ite_eq_left (show (((1 : ℕ) : ℤ) + -1 = 0) by norm_num), B.vacuum _ (by norm_num),
          zero_add]
        push_cast
        rw [one_mul]
      · rw [ite_eq_right (show ¬ (i = 0) by omega), ite_eq_right (show ¬ (i = 1) by omega),
          ite_eq_right (show ¬ ((i : ℤ) + -1 = 0) by omega), zero_smul, add_zero,
          B.vacuum _ (by omega)]
    have h1 := A.mode_comm (B.op (-1) x W.vacuum) (B.op (-1) y W.vacuum) (I := 2)
      (fun i hi => by rw [h0, ite_eq_right (by omega), ite_eq_right (by omega)]) m n u
    have e1 : cbz m ((1 : ℕ) : ℤ) = m := by simp [cbz, gBinom]
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h0, ite_eq_left rfl,
      ite_eq_right (by norm_num), ite_eq_left rfl, map_smul, mode_smul, LinearMap.smul_apply, e1,
      Nat.cast_zero, cbz_zero, one_smul, sub_zero, Nat.cast_one] at h1
    have h2 : mode (A.YM W.vacuum) (m + n - 1) u = if m + n = 0 then u else 0 := by
      have h := A.act_vacuum (m + n - 1) u
      rw [act_def] at h
      rw [h]
      by_cases hmn : m + n = 0
      · rw [ite_eq_left (by omega), ite_eq_left hmn]
      · rw [ite_eq_right (by omega), ite_eq_right hmn]
    rw [h2] at h1
    change mode (A.YM (B.op (-1) x W.vacuum)) m (mode (A.YM (B.op (-1) y W.vacuum)) n u) =
      mode (A.YM (B.op (-1) y W.vacuum)) n (mode (A.YM (B.op (-1) x W.vacuum)) m u) +
        mode (A.YM (B.op (-1) ⁅x, y⁆ W.vacuum)) (m + n) u + _
    rw [sub_eq_iff_eq_add.mp h1]
    split_ifs
    · module
    · rw [smul_zero, smul_zero, zero_smul]
      abel

@[simp] theorem onModule_op (m : ℤ) (x : 𝔤) :
    (B.onModule hr A).op m x = mode (A.YM (B.op (-1) x W.vacuum)) m := rfl

variable {A} (G : A.Graded)

/-- **The currents on the square-zero extension** of the algebra by a module. -/
def onExtension : VacuumCurrents κ k G.extension.toSuper.vacuum where
  op m :=
    { toFun := fun x => LinearMap.prodMap (B.op m x) ((B.onModule hr A).op m x)
      map_add' := fun x y => LinearMap.ext fun z => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun c x => LinearMap.ext fun z => by
        rw [map_smul, map_smul]
        rfl }
  vacuum m hm x := Prod.ext (B.vacuum m hm x) (map_zero ((B.onModule hr A).op m x))
  comm m n x y u := Prod.ext (B.comm m n x y u.1) ((B.onModule hr A).comm m n x y u.2)

@[simp] theorem onExtension_op (m : ℤ) (x : 𝔤) (z : 𝒱 × M) :
    (B.onExtension hr G).op m x z = (B.op m x z.1, (B.onModule hr A).op m x z.2) := rfl

theorem onExtension_op_vacuum (m : ℤ) (x : 𝔤) :
    (B.onExtension hr G).op m x G.extension.toSuper.vacuum = (B.op m x W.vacuum, 0) :=
  Prod.ext rfl (map_zero ((B.onModule hr A).op m x))

/-- The currents of the extension are the modes of their fields. -/
theorem onExtension_realized : Realized G.extension.toSuper (B.onExtension hr G) := by
  intro m x
  refine LinearMap.ext fun z => ?_
  rw [onExtension_op_vacuum, onExtension_op]
  have h1 : mode (G.extension.Y (B.op (-1) x W.vacuum, 0)) m z =
      (mode (W.Y (B.op (-1) x W.vacuum)) m z.1, mode (A.YM (B.op (-1) x W.vacuum)) m z.2) :=
    G.extension_mode_inl _ z m
  refine h1.trans (Prod.ext ?_ rfl)
  exact LinearMap.congr_fun (hr m x) z.1

end AffineGeneral.VacuumCurrents

/-! ## §3  The level-one modules as graded modules -/

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl WeakModule

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}

/-- Subspaces of independent subspaces that span everything are equal to them. -/
theorem eq_of_le_of_iSup_eq_top {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    {S T : ι → Submodule ℂ X} (h : ∀ i, S i ≤ T i) (hS : ⨆ i, S i = ⊤) (hT : iSupIndep T) (i : ι) :
    S i = T i := by
  refine le_antisymm (h i) fun x hx => ?_
  have h1 : x ∈ S i ⊔ ⨆ (j) (_ : j ≠ i), S j := by
    rw [← iSup_split_single]
    rw [hS]
    trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h1
  have h2 : z ∈ T i := by
    have h3 := Submodule.sub_mem _ hx (h i hy)
    rwa [add_sub_cancel_left] at h3
  have h4 : z ∈ ⨆ (j) (_ : j ≠ i), T j := iSup₂_mono (fun j _ => h j) hz
  rw [Submodule.disjoint_def.mp (hT i) z h2 h4, add_zero]
  exact hy

variable (C : CartanModel W B) (hi : (matrixAction B).Integral) (w : Fin n → ℤ)

variable (W B) in
/-- The degree on `M_w`: the energy `L₀ + h₍₀₎`, shifted by `∑_i w_i²` so that its eigenvalues are
natural numbers. -/
def flowDegree : End ℂ V :=
  (adjointWeakModule W).flowEnergy (flowState B w) + ((∑ i, w i * w i : ℤ) : ℂ) • 1

include C in
/-- The degree of a vector of weight `u` and energy `e` of `W`. -/
theorem flowDegree_sector {u : Fin n → ℤ} {e : ℤ} {x : V} (hx : x ∈ sector W B u e) :
    flowDegree W B w x = ((e + ∑ i, w i * u i + ∑ i, w i * w i : ℤ) : ℂ) • x := by
  have h1 : mode (W.Y W.conformalVector) 1 x = (e : ℂ) • x := W.L0_grading x hx.1
  have h2 : mode (W.Y (flowState B w)) 0 x = ((∑ i, w i * u i : ℤ) : ℂ) • x := by
    rw [flowState, current_mode C, cartanEl, map_sum, LinearMap.sum_apply]
    have h3 : ∀ i, B.op 0 (axis i) x = (u i : ℂ) • x := hx.2
    simp only [map_smul, LinearMap.smul_apply, h3, smul_smul]
    rw [← Finset.sum_smul]
    push_cast
    rfl
  change mode (W.Y W.conformalVector) 1 x + mode (W.Y (flowState B w)) 0 x +
    ((∑ i, w i * w i : ℤ) : ℂ) • x = _
  rw [h1, h2]
  push_cast
  module

include C hi in
theorem flowGrade_eq_eigenspace (d : ℤ) :
    flowGrade W B w (d - ∑ i, w i * w i) = End.eigenspace (flowDegree W B w) (d : ℂ) := by
  have hle : ∀ d : ℤ, flowGrade W B w (d - ∑ i, w i * w i) ≤
      End.eigenspace (flowDegree W B w) (d : ℂ) := by
    intro d
    refine iSup_le fun u x hx => ?_
    rw [End.mem_eigenspace_iff, flowDegree_sector C w hx]
    congr 2
    ring
  refine eq_of_le_of_iSup_eq_top hle ?_
    ((End.eigenspaces_iSupIndep _).comp Int.cast_injective) d
  rw [eq_top_iff, ← flowGrade_iSup hi C w]
  exact iSup_le fun d => le_iSup_of_le (d + ∑ i, w i * w i) (by rw [add_sub_cancel_right])

/-- **The level-one module `M_w` as a graded module**, with the degree `L₀ + h₍₀₎ + ∑_i w_i²`. -/
def flowGraded : (flowModule C hi w).Graded :=
  Graded.ofOperator (flowModule C hi w) (flowDegree W B w)
    (fun u m x => by
      have h := (adjointWeakModule W).flowEnergy_mode (integralCharges C hi w) u m x
      rw [flowDegree, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_add, map_smul]
      change (adjointWeakModule W).flowEnergy (flowState B w)
        (mode ((flowModule C hi w).YM u) m x) + _ = _
      rw [show (adjointWeakModule W).flowEnergy (flowState B w)
        (mode ((flowModule C hi w).YM u) m x) = _ from h]
      change mode ((flowModule C hi w).YM u) m _ + mode ((flowModule C hi w).YM (W.L 0 u)) m x -
        ((m : ℂ) + 1) • mode ((flowModule C hi w).YM u) m x + _ = _
      abel)
    (fun d => by
      rw [← flowGrade_eq_eigenspace C hi w d]
      exact flowGrade_finite C w _)
    (by
      rw [eq_top_iff, ← flowGrade_iSup hi C w]
      refine iSup_le fun d => le_iSup_of_le (d + ∑ i, w i * w i) ?_
      rw [← flowGrade_eq_eigenspace C hi w, add_sub_cancel_right])

theorem flowGraded_piece (d : ℤ) :
    (flowGraded C hi w).piece d = flowGrade W B w (d - ∑ i, w i * w i) :=
  (flowGrade_eq_eigenspace C hi w d).symm

/-- A vector of weight `u` and energy `e` of `W` has the degree `e + (w, u) + (w, w)` in `M_w`. -/
theorem mem_flowGraded {u : Fin n → ℤ} {e : ℤ} {x : V} (hx : x ∈ sector W B u e) :
    x ∈ (flowGraded C hi w).piece (e + ∑ i, w i * u i + ∑ i, w i * w i) :=
  End.mem_eigenspace_iff.mpr (flowDegree_sector C w hx)

/-- The degrees of `M_w` are natural numbers. -/
theorem flowGraded_eq_bot {d : ℤ} (hd : d < 0) : (flowGraded C hi w).piece d = ⊥ := by
  rw [flowGraded_piece, eq_bot_iff]
  refine iSup_le fun u x hx => ?_
  rw [Submodule.mem_bot]
  refine C.below hx ?_
  have h3 : ∑ i, (u i + w i) * (u i + w i) =
      normSq u + 2 * ∑ i, w i * u i + ∑ i, w i * w i := by
    rw [normSq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : 0 ≤ ∑ i, (u i + w i) * (u i + w i) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h5 : 0 ≤ ∑ i, w i * w i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [groundEnergy]
  omega

/-- The norm of the traceless part of a weight. -/
def tracelessNorm (w : Fin n → ℤ) : ℂ := ∑ i, (w i : ℂ) ^ 2 - (n : ℂ)⁻¹ * (∑ i, (w i : ℂ)) ^ 2

include C in
/-- **`L₀` on the level-one module `M_w`**: the degree minus `(w, w)`, plus half the norm of the
traceless part of `w`. -/
theorem flow_L0 (x : V) :
    mode ((flowModule C hi w).YM W.conformalVector) 1 x = flowDegree W B w x -
      ((∑ i, w i * w i : ℤ) : ℂ) • x + (tracelessNorm w / 2) • x := by
  -- the products of the Cartan current of `w` with the conformal vector
  have hprod : ∀ (m : ℤ), 0 ≤ m → B.op m (cartanEl w) W.conformalVector =
      if m = 1 then flowState B w else 0 := by
    intro m hm
    have h1 : ∀ i, B.op m (cartanEl w) (B.op (-1) (axis i) (B.op (-1) (axis i) W.vacuum)) =
        if m = 1 then (2 * form (Fin n) (cartanEl w) (axis i)) • B.op (-1) (axis i) W.vacuum
          else 0 := by
      intro i
      have h2 : ∀ y, B.op m (cartanEl w) (B.op (-1) (axis i) y) =
          B.op (-1) (axis i) (B.op m (cartanEl w) y) +
            if m = 1 then form (Fin n) (cartanEl w) (axis i) • y else 0 := by
        intro y
        rw [B.comm, cartanEl_axis, map_zero, LinearMap.zero_apply, add_zero]
        congr 1
        by_cases h : m = 1
        · subst h
          rw [ite_eq_left (by norm_num), ite_eq_left rfl, Int.cast_one, one_mul, one_mul]
        · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
      rw [h2, h2, B.vacuum m hm, map_zero, zero_add]
      by_cases h : m = 1
      · simp only [ite_eq_left h, map_smul]
        module
      · simp only [ite_eq_right h, map_zero, add_zero]
    rw [C.stress, cartanState, map_smul, map_sum]
    simp only [h1]
    by_cases h : m = 1
    · simp only [ite_eq_left h]
      have h3 : flowState B w = ∑ i, form (Fin n) (cartanEl w) (axis i) •
          B.op (-1) (axis i) W.vacuum := by
        have h4 : ∑ i, B.op (-1) (axis i) W.vacuum = 0 := by
          have h5 : B.op (-1) (∑ i, axis i) W.vacuum = 0 := by
            rw [axis_sum, map_zero, LinearMap.zero_apply]
          rwa [map_sum, LinearMap.sum_apply] at h5
        simp only [form_cartanEl_axis, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h4,
          smul_zero, sub_zero]
        rw [flowState, cartanEl, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply]
      rw [h3, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      ring
    · simp only [ite_eq_right h, Finset.sum_const_zero, smul_zero]
  have hself : ∀ (m : ℤ), 0 ≤ m → B.op m (cartanEl w) (flowState B w) =
      if m = 1 then tracelessNorm w • W.vacuum else 0 := by
    intro m hm
    rw [flowState, B.comm, B.vacuum m hm, map_zero, zero_add, lie_self, map_zero,
      LinearMap.zero_apply, zero_add]
    by_cases h : m = 1
    · subst h
      rw [ite_eq_left (by norm_num), ite_eq_left rfl, Int.cast_one, one_mul, one_mul]
      congr 1
      rw [cartanEl, map_sum]
      simp only [map_smul, smul_eq_mul]
      have h6 : ∀ i, form (Fin n) (∑ j, (w j : ℂ) • axis j) (axis i) =
          (w i : ℂ) - (n : ℂ)⁻¹ * ∑ j, (w j : ℂ) := form_cartanEl_axis w
      simp only [h6, tracelessNorm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring_nf
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  have hm : ∀ (m : ℤ) (y : V), mode (W.Y (flowState B w)) m y =
    B.op m (cartanEl w) y := fun m y => by
    rw [flowState, current_mode C]
  have key := (adjointWeakModule W).flow_mode_conformal (integralCharges C hi w)
    (c := tracelessNorm w)
    (by rw [hm, hprod 0 le_rfl, ite_eq_right (by norm_num)])
    (by rw [hm, hprod 1 (by norm_num), ite_eq_left rfl])
    (fun m => by rw [hm, hprod _ (by omega), ite_eq_right (by omega)])
    (by rw [hm, hself 1 (by norm_num), ite_eq_left rfl])
    (fun m => by rw [hm, hself _ (by omega), ite_eq_right (by omega)]) 1 x
  rw [ite_eq_left rfl, sub_self] at key
  refine Eq.trans key ?_
  change mode (W.Y W.conformalVector) 1 x + mode (W.Y (flowState B w)) 0 x +
    (tracelessNorm w / 2) • x = (mode (W.Y W.conformalVector) 1 x +
      mode (W.Y (flowState B w)) 0 x + ((∑ i, w i * w i : ℤ) : ℂ) • x) -
        ((∑ i, w i * w i : ℤ) : ℂ) • x + (tracelessNorm w / 2) • x
  abel

/-- **The extension of `W` by the level-one module `M_w`.** -/
abbrev flowExt : PreVertexAlgebra (V × V) := (flowGraded C hi w).extension

/-- **The currents of `𝔰𝔩_n` on the level-one module `M_w`.** -/
abbrev flowCur : VacuumCurrents (form (Fin n)) 1 (0 : V) := B.onModule C.real (flowModule C hi w)

/-- The root currents of `M_w`. -/
theorem flowCur_root {i j : Fin n} (hij : i ≠ j) (k : ℤ) :
    (flowCur C hi w).op k (matrixRoot i j) = B.op (k + (w i - w j)) (matrixRoot i j) :=
  flow_root_mode C hi w hij k

/-- The Cartan currents of `M_w`. -/
theorem flowCur_axis (i : Fin n) (k : ℤ) (x : V) :
    (flowCur C hi w).op k (axis i) x = B.op k (axis i) x +
      if k = 0 then ((w i : ℂ) - (n : ℂ)⁻¹ * ∑ j, (w j : ℂ)) • x else 0 :=
  flow_axis_mode C hi w i k x

/-- The currents of `𝔰𝔩_n` on the extension. -/
abbrev extCur : VacuumCurrents (form (Fin n)) 1 (flowExt C hi w).toSuper.vacuum :=
  B.onExtension C.real (flowGraded C hi w)

theorem extCur_realized : Realized (flowExt C hi w).toSuper (extCur C hi w) :=
  B.onExtension_realized C.real (flowGraded C hi w)

theorem flowExt_natSupported : DSMor.NatSupported (flowExt C hi w).toSuper.grading :=
  (flowGraded C hi w).extension_natSupported fun _ hd => flowGraded_eq_bot C hi w hd

end

end AffineGeneral.MatrixCurrent

end VOA
