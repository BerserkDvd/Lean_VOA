/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneScreening
import VOA.Examples.ShiftedModule
import VOA.Representation.InvariantModes

/-!
# The spectral flow of the vacuum module of `𝔰𝔩_N` at level one

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_n` at level one whose conformal vector is
the Cartan quadratic (`CartanModel`), for example the simple affine vertex operator algebra
`L₁(𝔰𝔩_n)`, and let `w : Fin n → ℤ`.  The Cartan current `h_w = ∑_i w_i H_i` has integral charges
(`integralCharges`), and the spectral flow of `W` by `h_w` is a module `M_w` on the space of `W`, in
which the root currents act by

  `E_ij^w₍ₖ₎ = E_ij₍ₖ₊w_i−w_j₎`.

The zero modes of the currents of `M_w`, with the constant `(∑_i w_i)/n` added to the diagonal ones,
give an action of the matrix units on `M_w` (`flowAction`), with integral weights; the vacuum of `W`
has the weight `w`.  The action is locally finite (`flowAction_locallyFinite`), since the energy
`L₀ + h_w₍₀₎` commutes with it and has finite-dimensional eigenspaces.

If `W` is simple, `M_w` is irreducible, and the modes of the singlets of `W` act irreducibly on the
space of the lowest weight vectors of `M_w` of a given weight (`exists_singlet_modes`).

## Main declarations

* `MatrixCurrent.cartanEl`, `flowState`, `integralCharges`, `flowModule`.
* `flow_root_mode`, `flow_axis_mode` — the currents of the spectral flow.
* `flowAction`, `flowAction_locallyFinite`, `flow_derives`.
* **`exists_singlet_modes`.**
-/

namespace VOA.AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl WeakModule
open Module (End)

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : VertexOperatorAlgebra V} {B : VacuumCurrents (form (Fin n)) 1 W.vacuum}

/-! ## §1  The current of a weight -/

/-- The element `∑_i w_i H_i` of the Cartan subalgebra. -/
def cartanEl (w : Fin n → ℤ) : sl (Fin n) ℂ := ∑ i, (w i : ℂ) • axis i

theorem cartanEl_root (w : Fin n → ℤ) (i j : Fin n) :
    ⁅cartanEl w, matrixRoot i j⁆ = ((w i - w j : ℤ) : ℂ) • matrixRoot i j := by
  rw [cartanEl, sum_lie]
  simp only [smul_lie, axis_root, smul_smul, ← Finset.sum_smul]
  congr 1
  simp [root, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

theorem cartanEl_axis (w : Fin n → ℤ) (i : Fin n) : ⁅cartanEl w, axis i⁆ = 0 := by
  rw [cartanEl, sum_lie]
  simp only [smul_lie, axis_comm, smul_zero, Finset.sum_const_zero]

theorem form_cartanEl_axis (w : Fin n → ℤ) (i : Fin n) :
    form (Fin n) (cartanEl w) (axis i) = (w i : ℂ) - (n : ℂ)⁻¹ * ∑ j, (w j : ℂ) := by
  rw [cartanEl, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, axis_pair, Fintype.card_fin, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem form_cartanEl_root (w : Fin n → ℤ) {i j : Fin n} (hij : i ≠ j) :
    form (Fin n) (cartanEl w) (matrixRoot i j) = 0 := by
  rw [cartanEl, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, form_axis_root hij, smul_zero]

variable (B) in
/-- The state of the Cartan current of a weight. -/
def flowState (w : Fin n → ℤ) : V := B.op (-1) (cartanEl w) W.vacuum

variable (C : CartanModel W B)

include C in
theorem current_mode (x : sl (Fin n) ℂ) (k : ℤ) :
    mode (W.Y (B.op (-1) x W.vacuum)) k = B.op k x := C.real k x

include C in
/-- **The Cartan current of an integral weight has integral charges.** -/
theorem integralCharges (hi : (matrixAction B).Integral) (w : Fin n → ℤ) :
    IntegralCharges W (flowState B w) where
  weight := by
    have h : flowState B w ∈ W.toPreVertexAlgebra.gradingC 1 := C.one (cartanEl w)
    have h2 := W.toPreVertexAlgebra.gradingC_intCast 1
    rw [Int.cast_one] at h2
    rwa [h2] at h
  self := by
    rw [flowState, current_mode C, B.comm, B.vacuum 0 le_rfl, map_zero, lie_self, map_zero,
      LinearMap.zero_apply, Int.cast_zero, zero_mul, zero_mul, ite_self, zero_smul, add_zero,
      add_zero]
  span := by
    rw [eq_top_iff, ← hi]
    refine iSup_le fun u x hx => ?_
    refine Submodule.mem_iSup_of_mem (∑ i, w i * u i) ?_
    rw [End.mem_eigenspace_iff, flowState, current_mode C, cartanEl, map_sum, LinearMap.sum_apply]
    have h1 : ∀ i, B.op 0 (axis i) x = (u i : ℂ) • x := hx.2
    simp only [map_smul, LinearMap.smul_apply, h1, smul_smul]
    rw [← Finset.sum_smul]
    push_cast
    rfl

/-- **The spectral flow `M_w`** of the vacuum module by the Cartan current of the weight `w`. -/
def flowModule (hi : (matrixAction B).Integral) (w : Fin n → ℤ) : WeakModule W V :=
  (adjointWeakModule W).flow (integralCharges C hi w)

/-- **The spectral flow `M_0` is the vertex algebra itself**, as a module over itself. -/
theorem flowModule_zero (hi : (matrixAction B).Integral) :
    flowModule C hi 0 = adjointWeakModule W := by
  have h0 : flowState B (0 : Fin n → ℤ) = 0 := by
    have h1 : cartanEl (0 : Fin n → ℤ) = 0 := by simp [cartanEl]
    rw [flowState, h1, map_zero, LinearMap.zero_apply]
  have hz : ∀ (j : ℤ) (v : V), mode (W.Y (flowState B (0 : Fin n → ℤ))) j v = 0 := fun j v => by
    rw [h0, map_zero, mode_zero, LinearMap.zero_apply]
  refine eq_of_mode fun u m x => ?_
  have hu : u ∈ End.eigenspace (mode (W.Y (flowState B (0 : Fin n → ℤ))) 0) ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, hz, Int.cast_zero, zero_smul]
  rw [flowModule, flow_mode_of_primary _ _ hu (fun m => hz _ _), add_zero]

/-- **The root currents of the spectral flow**: `E_ij^w₍ₖ₎ = E_ij₍ₖ₊w_i−w_j₎`. -/
theorem flow_root_mode (hi : (matrixAction B).Integral) (w : Fin n → ℤ) {i j : Fin n}
    (hij : i ≠ j) (k : ℤ) :
    mode ((flowModule C hi w).YM (B.op (-1) (matrixRoot i j) W.vacuum)) k =
      B.op (k + (w i - w j)) (matrixRoot i j) := by
  have hq : B.op (-1) (matrixRoot i j) W.vacuum ∈
      End.eigenspace (mode (W.Y (flowState B w)) 0) ((w i - w j : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, flowState, current_mode C, B.comm, B.vacuum 0 le_rfl, map_zero,
      cartanEl_root, map_smul, LinearMap.smul_apply, zero_add, zero_add,
      ite_eq_right (by norm_num), zero_smul, add_zero]
  refine LinearMap.ext fun x => ?_
  rw [flowModule, flow_mode_of_primary _ _ hq]
  · change mode (W.Y _) _ x = _
    rw [current_mode C]
  · intro m
    rw [flowState, current_mode C, B.comm, B.vacuum _ (by positivity), map_zero, cartanEl_root,
      map_smul, LinearMap.smul_apply, form_cartanEl_root w hij, mul_zero, ite_self, zero_smul,
      B.vacuum _ (by omega), smul_zero, add_zero, add_zero]

/-- **The Cartan currents of the spectral flow**: the zero modes are shifted by the traceless part
of the weight. -/
theorem flow_axis_mode (hi : (matrixAction B).Integral) (w : Fin n → ℤ) (i : Fin n) (k : ℤ)
    (x : V) :
    mode ((flowModule C hi w).YM (B.op (-1) (axis i) W.vacuum)) k x =
      B.op k (axis i) x +
        if k = 0 then ((w i : ℂ) - (n : ℂ)⁻¹ * ∑ j, (w j : ℂ)) • x else 0 := by
  have hq : B.op (-1) (axis i) W.vacuum ∈
      End.eigenspace (mode (W.Y (flowState B w)) 0) ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, flowState, current_mode C, B.comm, B.vacuum 0 le_rfl, map_zero,
      cartanEl_axis, map_zero, LinearMap.zero_apply, ite_eq_right (by norm_num), zero_smul,
      add_zero, add_zero, Int.cast_zero, zero_smul]
  rw [flowModule, flow_mode_of_current _ _ hq (c := (w i : ℂ) - (n : ℂ)⁻¹ * ∑ j, (w j : ℂ))]
  · change mode (W.Y _) _ x + _ = _
    rw [current_mode C]
  · rw [flowState, current_mode C, B.comm, B.vacuum 1 (by norm_num), map_zero, cartanEl_axis,
      map_zero, LinearMap.zero_apply, ite_eq_left (by norm_num), form_cartanEl_axis, Int.cast_one,
      one_mul, one_mul, zero_add, zero_add]
  · intro m
    rw [flowState, current_mode C, B.comm, B.vacuum _ (by positivity), map_zero, cartanEl_axis,
      map_zero, LinearMap.zero_apply, ite_eq_right (by omega), zero_smul, add_zero, add_zero]

/-! ## §2  The action of the matrix units on the spectral flow -/

theorem form_matrixRoot {i j : Fin n} (hij : i ≠ j) (k l : Fin n) :
    form (Fin n) (matrixRoot i j) (matrixRoot k l) = if j = k ∧ l = i then 1 else 0 := by
  have h2 : Matrix.trace (unit (i, j) : Matrix (Fin n) (Fin n) ℂ) = 0 :=
    Matrix.trace_single_eq_of_ne i j 1 hij
  rw [matrixRoot, matrixRoot, pair_proj, proj_val, sub_mul, Matrix.trace_sub, h2, zero_div,
    zero_smul, zero_mul, Matrix.trace_zero, sub_zero]
  change Matrix.trace (Matrix.single i j (1 : ℂ) * Matrix.single k l 1) = _
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.single_mul_single_same, mul_one]
    by_cases hli : l = i
    · subst hli
      rw [Matrix.trace_single_eq_same, ite_eq_left ⟨rfl, rfl⟩]
    · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hli), ite_eq_right (fun h => hli h.2)]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.trace_zero,
      ite_eq_right (fun h => hjk h.1)]

theorem flow_central (w : Fin n → ℤ) (i j k l : Fin n) :
    (if w i - w j + (w k - w l) = 0 then ((w i - w j : ℤ) : ℂ) * 1 *
      form (Fin n) (matrixRoot i j) (matrixRoot k l) else 0) =
      if j = k ∧ l = i then ((w i : ℂ) - w j) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [sub_self, Int.cast_zero, zero_mul, zero_mul, ite_self, sub_self, ite_self]
  · rw [form_matrixRoot hij]
    by_cases h : j = k ∧ l = i
    · obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left (by ring), ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
      push_cast
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, ite_self]

variable (B) in
/-- **The action of the matrix units on the spectral flow** `M_w`: `E_ij` acts by
`E_ij₍w_i−w_j₎`, with the constant `w_i` added for `i = j`. -/
def flowAction (w : Fin n → ℤ) : Action n V where
  E i j := B.op (w i - w j) (matrixRoot i j) + (if i = j then (w i : ℂ) else 0) • 1
  comm i j k l v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul]
    rw [B.comm, matrixRoot_lie, flow_central]
    by_cases hjk : j = k
    · subst hjk
      by_cases hli : l = i
      · subst hli
        simp only [ite_true, and_self, map_sub, LinearMap.sub_apply, sub_self,
          show w l - w j + (w j - w l) = 0 by ring]
        module
      · simp only [ite_true, ite_eq_right hli, ite_eq_right (Ne.symm hli), sub_zero,
          show w i - w j + (w j - w l) = w i - w l by ring, true_and]
        module
    · by_cases hli : l = i
      · subst hli
        simp only [ite_true, ite_eq_right hjk, ite_eq_right (Ne.symm hjk), zero_sub, map_neg,
          LinearMap.neg_apply, show w l - w j + (w k - w l) = w k - w j by ring, and_true]
        module
      · simp only [ite_eq_right hjk, ite_eq_right hli, sub_self, map_zero, LinearMap.zero_apply,
          ite_eq_right (fun h : j = k ∧ l = i => hjk h.1)]
        module

theorem flowAction_E (w : Fin n → ℤ) (i j : Fin n) (x : V) :
    (flowAction B w).E i j x =
      B.op (w i - w j) (matrixRoot i j) x + (if i = j then (w i : ℂ) else 0) • x := rfl

/-- The matrix units act on the spectral flow by the zero modes of its currents, up to the constant
`(∑_i w_i)/n` for the diagonal ones. -/
theorem flowAction_eq (hi : (matrixAction B).Integral) (w : Fin n → ℤ) (i j : Fin n) (x : V) :
    (flowAction B w).E i j x =
      mode ((flowModule C hi w).YM (B.op (-1) (matrixRoot i j) W.vacuum)) 0 x +
        (if i = j then (n : ℂ)⁻¹ * ∑ l, (w l : ℂ) else 0) • x := by
  rw [flowAction_E]
  by_cases hij : i = j
  · subst hij
    have h := flow_axis_mode C hi w i 0 x
    change mode ((flowModule C hi w).YM (B.op (-1) (matrixRoot i i) W.vacuum)) 0 x = _ at h
    rw [h, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, sub_self, add_assoc, ← add_smul,
      sub_add_cancel]
    rfl
  · rw [flow_root_mode C hi w hij, zero_add, ite_eq_right hij, ite_eq_right hij]

/-- The matrix units act by derivations on the vacuum module and on its spectral flow. -/
theorem flow_derives (hi : (matrixAction B).Integral) (w : Fin n → ℤ) :
    Action.Derives (matrixAction B) (flowAction B w) (flowModule C hi w) := by
  intro i j a k x
  rw [flowAction_eq C hi, flowAction_eq C hi, map_add, map_smul]
  have h1 := zero_mode_mode (flowModule C hi w) (B.op (-1) (matrixRoot i j) W.vacuum) a k x
  rw [h1]
  have h2 : mode (W.Y (B.op (-1) (matrixRoot i j) W.vacuum)) 0 a = (matrixAction B).E i j a := by
    rw [current_mode C]
    rfl
  rw [h2]
  abel

/-! ## §3  Local finiteness -/

variable (W B) in
/-- The eigenspaces of the energy `L₀ + h_w₍₀₎`, as sums of the spaces of a given weight and
energy. -/
def flowGrade (w : Fin n → ℤ) (d : ℤ) : Submodule ℂ V :=
  ⨆ u : Fin n → ℤ, sector W B u (d - ∑ i, w i * u i)

include C in
theorem flowGrade_stable (w : Fin n → ℤ) (d : ℤ) :
    (flowAction B w).Stable (flowGrade W B w d) := by
  intro i j x hx
  induction hx using Submodule.iSup_induction' with
  | mem u x hx =>
    rw [flowAction_E]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem u hx))
    refine Submodule.mem_iSup_of_mem (u + root i j) ?_
    have h1 := C.root_shift i j (w i - w j) hx
    have h2 : ∑ k, w k * (u + root i j) k = ∑ k, w k * u k + (w i - w j) := by
      simp [root, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Pi.single_apply]
    rwa [h2, ← sub_sub]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

omit [NeZero n] in
/-- Only finitely many weights occur at a given value of `L₀ + h_w₍₀₎`. -/
theorem flowGrade_finite_weights (w : Fin n → ℤ) (d : ℤ) :
    Set.Finite {u : Fin n → ℤ | groundEnergy u ≤ d - ∑ i, w i * u i} := by
  -- each coordinate of `u + w` is bounded
  set b : ℤ := 2 * d + ∑ i, w i * w i + 2 with hb
  refine (Set.Finite.pi' fun i => Set.finite_Icc (-b - w i) (b - w i)).subset fun u hu => ?_
  have h1 : normSq u ≤ 2 * (d - ∑ i, w i * u i) + 1 := by
    have h2 : normSq u / 2 ≤ d - ∑ i, w i * u i := hu
    omega
  have h3 : ∑ i, (u i + w i) * (u i + w i) =
      normSq u + 2 * ∑ i, w i * u i + ∑ i, w i * w i := by
    rw [normSq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∀ i, (u i + w i) * (u i + w i) ≤ b := by
    intro i
    refine le_trans (Finset.single_le_sum (f := fun i => (u i + w i) * (u i + w i))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)) ?_
    rw [h3]
    omega
  intro i
  have h5 := h4 i
  constructor <;> nlinarith [h5]

include C in
theorem flowGrade_finite (w : Fin n → ℤ) (d : ℤ) :
    FiniteDimensional ℂ (flowGrade W B w d) := by
  have hfin := flowGrade_finite_weights w d
  have h1 : flowGrade W B w d =
      ⨆ u : hfin.toFinset, sector W B u.1 (d - ∑ i, w i * u.1 i) := by
    refine le_antisymm (iSup_le fun u => ?_) (iSup_le fun u =>
      le_iSup (fun u : Fin n → ℤ => sector W B u (d - ∑ i, w i * u i)) u.1)
    by_cases hu : u ∈ hfin.toFinset
    · exact le_iSup (fun u : hfin.toFinset => sector W B u.1 (d - ∑ i, w i * u.1 i)) ⟨u, hu⟩
    · intro x hx
      have h2 : ¬ groundEnergy u ≤ d - ∑ i, w i * u i := fun h => hu (hfin.mem_toFinset.mpr h)
      rw [C.below hx (not_le.mp h2)]
      exact Submodule.zero_mem _
  rw [h1]
  infer_instance

theorem flowGrade_iSup (hi : (matrixAction B).Integral) (C : CartanModel W B) (w : Fin n → ℤ) :
    ⨆ d, flowGrade W B w d = ⊤ := by
  rw [eq_top_iff, ← W.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun e x hx => ?_
  have hst : (matrixAction B).Stable (W.grading e) := by
    intro i j v hv
    have h := grade_shift W B C.real C.one (matrixRoot i j) 0 hv
    rwa [sub_zero] at h
  obtain ⟨f, hf, rfl⟩ := hi.decompose hst hx
  refine Submodule.sum_mem _ fun u _ => ?_
  refine Submodule.mem_iSup_of_mem (e + ∑ i, w i * u i) (Submodule.mem_iSup_of_mem u ?_)
  rw [add_sub_cancel_right]
  exact hf u

/-- **The matrix units act locally finitely on the spectral flow.** -/
theorem flowAction_locallyFinite (hi : (matrixAction B).Integral) (C : CartanModel W B)
    (w : Fin n → ℤ) : (flowAction B w).LocallyFinite :=
  have : ∀ d, FiniteDimensional ℂ (flowGrade W B w d) := flowGrade_finite C w
  Action.locallyFinite_of_iSup (flowGrade W B w) (flowGrade_stable C w) (flowGrade_iSup hi C w)

include C in
theorem matrixAction_locallyFinite : (matrixAction B).LocallyFinite :=
  Action.locallyFinite_of_grading (W := W) fun d i j v hv => by
    have h := grade_shift W B C.real C.one (matrixRoot i j) 0 hv
    rwa [sub_zero] at h

/-! ## §4  The singlets act irreducibly on the lowest weight vectors -/

/-- **The modes of the singlets act irreducibly on the lowest weight vectors of the spectral flow**
of a simple vertex operator algebra: if `x ≠ 0` and `y` are lowest weight vectors of the same
weight, then `y` is a finite sum of vectors `s₍ₖ₎x` with singlets `s`. -/
theorem exists_singlet_modes (hs : W.IsSimple) (hi : (matrixAction B).Integral) (w u : Fin n → ℤ)
    {x y : V} (hx : (flowAction B w).IsLowest u x) (hy : (flowAction B w).IsLowest u y)
    (hne : x ≠ 0) :
    ∃ (m : ℕ) (s : Fin m → V) (k : Fin m → ℤ), (∀ l, s l ∈ singlets B) ∧
      y = ∑ l, mode ((flowModule C hi w).YM (s l)) (k l) x := by
  obtain ⟨m, s, k, hs', h⟩ := hx.exists_modes_eq
    (IsIrreducible.flow (integralCharges C hi w) (adjoint_irreducible hs))
    (Schur.flow (integralCharges C hi w) (adjoint_schur W)) hi (matrixAction_locallyFinite C)
    (flowAction_locallyFinite hi C w) (flow_derives C hi w) hy hne
  refine ⟨m, s, k, fun l => ?_, h⟩
  have h1 : s l ∈ (matrixAction B).fixed ⊤ :=
    ((matrixAction B).mem_fixed).mpr ⟨Submodule.mem_top, hs' l⟩
  rw [matrixAction_fixed, top_inf_eq] at h1
  exact h1

end

end VOA.AffineGeneral.MatrixCurrent
