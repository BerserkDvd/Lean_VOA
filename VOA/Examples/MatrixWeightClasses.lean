/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedCount
import VOA.Examples.MatrixHighest

/-!
# Integral weights of `𝔰𝔩_n` and their classes modulo the root lattice

A vector `μ ∈ ℤⁿ` gives a weight of `𝔰𝔩_n`: the traceless diagonal matrix `E_tt − 1/n` has the
eigenvalue `μ_t − mean μ` on a vector of weight `μ`.  Two vectors of integers give the same weight
if they differ by a constant (`SameWeight`).  The mean of the entries modulo `ℤ` is the class of the
weight modulo the root lattice; there are `n` classes.

Let currents of `𝔰𝔩_n` act on a space `X`, and let `c` be a rational number.  Let `X_c` be the sum
of the eigenspaces of the zero mode of one diagonal matrix for the eigenvalues in `ℤ − c`
(`weightClass`).  This subspace is stable under the currents (`op_mem_weightClass`).  If `X` is
spanned by vectors of integral weights, then `X_c` is the space of the vectors whose weights have
the class of `c`, and on it the zero modes of the matrix units, with `c` added to the diagonal, have
integral weights (`integral_weightClass`).  If `X` is graded, with integral weights, then so is
every `X_c` (`IntegralGrading.restrict`), and these subspaces span `X`.  So a statement on graded
modules may be proved for the weights of one class at a time.

## Main declarations

* `VacuumCurrents.restrict` — currents on a stable subspace.
* `MatrixCurrent.SameWeight`, `SameWeight.highest_eq`, `SameWeight.eq_of_sum`.
* `MatrixCurrent.weightClass`, `op_mem_weightClass`, **`integral_weightClass`**.
* **`MatrixCurrent.IntegralGrading.restrict`**, `iSup_weightVec_of_shift`, `integral_shift_map`,
  `exists_sameWeight`.
-/

namespace VOA.AffineGeneral

open Module (End)

noncomputable section

/-- The eigenvalues of the diagonal matrix units are integers, if the weights are integral. -/
theorem _root_.VOA.TypeAWeyl.Action.Integral.exists_int {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module ℂ M] {B : TypeAWeyl.Action n M} (hi : B.Integral) {t : Fin n} {u : M} (hu : u ≠ 0)
    {a : ℂ} (h : B.E t t u = a • u) : ∃ z : ℤ, a = z := by
  by_contra hno
  have h1 : ⨆ (b : ℂ) (_ : b ≠ a), End.eigenspace (B.E t t) b = ⊤ :=
    eq_top_iff.mpr (le_trans (show (⊤ : Submodule ℂ M) ≤ _ from hi.ge) (iSup_le fun w x hx =>
      Submodule.mem_iSup_of_mem (w t : ℂ) (Submodule.mem_iSup_of_mem
        (fun h => hno ⟨w t, h.symm⟩) (End.mem_eigenspace_iff.mpr (hx.2 t)))))
  exact hu (Submodule.disjoint_def.mp (End.eigenspaces_iSupIndep (B.E t t) a) u
    (End.mem_eigenspace_iff.mpr h) (h1.ge Submodule.mem_top))

/-- The currents on a stable subspace. -/
def VacuumCurrents.restrict {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] {v : M}
    (A : VacuumCurrents κ k v) {Y : Submodule ℂ M}
    (hY : ∀ (m : ℤ) (x : 𝔤), ∀ u ∈ Y, A.op m x u ∈ Y) : VacuumCurrents κ k (0 : Y) where
  op m :=
    { toFun := fun x => (A.op m x).restrict (hY m x)
      map_add' := fun x y => LinearMap.ext fun u => Subtype.ext
        (LinearMap.congr_fun (map_add (A.op m) x y) u.1)
      map_smul' := fun c x => LinearMap.ext fun u => Subtype.ext
        (LinearMap.congr_fun (map_smul (A.op m) c x) u.1) }
  vacuum _ _ _ := map_zero _
  comm m m' x y u := Subtype.ext (A.comm m m' x y u.1)

namespace MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl

variable {n : ℕ}

/-! ## §1  Weights of `𝔰𝔩_n` -/

/-- **The same weight of `𝔰𝔩_n`**: the two vectors of integers differ by a constant. -/
def SameWeight (μ ν : Fin n → ℤ) : Prop := ∀ s t, μ s - μ t = ν s - ν t

variable [NeZero n]

theorem SameWeight.sub_mean {μ ν : Fin n → ℤ} (h : SameWeight μ ν) (t : Fin n) :
    (μ t : ℂ) - mean μ = ν t - mean ν := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : ∀ s, (μ s : ℂ) = ν s + (μ t - ν t) := fun s => by
    have h2 : (μ s : ℂ) - μ t = ν s - ν t := by exact_mod_cast h s t
    linear_combination h2
  have h3 : mean μ = mean ν + (μ t - ν t) := by
    rw [mean, Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hn, mean]
  rw [h3]
  ring

variable {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X] {v₀ : X}
  (A : VacuumCurrents (form (Fin n)) k v₀)

omit [NeZero n] in
/-- Two vectors with the same sum of entries that give the same weight are equal. -/
theorem SameWeight.eq_of_sum {μ ν : Fin n → ℤ} (h : SameWeight μ ν) (hs : ∑ t, μ t = ∑ t, ν t) :
    μ = ν := by
  funext t
  have h1 : ∀ s, μ s = ν s + (μ t - ν t) := fun s => by
    have h2 := h s t
    omega
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (Fin.pos t).ne'
  have h2 := (mul_eq_zero.mp (left_eq_add.mp hs.symm)).resolve_left hn
  omega

theorem SameWeight.weightVec_eq {μ ν : Fin n → ℤ} (h : SameWeight μ ν) :
    weightVec A μ = weightVec A ν :=
  Submodule.ext fun u => forall_congr' fun t => by rw [h.sub_mean t]

/-- The highest weight vectors depend only on the weight of `𝔰𝔩_n`. -/
theorem SameWeight.highest_eq {μ ν : Fin n → ℤ} (h : SameWeight μ ν) :
    highest A μ = highest A ν :=
  Submodule.ext fun u => by rw [mem_highest, mem_highest, h.weightVec_eq A]

/-! ## §2  The classes -/

/-- The numbers `z − c`, `z ∈ ℤ`. -/
def classValues (c : ℚ) : Set ℂ := {a | ∃ z : ℤ, a = z - c}

/-- **The vectors whose weights have the class of `c`** modulo the root lattice: the sum of the
eigenspaces of the zero mode of `E_00 − 1/n` for the eigenvalues in `ℤ − c`. -/
def weightClass (c : ℚ) : Submodule ℂ X :=
  ⨆ a ∈ classValues c, End.eigenspace (A.op 0 (axis 0)) a

/-- **The classes are stable under the currents.** -/
theorem op_mem_weightClass (c : ℚ) (m : ℤ) (x : sl (Fin n) ℂ) (u : X) (hu : u ∈ weightClass A c) :
    A.op m x u ∈ weightClass A c := by
  have key : ∀ i j : Fin n, weightClass A c ≤
      (weightClass A c).comap (A.op m (matrixRoot i j)) := by
    refine fun i j => iSup₂_le fun a ha _ hu => ?_
    obtain ⟨z, rfl⟩ := ha
    rw [Submodule.mem_comap]
    refine Submodule.mem_iSup_of_mem ((z : ℂ) - c + (root i j 0 : ℤ)) (Submodule.mem_iSup_of_mem
      ⟨z + root i j 0, by push_cast; ring⟩ (End.mem_eigenspace_iff.mpr ?_))
    rw [A.comm, End.mem_eigenspace_iff.mp hu, axis_root, map_smul, map_smul, LinearMap.smul_apply,
      zero_add]
    simp only [Int.cast_zero, zero_mul, ite_self, zero_smul, add_zero]
    rw [← add_smul]
  rw [← proj_sl x, ← expand x.val, map_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (key p.1 p.2 hu)

variable {A}

theorem weightVec_le_weightClass {μ : Fin n → ℤ} {c : ℚ}
    (h : (μ 0 : ℂ) - mean μ ∈ classValues c) : weightVec A μ ≤ weightClass A c := fun _ hu =>
  Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h (End.mem_eigenspace_iff.mpr (hu 0)))

/-- A subspace of a class that spans the space together with the other eigenspaces is the class. -/
theorem weightClass_le {c : ℚ} {T : Submodule ℂ X} (hT : T ≤ weightClass A c)
    (h : ⊤ ≤ T ⊔ ⨆ a ∈ (classValues c)ᶜ, End.eigenspace (A.op 0 (axis 0)) a) :
    weightClass A c ≤ T :=
  (eq_of_le_of_inf_le_of_sup_le hT
    (((End.eigenspaces_iSupIndep (A.op 0 (axis 0))).disjoint_biSup_biSup
      disjoint_compl_right).le_bot.trans bot_le) (le_top.trans h)).ge

theorem weightClass_le_iSup (htop : ⨆ μ, weightVec A μ = ⊤) (c : ℚ) : weightClass A c ≤
    ⨆ (μ : Fin n → ℤ) (_ : (μ 0 : ℂ) - mean μ ∈ classValues c), weightVec A μ := by
  refine weightClass_le (iSup₂_le fun μ => weightVec_le_weightClass) (htop.ge.trans
    (iSup_le fun μ => ?_))
  by_cases h : (μ 0 : ℂ) - mean μ ∈ classValues c
  · exact (le_iSup₂_of_le (f := fun (μ : Fin n → ℤ) (_ : (μ 0 : ℂ) - mean μ ∈ classValues c) =>
      weightVec A μ) μ h le_rfl).trans le_sup_left
  · refine le_trans (fun _ hu => ?_) le_sup_right
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h
      (End.mem_eigenspace_iff.mpr (hu 0)))

/-- **On a class the zero modes give an action of the matrix units with integral weights**, after
the constant `c` is added to the diagonal. -/
theorem integral_weightClass (htop : ⨆ μ, weightVec A μ = ⊤) (c : ℚ) :
    ((matrixAction (A.restrict (op_mem_weightClass A c))).shift c).Integral := by
  refine Submodule.map_injective_of_injective (weightClass A c).injective_subtype ?_
  rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
  refine le_antisymm (iSup_le fun w => Submodule.map_subtype_le _ _)
    ((weightClass_le_iSup htop c).trans (iSup₂_le fun μ hμ u hu => ?_))
  have hu' : u ∈ weightClass A c := weightVec_le_weightClass hμ hu
  obtain ⟨z, hz⟩ := hμ
  refine Submodule.mem_iSup_of_mem (fun t => μ t - μ 0 + z)
    ⟨⟨u, hu'⟩, ⟨trivial, fun t => Subtype.ext ?_⟩, rfl⟩
  change A.op 0 (axis t) u + (if t = t then (c : ℂ) else 0) • u = ((μ t - μ 0 + z : ℤ) : ℂ) • u
  rw [ite_eq_left rfl, hu t, ← add_smul]
  congr 1
  push_cast
  linear_combination hz

/-- Integral weights of the zero modes, after a constant is added to the diagonal matrix units, are
integral weights of `𝔰𝔩_n`. -/
theorem iSup_weightVec_of_shift {c : ℂ} (hc : ((matrixAction A).shift c).Integral) :
    ⨆ μ, weightVec A μ = ⊤ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine eq_top_iff.mpr (le_trans (show (⊤ : Submodule ℂ X) ≤ _ from hc.ge)
    (iSup_mono fun w u hu => ?_))
  by_cases h0 : u = 0
  · rw [h0]
    exact Submodule.zero_mem _
  have h1 : ∀ t, A.op 0 (axis t) u = ((w t : ℂ) - c) • u := fun t => by
    have h2 : A.op 0 (matrixRoot t t) u + (if t = t then c else 0) • u = (w t : ℂ) • u := hu.2 t
    rw [ite_eq_left rfl] at h2
    rw [sub_smul]
    exact eq_sub_of_add_eq h2
  have h3 : ((∑ t, (w t : ℂ)) - n * c) • u = 0 := by
    have h4 : ∑ t, A.op 0 (axis t) u = 0 := by
      rw [← LinearMap.sum_apply, ← map_sum, axis_sum, map_zero, LinearMap.zero_apply]
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← Finset.sum_smul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    exact h4
  have h5 : mean w = c := by
    rw [mean, sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right h0), inv_mul_cancel_left₀ hn]
  intro t
  rw [h1, h5]

/-! ## §3  Gradings -/

/-- **The vectors of a class in a graded module** form a graded module. -/
theorem IntegralGrading.restrict {G : ℕ → Submodule ℂ X} (h : IntegralGrading A G) (c : ℚ) :
    IntegralGrading (A.restrict (op_mem_weightClass A c))
      (fun d => (G d).comap (weightClass A c).subtype) where
  finite d := by
    have := h.finite d
    exact Module.Finite.of_injective ((weightClass A c).subtype.restrict
      (p := (G d).comap (weightClass A c).subtype) (q := G d) fun _ hu => hu)
      fun a b hab => by
        have h1 := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext h1)
  top := by
    refine GradedCount.iSup_comap_subtype (weightClass_le (iSup_le fun d => inf_le_left)
      (h.top.ge.trans (iSup_le fun d => ?_)))
    have h1 : ⨆ a : ℂ, End.eigenspace (A.op 0 (axis 0)) a = ⊤ :=
      eq_top_iff.mpr (h.integral.ge.trans (iSup_le fun μ u hu =>
        Submodule.mem_iSup_of_mem _ (End.mem_eigenspace_iff.mpr (hu 0))))
    refine (GradedCount.le_iSup_inf h1 (c := id) Function.injective_id
      (fun a u hu => End.mem_eigenspace_iff.mp hu)
      (fun u hu => h.lower d d 0 (by simp) (axis 0) u hu)).trans (iSup_le fun a => ?_)
    by_cases ha : a ∈ classValues c
    · refine le_trans ?_ le_sup_left
      exact le_iSup_of_le d (le_inf (inf_le_right.trans (le_iSup₂_of_le
        (f := fun a (_ : a ∈ classValues c) => End.eigenspace (A.op 0 (axis 0)) a) a ha le_rfl))
          inf_le_left)
    · refine le_trans ?_ le_sup_right
      exact inf_le_right.trans (le_iSup₂_of_le
        (f := fun a (_ : a ∈ (classValues c)ᶜ) => End.eigenspace (A.op 0 (axis 0)) a) a ha le_rfl)
  integral := iSup_weightVec_of_shift (integral_weightClass h.integral c)
  lower d e m hde x u hu := h.lower d e m hde x u.1 hu
  below d m hm x u hu := Subtype.ext (h.below d m hm x u.1 hu)

/-- An isomorphism that intertwines the currents, and integral weights after a constant is added to
the diagonal matrix units. -/
theorem integral_shift_map {c : ℂ} (hc : ((matrixAction A).shift c).Integral) {X' : Type*}
    [AddCommGroup X'] [Module ℂ X'] {v' : X'} {A' : VacuumCurrents (form (Fin n)) k v'}
    (e : X ≃ₗ[ℂ] X') (he : ∀ (m : ℤ) x u, A'.op m x (e u) = e (A.op m x u)) :
    ((matrixAction A').shift c).Integral := by
  have h1 : ∀ w, (((matrixAction A).shift c).space ⊤ w).map e.toLinearMap ≤
      ((matrixAction A').shift c).space ⊤ w := by
    rintro w _ ⟨u, hu, rfl⟩
    refine ⟨trivial, fun i => ?_⟩
    have h2 : A.op 0 (matrixRoot i i) u + (if i = i then c else 0) • u = (w i : ℂ) • u := hu.2 i
    change A'.op 0 (matrixRoot i i) (e u) + (if i = i then c else 0) • e u = (w i : ℂ) • e u
    rw [he, ← map_smul, ← map_smul, ← map_add, h2]
  refine eq_top_iff.mpr (le_trans ?_ (iSup_mono h1))
  rw [← Submodule.map_iSup, show (⨆ w, ((matrixAction A).shift c).space ⊤ w) = ⊤ from hc,
    Submodule.map_top, LinearEquiv.range]

/-- If the weights of the zero modes are integral after the constant `c` is added to the diagonal
matrix units, every weight that occurs is given by a vector of integers with the mean `c`. -/
theorem exists_sameWeight {c : ℂ} (hc : ((matrixAction A).shift c).Integral) {ν : Fin n → ℤ}
    (h : weightVec A ν ≠ ⊥) : ∃ μ : Fin n → ℤ, SameWeight μ ν ∧ mean μ = c := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp h
  -- the eigenvalues are integers minus `c`
  have h1 : ∀ t, ∃ z : ℤ, (ν t : ℂ) - mean ν + c = z := fun t =>
    hc.exists_int hu0 (t := t) (by
      rw [Action.shift_E, ite_eq_left rfl]
      change A.op 0 (axis t) u + c • u = _
      rw [hu t, ← add_smul])
  choose μ hμ using h1
  refine ⟨μ, fun s t => ?_, ?_⟩
  · have h2 : ((μ s - μ t : ℤ) : ℂ) = ((ν s - ν t : ℤ) : ℂ) := by
      push_cast
      linear_combination hμ t - hμ s
    exact_mod_cast h2
  · rw [mean, Finset.sum_congr rfl fun t _ => (hμ t).symm, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ t, (ν t : ℂ) = n * mean ν by rw [mean, mul_inv_cancel_left₀ hn], sub_self, zero_add,
      inv_mul_cancel_left₀ hn]

end MatrixCurrent

end

end VOA.AffineGeneral
