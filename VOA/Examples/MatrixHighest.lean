/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.LinearAlgebra.Charpoly.Basic
import VOA.Examples.CartanStress
import VOA.Representation.MatrixSpectrum

/-!
# Highest weight vectors of currents of `𝔰𝔩_n`, and the energy at irrational level

Let the modes `A.op m x` of currents of `𝔰𝔩_n` at a level `k` act on a space, and let `μ` be an
integral weight.  The space `highest A μ` consists of the vectors of weight `μ`, up to the multiple
of the identity that makes the matrix units traceless, that are killed by the positive modes and by
the zero modes of the strictly upper triangular matrices: the highest weight vectors of the affine
algebra.

Let the space be graded by finite-dimensional pieces in the degrees `0, 1, 2, …`, with integral
weights (`IntegralGrading`).  Suppose that `E` is an operator that preserves the pieces, with `[E,
A.op m x] = −m A.op m x`, and acts on the vectors killed by the positive modes as the Casimir
operator divided by `2(k + n)`, as the Sugawara energy does (`EnergyOp`).  Let the weights lie in
one class modulo the root lattice: the matrix units, with a rational constant `c` added to the
diagonal, have integral weights.  Then every eigenvalue `e` of `E` satisfies `2(k + n) e = q + 2(k +
n) j` for a rational number `q` and a natural number `j` (`EnergyOp.eigenvalue`).  If the level is
not rational, a generalized eigenvector whose eigenvalue satisfies this with `j = 0` is killed by
the positive modes (`EnergyOp.kills`).

## Main declarations

* `TypeAWeyl.Action.shift`, `shift_cas`; `highCas`, `cas_of_highest`.
* `MatrixCurrent.upper`, `highest`, `mem_highest`, `map_mem_highest`, `highestEquiv`, `cas_highest`.
* `MatrixCurrent.IntegralGrading`, `IntegralGrading.map`.
* `MatrixCurrent.EnergyOp`, `EnergyOp.eigenvalue_primary`, `EnergyOp.eigenvalue`,
  **`EnergyOp.kills`**.
-/

namespace VOA

open Module (End)
open Finset (Iio)

/-! ## §1  The Casimir operator on highest weight vectors -/

namespace TypeAWeyl.Action

noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (A : Action n M)

/-- The action with a constant added to the diagonal matrix units. -/
def shift (c : ℂ) : Action n M where
  E i j := A.E i j + (if i = j then c else 0) • 1
  comm i j k l v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul]
    rw [A.comm i j k l v]
    by_cases hjk : j = k <;> by_cases hli : l = i
    · subst hjk hli
      simp only [ite_true]
      by_cases h : l = j
      · subst h
        simp only [ite_true]
        module
      · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
        module
    · subst hjk
      simp only [ite_true, ite_eq_right hli, ite_eq_right (Ne.symm hli)]
      module
    · subst hli
      simp only [ite_true, ite_eq_right hjk, ite_eq_right (Ne.symm hjk)]
      module
    · simp only [ite_eq_right hjk, ite_eq_right hli]
      module

theorem shift_E (c : ℂ) (i j : Fin n) (v : M) :
    (A.shift c).E i j v = A.E i j v + (if i = j then c else 0) • v := rfl

theorem shift_cas (c : ℂ) (v : M) :
    (A.shift c).cas v = A.cas v + (2 * c) • ∑ i, A.E i i v + (n * c ^ 2) • v := by
  rw [cas_apply, cas_apply]
  have h : ∀ i j : Fin n, (A.shift c).E i j ((A.shift c).E j i v) =
      A.E i j (A.E j i v) + (if i = j then (2 * c) • A.E i i v + (c ^ 2) • v else 0) := by
    intro i j
    rw [shift_E, shift_E, map_add, map_smul]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      module
    · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), zero_smul, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, add_assoc, mul_comm (c ^ 2)]

/-- The Casimir scalar of a highest weight. -/
def highCas (w : Fin n → ℤ) : ℤ := normSq w + ∑ i, ∑ j ∈ Finset.Ioi i, (w i - w j)

variable {A}

/-- **The Casimir operator on a highest weight vector**: a weight vector killed by the operators
`E_ij`, `i < j`. -/
theorem cas_of_highest {w : Fin n → ℤ} {v : M} (hd : ∀ i, A.E i i v = (w i : ℂ) • v)
    (hu : ∀ i j, i < j → A.E i j v = 0) : A.cas v = (highCas w : ℂ) • v := by
  have h1 : ∀ i j : Fin n, A.E i j (A.E j i v) =
      (if i < j then ((w i : ℂ) - w j) • v else 0) + if i = j then ((w i : ℂ) ^ 2) • v else 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [ite_eq_left hij, ite_eq_right hij.ne, add_zero, A.comm, hu i j hij, map_zero,
        zero_add, ite_eq_left rfl, ite_eq_left rfl, hd, hd, sub_smul]
    · subst hij
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add, hd, map_smul, hd, smul_smul, sq]
    · rw [ite_eq_right (not_lt.mpr hij.le), ite_eq_right hij.ne', add_zero, hu j i hij, map_zero]
  rw [cas_apply]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [highCas, normSq]
  push_cast
  rw [add_smul, add_comm, Finset.sum_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun j _ => rfl

end

end TypeAWeyl.Action

/-! ## §2  Highest weight vectors of the affine algebra -/

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl

noncomputable section

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℂ} {v₀ : V}
  (A : VacuumCurrents (form (Fin n)) k v₀)

/-- **The vectors killed by the nonnegative modes of the currents of the strictly upper triangular
matrices.** -/
def upper : Submodule ℂ V where
  carrier := {u | ∀ r s : Fin n, r < s → ∀ m : ℤ, 0 ≤ m → A.op m (matrixRoot r s) u = 0}
  zero_mem' _ _ _ _ _ := map_zero _
  add_mem' hu hv r s hrs m hm := by rw [map_add, hu r s hrs m hm, hv r s hrs m hm, add_zero]
  smul_mem' c _ hu r s hrs m hm := by rw [map_smul, hu r s hrs m hm, smul_zero]

/-- The mean of the entries of a weight. -/
def mean (μ : Fin n → ℤ) : ℂ := (n : ℂ)⁻¹ * ∑ i, (μ i : ℂ)

omit [NeZero n] in
theorem mean_eq (w : Fin n → ℤ) {μ : Fin n → ℤ} (hμ : ∑ i, μ i = ∑ i, w i) : mean μ = mean w := by
  rw [mean, mean, ← Int.cast_sum, ← Int.cast_sum, hμ]

/-- **The vectors of weight `μ`**, up to the multiple of the identity that makes the matrix units
traceless. -/
def weightVec (μ : Fin n → ℤ) : Submodule ℂ V where
  carrier := {u | ∀ t, A.op 0 (axis t) u = ((μ t : ℂ) - mean μ) • u}
  zero_mem' t := by rw [map_zero, smul_zero]
  add_mem' hu hv t := by rw [map_add, hu t, hv t, smul_add]
  smul_mem' c _ hu t := by rw [map_smul, hu t, smul_comm]

/-- **The highest weight vectors of weight `μ` of the affine algebra**: the vectors of weight `μ`
killed by the positive modes of the currents and by the zero modes of the currents of the strictly
upper triangular matrices. -/
def highest (μ : Fin n → ℤ) : Submodule ℂ V where
  carrier := {u | (∀ m : ℤ, 0 < m → ∀ x, A.op m x u = 0) ∧ u ∈ upper A ∧ u ∈ weightVec A μ}
  zero_mem' := ⟨fun _ _ _ => map_zero _, Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' hu hv := ⟨fun m hm x => by rw [map_add, hu.1 m hm x, hv.1 m hm x, add_zero],
    Submodule.add_mem _ hu.2.1 hv.2.1, Submodule.add_mem _ hu.2.2 hv.2.2⟩
  smul_mem' c _ hu := ⟨fun m hm x => by rw [map_smul, hu.1 m hm x, smul_zero],
    Submodule.smul_mem _ c hu.2.1, Submodule.smul_mem _ c hu.2.2⟩

variable {A}

theorem mem_highest {μ : Fin n → ℤ} {u : V} : u ∈ highest A μ ↔
    (∀ m : ℤ, 0 < m → ∀ x, A.op m x u = 0) ∧ u ∈ upper A ∧ u ∈ weightVec A μ := Iff.rfl

/-- **A linear map that intertwines the currents preserves the highest weight vectors.** -/
theorem map_mem_highest {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {v' : V'}
    {A' : VacuumCurrents (form (Fin n)) k v'} {T : V →ₗ[ℂ] V'}
    (hT : ∀ (m : ℤ) x u, A'.op m x (T u) = T (A.op m x u))
    {μ : Fin n → ℤ} {u : V} (hu : u ∈ highest A μ) : T u ∈ highest A' μ := by
  refine ⟨fun m hm x => ?_, fun r s hrs m hm => ?_, fun t => ?_⟩
  · rw [hT, hu.1 m hm x, map_zero]
  · rw [hT, hu.2.1 r s hrs m hm, map_zero]
  · rw [hT, hu.2.2 t, map_smul]

/-- An isomorphism that intertwines the currents restricts to the highest weight vectors. -/
def highestEquiv {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {v' : V'}
    {A' : VacuumCurrents (form (Fin n)) k v'} (e : V ≃ₗ[ℂ] V')
    (he : ∀ (m : ℤ) x u, A'.op m x (e u) = e (A.op m x u)) (μ : Fin n → ℤ) :
    highest A μ ≃ₗ[ℂ] highest A' μ :=
  LinearEquiv.ofSubmodules e _ _ (le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun _ hu => map_mem_highest (T := e.toLinearMap) he hu)
    fun u hu => ⟨e.symm u, map_mem_highest (T := e.symm.toLinearMap)
      (fun m x u => e.injective (((he m x _).symm.trans
        (congrArg (A'.op m x) (e.apply_symm_apply u))).trans (e.apply_symm_apply _).symm)) hu,
          e.apply_symm_apply u⟩)

theorem sum_axis_op (u : V) : ∑ i, A.op 0 (axis i) u = 0 := by
  have h : A.op 0 (∑ i, axis i) u = 0 := by rw [axis_sum, map_zero, LinearMap.zero_apply]
  rwa [map_sum, LinearMap.sum_apply] at h

/-- The Casimir operator of the action shifted by a constant. -/
theorem shift_cas_matrixAction (c : ℂ) (u : V) :
    ((matrixAction A).shift c).cas u = (matrixAction A).cas u + (n * c ^ 2) • u := by
  have h : ∑ i, (matrixAction A).E i i u = 0 := sum_axis_op u
  rw [Action.shift_cas, h, smul_zero, add_zero]

/-- The scalar by which the Casimir operator acts on the vectors of highest weight `μ`. -/
def casValue (μ : Fin n → ℤ) : ℚ :=
  (Action.highCas μ : ℚ) - (n : ℚ)⁻¹ * (∑ i, (μ i : ℚ)) ^ 2

/-- **The Casimir operator on a highest weight vector.** -/
theorem cas_highest {μ : Fin n → ℤ} {u : V} (hu : u ∈ upper A) (hw : u ∈ weightVec A μ) :
    (matrixAction A).cas u = (casValue μ : ℂ) • u := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 := Action.cas_of_highest (A := (matrixAction A).shift (mean μ)) (w := μ) (v := u)
    (fun i => by
      rw [Action.shift_E, ite_eq_left rfl]
      change A.op 0 (axis i) u + _ = _
      rw [hw i, ← add_smul, sub_add_cancel])
    (fun i j hij => by
      rw [Action.shift_E, ite_eq_right hij.ne, zero_smul, add_zero]
      exact hu i j hij 0 le_rfl)
  rw [shift_cas_matrixAction] at h1
  rw [eq_sub_of_add_eq h1, ← sub_smul]
  congr 1
  rw [casValue, mean]
  push_cast
  field_simp

/-! ## §3  The energy at an irrational level -/

variable (A)

/-- **A grading with finite-dimensional pieces and integral weights** of a space with currents of
`𝔰𝔩_n`: the space is spanned by finite-dimensional pieces `G d`, `d : ℕ`, the mode `x₍ₘ₎` maps `G d`
to `G (d − m)`, which is zero if `m > d`, and the space is spanned by vectors whose weights are
integral weights of `𝔰𝔩_n`. -/
structure IntegralGrading (G : ℕ → Submodule ℂ V) : Prop where
  finite : ∀ d, FiniteDimensional ℂ (G d)
  top : ⨆ d, G d = ⊤
  integral : ⨆ μ, weightVec A μ = ⊤
  lower : ∀ (d e : ℕ) (m : ℤ), (e : ℤ) = d - m → ∀ x, ∀ u ∈ G d, A.op m x u ∈ G e
  below : ∀ (d : ℕ) (m : ℤ), (d : ℤ) < m → ∀ x, ∀ u ∈ G d, A.op m x u = 0

/-- **An energy operator** for a graded space with currents at the level `k`: `E` preserves the
pieces, has the commutators of a grading with the modes, and is the Casimir operator divided by
`2(k + n)` on the vectors killed by the positive modes.  The Sugawara energy is one
(`IntegralGrading.energyOp` in `Examples.WeylDecomposition`). -/
structure EnergyOp (E : End ℂ V) (G : ℕ → Submodule ℂ V) : Prop
    extends IntegralGrading A G where
  stable : ∀ d, ∀ u ∈ G d, E u ∈ G d
  comm : ∀ (m : ℤ) x u, E (A.op m x u) = A.op m x (E u) - (m : ℂ) • A.op m x u
  primary : ∀ u, (∀ m : ℤ, 0 < m → ∀ x, A.op m x u = 0) →
    (matrixAction A).cas u = (2 * (k + n)) • E u

variable {A} {E : End ℂ V} {G : ℕ → Submodule ℂ V}

/-- **An isomorphism that intertwines the currents** takes a grading to a grading. -/
theorem IntegralGrading.map (h : IntegralGrading A G) {V' : Type*} [AddCommGroup V']
    [Module ℂ V'] {v' : V'} {A' : VacuumCurrents (form (Fin n)) k v'} (e : V ≃ₗ[ℂ] V')
    (he : ∀ (m : ℤ) x u, A'.op m x (e u) = e (A.op m x u)) :
    IntegralGrading A' (fun d => (G d).map e.toLinearMap) where
  finite d := by
    have := h.finite d
    infer_instance
  top := by rw [← Submodule.map_iSup, h.top, Submodule.map_top, LinearEquiv.range]
  integral := by
    have h1 : ∀ μ, (weightVec A μ).map e.toLinearMap ≤ weightVec A' μ := by
      rintro μ _ ⟨u, hu, rfl⟩ t
      exact (he 0 (axis t) u).trans ((congrArg e (hu t)).trans (map_smul e _ u))
    refine eq_top_iff.mpr (le_trans ?_ (iSup_mono h1))
    rw [← Submodule.map_iSup, h.integral, Submodule.map_top, LinearEquiv.range]
  lower := by
    rintro d d' m hm x _ ⟨u, hu, rfl⟩
    exact ⟨_, h.lower d d' m hm x u hu, (he m x u).symm⟩
  below := by
    rintro d m hm x _ ⟨u, hu, rfl⟩
    exact (he m x u).trans ((congrArg e (h.below d m hm x u hu)).trans (map_zero e))

/-- **The eigenvalues on the vectors killed by the positive modes**: `2(k + n) e` is a rational
number. -/
theorem EnergyOp.eigenvalue_primary (h : EnergyOp A E G) {c : ℚ}
    (hc : ((matrixAction A).shift c).Integral) {e : ℂ} {d : ℕ} {u : V} (hu : u ∈ G d)
    (hne : u ≠ 0) (he : E u = e • u) (hp : ∀ m : ℤ, 0 < m → ∀ x, A.op m x u = 0) :
    ∃ q : ℚ, 2 * (k + n) * e = q := by
  have h1 := h.primary u hp
  have := h.finite d
  have hst : ((matrixAction A).shift c).Stable (G d) := by
    intro i j v hv
    rw [Action.shift_E]
    exact Submodule.add_mem _ (h.lower d d 0 (by simp) _ v hv) (Submodule.smul_mem _ _ hv)
  have h2 : ((matrixAction A).shift c).cas u = (2 * (k + n) * e + n * (c : ℂ) ^ 2) • u := by
    rw [shift_cas_matrixAction, h1, he, smul_smul, ← add_smul]
  obtain ⟨p, hp'⟩ := hc.spectrum hst hu hne h2
  refine ⟨p - n * c ^ 2, ?_⟩
  push_cast
  linear_combination hp'

/-- **The eigenvalues of an energy operator**: `2(k + n) e = q + 2(k + n) j` with `q` rational and
`j` a natural number. -/
theorem EnergyOp.eigenvalue (h : EnergyOp A E G) {c : ℚ}
    (hc : ((matrixAction A).shift c).Integral) {e : ℂ} : ∀ (d : ℕ) {u : V}, u ∈ G d → u ≠ 0 →
    E u = e • u → ∃ (q : ℚ) (j : ℕ), 2 * (k + n) * e = q + 2 * (k + n) * j := by
  intro d
  induction d using Nat.strong_induction_on generalizing e with
  | _ d ih =>
    intro u hu hne he
    by_cases hp : ∀ m : ℤ, 0 < m → ∀ x, A.op m x u = 0
    · obtain ⟨q, hq⟩ := h.eigenvalue_primary hc hu hne he hp
      exact ⟨q, 0, by rw [hq, Nat.cast_zero, mul_zero, add_zero]⟩
    · push Not at hp
      obtain ⟨m, hm, x, hx⟩ := hp
      by_cases hmd : (d : ℤ) < m
      · exact absurd (h.below d m hmd x u hu) hx
      · obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' := ⟨m.toNat, by omega⟩
        have h1 : E (A.op m' x u) = (e - m') • A.op m' x u := by
          rw [h.comm, he, map_smul, sub_smul, Int.cast_natCast]
        obtain ⟨q, j, hq⟩ := ih (d - m') (by omega)
          (h.lower d (d - m') m' (by push_cast [Nat.cast_sub (show m' ≤ d by omega)]; ring) x u hu)
          hx h1
        refine ⟨q, j + m', ?_⟩
        push_cast
        linear_combination hq

/-- A generalized eigenvector gives an eigenvector. -/
theorem exists_eigenvector {T : End ℂ V} {S : Submodule ℂ V} (hS : ∀ u ∈ S, T u ∈ S) {u : V}
    (hu : u ∈ S) (hne : u ≠ 0) : ∀ {r : ℕ}, (T ^ r) u = 0 → ∃ w ∈ S, w ≠ 0 ∧ T w = 0 := by
  intro r
  induction r generalizing u with
  | zero =>
    intro h
    rw [pow_zero, Module.End.one_apply] at h
    exact absurd h hne
  | succ r ih =>
    intro h
    by_cases hT : T u = 0
    · exact ⟨u, hu, hne, hT⟩
    · refine ih (hS u hu) hT ?_
      rwa [pow_succ, Module.End.mul_apply] at h

/-- **At an irrational level a generalized eigenvector of lowest eigenvalue is killed by the
positive modes**: if `2(k + n) e` is rational and `(E − e)^r u = 0`, then `A.op m x u = 0` for
`m > 0`. -/
theorem EnergyOp.kills (h : EnergyOp A E G) {c : ℚ} (hc : ((matrixAction A).shift c).Integral)
    (hk : ∀ q : ℚ, k ≠ q) {e : ℂ} {q : ℚ}
    (he : 2 * (k + n) * e = q) {d : ℕ} {u : V} (hu : u ∈ G d) {r : ℕ}
    (hr : ((E - e • 1) ^ r) u = 0) {m : ℤ} (hm : 0 < m) (x : sl (Fin n) ℂ) : A.op m x u = 0 := by
  by_contra hne
  by_cases hmd : (d : ℤ) < m
  · exact hne (h.below d m hmd x u hu)
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' := ⟨m.toNat, by omega⟩
  -- the vector `A.op m x u` is a generalized eigenvector of eigenvalue `e − m`
  have h1 : ∀ (r : ℕ) (w : V), ((E - (e - m') • 1) ^ r) (A.op m' x w) =
      A.op m' x (((E - e • 1) ^ r) w) := by
    intro r
    induction r with
    | zero => intro w; simp
    | succ r ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
      congr 1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h.comm, map_sub,
        map_smul, Int.cast_natCast]
      module
  have h2 : A.op m' x u ∈ G (d - m') :=
    h.lower d (d - m') m' (by push_cast [Nat.cast_sub (show m' ≤ d by omega)]; ring) x u hu
  obtain ⟨w, hw, hw0, hwE⟩ := exists_eigenvector (T := E - (e - m') • 1) (S := G (d - m'))
    (fun u hu => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact Submodule.sub_mem _ (h.stable _ u hu) (Submodule.smul_mem _ _ hu)) h2 hne
    (r := r) (by rw [h1, hr, map_zero])
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hwE
  obtain ⟨q', j, hq⟩ := h.eigenvalue hc (d - m') hw hw0 hwE
  have hj : ((j : ℂ) + m') ≠ 0 := by
    have : 0 < j + m' := by omega
    exact_mod_cast this.ne'
  have hk' : k = (((q - q') / (2 * ((j : ℚ) + m')) - n : ℚ) : ℂ) := by
    push_cast
    have h3 : 2 * (k + n) * ((j : ℂ) + m') = q - q' := by linear_combination he - hq
    field_simp
    linear_combination h3
  exact hk _ hk'

end

end AffineGeneral.MatrixCurrent

end VOA
