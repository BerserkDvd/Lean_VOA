/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.CurrentMoments
import VOA.Examples.HeisenbergCoset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Removing a free boson

For each nonzero level and any choice of one of the `r + 1` currents, the
coset is canonically isomorphic to the rank-`r` Heisenberg VOA, once the
remaining currents are ordered by `Fin.succAbove`. This includes rank zero.

First use the annihilation modes to exclude dependence on the removed
variables. Polynomial induction proves strong generation. The oscillator
commutators give equality of all moments, and reconstruction supplies a
unique marked isomorphism. The two Sugawara sums match term by term.
-/

namespace VOA.HeisenbergCoset

open ModeCommutant VacuumMoments HeisenbergN MvPolynomial

noncomputable section

variable {r m : ℕ} {k : ℂ}

/-- A polynomial killed by a partial derivative omits that variable. -/
private theorem notMem_vars_of_pderiv_zero {σ : Type*} {p : MvPolynomial σ ℂ} {i : σ}
    (hp : pderiv i p = 0) : i ∉ p.vars := by
  classical
  intro hi
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hid)
  have e := coeff_pderiv (i := i) p (d - Finsupp.single i 1)
  rw [hp, tsub_add_cancel_of_le hle] at e
  have hne (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hzero : p.coeff d * (((d - Finsupp.single i 1 : σ →₀ ℕ) i : ℂ) + 1) = 0 := by
    simpa using e.symm
  exact (mul_ne_zero (mem_support_iff.mp hd) (hne _)) hzero

variable (hk : k ≠ 0) (a : Fin (r + 1))

/-- The surviving modes use every variable outside the chosen column. -/
def keep (a : Fin (r + 1)) (u : ℕ × Fin r) : ℕ × Fin (r + 1) := (u.1, a.succAbove u.2)

theorem exists_rename (p : FockN (r + 1))
    (hp : p ∈ commutant (heisenbergNVOA (r + 1) k hk) {J k a}) :
    ∃ q : FockN r, rename (keep a) q = p := by
  apply exists_rename_eq_of_vars_subset_range
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    simpa only [keep, Prod.mk.injEq, Fin.succAbove_right_inj] using h
  rintro ⟨i, b⟩ hi
  have hb : b ≠ a := by
    rintro rfl
    have h := hp _ (Set.mem_singleton _) ((i : ℤ) + 1) (by omega)
    rw [PreVertexAlgebra.smul_def, mode_current, oscN_apply_pos _ _ _ (by omega),
      show ((i : ℤ) + 1 - 1).toNat = i by omega] at h
    have hn : (((i : ℤ) + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : (i : ℤ) + 1 ≠ 0)
    exact notMem_vars_of_pderiv_zero
      ((smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hn)).resolve_left hk) hi
  obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
  exact ⟨(i, c), rfl⟩

section Generation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}

/-- Polynomial induction applies both to the ambient Fock space and a
subspace whose elements use only the variables indexed by `f`. -/
private theorem generation (g : Fin r → V) (f : Fin r → Fin m)
    (φ : V →ₗ[ℂ] FockN m) (hinj : Function.Injective φ)
    (hv : φ W.vacuum = 1)
    (hmode : ∀ i n x, φ (W.smul (g i) n x) = oscN m k (f i) n (φ x))
    (hall : ∀ x, ∃ p : FockN r, rename (fun z => (z.1, f z.2)) p = φ x) :
    iterProdSpan W (Set.range g) = ⊤ := by
  let I := iterProdSpan W (Set.range g)
  have mem (p : FockN r) : rename (fun z => (z.1, f z.2)) p ∈ I.map φ := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨c • W.vacuum, I.smul_mem _ (vacuum_mem_iterProdSpan _ _), ?_⟩
      rw [map_smul, hv, smul_eq_C_mul, mul_one, rename_C]
    | add p q hp hq => rw [map_add]; exact (I.map φ).add_mem hp hq
    | mul_X p z hp =>
      obtain ⟨i, b⟩ := z
      obtain ⟨y, hy, e⟩ := hp
      refine ⟨_, smul_mem_iterProdSpan W (Set.range g) (Set.mem_range_self b)
        (show 1 ≤ (i : ℤ) + 1 by omega) hy, ?_⟩
      rw [hmode, e, oscN_apply_neg _ _ _ (by omega), map_mul, rename_X,
        show (-(-((i : ℤ) + 1)) - 1).toNat = i by omega, mul_comm]
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨p, hp⟩ := hall x
  obtain ⟨y, hy, e⟩ := mem p
  exact hinj (e.trans hp) ▸ hy

end Generation

abbrev ambient (r : ℕ) {k : ℂ} (hk : k ≠ 0) := heisenbergNVOA r k hk
abbrev residual (hk : k ≠ 0) (a : Fin (r + 1)) := (denominator hk a).coset

/-- The surviving marked currents, in the order skipping `a`. -/
def remaining (i : Fin r) : commutant (ambient (r + 1) hk) {J k a} :=
  ⟨J k (a.succAbove i), other_mem hk a (a.ne_succAbove i)⟩

theorem current_mode (i : Fin r) (n : ℤ) (x : FockN r) :
    (ambient r hk).smul (J k i) n x = oscN r k i n x := by
  rw [PreVertexAlgebra.smul_def, mode_current]

theorem remaining_mode (i : Fin r) (n : ℤ) (x : commutant (ambient (r + 1) hk) {J k a}) :
    ((residual hk a).smul (remaining hk a i) n x : FockN (r + 1)) =
      oscN (r + 1) k (a.succAbove i) n x :=
  current_mode hk (a.succAbove i) n x.val

theorem ambient_generated (r : ℕ) :
    iterProdSpan (ambient r hk) (Set.range (J (r := r) k)) = ⊤ := by
  refine generation (J k) id LinearMap.id Function.injective_id rfl (current_mode hk) ?_
  intro x
  exact ⟨x, show rename (id : ℕ × Fin r → _) x = x by rw [rename_id]; rfl⟩

theorem residual_generated :
    iterProdSpan (residual hk a) (Set.range (remaining hk a)) = ⊤ :=
  generation _ a.succAbove (commutant (ambient (r + 1) hk) {J k a}).subtype
    Subtype.val_injective rfl (remaining_mode hk a) (fun x => exists_rename hk a x x.2)

theorem current_weight (i : Fin r) : J k i ∈ (ambient r hk).grading 1 :=
  mem_gradingZN_of_gradingWN
    (oscN_neg_weight r k i (show (-1 : ℤ) < 0 by decide) (vacuumN_mem_gradingWN r))

theorem remaining_weight (i : Fin r) : remaining hk a i ∈ (residual hk a).grading 1 :=
  current_weight hk (a.succAbove i)

private theorem simple_of_generation {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra V} {g : Fin r → V}
    (hv : W.vacuum ≠ 0) (hg : iterProdSpan W (Set.range g) = ⊤)
    (hw : ∀ i, g i ∈ W.grading 1) (hz : ∀ i x, W.smul (g i) 0 x = 0) : W.IsSimple := by
  apply simple_of_currents (S := Set.range g) hv
  · rintro _ ⟨i, rfl⟩; exact hw i
  · rintro _ ⟨i, rfl⟩; exact hz i
  · apply mem_bicommutant_of_mem_iterProdSpan
    rw [hg]
    exact Submodule.mem_top

theorem ambient_simple (r : ℕ) : (ambient r hk).IsSimple := by
  apply simple_of_generation (show (ambient r hk).vacuum ≠ 0 from one_ne_zero)
    (ambient_generated hk r) (current_weight hk)
  intro i x
  rw [current_mode, oscN_zero, LinearMap.zero_apply]

theorem residual_simple : (residual hk a).IsSimple := by
  have hv : (residual hk a).vacuum ≠ 0 := fun h =>
    (show (ambient (r + 1) hk).vacuum ≠ 0 from one_ne_zero) (congrArg Subtype.val h)
  apply simple_of_generation hv (residual_generated hk a) (remaining_weight hk a)
  intro i x
  apply Subtype.ext
  rw [remaining_mode, oscN_zero, LinearMap.zero_apply]
  rfl

private def pairing (k : ℂ) (i j : Fin r) (m n : ℤ) : ℂ :=
  if i = j ∧ m + n = 0 then (m : ℂ) * k else 0

theorem moments (w : Word (Fin r)) :
    moment (ambient r hk) (J k) (ambient_simple hk r).vacuum_ne_zero w =
      moment (residual hk a) (remaining hk a) (residual_simple hk a).vacuum_ne_zero w := by
  apply moment_eq_of_mode_commutators _ _ (fun i => ⟨1, zero_lt_one, current_weight hk i⟩)
    (fun i => ⟨1, zero_lt_one, remaining_weight hk a i⟩) (B := pairing k) (A := fun _ _ _ _ => [])
  · intro i j m n _ _ x
    simp only [current_mode, modeSum, zero_add]
    exact DFunLike.congr_fun (oscN_comm r k i j m n) x
  · intro i j m n _ _ x
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul, remaining_mode, pairing, modeSum, zero_add]
    have e := DFunLike.congr_fun (oscN_comm (r + 1) k (a.succAbove i) (a.succAbove j) m n) x.val
    simp only [Fin.succAbove_right_inj] at e
    exact e

theorem ambient_tensor (r : ℕ) : (ambient r hk).conformalVector =
    ∑ i : Fin r, (1 / (2 * k)) • (ambient r hk).smul (J k i) (-1) (J k i) := by
  simp only [current_mode]
  rfl

theorem residual_tensor : (residual hk a).conformalVector =
    ∑ i : Fin r, (1 / (2 * k)) • (residual hk a).smul (remaining hk a i) (-1)
      (remaining hk a i) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, remaining_mode]
  change ωN (r + 1) k - ωNa (r + 1) k a = ∑ i : Fin r, ωNa (r + 1) k (a.succAbove i)
  rw [ωN, Fin.sum_univ_succAbove _ a, add_sub_cancel_left]

/-- Removing any one of the `r + 1` currents gives the rank-`r` Heisenberg
VOA, by a unique conformal isomorphism respecting the ordered currents. -/
theorem reconstruct_coset :
    ∃! e : FockN r ≃ₗ[ℂ] (commutant (ambient (r + 1) hk) {J k a}),
      IsVOAHom (ambient r hk) (residual hk a) e.toLinearMap ∧
      (∀ i, e (J k i) = remaining hk a i) ∧
      e (ambient r hk).conformalVector = (residual hk a).conformalVector := by
  obtain ⟨e, ⟨hh, hg⟩, hu⟩ := reconstruct (cyclic_of_strong _ _ (ambient_generated hk r))
    (cyclic_of_strong _ _ (residual_generated hk a)) (ambient_simple hk r)
    (residual_simple hk a) (moments hk a)
  refine ⟨e, ⟨hh, hg, ?_⟩, fun e' he => hu e' ⟨he.1, he.2.1⟩⟩
  rw [ambient_tensor, residual_tensor, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have e' := hh.map_smul (J k i) (-1) (J k i)
  simp only [LinearEquiv.coe_coe, hg] at e'
  rw [e']

end
end VOA.HeisenbergCoset
