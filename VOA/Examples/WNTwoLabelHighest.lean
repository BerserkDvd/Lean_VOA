/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNTwoLabelCount
import VOA.Representation.MatrixTensor

/-!
# Highest weight vectors in the product of a representation with a level-one module

Let `N = n + 2`, let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` at level one
(`CartanModel`), and `M_w` its spectral flow by a weight `w`.  Let `F` be an irreducible
finite-dimensional representation of the matrix units with the highest weight `λ`, and `μ` a
dominant weight with `∑_i μ_i = ∑_i λ_i + ∑_i w_i`.

**Theorem** (`Miura.finrank_highest_tensor_flow`).  The highest weight vectors of weight `μ` in
`F ⊗ M_w`, graded by the degree of `M_w`, are counted by the character with the two labels
`ν = −μ ∘ rev` and `ν' = −λ ∘ rev` (`Examples.WNTwoLabelCount`).  The lowest degree is that of the
extremal vectors of weight `μ − λ` in `M_w`.

For the trivial representation `F` this is `Miura.finrank_highest_flow`.

## Main declarations

* `Miura.two_mul_extremalDegree`, `Miura.extremalDegree_orbit`, `Miura.finrank_flow_space`.
* **`Miura.finrank_highest_tensor_flow`**.
-/

namespace VOA.Miura

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent DSSln
open LieAlgebra.SpecialLinear TypeAWeyl TypeAWeyl.Action HeisenbergN Finset Equiv
open Module (End finrank)

noncomputable section

variable {n : ℕ}

theorem two_groundEnergy {u : Fin (n + 2) → ℤ} (hu : ∑ i, u i = 0) :
    2 * groundEnergy u = ∑ i, u i ^ 2 := by
  have h : (2 : ℤ) ∣ normSq u := by
    have h1 : (∑ i, u i ^ 2) % 2 = (∑ i, u i) % 2 := by
      rw [Finset.sum_int_mod, Finset.sum_int_mod (f := u)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Int.emod_two_eq_zero_or_one (u i) with h | h <;> simp [pow_two, Int.mul_emod, h]
    rw [hu] at h1
    rw [normSq]
    exact Int.dvd_of_emod_eq_zero (by simpa [pow_two] using h1)
  rw [groundEnergy, Int.mul_ediv_cancel' h, normSq]

theorem two_mul_extremalDegree {w ξ : Fin (n + 2) → ℤ} (h : ∑ i, ξ i = ∑ i, w i) :
    2 * extremalDegree w ξ = ∑ i, (ξ i * ξ i + w i * w i) := by
  have h1 : ∑ i, (ξ - w) i = 0 := by simp only [Pi.sub_apply, sum_sub_distrib, h, sub_self]
  rw [extremalDegree, mul_add, mul_add, two_groundEnergy h1, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  ring

theorem sum_orbit {w lam μ : Fin (n + 2) → ℤ} (h : ∑ i, μ i = ∑ i, lam i + ∑ i, w i)
    (τ : Perm (Fin (n + 2))) :
    ∑ i, (μ - ((lam - stair (n + 2)) ∘ τ + stair (n + 2))) i = ∑ i, w i := by
  have hstair : ∑ i, (stair (n + 2) ∘ τ) i = ∑ i, stair (n + 2) i := Equiv.sum_comp τ _
  have hlam : ∑ i, (lam ∘ τ) i = ∑ i, lam i := Equiv.sum_comp τ _
  have e : ∀ i, (μ - ((lam - stair (n + 2)) ∘ τ + stair (n + 2))) i =
      μ i - (lam ∘ τ) i + (stair (n + 2) ∘ τ) i - stair (n + 2) i := fun i => by
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    ring
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, hstair,
    hlam, h]
  ring

/-- The lowest degrees of the vectors of the weights `μ + ρ − (λ + ρ)∘τ` in `M_w`, compared with
that of the weight `μ − λ`. -/
theorem extremalDegree_orbit {w lam μ : Fin (n + 2) → ℤ}
    (h : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) (τ : Perm (Fin (n + 2))) :
    extremalDegree w (μ - ((lam - stair (n + 2)) ∘ τ + stair (n + 2))) =
      extremalDegree w (μ - lam) + ∑ i, labelWeight (dualWeight μ) i *
        (labelWeight (dualWeight lam) i - labelWeight (dualWeight lam) (τ i)) := by
  have h1 := sum_orbit h τ
  have h2 : ∑ i, (μ - lam) i = ∑ i, w i := by
    simp only [Pi.sub_apply, sum_sub_distrib, h]
    ring
  refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
  rw [mul_add, two_mul_extremalDegree h1, two_mul_extremalDegree h2, labelWeight_dualWeight,
    labelWeight_dualWeight, mul_sum, ← sum_add_distrib]
  have h3 : ∑ i, (((τ i).val : ℤ) - lam (τ i)) * (((τ i).val : ℤ) - lam (τ i)) =
      ∑ i : Fin (n + 2), ((i.val : ℤ) - lam i) * ((i.val : ℤ) - lam i) :=
    Equiv.sum_comp τ fun i : Fin (n + 2) => ((i.val : ℤ) - lam i) * ((i.val : ℤ) - lam i)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rw [← sub_eq_zero, ← sum_sub_distrib] at h3
  rw [← h3]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, stair]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ)

/-- **The dimensions of the weight spaces of `M_w`.** -/
theorem finrank_flow_space {ξ : Fin (n + 2) → ℤ} (h : ∑ i, ξ i = ∑ i, w i) (d : ℤ) :
    (finrank ℂ ((flowAction B w).space ((flowGraded C hi w).piece d) ξ) : ℤ) =
      oscCount (n + 1) (d - extremalDegree w ξ) := by
  have h1 : ∑ i, (ξ - w) i = 0 := by simp only [Pi.sub_apply, sum_sub_distrib, h, sub_self]
  rw [flowGraded_piece, flow_space C hi, finrank_sector C h1, extremalDegree]
  congr 1
  ring

/-- **The number of the highest weight vectors** of weight `μ` in `F ⊗ M_w`, for an irreducible
representation `F` of highest weight `λ`: the coefficients of the character with the labels
`ν = −μ ∘ rev` and `ν' = −λ ∘ rev`. -/
theorem finrank_highest_tensor_flow {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] {A : Action (n + 2) F} (hA : A.Irreducible) {lam : Fin (n + 2) → ℤ}
    {φ : F} (hφ : A.IsHighest lam φ) (h0 : φ ≠ 0) {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ i j : Fin (n + 2), i < j → μ j ≤ μ i) (h : ∑ i, μ i = ∑ i, lam i + ∑ i, w i) (d : ℤ) :
    (finrank ℂ ((A.tensor (flowAction B w)).highest
      (tensorRange F ((flowGraded C hi w).piece d)) μ) : ℤ) =
        twoLabelCount (labelWeight (dualWeight μ)) (labelWeight (dualWeight lam))
          (d - extremalDegree w (μ - lam)) := by
  have hfin : FiniteDimensional ℂ ((flowGraded C hi w).piece d) := (flowGraded C hi w).finite d
  have hst : (flowAction B w).Stable ((flowGraded C hi w).piece d) := by
    rw [flowGraded_piece]
    exact flowGrade_stable C w _
  rw [hA.finrank_highest_tensor hφ h0 hst hμ, twoLabelCount]
  refine sum_congr rfl fun τ _ => congrArg (_ * ·) ?_
  have h1 := sum_orbit h τ
  rw [finrank_flow_space C hi w h1, extremalDegree_orbit h]
  congr 1
  ring

end

end VOA.Miura
