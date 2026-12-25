/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneExtremal
import VOA.Examples.LevelOneModules
import VOA.Examples.MatrixHighest
import VOA.Examples.TypeACosetWeights

/-!
# Highest weight vectors of the level-one modules and degenerate modules at `α = 0`

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` at level one, `N = n + 2`, and `M_w`
its spectral flow by a weight `w`.  The vectors of `M_w` of weight `μ` that are killed by the zero
modes of the currents of the strictly upper triangular matrices are the values `P(−φ) v` of the
polynomials `P` of the degenerate module `T_ν` of `W_N` at `α = 0`, `ν = −μ ∘ rev`, in the creation
modes `φ` of the Cartan currents, on an extremal vector `v` of weight `μ − w`
(`exists_degenerate_of_flowHighest`): the equations `E_rs y = 0` are the screening equations at
`β = 1`, with the opposite sign of the bosons (`vop_neg`). This bounds the number of highest weight
vectors, degree by degree (`finrank_flowHighest_le`).

## Main declarations

* `HeisenbergN.linX_neg`, `gam_neg`, **`vop_neg`** — the change of sign of the bosons.
* `DSSln.flowHighest`, `mem_sector_of_flow`, `vop_eq_zero_of_flowHighest`.
* **`DSSln.exists_degenerate_of_flowHighest`**, **`finrank_flowHighest_le`**.
-/

namespace VOA

open Module (End)

noncomputable section

/-! ## §1  The change of sign of the bosons -/

namespace HeisenbergN

open MvPolynomial AffineGeneral.MatrixCurrent

variable {N : ℕ}

theorem scl_neg_X (p : ℕ × Fin N) : scl (-1) (X p : FockN N) = -X p := by
  rw [scl_X, map_neg, C_1, neg_one_mul]

theorem linX_neg (q : Fin N → ℂ) (m : ℕ) : linX (-q) m = scl (-1) (linX q m) := by
  simp only [linX, map_sum, map_smul, scl_neg_X, Pi.neg_apply, neg_smul, smul_neg]

theorem gam_neg (q : Fin N → ℂ) (β : ℂ) (m : ℕ) : gam (-q) β m = scl (-1) (gam q β m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [gam_zero, gam_zero, map_one]
    | succ m =>
      rw [gam, gam, map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
      rw [map_mul, linX_neg, ih (m - r) (by omega)]

theorem gamZ_neg (q : Fin N → ℂ) (β : ℂ) (i : ℤ) : gamZ (-q) β i = scl (-1) (gamZ q β i) := by
  rw [gamZ, gamZ]
  split_ifs
  · exact gam_neg q β _
  · rw [map_zero]

/-- **The change of sign of the bosons reverses the charge of a vertex operator.** -/
theorem vop_neg (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (P : FockN N) :
    vop (-q) β j (scl (-1) P) = scl (-1) (vop q β j P) := by
  induction P using MvPolynomial.induction_on generalizing j with
  | C c => rw [scl_C, vop_C, vop_C, map_smul, gamZ_neg]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P x ih =>
    obtain ⟨m, a⟩ := x
    rw [mul_comm P, map_mul, scl_neg_X, neg_mul, map_neg, vop_X_mul, vop_X_mul, map_sub, map_mul,
      map_smul, scl_neg_X, ih, ih, Pi.neg_apply, neg_mul]
    module

end HeisenbergN

/-! ## §2  The highest weight vectors of the zero modes -/

namespace DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura TypeAWeyl WeakModule

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w μ : Fin (n + 2) → ℤ)

/-- **The highest weight vectors of weight `μ` for the zero modes of the currents of `M_w`.** -/
def flowHighest : Submodule ℂ V :=
  (⨅ (r : Fin (n + 2)) (s : Fin (n + 2)) (_ : r < s),
    LinearMap.ker ((flowCur C hi w).op 0 (matrixRoot r s))) ⊓ weightVec (flowCur C hi w) μ

theorem mem_flowHighest {y : V} : y ∈ flowHighest C hi w μ ↔
    (∀ r s : Fin (n + 2), r < s → (flowCur C hi w).op 0 (matrixRoot r s) y = 0) ∧
      ∀ t, (flowCur C hi w).op 0 (axis t) y = ((μ t : ℂ) - mean μ) • y := by
  simp only [flowHighest, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

variable {w μ} (hμ : ∑ i, μ i = ∑ i, w i)

include hμ in
/-- The weight of a highest weight vector for the zero modes of the currents of `W`. -/
theorem axis_flowHighest {y : V} (hy : y ∈ flowHighest C hi w μ) (t : Fin (n + 2)) :
    B.op 0 (axis t) y = (((μ - w) t : ℤ) : ℂ) • y := by
  have h := ((mem_flowHighest C hi w μ).mp hy).2 t
  rw [flowCur_axis, ite_eq_left rfl, mean_eq w hμ] at h
  rw [eq_sub_of_add_eq h, ← mean, ← sub_smul, Pi.sub_apply]
  push_cast
  congr 1
  ring

/-- The energy of a vector of a weight and a degree of `M_w`. -/
theorem mem_sector_of_flow {u : Fin (n + 2) → ℤ} {d : ℤ} {y : V}
    (hy : ∀ t, B.op 0 (axis t) y = (u t : ℂ) • y) (hd : y ∈ (flowGraded C hi w).piece d) :
    y ∈ sector W B u (d - ∑ i, w i * u i - ∑ i, w i * w i) := by
  refine (sector_mem W B).mpr ⟨?_, hy⟩
  have h0 : flowDegree W B w y = (d : ℂ) • y := End.mem_eigenspace_iff.mp hd
  have h2 : mode (W.Y (flowState B w)) 0 y = ((∑ i, w i * u i : ℤ) : ℂ) • y := by
    rw [flowState, AffineGeneral.MatrixCurrent.current_mode C, cartanEl, map_sum,
      LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hy, smul_smul]
    rw [← Finset.sum_smul]
    push_cast
    rfl
  have h1 : mode (W.Y W.conformalVector) 1 y + mode (W.Y (flowState B w)) 0 y +
    ((∑ i, w i * w i : ℤ) : ℂ) • y = (d : ℂ) • y := h0
  rw [Deform.grading_eq_L_zero_eigenspace, End.mem_eigenspace_iff]
  change mode (W.Y W.conformalVector) 1 y = _
  rw [h2] at h1
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq h1)]
  push_cast
  module

variable {v : V} (hv : Extremal W B (μ - w) v)

include hv in
/-- The equations `E_rs y = 0`, `r < s`, for a polynomial in the Cartan currents on an extremal
vector. -/
theorem vop_eq_zero_of_flowHighest {Q : FockN (n + 2)} (hQ : ∀ l, sumDerivN (n + 2) l Q = 0)
    (hy : creOp B Q v ∈ flowHighest C hi w μ) {r s : Fin (n + 2)} (hrs : r < s) :
    vop (pairCharge r s) 1 (μ r - μ s) Q = 0 := by
  have h := ((mem_flowHighest C hi w μ).mp hy).1 r s hrs
  rw [flowCur_root C hi w hrs.ne, op_root_creOp_extremal C hv hrs.ne,
    show 0 + (w r - w s) + ((μ - w) r - (μ - w) s) = μ r - μ s by
      simp only [Pi.sub_apply]
      ring] at h
  exact eq_zero_of_creOp B (hv.next_ne_zero C hrs.ne) (fun l t => hv.next_axis_pos C hrs.ne l t) _ _
    rfl (fun l => sumDerivN_vop (sum_pairCharge r s) _ _ l (hQ l)) h

include hμ hv in
/-- **The highest weight vectors of `M_w` come from the degenerate module at `α = 0`**: a vector of
weight `μ`, highest for the zero modes, of the degree of the extremal vector plus `d`, is the value
of the polynomial `P(−φ)` in the Cartan currents on the extremal vector, for a vector `P` of `T_ν`,
`ν = −μ ∘ rev`, of weight `d`. -/
theorem exists_degenerate_of_flowHighest {d : ℕ} {y : V} (hy : y ∈ flowHighest C hi w μ)
    (hd : y ∈ (flowGraded C hi w).piece (extremalDegree w μ + d)) :
    ∃ P ∈ degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d, creOp B (scl (-1) P) v = y := by
  have h1 := mem_sector_of_flow C hi (axis_flowHighest C hi hμ hy) hd
  rw [show extremalDegree w μ + (d : ℤ) - ∑ i, w i * (μ - w) i - ∑ i, w i * w i =
    groundEnergy (μ - w) + d by rw [extremalDegree]; ring] at h1
  obtain ⟨Q, hQ, rfl⟩ := exists_creOp_of_sector_weight (r := n + 1) C hv h1
  have hQ' := mem_centredGrading.mp hQ
  refine ⟨scl (-1) Q, ⟨(mem_degenerate 0).mpr ⟨fun l => by rw [sumDerivN_scl, hQ'.2 l, map_zero,
    smul_zero], fun a b hab => ?_⟩, scl_mem_gradingWN _ hQ'.1⟩, ?_⟩
  · have hrs : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr (by rw [Fin.lt_def]; omega)
    have h2 := vop_eq_zero_of_flowHighest C hi hv hQ'.2 hy hrs
    have h3 : pairQ a b = -pairCharge (Fin.rev b) (Fin.rev a) := by
      rw [pairQ_eq_pairCharge]
      funext c
      simp only [pairCharge, Pi.neg_apply]
      ring
    rw [h3, zero_add, inv_one, show dualWeight μ a - dualWeight μ b =
      μ (Fin.rev b) - μ (Fin.rev a) by simp only [dualWeight]; ring, vop_neg, h2, map_zero]
  · rw [scl_scl, neg_mul_neg, one_mul, scl_one]

include hμ hv in
/-- **The number of highest weight vectors of `M_w`** is at most the dimension of the degenerate
module at `α = 0`, degree by degree. -/
theorem finrank_flowHighest_le (d : ℕ) :
    Module.finrank ℂ (flowHighest C hi w μ ⊓ (flowGraded C hi w).piece (extremalDegree w μ + d) :
      Submodule ℂ V) ≤
      Module.finrank ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d :
        Submodule ℂ (FockN (n + 2))) := by
  have := gradingWN_finiteDimensional (n + 2) d
  have hfin : FiniteDimensional ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) := Submodule.finiteDimensional_of_le inf_le_right
  let g : FockN (n + 2) →ₗ[ℂ] V := (creOp B).toLinearMap.flip v ∘ₗ (scl (-1)).toLinearMap
  refine le_trans (Submodule.finrank_mono (t := (degenerate 0 (dualWeight μ) ⊓
    gradingWN (n + 2) d).map g) fun y hy => ?_) (Submodule.finrank_map_le g _)
  obtain ⟨P, hP, e⟩ := exists_degenerate_of_flowHighest C hi hμ hv hy.1 hy.2
  exact ⟨P, hP, e⟩

end DSSln

end

end VOA
