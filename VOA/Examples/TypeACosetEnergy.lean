/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.TypeACosetModules

/-!
# The conformal vector of the coset

Let `W` be a vertex operator algebra with currents of `𝔰𝔩_N` at level one (`CartanModel`).  The
*conformal vector of the coset* of `V^k(𝔰𝔩_N) ⊗ W` is the difference of the conformal vector of
`V^k ⊗ W` and the Sugawara vector of the diagonal currents (`cosetVector`).  Its zero mode relates
the energy of the diagonal currents on the modules of `V^k ⊗ W` to `L₀`
(`Examples.TypeACosetWeylEnergy`).

## Main declarations

* `map_sugawara` — a map that intertwines currents takes the Sugawara vector to the Sugawara vector.
* `sumOp`, `sumOp_tmul`, `mode_sum_states`, `sumOp_of_mem_tenGrading` — sums of operators on the two
  factors of a tensor product.
* `diagSugawara`, `totalOmega`, **`cosetVector`**, `inAlg_diagSugawara`.
* `meanQ`, `integral_flowCur` — the weights of the zero modes on `M_w`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

noncomputable section

/-! ## §1  General facts on tensor products -/

section General

/-- A linear map that intertwines currents takes the Sugawara vector to the Sugawara vector. -/
theorem map_sugawara {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LieData κ ι) {M M' : Type*} [AddCommGroup M]
    [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] {k : ℂ} {v : M} {v' : M'}
      (A : VacuumCurrents κ k v)
    (A' : VacuumCurrents κ k v') (f : M →ₗ[ℂ] M') (hv : f v = v')
    (hf : ∀ (m : ℤ) (x : 𝔤) (y : M), f (A.op m x y) = A'.op m x (f y)) :
    f (sugawara D A) = sugawara D A' := by
  subst hv
  rw [sugawara, sugawara, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hf, hf]

variable {X Y Z : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The sum of an operator on the first factor and one on the second. -/
def sumOp (S : End ℂ X) (T : End ℂ Y) : End ℂ (X ⊗[ℂ] Y) := S.rTensor Y + T.lTensor X

theorem sumOp_tmul (S : End ℂ X) (T : End ℂ Y) (x : X) (y : Y) :
    sumOp S T (x ⊗ₜ[ℂ] y) = S x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] T y := rfl

/-- The modes of a sum of a state of the first factor and an even state of the second. -/
theorem mode_sum_states (U : SuperVertexAlgebra X) (L : SuperVertexAlgebra Y)
    (hU : TensorVA.ParityCompatible U) (hL : TensorVA.ParityCompatible L)
    (hg : TensorVA.TensorGradingHyp U L) (a : X) {b : Y} (hb : b ∈ L.parity 0) (m : ℤ)
    (z : X ⊗[ℂ] Y) :
    mode ((TensorVA.tensorSVA U L hU hL hg).Y (a ⊗ₜ[ℂ] L.vacuum + U.vacuum ⊗ₜ[ℂ] b)) m z =
      sumOp (mode (U.Y a) m) (mode (L.Y b) m) z := by
  induction z with
  | add z z' hz hz' =>
    exact ((LinearMap.map_add _ z z').trans (congrArg₂ (· + ·) hz hz')).trans
      (LinearMap.map_add _ z z').symm
  | tmul x y =>
    rw [map_add, mode_add, LinearMap.add_apply, TensorVA.mode_left_tmul,
      mode_right_tmul_even' _ _ hU hL hg hb, sumOp_tmul]

theorem mode_sub_apply (U : SuperVertexAlgebra X) (a b : X) (m : ℤ) (z : X) :
    mode (U.Y (a - b)) m z = mode (U.Y a) m z - mode (U.Y b) m z := by
  rw [map_sub, mode_sub, LinearMap.sub_apply]

/-- The degree operators of two gradings add up to the degree operator of the tensor product. -/
theorem sumOp_of_mem_tenGrading (U : SuperVertexAlgebra X) (L : SuperVertexAlgebra Y) {S : End ℂ X}
    {T : End ℂ Y} (hS : ∀ h x, x ∈ U.grading h → S x = h • x)
    (hT : ∀ h y, y ∈ L.grading h → T y = h • y) {d : ℂ} {z : X ⊗[ℂ] Y}
    (hz : z ∈ TensorVA.tenGrading U L d) : sumOp S T z = d • z := by
  refine TensorVA.tenGrading_induction U L (motive := fun z => sumOp S T z = d • z) ?_ ?_ ?_ ?_ hz
  · rw [map_zero, smul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, smul_add]
  · intro c x hx
    rw [map_smul, hx, smul_comm]
  · intro h x hx y hy
    rw [sumOp_tmul, hS h x hx, hT _ y hy, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      ← add_smul, add_sub_cancel]

/-- The currents of a tensor product have weight one. -/
theorem tensor_weight_one {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {k l : ℂ} (U : SuperVertexAlgebra X) (L : SuperVertexAlgebra Y)
    (hU : TensorVA.ParityCompatible U) (hL : TensorVA.ParityCompatible L)
    (hg : TensorVA.TensorGradingHyp U L) (A : VacuumCurrents κ k U.vacuum)
    (B : VacuumCurrents κ l L.vacuum) (hA : ∀ x, A.op (-1) x U.vacuum ∈ U.grading 1)
    (hB : ∀ x, B.op (-1) x L.vacuum ∈ L.grading 1) (x : 𝔤) :
    (A.tensor B).op (-1) x (TensorVA.tensorSVA U L hU hL hg).vacuum ∈
      (TensorVA.tensorSVA U L hU hL hg).grading 1 := by
  have e : (A.tensor B).op (-1) x (TensorVA.tensorSVA U L hU hL hg).vacuum =
      A.op (-1) x U.vacuum ⊗ₜ[ℂ] L.vacuum + U.vacuum ⊗ₜ[ℂ] B.op (-1) x L.vacuum := rfl
  rw [e]
  refine Submodule.add_mem _ ?_ ?_
  · have h := tmul_mem_tenGrading_add U L (hA x) L.vacuum_mem
    rwa [add_zero] at h
  · have h := tmul_mem_tenGrading_add U L U.vacuum_mem (hB x)
    rwa [zero_add] at h

/-- The tensor product of two even vertex algebras is even. -/
theorem tensor_even (U : SuperVertexAlgebra X) (L : SuperVertexAlgebra Y)
    (hU : TensorVA.ParityCompatible U) (hL : TensorVA.ParityCompatible L)
    (hg : TensorVA.TensorGradingHyp U L) (heU : ∀ x, x ∈ U.parity 0) (heL : ∀ y, y ∈ L.parity 0)
    (z : X ⊗[ℂ] Y) : z ∈ (TensorVA.tensorSVA U L hU hL hg).parity 0 := by
  induction z with
  | add z z' h h' => exact Submodule.add_mem _ h h'
  | tmul x y => exact TensorVA.tmul_mem_tenParity _ _ (heU x) (by rw [sub_zero]; exact heL y)

end General

/-! ## §2  The conformal vectors -/

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ) (hk : k + (slD n).h ≠ 0)

/-- The Sugawara vector of the diagonal currents of `V^k ⊗ W`. -/
def diagSugawara : Vacuum (slD n) k ⊗[ℂ] V := sugawara (slD n) ((baseFactor C).diag k)

/-- The conformal vector of `V^k ⊗ W`. -/
def totalOmega (W : VertexOperatorAlgebra V) : Vacuum (slD n) k ⊗[ℂ] V :=
  (affineVOA (slD n) k hk).conformalVector ⊗ₜ[ℂ] W.vacuum +
    vacuumA (slD n) k ⊗ₜ[ℂ] W.conformalVector

/-- **The conformal vector of the coset**: the difference of the conformal vector of `V^k ⊗ W` and
the Sugawara vector of the diagonal currents. -/
def cosetVector : Vacuum (slD n) k ⊗[ℂ] V := totalOmega k hk W - diagSugawara C k

theorem inAlg_diagSugawara :
    inAlg k (diagSugawara C k) = sugawara (slD n) ((modFactor C hi w).diag k) :=
  map_sugawara (slD n) ((baseFactor C).diag k) ((modFactor C hi w).diag k) (inAlg k) rfl
    (fun m x y => (diag_inAlg C hi w k m x y).symm)

/-- The mean of a weight, as a rational number. -/
def meanQ {N : ℕ} (w : Fin N → ℤ) : ℚ := (N : ℚ)⁻¹ * ∑ i, (w i : ℚ)

theorem meanQ_cast {N : ℕ} [NeZero N] (w : Fin N → ℤ) : ((meanQ w : ℚ) : ℂ) = mean w := by
  rw [meanQ, mean]
  push_cast
  rfl

/-- The zero modes of the currents of `M_w`, with the mean of `w` added to the diagonal ones, have
integral weights. -/
theorem integral_flowCur : ((matrixAction (flowCur C hi w)).shift (mean w)).Integral := by
  refine eq_top_iff.mpr ?_
  rintro y -
  have hy : y ∈ ⨆ u, (matrixAction B).space ⊤ u := by
    rw [show (⨆ u, (matrixAction B).space ⊤ u) = ⊤ from hi]
    trivial
  induction hy using Submodule.iSup_induction' with
  | zero => exact Submodule.zero_mem _
  | add x x' _ _ h h' => exact Submodule.add_mem _ h h'
  | mem u y hy =>
    refine Submodule.mem_iSup_of_mem (u + w) ⟨trivial, fun i => ?_⟩
    have h1 : B.op 0 (axis i) y = (u i : ℂ) • y := hy.2 i
    rw [Action.shift_E, ite_eq_left rfl]
    change (flowCur C hi w).op 0 (axis i) y + _ = _
    rw [flowCur_axis, h1, ite_eq_left rfl, mean, Pi.add_apply]
    push_cast
    module

theorem coset_level_ne (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0) : k + 1 + ((n + 2 : ℕ) : ℂ) ≠ 0 := by
  rwa [add_right_comm]

end

end VOA.DSSln
