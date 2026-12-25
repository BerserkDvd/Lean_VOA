/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.GradedTensorModules
import VOA.Examples.MatrixSingularVectors
import VOA.Examples.TypeACosetWeights
import VOA.Examples.TypeACosetWeylMultiplicity

/-!
# The energy of the diagonal currents on `V^k(F) ⊗ M`

Let `V^k(F)` be the Weyl module of a finite-dimensional representation `F` of `𝔰𝔩_N` on which the
Casimir operator is a scalar, and `M_w` a spectral flow of a level-one algebra `W`.  The space
`V^k(F) ⊗ M_w` is graded by the sum of the degrees (`weylFlowPiece`), with finite-dimensional pieces
that span it (`iSup_weylFlowPiece`), and it has a degree operator (`weylFlowDegree`).

* It is a graded module of the diagonal currents, with finite-dimensional pieces and integral
  weights, in the sense of `Examples.MatrixHighest` (`flowWeylDiag_grading`), and its weights lie in
  one class modulo the root lattice (`flowWeylDiag_integral`).  The mode `S₍₁₎` of the Sugawara
  vector of the diagonal currents acts on their highest weight vectors by the Casimir scalar
  (`weylDiagEnergy_highest`).
* The multiplicity spaces are graded (`weylMultiplicity_le_iSup`), and on them the zero mode of the
  conformal vector of the coset is the degree plus a constant (`weylCosetAct_cosetVector`).

## Main declarations

* `weylFlowPiece`, `iSup_weylFlowPiece`, `weylFlowDegree`, `weylFlowDegree_piece`,
  `mem_weylFlowPiece`.
* `weylDiagEnergy`, `flowWeylDiag_integral`, **`flowWeylDiag_grading`**, `weylDiagEnergy_highest`.
* `weylCosetAct_totalOmega_piece`, `weylMultiplicity_le_iSup`, `cosetShift`,
  **`weylCosetAct_cosetVector`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl WeakModule
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-- **Integral weights of a tensor product**, for actions with constants added to the diagonal
matrix units. -/
theorem integral_tensor_shift₂ {N : ℕ} [NeZero N] {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {k l : ℂ} {v : X} {w : Y}
    (A : VacuumCurrents (MatrixCurrent.form (Fin N)) k v)
    (B : VacuumCurrents (MatrixCurrent.form (Fin N)) l w) (a b : ℂ)
    (hA : ((matrixAction A).shift a).Integral) (hB : ((matrixAction B).shift b).Integral) :
    ((matrixAction (A.tensor B)).shift (a + b)).Integral := by
  refine eq_top_iff.mpr ?_
  rintro z -
  induction z with
  | add z z' hz hz' => exact Submodule.add_mem _ hz hz'
  | tmul x y =>
    have hx : x ∈ ⨆ u, ((matrixAction A).shift a).space ⊤ u := by
      rw [show (⨆ u, ((matrixAction A).shift a).space ⊤ u) = ⊤ from hA]
      trivial
    have hy : y ∈ ⨆ u, ((matrixAction B).shift b).space ⊤ u := by
      rw [show (⨆ u, ((matrixAction B).shift b).space ⊤ u) = ⊤ from hB]
      trivial
    induction hx using Submodule.iSup_induction' with
    | zero => rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ h h'
    | mem u x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h h'
      | mem u' y hy =>
        refine Submodule.mem_iSup_of_mem (u + u') ⟨trivial, fun i => ?_⟩
        have h1 : A.op 0 (matrixRoot i i) x + (if i = i then a else 0) • x =
          (u i : ℂ) • x := hx.2 i
        have h2 : B.op 0 (matrixRoot i i) y + (if i = i then b else 0) • y =
          (u' i : ℂ) • y := hy.2 i
        rw [ite_eq_left rfl] at h1 h2
        rw [Action.shift_E, ite_eq_left rfl]
        change (A.tensor B).op 0 (matrixRoot i i) (x ⊗ₜ[ℂ] y) + (a + b) • (x ⊗ₜ[ℂ] y) = _
        rw [tensor_tmul, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2, TensorProduct.tmul_sub,
          TensorProduct.sub_tmul, Pi.add_apply, ← TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.tmul_smul]
        push_cast
        module

/-- Operators on two factors that differ by scalars from two others. -/
theorem sumOp_add_smul₂ {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {S S' : End ℂ X} {T T' : End ℂ Y} {a b : ℂ} (h : ∀ x, S' x = S x + a • x)
    (h' : ∀ y, T' y = T y + b • y) (z : X ⊗[ℂ] Y) :
    sumOp S' T' z = sumOp S T z + (a + b) • z := by
  induction z with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', smul_add]; abel
  | tmul x y =>
    rw [sumOp_tmul, sumOp_tmul, h, h', TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    module

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ) (hk : k + (slD n).h ≠ 0)
  {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-! ## §1  The pieces -/

/-- **The homogeneous pieces** of `V^k(F) ⊗ M_w`. -/
abbrev weylFlowPiece (d : ℕ) : Submodule ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] V) :=
  tenPiece (weylGraded (slD n) hk hz) (flowGraded C hi w) d

theorem weylGraded_neg (a : ℤ) (ha : a < 0) : (weylGraded (slD n) hk hz).piece a = ⊥ := by
  rw [weylGraded_piece]
  exact weylPiece_eq_bot (slD n).invariant σ ha

/-- **The pieces span `V^k(F) ⊗ M_w`.** -/
theorem iSup_weylFlowPiece : ⨆ d, weylFlowPiece C hi w k hk hz d = ⊤ :=
  iSup_tenPiece _ _ (weylGraded_neg k hk hz) fun _ hb => flowGraded_eq_bot C hi w hb

/-- The degree operator of `V^k(F) ⊗ M_w`. -/
def weylFlowDegree (W : VertexOperatorAlgebra V)
    (B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum) (w : Fin (n + 2) → ℤ) (k : ℂ)
    (σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F) : End ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] V) :=
  sumOp (-weylRep (slD n).invariant σ (AffineLie.ell0 _ (slD n).invariant)) (flowDegree W B w)

theorem weylFlowDegree_piece {d : ℕ} {u : WeylModule (slD n).invariant k σ ⊗[ℂ] V}
    (hu : u ∈ weylFlowPiece C hi w k hk hz d) : weylFlowDegree W B w k σ u = (d : ℂ) • u :=
  sumOp_tenPiece (weylGraded (slD n) hk hz) (flowGraded C hi w)
    (fun _ _ hx => End.mem_eigenspace_iff.mp hx) (fun _ _ hy => End.mem_eigenspace_iff.mp hy) hu

theorem mem_weylFlowPiece {d : ℕ} {u : WeylModule (slD n).invariant k σ ⊗[ℂ] V}
    (hu : weylFlowDegree W B w k σ u = (d : ℂ) • u) : u ∈ weylFlowPiece C hi w k hk hz d :=
  mem_tenPiece_of_sumOp (weylGraded (slD n) hk hz) (flowGraded C hi w)
    (fun _ _ hx => End.mem_eigenspace_iff.mp hx) (fun _ _ hy => End.mem_eigenspace_iff.mp hy)
    (weylGraded_neg k hk hz) (fun _ hb => flowGraded_eq_bot C hi w hb) hu

/-! ## §2  The Sugawara energy of the diagonal currents -/

/-- **The energy of the diagonal currents** on `V^k(F) ⊗ M_w`: the mode `S₍₁₎` of their Sugawara
vector. -/
def weylDiagEnergy : End ℂ (WeylModule (slD n).invariant k σ ⊗[ℂ] V) :=
  weylCosetAct C hi w k hk hz (diagSugawara C k) 1

theorem algIn_diagSugawara :
    SecondFactor.algIn (V × V) k σ (inAlg k (diagSugawara C k)) =
      sugawara (slD n) ((modFactor C hi w).weylAmbDiag k hk hz) :=
  (congrArg (SecondFactor.algIn (V × V) k σ) (inAlg_diagSugawara C hi w k)).trans
    (map_sugawara (slD n) ((modFactor C hi w).diag k) ((modFactor C hi w).weylAmbDiag k hk hz)
      (SecondFactor.algIn (V × V) k σ) rfl
        fun m x y => ((modFactor C hi w).weylAmbDiag_algIn k hk hz m x y).symm)

theorem tenIn_weylDiagEnergy (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    tenIn (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) V V
        (weylDiagEnergy C hi w k hk hz u) =
      sugawaraEnergy ((modFactor C hi w).weylAmb k hk hz) ((modFactor C hi w).weylAmbDiag k hk hz)
        (tenIn (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) V V u) :=
  (congrArg (SecondFactor.weylIn (V × V) k σ)
    (weylVec_weylCosetAct C hi w k hk hz (diagSugawara C k) 1 u)).trans
  (((modFactor C hi w).weylIn_weylAct k hk hz (inAlg k (diagSugawara C k)) 1 (weylVec k σ u)).trans
    (congrArg (fun a => mode (((modFactor C hi w).weylAmb k hk hz).Y a) 1
      (SecondFactor.weylIn (V × V) k σ (weylVec k σ u))) (algIn_diagSugawara C hi w k hk hz)))

theorem tenIn_flowWeylDiag (m : ℤ) (x : sl (Fin (n + 2)) ℂ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    tenIn (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) V V
        ((flowWeylDiag C hi w k σ).op m x u) =
      ((modFactor C hi w).weylAmbDiag k hk hz).op m x
        (tenIn (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) V V u) :=
  (congrArg (SecondFactor.weylIn (V × V) k σ) (weylDiag_weylVec C hi w k m x u).symm).trans
    ((modFactor C hi w).weylAmbDiag_weylIn k hk hz m x (weylVec k σ u)).symm

theorem weylAmb_supported : DSMor.NatSupported ((modFactor C hi w).weylAmb k hk hz).grading :=
  natSupported_tensorSVA _ _ _ _ _ (weylExt_supported k hk hz) (modFactor C hi w).supported

theorem weylExtCur_weight (x : sl (Fin (n + 2)) ℂ) :
    (SecondFactor.weylExtCur k hk hz).op (-1) x (weylExt k hk hz).vacuum ∈
      (weylExt k hk hz).grading 1 :=
  Set.mem_of_eq_of_mem (SecondFactor.weylExtCur_state k hk hz x)
    (inl_mem_grading (weylGraded (slD n) hk hz) (cur_mem_grading n k hk x))

theorem weylAmb_weight (x : sl (Fin (n + 2)) ℂ) :
    ((modFactor C hi w).weylAmbDiag k hk hz).op (-1) x ((modFactor C hi w).weylAmb k hk hz).vacuum ∈
      ((modFactor C hi w).weylAmb k hk hz).grading 1 :=
  tensor_weight_one (weylExt k hk hz) (modFactor C hi w).alg _ _ _
    (SecondFactor.weylExtCur k hk hz) (modFactor C hi w).currents (weylExtCur_weight k hk hz)
    (modFactor C hi w).weight x

/-- The diagonal currents, as currents of the tensor product of the two extensions. -/
abbrev weylAmbDiag' : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) (k + 1)
    ((modFactor C hi w).weylAmb k hk hz).vacuum := (modFactor C hi w).weylAmbDiag k hk hz

variable {lam : Fin (n + 2) → ℤ} (hF : ((repAction σ).shift (mean lam)).Integral)

omit [FiniteDimensional ℂ F] in
include hF in
/-- The weights of `V^k(F) ⊗ M_w` lie in one class modulo the root lattice. -/
theorem flowWeylDiag_integral : ((matrixAction (flowWeylDiag C hi w k σ)).shift
    ((meanQ lam + meanQ w : ℚ) : ℂ)).Integral := by
  rw [Rat.cast_add, meanQ_cast, meanQ_cast]
  exact integral_tensor_shift₂ (weylSmooth (slD n).invariant (k := k) σ).currents (flowCur C hi w)
    (mean lam) (mean w) (weyl_integral σ hF) (integral_flowCur C hi w)

include hF in
/-- **`V^k(F) ⊗ M_w` is a graded module of the diagonal currents**, with finite-dimensional pieces
and integral weights. -/
theorem flowWeylDiag_grading :
    IntegralGrading (flowWeylDiag C hi w k σ) (weylFlowPiece C hi w k hk hz) :=
  grading_of_inclusion (weylAmbDiag' C hi w k hk hz)
    ((modFactor C hi w).weylAmbDiag_realized k hk hz) (weylAmb_supported C hi w k hk hz)
    (weylAmb_weight C hi w k hk hz) (flowWeylDiag C hi w k σ)
    (tenIn (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) V V) tenIn_injective
    (tenIn_flowWeylDiag C hi w k hk hz)
    (iSup_weightVec_of_shift (flowWeylDiag_integral C hi w k hF))
    (iSup_weylFlowPiece C hi w k hk hz)

/-- The energy of the diagonal currents on their highest weight vectors. -/
theorem weylDiagEnergy_highest (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0) {μ : Fin (n + 2) → ℤ}
    {u : WeylModule (slD n).invariant k σ ⊗[ℂ] V} (hu : u ∈ weylMultiplicity C hi w k σ μ) :
    weylDiagEnergy C hi w k hk hz u =
      ((2 * (k + 1 + ((n + 2 : ℕ) : ℂ)))⁻¹ * (casValue μ : ℂ)) • u :=
  energy_highest_of_inclusion (weylAmbDiag' C hi w k hk hz)
    ((modFactor C hi w).weylAmbTranslation k hk hz)
    ((modFactor C hi w).weylAmb_even k hk hz) ((modFactor C hi w).weylAmbDiag_realized k hk hz)
    (coset_level_ne k hk1) (flowWeylDiag C hi w k σ)
    (tenIn (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) V V) tenIn_injective
    (tenIn_flowWeylDiag C hi w k hk hz) (weylDiagEnergy C hi w k hk hz)
    (tenIn_weylDiagEnergy C hi w k hk hz) hu

/-! ## §3  The conformal vector of the coset -/

/-- **The conformal vector of `V^k ⊗ W` acts on `V^k(F) ⊗ M_w` by `L₀`.** -/
theorem weylCosetAct_totalOmega (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    weylCosetAct C hi w k hk hz (totalOmega k hk W) 1 u =
      sumOp (mode ((weylMod n k hk σ).YM (affineVOA (slD n) k hk).conformalVector) 1)
        (mode ((flowModule C hi w).YM W.conformalVector) 1) u := by
  refine tenIn_injective (𝒱 := Vacuum (slD n) k) (𝒱' := V) ?_
  have h1 := (congrArg (SecondFactor.weylIn (V × V) k σ)
    (weylVec_weylCosetAct C hi w k hk hz (totalOmega k hk W) 1 u)).trans
      ((modFactor C hi w).weylIn_weylAct k hk hz (inAlg k (totalOmega k hk W)) 1 (weylVec k σ u))
  have h2 := mode_sum_states (weylExt k hk hz) (modFactor C hi w).alg
    (DSMor.parityCompatible_toSuper _) (modFactor C hi w).compatible
    ((modFactor C hi w).weylAmbHyp k hk hz)
    ((affineVOA (slD n) k hk).conformalVector, (0 : WeylModule (slD n).invariant k σ))
    ((modFactor C hi w).even (W.conformalVector, (0 : V))) 1
    (SecondFactor.weylIn (V × V) k σ (weylVec k σ u))
  have h3 := tenIn_sumOp (weylGraded (slD n) hk hz) (flowGraded C hi w)
    (affineVOA (slD n) k hk).conformalVector W.conformalVector 1 u
  exact h1.trans (h2.trans h3.symm)

/-- **`L₀` on the pieces of `V^k(F) ⊗ M_w`** is a scalar. -/
theorem weylCosetAct_totalOmega_piece {d : ℕ} {u : WeylModule (slD n).invariant k σ ⊗[ℂ] V}
    (hu : u ∈ weylFlowPiece C hi w k hk hz d) :
    weylCosetAct C hi w k hk hz (totalOmega k hk W) 1 u =
      ((d : ℂ) + ((2 * (k + (slD n).h))⁻¹ * z +
        (tracelessNorm w / 2 - ((∑ i, w i * w i : ℤ) : ℂ)))) • u := by
  have h1 : ∀ y, mode ((flowModule C hi w).YM W.conformalVector) 1 y = flowDegree W B w y +
      (tracelessNorm w / 2 - ((∑ i, w i * w i : ℤ) : ℂ)) • y := fun y => by
    rw [flow_L0 C hi w y]
    module
  have h2 : ∀ x : WeylModule (slD n).invariant k σ,
      mode ((weylMod n k hk σ).YM (affineVOA (slD n) k hk).conformalVector) 1 x =
        (-weylRep (slD n).invariant σ (AffineLie.ell0 _ (slD n).invariant)) x +
          ((2 * (k + (slD n).h))⁻¹ * z) • x := fun x => by
    refine (weyl_energy (slD n) hk hz x).trans ?_
    rw [LinearMap.neg_apply]
    abel
  rw [weylCosetAct_totalOmega, sumOp_add_smul₂ h2 h1]
  refine (congrArg (· + _) (weylFlowDegree_piece C hi w k hk hz hu)).trans ?_
  module

/-- The action of the coset is linear in the state. -/
theorem weylCosetAct_sub (a b : Vacuum (slD n) k ⊗[ℂ] V) (m : ℤ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    weylCosetAct C hi w k hk hz (a - b) m u =
      weylCosetAct C hi w k hk hz a m u - weylCosetAct C hi w k hk hz b m u := by
  refine tenIn_injective (𝒱 := Vacuum (slD n) k) (𝒱' := V) ?_
  have h1 := fun a => (congrArg (SecondFactor.weylIn (V × V) k σ)
    (weylVec_weylCosetAct C hi w k hk hz a m u)).trans
      ((modFactor C hi w).weylIn_weylAct k hk hz (inAlg k a) m (weylVec k σ u))
  have h2 := mode_sub_apply ((modFactor C hi w).weylAmb k hk hz)
    (SecondFactor.algIn (V × V) k σ (inAlg k a)) (SecondFactor.algIn (V × V) k σ (inAlg k b)) m
    (SecondFactor.weylIn (V × V) k σ (weylVec k σ u))
  have h3 : SecondFactor.algIn (V × V) k σ (inAlg k (a - b)) =
      SecondFactor.algIn (V × V) k σ (inAlg k a) - SecondFactor.algIn (V × V) k σ (inAlg k b) :=
    ((SecondFactor.algIn (V × V) k σ).comp (inAlg k)).map_sub a b
  refine (h1 (a - b)).trans ((congrArg (fun c => mode (((modFactor C hi w).weylAmb k hk hz).Y c) m
    (SecondFactor.weylIn (V × V) k σ (weylVec k σ u))) h3).trans (h2.trans ?_))
  refine Eq.trans ?_ (LinearMap.map_sub (tenIn (Vacuum (slD n) k)
    (WeylModule (slD n).invariant k σ) V V) _ _).symm
  exact congrArg₂ (· - ·) (h1 a).symm (h1 b).symm

/-! ## §4  The grading of the multiplicity spaces -/

variable {μ : Fin (n + 2) → ℤ} (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0)

include hk hz hF in
/-- The degree operator and the modes of the diagonal currents. -/
theorem weylFlowDegree_op (m : ℤ) (x : sl (Fin (n + 2)) ℂ)
    (u : WeylModule (slD n).invariant k σ ⊗[ℂ] V) :
    weylFlowDegree W B w k σ ((flowWeylDiag C hi w k σ).op m x u) =
      (flowWeylDiag C hi w k σ).op m x (weylFlowDegree W B w k σ u) -
        (m : ℂ) • (flowWeylDiag C hi w k σ).op m x u :=
  (flowWeylDiag_grading C hi w k hk hz hF).degree_comm
    (fun _ _ hu => weylFlowDegree_piece C hi w k hk hz hu) m x u

include hF in
/-- **The multiplicity spaces are graded by the degree.** -/
theorem weylMultiplicity_le_iSup : weylMultiplicity C hi w k σ μ ≤
    ⨆ d, weylMultiplicity C hi w k σ μ ⊓ weylFlowPiece C hi w k hk hz d :=
  GradedCount.le_iSup_inf (iSup_weylFlowPiece C hi w k hk hz) (E := weylFlowDegree W B w k σ)
    (c := fun d : ℕ => (d : ℂ)) Nat.cast_injective
    (fun _ _ hu => weylFlowDegree_piece C hi w k hk hz hu)
    (fun _ hu => degree_mem_highest (weylFlowDegree_op C hi w k hk hz hF) hu)

/-- The conformal weight of the highest weight vectors of weight `μ` and degree zero in
`V^k(F) ⊗ M_w`, for the coset. -/
def cosetShift (k z : ℂ) (w μ : Fin (n + 2) → ℤ) : ℂ :=
  (2 * (k + (slD n).h))⁻¹ * z + (tracelessNorm w / 2 - ((∑ i, w i * w i : ℤ) : ℂ)) -
    (2 * (k + 1 + ((n + 2 : ℕ) : ℂ)))⁻¹ * (casValue μ : ℂ)

include hk1 in
/-- **The conformal vector of the coset on the multiplicity spaces** is the degree plus a
constant. -/
theorem weylCosetAct_cosetVector {d : ℕ} {u : WeylModule (slD n).invariant k σ ⊗[ℂ] V}
    (hu : u ∈ weylMultiplicity C hi w k σ μ) (hd : u ∈ weylFlowPiece C hi w k hk hz d) :
    weylCosetAct C hi w k hk hz (cosetVector C k hk) 1 u = ((d : ℂ) + cosetShift k z w μ) • u := by
  have h1 := weylDiagEnergy_highest C hi w k hk hz hk1 hu
  have h2 := weylCosetAct_totalOmega_piece C hi w k hk hz hd
  refine (weylCosetAct_sub C hi w k hk hz (totalOmega k hk W) (diagSugawara C k) 1 u).trans
    ((congrArg₂ (· - ·) h2 h1).trans ?_)
  rw [cosetShift]
  module

end

end VOA.DSSln
