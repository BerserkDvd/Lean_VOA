/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.WeylPairing
import VOA.Examples.LevelOneFlowPairing
import VOA.Examples.MatrixHighestForm
import VOA.Examples.TensorCurrentPairing
import VOA.Examples.TypeACosetWeylEnergy

/-!
# Contravariant pairings of the modules `V^k(F) ⊗ M`

Let `W` be a level-one algebra with a contravariant pairing `P` with itself (`FlowPairing`), for
example `L₁(𝔰𝔩_N)`, and let `M_w` be its spectral flow by a weight `w`.  Let `F`, `F'` be
representations of `𝔰𝔩_N` with a pairing `b` for which `x` is adjoint to `xᵀ`.  The tensor product
of the contravariant pairing of the Weyl modules `V^k(F)`, `V^k(F')` with `P` is a pairing of
`V^k(F) ⊗ M_w` with `V^k(F') ⊗ M_w` (`weylFlowPairing`).

* The diagonal currents are adjoint up to the Chevalley involution (`weylFlowPairing_op`), and
  vectors of different degrees are orthogonal (`weylFlowPairing_eq_zero`).
* The annihilator of a subspace that is stable under the coset of `V^k(𝔰𝔩_N) ⊗ W` is stable under
  the coset (`weylFlowPairing_annihilator`).
* At an irrational level, if `F` is irreducible and `b ≠ 0`, the pairing is nondegenerate on the
  highest weight vectors of a weight `μ` of the diagonal currents (`eq_zero_of_weylFlowPairing`).

The first two statements follow from those for the factors (`Examples.TensorCurrentPairing`), and
the third one from the complete reducibility at irrational level (`Examples.MatrixHighestForm`) and
the irreducibility of the Weyl modules.

## Main declarations

* `linear_of_modes`, `isTensorAct_weylCosetAct`.
* **`weylFlowPairing`**, `weylFlowPairing_op`, `weylFlowPairing_degree`, `weylFlowPairing_eq_zero`.
* `universal_isPrimary`, `flowPairing_isPrimary`, **`weylFlowPairing_annihilator`**.
* **`eq_zero_of_weylFlowPairing`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl TypeAWeyl.Action WeakModule
open scoped TensorProduct
open Module (End)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ) (k : ℂ) (hk : k + (slD n).h ≠ 0)

/-! ## §1  The action of the coset as an action of a tensor product -/

/-- Operators that are given by the modes of a linear family of states of a vertex algebra are
linear in the state. -/
theorem linear_of_modes {A X Y : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (U : SuperVertexAlgebra X) {j : Y →ₗ[ℂ] X}
    (hj : Function.Injective j) (s : A →ₗ[ℂ] X) {act : A → ℤ → End ℂ Y}
    (h : ∀ a m u, j (act a m u) = mode (U.Y (s a)) m (j u)) :
    (∀ a b m, act (a + b) m = act a m + act b m) ∧ ∀ (c : ℂ) a m, act (c • a) m = c • act a m := by
  refine ⟨fun a b m => LinearMap.ext fun u => hj ?_, fun c a m => LinearMap.ext fun u => hj ?_⟩
  · rw [h, map_add, map_add, mode_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h, h]
  · rw [h, map_smul, map_smul, mode_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h]

section Act

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ} (hz : ∀ e, repCasimir (slD n) σ e = z • e)

/-- The operators `a₍ₘ₎` on `V^k(F) ⊗ M_w` are the action of the tensor product `V^k ⊗ W` on the
tensor product of two modules. -/
theorem isTensorAct_weylCosetAct :
    IsTensorAct (weylMod n k hk σ) (flowModule C hi w) (weylCosetAct C hi w k hk hz) :=
  have h := linear_of_modes ((modFactor C hi w).weylAmb k hk hz)
    (j := tenIn (Vacuum (slD n) k) (WeylModule (slD n).invariant k σ) V V)
    (tenIn_injective (𝒱 := Vacuum (slD n) k) (𝒱' := V))
    ((SecondFactor.algIn (V × V) k σ).comp (inAlg k)) (act := weylCosetAct C hi w k hk hz)
    fun a m u => (congrArg (SecondFactor.weylIn (V × V) k σ)
      (weylVec_weylCosetAct C hi w k hk hz a m u)).trans
        ((modFactor C hi w).weylIn_weylAct k hk hz (inAlg k a) m (weylVec k σ u))
  { add := h.1
    smul := h.2
    tmul := weylCosetAct_tmul C hi w k hk hz }

end Act

/-! ## §2  The pairing -/

section Pairing

variable {F : Type*} {F' : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
  {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {σ' : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F'}
  (b : F →ₗ[ℂ] F' →ₗ[ℂ] ℂ) (hb : ∀ x e e', b (σ x e) e' = -b e (σ' (chevalley _ x) e'))
  (P : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)

/-- **The pairing of `V^k(F) ⊗ M_w` with `V^k(F') ⊗ M_w`**: the tensor product of the contravariant
pairing of the Weyl modules with a pairing of the second factor with itself. -/
def weylFlowPairing : WeylModule (slD n).invariant k σ ⊗[ℂ] V →ₗ[ℂ]
    WeylModule (slD n).invariant k σ' ⊗[ℂ] V →ₗ[ℂ] ℂ :=
  tenPairing (weylPairing (slD n).invariant (chevalley _) form_chevalley b hb) P

variable {θ : V →ₗ[ℂ] V} {P} (hP : FlowPairing C hi θ P)

include hP in
/-- **The diagonal currents are adjoint up to the Chevalley involution.** -/
theorem weylFlowPairing_op (m : ℤ) (x : sl (Fin (n + 2)) ℂ)
    (U : WeylModule (slD n).invariant k σ ⊗[ℂ] V) (X : WeylModule (slD n).invariant k σ' ⊗[ℂ] V) :
    weylFlowPairing k b hb P ((flowWeylDiag C hi w k σ).op m x U) X =
      -weylFlowPairing k b hb P U ((flowWeylDiag C hi w k σ').op (-m) (chevalley _ x) X) :=
  tenPairing_tensor_op (A := (weylSmooth (slD n).invariant (k := k) σ).currents)
    (B := flowCur C hi w) (A' := (weylSmooth (slD n).invariant (k := k) σ').currents)
    (B' := flowCur C hi w) (θ := chevalley (Fin (n + 2)))
    (weylPairing_op (slD n).invariant (chevalley _) form_chevalley b hb)
    (flow_pairing_op C hi w hP.op) m x U X

include C hi hP in
/-- **The degree operators are adjoint.** -/
theorem weylFlowPairing_degree (U : WeylModule (slD n).invariant k σ ⊗[ℂ] V)
    (X : WeylModule (slD n).invariant k σ' ⊗[ℂ] V) :
    weylFlowPairing k b hb P (weylFlowDegree W B w k σ U) X =
      weylFlowPairing k b hb P U (weylFlowDegree W B w k σ' X) :=
  tenPairing_sumOp (fun u v => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg, LinearMap.neg_apply,
        weylPairing_ell0])
    (flow_pairing_degree C w hP.op hP.energy) U X

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ F'] {z z' : ℂ}
  (hz : ∀ e, repCasimir (slD n) σ e = z • e) (hz' : ∀ e, repCasimir (slD n) σ' e = z' • e)

include hP in
/-- Vectors of different degrees are orthogonal. -/
theorem weylFlowPairing_eq_zero {d d' : ℕ} (hd : d ≠ d')
    {U : WeylModule (slD n).invariant k σ ⊗[ℂ] V} {X : WeylModule (slD n).invariant k σ' ⊗[ℂ] V}
    (hU : U ∈ weylFlowPiece C hi w k hk hz d) (hX : X ∈ weylFlowPiece C hi w k hk hz' d') :
    weylFlowPairing k b hb P U X = 0 := by
  have h := weylFlowPairing_degree C hi w k b hb hP U X
  rw [weylFlowDegree_piece C hi w k hk hz hU, weylFlowDegree_piece C hi w k hk hz' hX, map_smul,
    map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hd))

/-! ### Annihilators -/

theorem universal_isPrimary :
    (universal (slD n) k).IsPrimary (W₁ := affineVOA (slD n) k hk) where
  real m x := LinearMap.ext fun a => currentState_smul (slD n) hk x m a
  weight x := currentState_mem_grading (slD n) k x
  primary x := affine_qp (slD n) k hk _ (currentState_mem_grading (slD n) k x)

include C hP in
theorem flowPairing_isPrimary : B.IsPrimary (W₁ := W) :=
  have h1 : W.toPreVertexAlgebra.gradingC 1 = W.grading 1 := by
    rw [← Int.cast_one, PreVertexAlgebra.gradingC_intCast]
  have h : ∀ x, B.op (-1) x W.vacuum ∈ W.grading 1 := fun x => h1.le (C.one x)
  { real := fun m x => MatrixCurrent.current_mode C x m
    weight := h
    primary := fun x => hP.primary _ (h x) }

include hP in
/-- **The vectors that annihilate a subspace stable under the coset** form a subspace that is stable
under the coset. -/
theorem weylFlowPairing_annihilator {T : Submodule ℂ (WeylModule (slD n).invariant k σ' ⊗[ℂ] V)}
    (hT : ∀ c ∈ ((baseFactor C).diag k).invariants, ∀ (m : ℤ), ∀ X ∈ T,
      weylCosetAct C hi w k hk hz' c m X ∈ T) {c : Vacuum (slD n) k ⊗[ℂ] V}
    (hc : c ∈ ((baseFactor C).diag k).invariants) (m : ℤ)
    {U : WeylModule (slD n).invariant k σ ⊗[ℂ] V}
    (hU : ∀ X ∈ T, weylFlowPairing k b hb P U X = 0) :
    ∀ X ∈ T, weylFlowPairing k b hb P (weylCosetAct C hi w k hk hz c m U) X = 0 :=
  tenPairing_annihilator_invariants (A := universal (slD n) k) (B := B)
    (θ := chevalley (Fin (n + 2))) (universal_isPrimary k hk) (flowPairing_isPrimary C hi hP)
    (isTensorAct_weylCosetAct C hi w k hk hz) (isTensorAct_weylCosetAct C hi w k hk hz')
    (weylPairing_contravariant (slD n) hk (chevalley _) form_chevalley b hb hz') (hP.contra w)
    (fun _ _ ha => vacuumTwist_grading (slD n) (chevalley _) form_chevalley hk ha) hP.grading
    chevalley_chevalley (vacuumTwist_op (slD n) (chevalley _) form_chevalley k) hP.twist_op hT hc m
    hU

/-! ### Nondegeneracy on the highest weight vectors -/

include hP hk hz' in
/-- **The pairing is nondegenerate on the highest weight vectors** of a weight `μ`, at an irrational
level: a highest weight vector of weight `μ` of `V^k(F) ⊗ M_w` that pairs to zero with those of
`V^k(F') ⊗ M_w` is zero. -/
theorem eq_zero_of_weylFlowPairing (hirr : ∀ q : ℚ, k ≠ q) (hE : (repAction σ).Irreducible)
    (hne : b ≠ 0) {lam' : Fin (n + 2) → ℤ}
    (hF' : ((repAction σ').shift (mean lam')).Integral) {μ : Fin (n + 2) → ℤ}
    {U : WeylModule (slD n).invariant k σ ⊗[ℂ] V} (hU : U ∈ weylMultiplicity C hi w k σ μ)
    (h : ∀ X ∈ weylMultiplicity C hi w k σ' μ, weylFlowPairing k b hb P U X = 0) : U = 0 := by
  have h0 : weylFlowPairing k b hb P U = 0 :=
    (flowWeylDiag_grading C hi w k hk hz' hF').pairing_eq_zero
      (fun q hq => hirr (q - 1) (by
        push_cast
        linear_combination hq)) (weylFlowPairing_op C hi w k b hb hP) hU h
  exact tenPairing_injective (weylPairing_injective (slD n) hk (chevalley _) form_chevalley b hb
    (weyl_irreducible σ hk hirr hE) hne) hP.injective (h0.trans (map_zero _).symm)

end Pairing

end

end VOA.DSSln
