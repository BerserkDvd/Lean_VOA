/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.SmoothEnergy
import VOA.Examples.MatrixHighestVectors
import VOA.Representation.InvariantModes

/-!
# Weyl modules of the affine Lie algebra of type A

Let `E` be a finite-dimensional irreducible representation of `𝔰𝔩_n`.

* **The Weyl module `V^k(E)` is irreducible at every level `k` that is not a rational number**
  (`weyl_irreducible`).  By the criterion of `AffineGeneral.SmoothEnergy` it is enough that
  `2(k + n)d` is not a difference of two eigenvalues of the Casimir operator for `d > 0`; with a
  constant added to the diagonal matrix units the weights are integral, and these differences are
  integers.
* **Homomorphisms from `V^k(E)` are highest weight vectors** (`weylHomEquiv`): if `e ∈ E` is a
  highest weight vector of weight `μ`, the map `f ↦ f(e)` identifies the homomorphisms from `V^k(E)`
  to a module with locally finite zero modes with the highest weight vectors of weight `μ` of the
  affine Lie algebra in this module.

A weight is given by `n` integers up to a common constant; the traceless part `E_ii − 1/n` of a
diagonal matrix unit acts by `μ_i − mean μ`.

## Main declarations

* `MatrixCurrent.repAction`, `irreducible_repAction` — a representation of `𝔰𝔩_n` in terms of matrix
  units.
* `MatrixCurrent.weyl_integral`, `weyl_casimir_shift`, **`MatrixCurrent.weyl_irreducible`**.
* `MatrixCurrent.mem_range_bottom_of_primary` — the vectors killed by the positive modes are the
  bottom.
* `MatrixCurrent.IsHighestVector`, `exists_bottomMap`, `weyl_hom_ext`, **`weylHomEquiv`**.
* `MatrixCurrent.exists_irreducible_of_highest` — a highest weight vector generates an irreducible
  representation.
* `MatrixCurrent.IntegralGrading.smooth`, `MatrixCurrent.IntegralGrading.locallyFinite`.
-/

namespace VOA.AffineGeneral

open Module (End)
open VOA.AffineLie VacuumCurrents

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## §1  Representations as actions of the matrix units -/

/-- The currents of a smooth module, in the form used for the currents of a vertex algebra. -/
def SmoothModule.currents {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
    {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X] (A : SmoothModule κ k X) :
    VacuumCurrents κ k (0 : X) where
  op := A.op
  vacuum _ _ _ := map_zero _
  comm m n x y u := A.comm m n x y u

namespace MatrixCurrent

open LieAlgebra.SpecialLinear TypeAWeyl

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

section

variable [NeZero n] (ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ E)

/-- The matrix units acting on a representation of `𝔰𝔩_n`. -/
def repAction : Action n E where
  E i j := ρ (matrixRoot i j)
  comm i j p l v := by
    have h : ρ ⁅matrixRoot i j, matrixRoot p l⁆ v = ρ (matrixRoot i j) (ρ (matrixRoot p l) v) -
        ρ (matrixRoot p l) (ρ (matrixRoot i j) v) := by
      rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply]
    rw [← sub_eq_iff_eq_add', ← h, matrixRoot_lie, map_sub]
    split_ifs <;> simp

theorem repAction_E (i j : Fin n) : (repAction ρ).E i j = ρ (matrixRoot i j) := rfl

/-- The stable subspaces of the matrix units are the subrepresentations. -/
theorem stable_repAction {G : Submodule ℂ E} :
    (repAction ρ).Stable G ↔ ∀ x, ∀ e ∈ G, ρ x e ∈ G := by
  refine ⟨fun h x e he => ?_, fun h i j e he => h _ e he⟩
  rw [← proj_sl x, ← expand x.val, map_sum, map_sum, LinearMap.sum_apply]
  refine G.sum_mem fun p _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact G.smul_mem _ (h p.1 p.2 e he)

/-- **An irreducible representation** of `𝔰𝔩_n`. -/
theorem irreducible_repAction : (repAction ρ).Irreducible ↔
    Nontrivial E ∧ ∀ G : Submodule ℂ E, (∀ x, ∀ e ∈ G, ρ x e ∈ G) → G = ⊥ ∨ G = ⊤ := by
  simp only [Action.Irreducible, stable_repAction]

end

/-! ## §2  The Casimir operator, and irreducibility at irrational level -/

section

variable [Nontrivial (Fin n)] [NeZero n] (ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ E)

/-- The Casimir operator of the matrix units. -/
theorem casimir_eq_cas (e : E) : repCasimir (data (Fin n)) ρ e = (repAction ρ).cas e := by
  rw [repCasimir_apply, change_basis (data (Fin n)) (fun a b => ρ b (ρ a e)), Fintype.sum_prod_type,
    Finset.sum_comm]
  · exact ((repAction ρ).cas_apply e).symm
  · intro; constructor <;> intros <;> simp
  · intro; constructor <;> intros <;> simp

theorem currents_casimir {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X]
    (A : SmoothModule (form (Fin n)) k X) (u : X) :
    ∑ i, A.op 0 ((data (Fin n)).dual i) (A.op 0 ((data (Fin n)).basis i) u) =
      (matrixAction A.currents).cas u := by
  rw [change_basis (data (Fin n)) (fun a b => A.op 0 b (A.op 0 a u)), Fintype.sum_prod_type,
    Finset.sum_comm]
  · exact ((matrixAction A.currents).cas_apply u).symm
  · intro; constructor <;> intros <;> simp
  · intro; constructor <;> intros <;> simp

/-- **The weights of the Weyl module of an integral representation are integral**, with the same
constant added to the diagonal matrix units. -/
theorem weyl_integral {k c : ℂ} (h : ((repAction ρ).shift c).Integral) :
    ((matrixAction (weylSmooth (data (Fin n)).invariant (k := k) ρ).currents).shift
      c).Integral := by
  let P := ⨆ w, ((matrixAction (weylSmooth (data (Fin n)).invariant (k := k)
    ρ).currents).shift c).space
    ⊤ w
  have hj := weylBottom_isBottomMap (data (Fin n)).invariant (k := k) ρ
  refine weyl_current_induction (data (Fin n)).invariant ρ (fun e => ?_) fun m a x hx => ?_
  · have he : e ∈ ⨆ w, ((repAction ρ).shift c).space ⊤ w := by
      rw [h]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (fun w => ((repAction ρ).shift c).space ⊤ w)
      (motive := fun e => weylBottom (data (Fin n)).invariant ρ e ∈ P) he (fun w y hy => ?_)
      (by rw [map_zero]; exact P.zero_mem)
      fun _ _ h g => by rw [map_add]; exact P.add_mem h g
    refine Submodule.mem_iSup_of_mem w ⟨Submodule.mem_top, fun i => ?_⟩
    have h1 := hy.2 i
    rw [Action.shift_E, ite_eq_left rfl] at h1 ⊢
    rw [← map_smul _ (w i : ℂ) y, ← h1, map_add, map_smul]
    exact congrArg (· + _) (hj.zero_mode _ y)
  · refine Submodule.iSup_induction (fun w => ((matrixAction (weylSmooth (data (Fin n)).invariant
        (k := k) ρ).currents).shift c).space ⊤ w)
      (motive := fun x => (weylSmooth (data (Fin n)).invariant (k := k) ρ).op m a x ∈ P) hx
      (fun w y hy => ?_) (by rw [map_zero]; exact P.zero_mem)
      fun _ _ h g => by rw [map_add]; exact P.add_mem h g
    have step (i j : Fin n) :
        (weylSmooth (data (Fin n)).invariant (k := k) ρ).op m (matrixRoot i j) y ∈ P := by
      refine Submodule.mem_iSup_of_mem (w + root i j) ⟨Submodule.mem_top, fun b => ?_⟩
      have h1 := hy.2 b
      rw [Action.shift_E, ite_eq_left rfl] at h1 ⊢
      change (weylSmooth (data (Fin n)).invariant (k := k) ρ).op 0 (axis b) y + c • y = _ at h1
      change (weylSmooth (data (Fin n)).invariant (k := k) ρ).op 0 (axis b)
        ((weylSmooth (data (Fin n)).invariant (k := k) ρ).op m (matrixRoot i j) y) + c • _ = _
      rw [SmoothModule.comm, axis_root, eq_sub_of_add_eq h1, map_sub, map_smul, map_smul, map_smul,
        LinearMap.smul_apply, zero_add, Int.cast_zero, zero_mul, zero_mul, ite_self, zero_smul,
        Pi.add_apply, Int.cast_add]
      module
    rw [← proj_sl a, ← expand a.val, map_sum, map_sum, LinearMap.sum_apply]
    refine P.sum_mem fun p _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact P.smul_mem _ (step p.1 p.2)

/-- The Casimir operator of an irreducible representation is a scalar. -/
theorem exists_repCasimir [FiniteDimensional ℂ E] (hE : (repAction ρ).Irreducible) :
    ∃ z : ℂ, ∀ e, repCasimir (data (Fin n)) ρ e = z • e :=
  hE.exists_cas.imp fun _ hz e => (casimir_eq_cas ρ e).trans (hz e)

variable {ρ} in
/-- **The Casimir operator on the pieces of positive degree**: at a level that is not rational, it
does not have the eigenvalue `z + 2(k + h)d` on the piece of degree `d > 0` of `V^k(E)`, for `z` its
value on the irreducible representation `E`. -/
theorem weyl_casimir_shift [FiniteDimensional ℂ E] {k : ℂ} (hirr : ∀ q : ℚ, k ≠ q)
    (hE : (repAction ρ).Irreducible) {z : ℂ} (hz : ∀ e, repCasimir (data (Fin n)) ρ e = z • e)
    {d : ℕ} (hd : 0 < d) {u : WeylModule (data (Fin n)).invariant k ρ}
    (hu : u ∈ weylPiece (data (Fin n)).invariant ρ d)
    (hcas : ∑ i, (weylSmooth (data (Fin n)).invariant ρ).op 0 ((data (Fin n)).dual i)
      ((weylSmooth (data (Fin n)).invariant ρ).op 0 ((data (Fin n)).basis i) u) =
        (z + 2 * (k + (data (Fin n)).h) * d) • u) : u = 0 := by
  have := hE.1
  have hint := weyl_integral ρ (k := k) hE.exists_integral.choose_spec
  set c := hE.exists_integral.choose
  -- the eigenvalues of the Casimir operator on the homogeneous vectors
  have hnat : ∀ (d : ℕ) (u : WeylModule (data (Fin n)).invariant k ρ) (y : ℂ),
      u ∈ weylPiece (data (Fin n)).invariant ρ d → u ≠ 0 →
      (matrixAction (weylSmooth (data (Fin n)).invariant ρ).currents).cas u = y • u →
      ∃ p : ℕ, y + n * c ^ 2 = p := fun d u y hu hne hy => by
    refine hint.spectrum (G := weylPiece (data (Fin n)).invariant ρ d)
      (fun i j x hx => ?_) hu hne ?_
    · rw [Action.shift_E]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hx)
      have h := weylSmooth_op_mem (data (Fin n)).invariant ρ hx 0 (matrixRoot i j)
      rwa [sub_zero] at h
    · rw [shift_cas_matrixAction, hy, add_smul]
  have hbot : ∃ p : ℕ, z + n * c ^ 2 = p := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    refine hnat 0 (weylBottom (data (Fin n)).invariant ρ e) z ?_ (fun h0 => ?_) ?_
    · exact weylBottom_mem_piece (data (Fin n)).invariant ρ e
    · exact he (weylBottom_injective (data (Fin n)).invariant ρ (h0.trans (map_zero _).symm))
    · have hj := weylBottom_isBottomMap (data (Fin n)).invariant (k := k) ρ
      rw [← currents_casimir, ← map_smul, ← hz, repCasimir_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hj.zero_mode, hj.zero_mode]
  obtain ⟨p₀, hp₀⟩ := hbot
  by_contra hne
  obtain ⟨p, hp⟩ := hnat d u _ hu hne ((currents_casimir _ u).symm.trans hcas)
  have hh : (data (Fin n)).h = (n : ℂ) := by
    change ((Fintype.card (Fin n) : ℕ) : ℂ) = n
    rw [Fintype.card_fin]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine hirr (((p : ℚ) - p₀) / (2 * d) - n) ?_
  rw [hh] at hp
  push_cast
  field_simp
  linear_combination hp - hp₀

/-- **The Weyl modules are irreducible at irrational level**: for a finite-dimensional irreducible
representation `E` of `𝔰𝔩_n` and a level `k` that is not a rational number the Weyl module `V^k(E)`
is an irreducible module of the affine vertex algebra `V^k(𝔰𝔩_n)`. -/
theorem weyl_irreducible [FiniteDimensional ℂ E] {k : ℂ} (hk : k + (data (Fin n)).h ≠ 0)
    (hirr : ∀ q : ℚ, k ≠ q) (hE : (repAction ρ).Irreducible) :
    ((weylSmooth (data (Fin n)).invariant (k := k) ρ).toWeakModule (data (Fin n))
      hk).IsIrreducible := by
  have := hE.1
  obtain ⟨z, hz⟩ := exists_repCasimir ρ hE
  exact weyl_irreducible_of_casimir (data (Fin n)) hk hz ((irreducible_repAction ρ).mp hE).2
    fun d hd u hu hcas => weyl_casimir_shift hirr hE hz hd hu hcas

variable {ρ} in
/-- **The vectors killed by the positive modes of a Weyl module are the bottom**, at irrational
level. -/
theorem mem_range_bottom_of_primary [FiniteDimensional ℂ E] {k : ℂ}
    (hk : k + (data (Fin n)).h ≠ 0) (hirr : ∀ q : ℚ, k ≠ q) (hE : (repAction ρ).Irreducible)
    {u : WeylModule (data (Fin n)).invariant k ρ}
    (hu : ∀ m : ℤ, 0 < m → ∀ x, (weylSmooth (data (Fin n)).invariant ρ).op m x u = 0) :
    u ∈ LinearMap.range (weylBottom (data (Fin n)).invariant (k := k) ρ) := by
  obtain ⟨z, hz⟩ := exists_repCasimir ρ hE
  let S : Submodule ℂ (WeylModule (data (Fin n)).invariant k ρ) :=
    { carrier := {u | ∀ m : ℤ, 0 < m → ∀ x,
        (weylSmooth (data (Fin n)).invariant ρ).op m x u = 0}
      zero_mem' := fun m _ x => map_zero _
      add_mem' := fun ha hb m hm x => by rw [map_add, ha m hm x, hb m hm x, add_zero]
      smul_mem' := fun c a ha m hm x => by rw [map_smul, ha m hm x, smul_zero] }
  have hS : ∀ v ∈ S, weylRep (data (Fin n)).invariant ρ
      (AffineLie.ell0 (form (Fin n)) (data (Fin n)).invariant) v ∈ S := fun v hv m hm x => by
    have h1 : weylRep (data (Fin n)).invariant ρ
        (AffineLie.ofLoop (form (Fin n)) (data (Fin n)).invariant x m) v = 0 := hv m hm x
    rw [weylSmooth_op, rep_comm, h1, map_zero, zero_add, ← lie_skew, AffineLie.ell0_lie_ofLoop,
      map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, h1, smul_zero, neg_zero]
  have h1 : u ∈ ⨆ d : ℕ, weylPiece (data (Fin n)).invariant (k := k) ρ d := by
    rw [iSup_weylPiece]
    exact Submodule.mem_top
  obtain ⟨f, hf, hfu⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h1
  have hfu' : ∑ d ∈ f.support, f d = u := hfu
  have hfS := weyl_component (data (Fin n)) hS f.support f hf (by rw [hfu']; exact hu)
  have h2 : ∀ d ∈ f.support, d ≠ 0 → f d = 0 := fun d hd hd0 => by
    refine weyl_casimir_shift hirr hE hz (Nat.pos_of_ne_zero hd0) (hf d) ?_
    have h3 := weyl_energy_piece (data (Fin n)) hk hz (hf d)
    rw [SmoothModule.energy_primary (data (Fin n)) hk _ (hfS d hd)] at h3
    have h4 : (2 * (k + (data (Fin n)).h)) ≠ 0 := mul_ne_zero two_ne_zero hk
    have h5 := congrArg ((2 * (k + (data (Fin n)).h)) • ·) h3
    simp only [smul_smul, mul_inv_cancel₀ h4, one_smul] at h5
    rw [h5]
    congr 1
    rw [mul_add, mul_inv_cancel_left₀ h4, Int.cast_natCast]
  rw [← weylPiece_zero, ← hfu]
  refine Submodule.sum_mem _ fun d hd => ?_
  by_cases hd0 : d = 0
  · subst hd0
    exact hf 0
  · change f d ∈ _
    rw [h2 d hd hd0]
    exact Submodule.zero_mem _

end

/-! ## §3  Homomorphisms and highest weight vectors -/

section

variable [NeZero n] {ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ E}

variable (ρ) in
/-- **A highest weight vector of weight `μ`** of a representation of `𝔰𝔩_n`; the weight is given by
`n` integers, up to a common constant. -/
structure IsHighestVector (μ : Fin n → ℤ) (e : E) : Prop where
  ne_zero : e ≠ 0
  upper : ∀ i j, i < j → ρ (matrixRoot i j) e = 0
  weight : ∀ t, ρ (axis t) e = ((μ t : ℂ) - mean μ) • e

variable {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X] {v₀ : X}
  {A : VacuumCurrents (form (Fin n)) k v₀}

theorem IsHighestVector.isHighest {μ : Fin n → ℤ} {e : E} (he : IsHighestVector ρ μ e) :
    ((repAction ρ).shift (mean μ)).IsHighest μ e where
  diag i := by
    rw [Action.shift_E, ite_eq_left rfl]
    refine (congrArg (· + mean μ • e) (he.weight i)).trans ?_
    module
  upper i j hij := by
    rw [Action.shift_E, ite_eq_right hij.ne, zero_smul, add_zero]
    exact he.upper i j hij

theorem isHighest_of_mem_highest {μ : Fin n → ℤ} {u : X} (hu : u ∈ highest A μ) :
    ((matrixAction A).shift (mean μ)).IsHighest μ u where
  diag i := by
    rw [Action.shift_E, ite_eq_left rfl]
    refine (congrArg (· + mean μ • u) (hu.2.2 i)).trans ?_
    module
  upper i j hij := by
    rw [Action.shift_E, ite_eq_right hij.ne, zero_smul, add_zero]
    exact hu.2.1 i j hij 0 le_rfl

omit [NeZero n] in
/-- The stable subspaces do not depend on the constant added to the diagonal matrix units. -/
theorem stable_shift {M : Type*} [AddCommGroup M] [Module ℂ M] {B : Action n M} (c : ℂ)
    {G : Submodule ℂ M} : (B.shift c).Stable G ↔ B.Stable G := by
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun v => ?_
  refine imp_congr_right fun hv => ?_
  rw [Action.shift_E]
  exact Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ hv)

omit [NeZero n] in
/-- Irreducibility does not depend on the constant added to the diagonal matrix units. -/
theorem irreducible_shift {M : Type*} [AddCommGroup M] [Module ℂ M] {B : Action n M}
    (hB : B.Irreducible) (z : ℂ) : (B.shift z).Irreducible :=
  ⟨hB.1, fun G hG => hB.2 G ((stable_shift z).mp hG)⟩

/-- **An irreducible finite-dimensional representation has a highest weight vector.** -/
theorem exists_isHighestVector [FiniteDimensional ℂ E] (hE : (repAction ρ).Irreducible) :
    ∃ μ e, IsHighestVector ρ μ e := by
  obtain ⟨c, hc⟩ := hE.exists_integral
  have := hE.1
  obtain ⟨μ, e, -, he, h⟩ := Action.exists_isHighest (G := ⊤) hc
    (fun _ _ _ _ => Submodule.mem_top) top_ne_bot
  have h1 : ∀ t, ρ (axis t) e = ((μ t : ℂ) - c) • e := fun t => by
    have h2 := h.diag t
    rw [Action.shift_E, ite_eq_left rfl] at h2
    have h3 : ρ (axis t) e + c • e = (μ t : ℂ) • e := h2
    rw [sub_smul, ← h3, add_sub_cancel_right]
  -- the trace is zero, so the constant is the mean of the weight
  have hc' : c = mean μ := by
    have h2 : ∑ t, ρ (axis t) e = 0 := by
      have h3 : ρ (∑ i, axis i) e = 0 := by rw [axis_sum, map_zero, LinearMap.zero_apply]
      rwa [map_sum, LinearMap.sum_apply] at h3
    simp only [h1, ← Finset.sum_smul] at h2
    have h3 := (smul_eq_zero.mp h2).resolve_right he
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_eq_zero] at h3
    rw [mean, h3, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  refine ⟨μ, e, he, fun i j hij => ?_, fun t => by rw [h1, hc']⟩
  have h2 := h.upper i j hij
  rwa [Action.shift_E, ite_eq_right hij.ne, zero_smul, add_zero] at h2

omit [NeZero n] in
/-- The vectors killed by the positive modes are stable under the zero modes. -/
theorem primary_stable {u : X} (hu : ∀ m : ℤ, 0 < m → ∀ x, A.op m x u = 0) (y : sl (Fin n) ℂ) :
    ∀ m : ℤ, 0 < m → ∀ x, A.op m x (A.op 0 y u) = 0 := fun m hm x => by
  rw [A.comm, hu m hm, map_zero, zero_add, hu _ (by omega), zero_add,
    ite_eq_right (by omega), zero_smul]

/-- **A highest weight vector is the image of the highest weight vector** of a unique map from an
irreducible representation to the vectors killed by the positive modes, if the zero modes are
locally finite. -/
theorem exists_bottomMap [FiniteDimensional ℂ E] (hE : (repAction ρ).Irreducible)
    (hs : ∀ (x : sl (Fin n) ℂ) (u : X), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → A.op n x u = 0)
    (hf : (matrixAction A).LocallyFinite) {μ : Fin n → ℤ} {e : E}
      (he : IsHighestVector ρ μ e) {u : X}
    (hu : u ∈ highest A μ) : ∃ j : E →ₗ[ℂ] X, IsBottomMap ρ (A.smooth hs) j ∧ j e = u := by
  obtain ⟨G, _, hG, huG⟩ := hf u
  obtain ⟨F, φ, hF, _, heF, hφ, h⟩ := he.isHighest.exists_intertwiner (G := ⊤)
    (fun _ _ _ _ => Submodule.mem_top) ((stable_shift (mean μ)).mpr hG)
      (isHighest_of_mem_highest hu)
    Submodule.mem_top huG he.ne_zero
  have hF' : F = ⊤ := (hE.2 F ((stable_shift _).mp hF)).resolve_left fun h0 => he.ne_zero (by
    rwa [h0, Submodule.mem_bot] at heF)
  have h1 : ∀ (i j : Fin n) (f : E), φ (ρ (matrixRoot i j) f) = A.op 0 (matrixRoot i j) (φ f) :=
    fun i j f => by
      have h2 := h i j f (hF' ▸ Submodule.mem_top)
      rw [Action.shift_E, Action.shift_E, map_add, map_smul] at h2
      exact add_right_cancel h2
  have h3 : ∀ (x : sl (Fin n) ℂ) (f : E), φ (ρ x f) = A.op 0 x (φ f) := fun x f => by
    have hx : x = ∑ p : Fin n × Fin n, Matrix.trace (unit p.swap * x.val) • matrixRoot p.1 p.2 := by
      conv_lhs => rw [← proj_sl x, ← expand x.val, map_sum]
      exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
    rw [hx]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h1]
  refine ⟨φ, ⟨fun x f => (h3 x f).symm, fun m x f hm => ?_⟩, hφ⟩
  let P : Submodule ℂ E :=
    { carrier := {f | ∀ m : ℤ, 0 < m → ∀ x, A.op m x (φ f) = 0}
      zero_mem' := fun m _ x => by rw [map_zero, map_zero]
      add_mem' := fun hf hg m hm x => by rw [map_add, map_add, hf m hm x, hg m hm x, add_zero]
      smul_mem' := fun c f hf m hm x => by rw [map_smul, map_smul, hf m hm x, smul_zero] }
  have hP : P = ⊤ := by
    refine (((irreducible_repAction ρ).mp hE).2 P fun x f hf m hm y => ?_).resolve_left fun h0 =>
      he.ne_zero ?_
    · rw [h3]
      exact primary_stable hf x m hm y
    · have : e ∈ P := fun m hm x => by
        rw [hφ]
        exact hu.1 m hm x
      rwa [h0, Submodule.mem_bot] at this
  have hfP : f ∈ P := by
    rw [hP]
    exact Submodule.mem_top
  exact hfP m hm x

/-- A map from an irreducible representation that intertwines the zero modes is determined by its
value on a nonzero vector. -/
theorem bottomMap_ext {B : SmoothModule (form (Fin n)) k X} (hE : (repAction ρ).Irreducible)
    {j j' : E →ₗ[ℂ] X} (hj : ∀ x f, B.op 0 x (j f) = j (ρ x f))
    (hj' : ∀ x f, B.op 0 x (j' f) = j' (ρ x f)) {e : E} (he : e ≠ 0) (h : j e = j' e) : j = j' := by
  refine LinearMap.eqLocus_eq_top.mp ((((irreducible_repAction ρ).mp hE).2 _
    fun x f hf => ?_).resolve_left fun h0 => he ?_)
  · have hf' : j f = j' f := hf
    change j (ρ x f) = j' (ρ x f)
    rw [← hj, ← hj', hf']
  · have : e ∈ LinearMap.eqLocus j j' := h
    rwa [h0, Submodule.mem_bot] at this

/-- **A homomorphism from the Weyl module of an irreducible representation is determined by its
value on a nonzero vector of the bottom.** -/
theorem weyl_hom_ext (hκ : (form (Fin n)).IsInvariant) {B : SmoothModule (form (Fin n)) k X}
    (hE : (repAction ρ).Irreducible) {f g : WeylModule hκ k ρ →ₗ[ℂ] X}
    (hf : f ∈ (weylSmooth hκ ρ).homs B) (hg : g ∈ (weylSmooth hκ ρ).homs B) {e : E} (he : e ≠ 0)
    (h : f (weylBottom hκ ρ e) = g (weylBottom hκ ρ e)) : f = g := by
  have hj := weylBottom_isBottomMap hκ (k := k) ρ
  have h2 : ∀ f ∈ (weylSmooth hκ (k := k) ρ).homs B, ∀ x d,
      B.op 0 x ((f ∘ₗ weylBottom hκ ρ) d) = (f ∘ₗ weylBottom hκ ρ) (ρ x d) := fun f hf x d => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hf, hj.zero_mode]
  have h3 := bottomMap_ext hE (h2 f hf) (h2 g hg) he h
  exact weyl_ext hκ hf hg fun d => LinearMap.congr_fun h3 d

/-- The image of a highest weight vector under a homomorphism from the Weyl module. -/
theorem hom_mem_highest (hκ : (form (Fin n)).IsInvariant)
    {hs : ∀ (x : sl (Fin n) ℂ) (u : X), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → A.op n x u = 0}
    {μ : Fin n → ℤ} {e : E} (he : IsHighestVector ρ μ e)
    {f : WeylModule hκ k ρ →ₗ[ℂ] X} (hf : f ∈ (weylSmooth hκ ρ).homs (A.smooth hs)) :
    f (weylBottom hκ ρ e) ∈ highest A μ := by
  have hj := weylBottom_isBottomMap hκ (k := k) ρ
  have h0 : ∀ (m : ℤ) (x : sl (Fin n) ℂ), A.op m x (f (weylBottom hκ ρ e)) =
      f ((weylSmooth hκ ρ).op m x (weylBottom hκ ρ e)) := fun m x => (hf m x _).symm
  have hpos : ∀ m : ℤ, 0 < m → ∀ x, A.op m x (f (weylBottom hκ ρ e)) = 0 := fun m hm x => by
    rw [h0, hj.positive m x e hm, map_zero]
  refine ⟨hpos, fun r s hrs m hm => ?_, fun t => ?_⟩
  · rcases hm.eq_or_lt with rfl | hm
    · rw [h0, hj.zero_mode, he.upper r s hrs, map_zero, map_zero]
    · exact hpos m hm _
  · rw [h0, hj.zero_mode, he.weight, map_smul, map_smul]

/-- **Homomorphisms from a Weyl module are highest weight vectors.**  Let `E` be a
finite-dimensional irreducible representation of `𝔰𝔩_n` with a highest weight vector `e` of weight
`μ`, and let currents of level `k` act on a space, such that on every vector the modes of large
index vanish, and such that the zero modes are locally finite.  The map `f ↦ f(e)` identifies the
homomorphisms from the Weyl module `V^k(E)` with the highest weight vectors of weight `μ` of the
affine Lie algebra. -/
def weylHomEquiv [FiniteDimensional ℂ E] (hκ : (form (Fin n)).IsInvariant)
    (hE : (repAction ρ).Irreducible)
    (hs : ∀ (x : sl (Fin n) ℂ) (u : X), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → A.op n x u = 0)
    (hf : (matrixAction A).LocallyFinite) {μ : Fin n → ℤ} {e : E} (he : IsHighestVector ρ μ e) :
    (weylSmooth hκ (k := k) ρ).homs (A.smooth hs) ≃ₗ[ℂ] highest A μ :=
  LinearEquiv.ofBijective
    { toFun := fun f => ⟨f.1 (weylBottom hκ ρ e), hom_mem_highest hκ he f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun f g h => Subtype.ext (weyl_hom_ext hκ hE f.2 g.2 he.ne_zero (congrArg Subtype.val h)),
    fun u => by
      obtain ⟨j, hj, hju⟩ := exists_bottomMap hE hs hf he u.2
      exact ⟨⟨weylLift hκ hj, weylLift_op hκ hj⟩,
        Subtype.ext ((weylLift_bottom hκ hj e).trans hju)⟩⟩

theorem weylHomEquiv_apply [FiniteDimensional ℂ E] (hκ : (form (Fin n)).IsInvariant)
    (hE : (repAction ρ).Irreducible)
    (hs : ∀ (x : sl (Fin n) ℂ) (u : X), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → A.op n x u = 0)
    (hf : (matrixAction A).LocallyFinite) {μ : Fin n → ℤ} {e : E} (he : IsHighestVector ρ μ e)
    (f : (weylSmooth hκ (k := k) ρ).homs (A.smooth hs)) :
    (weylHomEquiv hκ hE hs hf he f : X) = f.1 (weylBottom hκ ρ e) := rfl

/-! ## §4  The existence of the irreducible representations -/

/-- The trivial representation is irreducible. -/
theorem trivial_irreducible : (repAction (0 : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ)).Irreducible :=
  ⟨inferInstance, fun G _ => Ideal.eq_bot_or_top G⟩

/-- The trivial representation has the highest weight zero. -/
theorem trivial_isHighestVector : IsHighestVector (0 : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ ℂ) 0 1 where
  ne_zero := one_ne_zero
  upper _ _ _ := rfl
  weight t := by
    rw [mean, Finset.sum_congr rfl fun _ _ => by rw [Pi.zero_apply, Int.cast_zero],
      Finset.sum_const_zero, mul_zero, Pi.zero_apply, Int.cast_zero, sub_zero, zero_smul]
    rfl

/-- **A highest weight vector generates an irreducible representation**: let currents of `𝔰𝔩_n` act
on a space, such that the zero modes are locally finite, and let `u ≠ 0` be a vector of weight `μ`
killed by the zero modes of the strictly upper triangular matrices.  There is a finite-dimensional
irreducible representation with a highest weight vector of weight `μ`. -/
theorem exists_irreducible_of_highest (hf : (matrixAction A).LocallyFinite) {μ : Fin n → ℤ} {u : X}
    (hu : u ≠ 0) (hup : ∀ i j, i < j → A.op 0 (matrixRoot i j) u = 0)
    (hw : ∀ t, A.op 0 (axis t) u = ((μ t : ℂ) - mean μ) • u) :
    ∃ (F : Submodule ℂ X) (ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ F) (e : F), FiniteDimensional ℂ F ∧
      (repAction ρ).Irreducible ∧ IsHighestVector ρ μ e ∧ (e : X) = u ∧
      ∀ x (d : F), ((ρ x d : F) : X) = A.op 0 x d := by
  obtain ⟨G, _, hG, huG⟩ := hf u
  let B := ((matrixAction A).shift (mean μ)).reverse
  have hlow : B.IsLowest (μ ∘ Fin.rev) u := by
    refine Action.IsHighest.reverse ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [Action.shift_E, ite_eq_left rfl]
      refine (congrArg (· + mean μ • u) (hw i)).trans ?_
      module
    · rw [Action.shift_E, ite_eq_right hij.ne, zero_smul, add_zero]
      exact hup i j hij
  have hBst : ∀ {H : Submodule ℂ X}, B.Stable H ↔ (matrixAction A).Stable H := fun {H} => by
    refine ⟨fun h => (stable_shift (mean μ)).mp fun i j v hv => ?_,
      fun h => ((stable_shift (mean μ)).mpr h).reverse⟩
    have := h i.rev j.rev v hv
    rwa [Action.reverse_E, Fin.rev_rev, Fin.rev_rev] at this
  set F := ⨆ w, B.raised (μ ∘ Fin.rev) u w with hF
  have hFst : B.Stable F := Action.stable_iSup_raised hlow
  have hFG : F ≤ G := Action.iSup_raised_le (hBst.mpr hG) huG
  have huF : u ∈ F := Submodule.mem_iSup_of_mem _ (Submodule.subset_span Action.Raised.base)
  have hst : ∀ x, ∀ v ∈ F, A.op 0 x v ∈ F := fun x v hv => by
    rw [← proj_sl x, ← expand x.val, map_sum, map_sum, LinearMap.sum_apply]
    refine F.sum_mem fun p _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact F.smul_mem _ (hBst.mp hFst p.1 p.2 v hv)
  let ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ F :=
    { toFun := fun x => (A.op 0 x).restrict (hst x)
      map_add' := fun x y => LinearMap.ext fun d => Subtype.ext (by
        change A.op 0 (x + y) d.1 = A.op 0 x d.1 + A.op 0 y d.1
        rw [map_add, LinearMap.add_apply])
      map_smul' := fun c x => LinearMap.ext fun d => Subtype.ext (by
        change A.op 0 (c • x) d.1 = c • A.op 0 x d.1
        rw [map_smul, LinearMap.smul_apply])
      map_lie' := fun {x y} => LinearMap.ext fun d => Subtype.ext (by
        rw [Ring.lie_def]
        change A.op 0 ⁅x, y⁆ d.1 = A.op 0 x (A.op 0 y d.1) - A.op 0 y (A.op 0 x d.1)
        rw [A.comm 0 0 x y, Int.cast_zero, zero_mul, zero_mul, ite_self, zero_smul, add_zero]
        abel_nf) }
  have hρ : ∀ x (d : F), ((ρ x d : F) : X) = A.op 0 x d := fun _ _ => rfl
  have hfin : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le hFG
  refine ⟨F, ρ, ⟨u, huF⟩, hfin, ?_, ⟨fun h => hu (congrArg Subtype.val h), fun i j hij => ?_,
    fun t => ?_⟩, rfl, hρ⟩
  · refine (irreducible_repAction ρ).mpr ⟨⟨⟨u, huF⟩, 0, fun h => hu (congrArg Subtype.val h)⟩, ?_⟩
    intro H hH
    by_cases hbot : H = ⊥
    · exact Or.inl hbot
    refine Or.inr ?_
    have hH' : B.Stable (H.map F.subtype) := hBst.mpr fun i j v hv => by
      obtain ⟨d, hd, rfl⟩ := hv
      exact ⟨ρ (matrixRoot i j) d, hH _ d hd, rfl⟩
    have hmem : u ∈ H.map F.subtype := by
      refine hlow.mem_of_stable hu (hBst.mpr hG) huG hH' ?_ ?_ fun h => hbot ?_
      · exact (Submodule.map_subtype_le F H).trans hFG
      · exact Submodule.map_subtype_le F H
      · exact Submodule.map_injective_of_injective F.injective_subtype
          (h.trans (Submodule.map_bot _).symm)
    have hle : F ≤ H.map F.subtype := Action.iSup_raised_le hH' hmem
    refine Submodule.eq_top_iff'.mpr fun d => ?_
    obtain ⟨d', hd', h⟩ := hle d.2
    rwa [← Subtype.ext h]
  · exact Subtype.ext (hup i j hij)
  · exact Subtype.ext (hw t)

/-! ## §5  Smoothness and local finiteness of a graded module -/

/-- The currents on a graded space are smooth. -/
theorem IntegralGrading.smooth {G : ℕ → Submodule ℂ X} (h : IntegralGrading A G)
    (x : sl (Fin n) ℂ) (u : X) : ∃ N : ℤ, ∀ m : ℤ, N ≤ m → A.op m x u = 0 := by
  have hu : u ∈ ⨆ d, G d := by
    rw [h.top]
    exact Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | mem d v hv => exact ⟨d + 1, fun m hm => h.below d m (by omega) x v hv⟩
  | zero => exact ⟨0, fun m _ => map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨N', hN'⟩ := hb
    exact ⟨max N N', fun m hm => by
      rw [map_add, hN m ((le_max_left _ _).trans hm), hN' m
        ((le_max_right _ _).trans hm), add_zero]⟩

/-- The zero modes of the currents on a graded space are locally finite. -/
theorem IntegralGrading.locallyFinite {G : ℕ → Submodule ℂ X} (h : IntegralGrading A G) :
    (matrixAction A).LocallyFinite := by
  have := h.finite
  exact Action.locallyFinite_of_iSup G (fun d i j u hu => h.lower d d 0 (by simp) _ u hu) h.top

end

end MatrixCurrent

end

end VOA.AffineGeneral
