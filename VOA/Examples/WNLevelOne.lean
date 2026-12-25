/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneFlow
import VOA.Examples.MatrixCurrentWeights
import VOA.Examples.WNDegenerate

/-!
# The degenerate modules of `W_N` at `α = 0`

At `α = 0`, that is `κ = 1`, the algebra `W_N` is the algebra of the singlets of `L₁(𝔰𝔩_N)`: a
polynomial `P` in the bosons gives the vector `P 𝟙` of `L₁(𝔰𝔩_N)`, the bosons acting by the Cartan
currents (`creOp`), and the vertex operators at `β = 1` are the root currents.  This file extends
the comparison to the modules.  Let `ν : Fin N → ℤ` and `w = ν ∘ rev`.

* The map `P ↦ P 𝟙` takes the Fock module of momentum `ν` to the spectral flow `M_w` of
  `L₁(𝔰𝔩_N)` (`Examples.LevelOneFlow`), compatibly with the modes of `W_N` and of the singlets
  (`creOp_fock_mode`).
* The vectors of the degenerate module `T_ν` go to lowest weight vectors of weight `w`
  (`isLowest_of_degenerate`), because the screening equations are the equations `E_{i+1,i} x = 0`.
* Every singlet is the image of a state of `W_N` (`exists_wSubmodule_of_singlet`), by the count of
  the singlets.

Since the modes of the singlets act irreducibly on the lowest weight vectors of a given weight, a
nonzero vector of `T_ν` generates `T_ν` at `α = 0` (`exists_modes_degenerate_zero`), for every
weight `ν`.  So `T_ν` is irreducible if `ν` is dominant (`Examples.WNGeneric`).  For the other
weights it is zero (`degenerate_zero_eq_bot`).

## Main declarations

* `MatrixCurrent.creOp_current`, `Miura.creOp_fock_mode`.
* `Miura.isLowest_of_degenerate`, `Miura.exists_wSubmodule_of_singlet`.
* **`Miura.exists_modes_degenerate_zero`**, `Miura.degenerate_zero_eq_bot`.
-/

namespace VOA

open Module (End)

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl HeisenbergN MvPolynomial Miura WeakModule

noncomputable section

section Currents

variable {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℂ V] {v₀ : V}
  (B : VacuumCurrents (form (Fin n)) 1 v₀)

/-- **The modes of a current orthogonal to the sum of the bosons** act on the polynomials, applied
to the vacuum, as the modes of the corresponding Cartan current. -/
theorem creOp_current {θ : Fin n → ℂ} (hθ : ∑ a, θ a = 0) (k : ℤ) (P : FockN n) :
    ∑ a, θ a • B.op k (axis (Fin.rev a)) (creOp B P v₀) = creOp B (oscQ (0 + 1) θ k P) v₀ := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -1 - r := ⟨(-k - 1).toNat, by omega⟩
    rw [oscQ_neg, map_mul, Module.End.mul_apply, creOp_linX, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, LinearMap.smul_apply, show (-1 : ℤ) - r = -(r : ℤ) - 1 by ring]
  · subst hk
    have h1 : oscQ (0 + 1) θ 0 P = 0 := by
      simp [oscQ]
    rw [h1, map_zero, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [op_zero_axis_creOp, B.vacuum 0 le_rfl, map_zero, smul_zero]
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = (l : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have h1 : ∀ a, B.op ((l : ℤ) + 1) (axis (Fin.rev a)) (creOp B P v₀) =
        creOp B (annDer l (Fin.rev a) P) v₀ := by
      intro a
      rw [op_axis_creOp, B.vacuum _ (by positivity), map_zero, zero_add]
    have h2 : oscQ (0 + 1) θ ((l : ℤ) + 1) P = ∑ a, θ a • annDer l (Fin.rev a) P := by
      simp only [oscQ, LinearMap.sum_apply, LinearMap.smul_apply, annDer_apply, Fin.rev_rev]
      have h3 : ∀ a, oscN n (0 + 1) a ((l : ℤ) + 1) P =
          ((l : ℂ) + 1) • pderiv (l, a) P := by
        intro a
        rw [oscN_apply_pos n _ _ (by positivity), zero_add, one_smul,
          show ((l : ℤ) + 1 - 1).toNat = l by omega]
        push_cast
        rfl
      simp only [h3, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
      rw [eq_comm, sub_eq_self, ← Finset.sum_mul, hθ, zero_mul, zero_smul]
    simp only [h1, h2, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem creOp_currentStateN (θ : Fin n → ℂ) :
    creOp B (currentStateN n θ) v₀ = ∑ a, θ a • B.op (-1) (axis (Fin.rev a)) v₀ := by
  simp only [currentStateN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, creOp_X]
  rfl

end Currents

end

end AffineGeneral.MatrixCurrent

namespace Miura

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent DSSln
open LieAlgebra.SpecialLinear TypeAWeyl HeisenbergN MvPolynomial WeakModule

noncomputable section

theorem zero_add_one_ne : (0 : ℂ) + 1 ≠ 0 := by norm_num

section Model

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)

/-- **The polynomials in the Cartan currents, applied to the vacuum, intertwine the modes of `W_N`
at `α = 0`** on the Fock module of momentum `w ∘ rev` with the modes of their images on the spectral
flow `M_w`; and the images of the products are the products of the images. -/
theorem creOp_fock_mode (hi : (matrixAction B).Integral) (w : Fin (n + 2) → ℤ)
    {Q : FockN (n + 2)} (hQ : Q ∈ wSubmodule 0 zero_add_one_ne (n + 2)) :
    (∀ (k : ℤ) (P : FockN (n + 2)),
      creOp B (mode ((ambient 0 zero_add_one_ne (n + 2)).Y Q) k P) W.vacuum =
        mode (W.Y (creOp B Q W.vacuum)) k (creOp B P W.vacuum)) ∧
    ∀ (k : ℤ) (P : FockN (n + 2)),
      creOp B (mode ((fock 0 zero_add_one_ne fun a => ((w (Fin.rev a) : ℤ) : ℂ)).YM Q) k P)
          W.vacuum =
        mode ((flowModule C hi w).YM (creOp B Q W.vacuum)) k (creOp B P W.vacuum) := by
  set f : FockN (n + 2) →ₗ[ℂ] V := (creOp B).toLinearMap.flip W.vacuum with hf
  let S : Submodule ℂ (FockN (n + 2)) :=
    { carrier := {Q | (∀ (k : ℤ) (P : FockN (n + 2)),
        f (mode ((adjointWeakModule (ambient 0 zero_add_one_ne (n + 2))).YM Q) k P) =
          mode ((adjointWeakModule W).YM (f Q)) k (f P)) ∧
        ∀ (k : ℤ) (P : FockN (n + 2)),
          f (mode ((fock 0 zero_add_one_ne fun a => ((w (Fin.rev a) : ℤ) : ℂ)).YM Q) k P) =
            mode ((flowModule C hi w).YM (f Q)) k (f P)}
      add_mem' := fun ha hb => ⟨fun k P => by
          simp only [map_add, mode_add, LinearMap.add_apply, ha.1 k P, hb.1 k P], fun k P => by
          simp only [map_add, mode_add, LinearMap.add_apply, ha.2 k P, hb.2 k P]⟩
      zero_mem' := ⟨fun k P => by simp only [map_zero, mode_zero, LinearMap.zero_apply],
        fun k P => by simp only [map_zero, mode_zero, LinearMap.zero_apply]⟩
      smul_mem' := fun c _ ha => ⟨fun k P => by
          simp only [map_smul, mode_smul, LinearMap.smul_apply, ha.1 k P], fun k P => by
          simp only [map_smul, mode_smul, LinearMap.smul_apply, ha.2 k P]⟩ }
  have hf1 : f 1 = W.vacuum := by
    change creOp B 1 W.vacuum = _
    rw [map_one, Module.End.one_apply]
  have hS : wSubmodule 0 zero_add_one_ne (n + 2) ≤ S := by
    refine wSubmodule_le_of_currents 0 zero_add_one_ne n ?_ ?_ ?_
    · -- the vacuum
      constructor
      · intro k P
        rw [hf1]
        have h1 := (adjointWeakModule (ambient 0 zero_add_one_ne (n + 2))).act_vacuum k P
        have h2 := (adjointWeakModule W).act_vacuum k (f P)
        refine (congrArg f h1).trans (Eq.trans ?_ h2.symm)
        split_ifs
        · rfl
        · exact map_zero f
      · intro k P
        rw [hf1]
        have h1 := (fock 0 zero_add_one_ne fun a => ((w (Fin.rev a) : ℤ) : ℂ)).act_vacuum k P
        have h2 := (flowModule C hi w).act_vacuum k (f P)
        refine (congrArg f h1).trans (Eq.trans ?_ h2.symm)
        split_ifs
        · rfl
        · exact map_zero f
    · -- products
      intro Q₁ h₁ Q₂ h₂ l
      have h3 : f (mode ((ambient 0 zero_add_one_ne (n + 2)).Y Q₁) l Q₂) =
          mode (W.Y (f Q₁)) l (f Q₂) := h₁.1 l Q₂
      exact ⟨map_mode_product f f h₁.1 h₂.1 l h3, map_mode_product f f h₁.2 h₂.2 l h3⟩
    · -- the currents
      intro θ hθ
      have h1 : f (currentStateN (n + 2) θ) =
          ∑ a, θ a • B.op (-1) (axis (Fin.rev a)) W.vacuum := creOp_currentStateN B θ
      constructor
      · intro k P
        rw [h1]
        change f (mode (YN (n + 2) (0 + 1) (currentStateN (n + 2) θ)) k P) = _
        rw [mode_YN_currentStateN, mode_YM_sum]
        refine (creOp_current B hθ k P).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
        rw [map_smul, mode_smul, LinearMap.smul_apply]
        congr 1
        exact (LinearMap.congr_fun (MatrixCurrent.current_mode C (axis (Fin.rev a)) k) _).symm
      · intro k P
        rw [h1, fock_currentStateN, fockCur_eq, map_add, mode_YM_sum]
        have h2 : ∀ a, mode ((flowModule C hi w).YM
            (θ a • B.op (-1) (axis (Fin.rev a)) W.vacuum)) k (f P) =
            θ a • B.op k (axis (Fin.rev a)) (f P) + if k = 0 then
              (θ a * ((w (Fin.rev a) : ℂ) - ((n + 2 : ℕ) : ℂ)⁻¹ * ∑ j, (w j : ℂ))) • f P
              else 0 := by
          intro a
          rw [map_smul, mode_smul, LinearMap.smul_apply, flow_axis_mode C hi w, smul_add]
          split_ifs
          · rw [smul_smul]
          · rw [smul_zero]
        rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_add_distrib]
        congr 1
        · exact (creOp_current B hθ k P).symm
        · split_ifs
          · rw [map_smul, ← Finset.sum_smul]
            congr 1
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hθ, zero_mul, sub_zero]
          · rw [map_zero, Finset.sum_const_zero]
  exact hS hQ

include C in
/-- **The vectors of the degenerate module at `α = 0` are lowest weight vectors** of the spectral
flow. -/
theorem isLowest_of_degenerate (w : Fin (n + 2) → ℤ) {P : FockN (n + 2)}
    (hP : P ∈ degenerate 0 fun a => w (Fin.rev a)) :
    (flowAction B w).IsLowest w (creOp B P W.vacuum) := by
  have hP' := (mem_degenerate 0).mp hP
  refine ⟨fun i => ?_, ?_⟩
  · rw [flowAction_E, ite_eq_left rfl, sub_self]
    change B.op 0 (axis i) _ + _ = _
    rw [op_zero_axis_creOp, B.vacuum 0 le_rfl, map_zero, zero_add]
  -- the simple lowering operators
  have h1 : ∀ i j : Fin (n + 2), i.val = j.val + 1 →
      (flowAction B w).E i j (creOp B P W.vacuum) = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => by
      rw [h] at hij
      omega
    have h2 := hP'.2 (Fin.rev i) (Fin.rev j) (by
      rw [Fin.val_rev, Fin.val_rev]
      have := i.isLt
      omega)
    rw [Fin.rev_rev, Fin.rev_rev, zero_add, inv_one] at h2
    have h3 : pairQ (Fin.rev i) (Fin.rev j) = pairCharge i j := rfl
    rw [flowAction_E, ite_eq_right hne, zero_smul, add_zero, op_root_creOp C hne,
      ← h3, h2, map_zero,
      LinearMap.zero_apply]
  -- the others are commutators
  have h2 : ∀ (d : ℕ) (i j : Fin (n + 2)), i.val = j.val + d + 1 →
      (flowAction B w).E i j (creOp B P W.vacuum) = 0 := by
    intro d
    induction d with
    | zero => exact fun i j hij => h1 i j (by omega)
    | succ d ih =>
      intro i j hij
      have hk : j.val + 1 < n + 2 := by omega
      have h3 := (flowAction B w).comm i ⟨j.val + 1, hk⟩ ⟨j.val + 1, hk⟩ j (creOp B P W.vacuum)
      have hne : j ≠ i := fun h => by
        rw [h] at hij
        omega
      rw [h1 ⟨j.val + 1, hk⟩ j rfl, ih i ⟨j.val + 1, hk⟩ (by
          change i.val = j.val + 1 + d + 1
          omega), map_zero, map_zero, zero_add, ite_eq_left rfl, ite_eq_right hne, sub_zero] at h3
      exact h3.symm
  exact fun i j hij => h2 (i.val - j.val - 1) i j (by
    have : j.val < i.val := hij
    omega)

include C in
/-- A singlet of a given weight is the image of a state of `W_N`, by the count of the singlets. -/
theorem exists_wSubmodule_of_horizontal (d : ℕ)
    (hcount : Module.finrank ℂ (horizontal W B d) = Nat.card (TraceParts n d)) {s : V}
    (hs : s ∈ horizontal W B d) :
    ∃ Q ∈ wSubmodule 0 zero_add_one_ne (n + 2), creOp B Q W.vacuum = s := by
  set S : Submodule ℂ (FockN (n + 2)) :=
    wSubmodule 0 zero_add_one_ne (n + 2) ⊓ gradingWN (n + 2) d with hS
  have hker : ∀ Q ∈ S, Q ∈ screeningKernel (n + 2) 1 d := by
    intro Q hQ
    have h := wSubmodule_inf_le 0 zero_add_one_ne n d hQ
    rwa [zero_add, inv_one] at h
  let f : S →ₗ[ℂ] horizontal W B d :=
    LinearMap.codRestrict _ (((creOp B).toLinearMap.flip W.vacuum) ∘ₗ S.subtype)
      (fun Q => creOp_vac_mem_horizontal C (hker _ Q.2))
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Q hQ
    exact Subtype.ext (eq_zero_of_creOp_vac B C.nonzero _ Q.1 rfl
      (hker _ Q.2).2.1 (congrArg Subtype.val hQ))
  have hfin : FiniteDimensional ℂ S :=
    have := gradingWN_finiteDimensional (n + 2) d
    Submodule.finiteDimensional_of_le (inf_le_right : S ≤ gradingWN (n + 2) d)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [LinearMap.finrank_range_of_inj hinj, hcount]
    exact card_le_finrank_wSubmodule_inf 0 zero_add_one_ne n d
  obtain ⟨Q, hQ⟩ := hsurj ⟨s, hs⟩
  exact ⟨Q.1, Q.2.1, congrArg Subtype.val hQ⟩

include C in
/-- The matrix units commute with the projections to the conformal weights. -/
theorem matrixAction_piHom (i j : Fin (n + 2)) (d : ℤ) (x : V) :
    (matrixAction B).E i j (piHom W d x) = piHom W d ((matrixAction B).E i j x) := by
  have hst : ∀ (e : ℤ) (v : V), v ∈ W.grading e → (matrixAction B).E i j v ∈ W.grading e := by
    intro e v hv
    have h := grade_shift W B C.real C.one (matrixRoot i j) 0 hv
    rwa [sub_zero] at h
  have hx : x ∈ ⨆ e, W.grading e := by
    rw [W.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem e x hx =>
    by_cases he : e = d
    · subst he
      rw [piHom_of_mem _ hx, piHom_of_mem _ (hst _ _ hx)]
    · rw [piHom_of_mem_ne _ he hx, piHom_of_mem_ne _ he (hst _ _ hx), map_zero]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]

include C in
/-- **Every singlet is the image of a state of `W_N` at `α = 0`.** -/
theorem exists_wSubmodule_of_singlet
    (hcount : ∀ d, Module.finrank ℂ (horizontal W B d) = Nat.card (TraceParts n d)) {s : V}
    (hs : s ∈ singlets B) :
    ∃ Q ∈ wSubmodule 0 zero_add_one_ne (n + 2), creOp B Q W.vacuum = s := by
  classical
  -- the image of `W_N`, as a subspace
  let P : Submodule ℂ V := (wSubmodule 0 zero_add_one_ne (n + 2)).map
    ((creOp B).toLinearMap.flip W.vacuum)
  change s ∈ P
  have hfix : ∀ i j, (matrixAction B).E i j s = 0 := by
    have h1 : s ∈ (matrixAction B).fixed ⊤ := by
      rw [matrixAction_fixed, top_inf_eq]
      exact hs
    exact ((Action.mem_fixed _).mp h1).2
  have hcomp : ∀ d : ℤ, piHom W d s ∈ P := by
    intro d
    have hd := piHom_mem W d s
    by_cases hneg : d < 0
    · rw [W.positivity d hneg, Submodule.mem_bot] at hd
      rw [hd]
      exact Submodule.zero_mem _
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
      have h2 : piHom W (m : ℤ) s ∈ (matrixAction B).fixed (W.grading (m : ℤ)) :=
        (Action.mem_fixed _).mpr ⟨hd, fun i j => by rw [matrixAction_piHom C, hfix, map_zero]⟩
      rw [matrixAction_fixed] at h2
      have h3 : piHom W (m : ℤ) s ∈ horizontal W B m := by
        refine Submodule.mem_inf.mpr ⟨?_, h2.2⟩
        have h4 := h2.1
        rwa [← W.toPreVertexAlgebra.gradingC_intCast, Int.cast_natCast] at h4
      obtain ⟨Q, hQ, h⟩ := exists_wSubmodule_of_horizontal C m (hcount m) h3
      exact ⟨Q, hQ, h⟩
  have hsum : s = ∑ d ∈ (DirectSum.decompose W.grading s).support, piHom W d s := by
    simp only [piHom_apply]
    exact (DirectSum.sum_support_decompose W.grading s).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun d _ => hcomp d

include C in
/-- The irreducibility at `α = 0`, from a model of the currents at level one. -/
theorem exists_modes_degenerate_of_model (hs : W.IsSimple) (hi : (matrixAction B).Integral)
    (hcount : ∀ d, Module.finrank ℂ (horizontal W B d) = Nat.card (TraceParts n d))
    (ν : Fin (n + 2) → ℤ) {P P' : FockN (n + 2)}
    (hP : P ∈ degenerate 0 ν) (hP' : P' ∈ degenerate 0 ν) (hne : P ≠ 0) :
    ∃ (m : ℕ) (Q : Fin m → FockN (n + 2)) (k : Fin m → ℤ),
      (∀ l, Q l ∈ wSubmodule 0 zero_add_one_ne (n + 2)) ∧
        P' = ∑ l, mode ((fock 0 zero_add_one_ne (momentum 0 ν)).YM (Q l)) (k l) P := by
  set w : Fin (n + 2) → ℤ := fun i => ν (Fin.rev i) with hw
  have hν : (fun a => w (Fin.rev a)) = ν := by
    funext a
    rw [hw]
    exact congrArg ν (Fin.rev_rev a)
  have hp : (fun a => ((w (Fin.rev a) : ℤ) : ℂ)) = momentum 0 ν := by
    funext a
    rw [momentum, zero_add, one_mul, hw]
    exact congrArg (fun b => ((ν b : ℤ) : ℂ)) (Fin.rev_rev a)
  have hc : ∀ {R : FockN (n + 2)}, R ∈ degenerate 0 ν → ∀ l, sumDerivN (n + 2) l R = 0 :=
    fun hR => ((mem_degenerate 0).mp hR).1
  have hinj : ∀ R : FockN (n + 2), (∀ l, sumDerivN (n + 2) l R = 0) →
      creOp B R W.vacuum = 0 → R = 0 := fun R h1 h2 =>
    eq_zero_of_creOp_vac B C.nonzero _ R rfl h1 h2
  -- the images are lowest weight vectors
  have hx := isLowest_of_degenerate C w (P := P) (by rwa [hν])
  have hy := isLowest_of_degenerate C w (P := P') (by rwa [hν])
  obtain ⟨m, s, k, hs', h⟩ := exists_singlet_modes C hs hi w w hx hy
    (fun h0 => hne (hinj P (hc hP) h0))
  choose Q hQ hQs using fun l => exists_wSubmodule_of_singlet C hcount (hs' l)
  refine ⟨m, Q, k, hQ, ?_⟩
  rw [← sub_eq_zero]
  refine hinj _ (fun l => ?_) ?_
  · rw [map_sub, hc hP' l, map_sum, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sumDerivN_intertwines 0 zero_add_one_ne n _ l (hQ i), hc hP l, map_zero]
  · rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, sub_eq_zero, h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 := (creOp_fock_mode C hi w (hQ l)).2 (k l) P
    rw [hp] at h1
    rw [h1, hQs l]

end Model

/-- **The degenerate modules are irreducible at `α = 0`**: if `P ≠ 0` and `P'` are vectors of `T_ν`,
then `P'` is a finite sum of vectors `Q₍ₖ₎P` with states `Q` of `W_N`. -/
theorem exists_modes_degenerate_zero (n : ℕ) (ν : Fin (n + 2) → ℤ) {P P' : FockN (n + 2)}
    (hP : P ∈ degenerate 0 ν) (hP' : P' ∈ degenerate 0 ν) (hne : P ≠ 0) :
    ∃ (m : ℕ) (Q : Fin m → FockN (n + 2)) (k : Fin m → ℤ),
      (∀ l, Q l ∈ wSubmodule 0 zero_add_one_ne (n + 2)) ∧
        P' = ∑ l, mode ((fock 0 zero_add_one_ne (momentum 0 ν)).YM (Q l)) (k l) P :=
  exists_modes_degenerate_of_model (l1_cartanModel n)
    (simpleVOA_isSimple (slD n) 1 (levelOne_shift (Fin (n + 2))))
    (integral_of_generated _ (simple_generated 1 (levelOne_shift (Fin (n + 2)))))
    (fun d => simple_singlet_count (n := n) d) ν hP hP' hne

/-- At `α = 0` the degenerate module of a weight that is not dominant is zero. -/
theorem degenerate_zero_eq_bot {n : ℕ} {ν : Fin (n + 2) → ℤ} {a b : Fin (n + 2)} (hab : a < b)
    (h : ν a < ν b) : degenerate 0 ν = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun P hP => ?_
  have hP' : P ∈ degenerate 0 fun a => (fun i => ν (Fin.rev i)) (Fin.rev a) := by
    simpa only [Fin.rev_rev] using hP
  have h1 := isLowest_of_degenerate (l1_cartanModel n) (fun i => ν (Fin.rev i)) hP'
  by_contra hne
  have h2 : creOp (l1Cur n) P (l1VOA n).vacuum ≠ 0 := fun h0 => hne
    (eq_zero_of_creOp_vac (l1Cur n) (l1_cartanModel n).nonzero _ P rfl
      ((mem_degenerate 0).mp hP).1 h0)
  obtain ⟨G, hG, hst, hx⟩ := flowAction_locallyFinite
    (integral_of_generated _ (simple_generated 1 (levelOne_shift (Fin (n + 2))))) (l1_cartanModel n)
    (fun i => ν (Fin.rev i)) (creOp (l1Cur n) P (l1VOA n).vacuum)
  have h3 := h1.antidominant hst hx h2 (i := Fin.rev b) (j := Fin.rev a) (Fin.rev_lt_rev.mpr hab)
  simp only [Fin.rev_rev] at h3
  omega

end

end Miura

end VOA
