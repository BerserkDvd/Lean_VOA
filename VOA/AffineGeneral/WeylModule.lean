/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.SmoothModule
import VOA.Foundations.PBWTheorem.InducedBasis
import VOA.Foundations.PBWTheorem.VacuumBasis
import Mathlib.Data.Multiset.Interval

/-!
# Weyl modules of affine Lie algebras

Let `E` be a representation of a Lie algebra `𝔤` with an invariant form.  The **Weyl module**
`V^k(E)` of level `k` (`WeylModule`) is the module of the affine Lie algebra induced from the
representation of `𝔤[t] ⊕ ℂC ⊕ ℂℓ₀` on `E` in which `x ⊗ tⁿ` acts by `x` for `n = 0` and by zero for
`n > 0`, and `C` by `k`.  In the literature the name is mostly used for a finite-dimensional
irreducible `E`; no condition on `E` is needed for the statements of this file.

* `V^k(E)` is a smooth module of level `k` (`weylSmooth`).  So, for `𝔤` with the data of the
  Sugawara construction and a noncritical level, it is a weak module of the affine vertex algebra
  `V^k(𝔤)` (`SmoothModule.toWeakModule`).
* It has a basis over `E`: the ordered words in the modes `b_i ⊗ t⁻ⁿ⁻¹`, `n ≥ 0`, for a basis `b_i`
  of `𝔤` (`weylEquiv`).  In particular `E` is a subspace, the *bottom* (`weylBottom_injective`).
* The universal property: a map from `E` to a smooth module of level `k` that intertwines the zero
  modes, and whose image is killed by the positive modes, extends uniquely to `V^k(E)` (`weylLift`,
  `weyl_ext`).
* It is graded by the natural numbers, with the bottom as the piece of degree zero, and with
  finite-dimensional pieces if `𝔤` and `E` are finite-dimensional (`weylPiece_zero`,
  `iSup_weylPiece`, `finite_weylPiece`).
* The Weyl module of the trivial representation is the vacuum module (`weylVacuumEquiv`,
  `weylAdjointEquiv`).

## Main declarations

* `evalRep`, **`WeylModule`**, `weylRep`, `weylBottom`, `weylRep_C`, **`weylSmooth`**.
* **`weylEquiv`**, `weylWord`, `weylEquiv_symm_single`.
* `weylPiece`, `weylSmooth_op_mem`, `weylPiece_eq_bot`, `weylPiece_zero`, `iSup_weylPiece`,
  `finite_weylPiece`.
* `weyl_current_induction` — the bottom generates the module.
* `IsBottomMap`, **`weylLift`**, `weylLift_bottom`, `weylLift_op`, `weyl_ext`.
* **`weylVacuumEquiv`**, `weylVacuumEquiv_op`, `weylAdjointEquiv`.
-/

namespace VOA.AffineGeneral

open Module (End)
open Finsupp
open VOA.AffineLie VOA.PBWTheorem VacuumCurrents

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
  (hκ : κ.IsInvariant) {k : ℂ}

/-! ## §1  The Weyl module -/

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E)

theorem loopBracket_single_apply (m : ℤ) (x : 𝔤) (h : ℤ →₀ 𝔤) (p : ℤ) :
    loopBracket (single m x) h p = ⁅x, h (p - m)⁆ := by
  induction h using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply, lie_zero]
  | add h h' e e' => rw [map_add, Finsupp.add_apply, e, e', Finsupp.add_apply, lie_add]
  | single n y =>
    rw [loopBracket_single, single_apply, single_apply]
    by_cases e : m + n = p
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e, ite_eq_right (by omega), lie_zero]

/-- The value at `0` of the bracket of two loops without negative modes. -/
theorem loopBracket_apply_zero {f h : ℤ →₀ 𝔤} (hf : f ∈ supported 𝔤 ℂ (Set.Ici (0 : ℤ)))
    (hh : h ∈ supported 𝔤 ℂ (Set.Ici (0 : ℤ))) : loopBracket f h 0 = ⁅f 0, h 0⁆ := by
  have hz : ∀ {g : ℤ →₀ 𝔤}, g ∈ supported 𝔤 ℂ (Set.Ici (0 : ℤ)) → ∀ m : ℤ, m < 0 → g m = 0 :=
    fun hg m hm => by
      by_contra hne
      have := (mem_supported ℂ _).mp hg (Finsupp.mem_support_iff.mpr hne)
      exact absurd (Set.mem_Ici.mp this) (not_le.mpr hm)
  conv_lhs => rw [← f.sum_single, Finsupp.sum, map_sum, LinearMap.sum_apply,
    Finsupp.finsetSum_apply]
  simp only [loopBracket_single_apply, zero_sub]
  by_cases h0 : (0 : ℤ) ∈ f.support
  · rw [Finset.sum_eq_single_of_mem 0 h0, neg_zero]
    intro m hm hne
    have hm' : (0 : ℤ) ≤ m := hf hm
    rw [hz hh (-m) (by omega), lie_zero]
  · rw [Finsupp.notMem_support_iff.mp h0, zero_lie]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' : (0 : ℤ) ≤ m := hf hm
    have hne : m ≠ 0 := fun e => h0 (e ▸ hm)
    rw [hz hh (-m) (by omega), lie_zero]

theorem loopDeriv_apply_zero (f : ℤ →₀ 𝔤) : loopDeriv f 0 = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => rfl
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single n x =>
    rw [loopDeriv_single]
    by_cases h : n = 0
    · rw [h, Int.cast_zero, zero_smul, single_zero, Finsupp.zero_apply]
    · rw [single_apply, ite_eq_right h]

variable (k) in
/-- **The evaluation representation** of `𝔤[t] ⊕ ℂC ⊕ ℂℓ₀` on a `𝔤`-module: `x ⊗ tⁿ` acts by `x` for
`n = 0` and by zero for `n > 0`, the central element by `k`, and the derivation by zero. -/
def evalRep : nonnegSub κ hκ →ₗ⁅ℂ⁆ End ℂ E where
  toFun X := ρ ((X : AffineLie 𝔤 κ hκ).carrier.1 0) +
    (k * (X : AffineLie 𝔤 κ hκ).carrier.2.1) • (1 : End ℂ E)
  map_add' X Y := by
    change ρ ((X.1.carrier.1 + Y.1.carrier.1) 0) + (k * (X.1.carrier.2.1 + Y.1.carrier.2.1)) • 1 = _
    rw [Finsupp.add_apply, map_add]
    module
  map_smul' r X := by
    change ρ ((r • X.1.carrier.1) 0) + (k * (r * X.1.carrier.2.1)) • 1 = _
    rw [Finsupp.smul_apply, map_smul, RingHom.id_apply]
    module
  map_lie' {X Y} := by
    have h0 : (⁅(X : AffineLie 𝔤 κ hκ), (Y : AffineLie 𝔤 κ hκ)⁆).carrier.2.1 = 0 :=
      cocycle_nonneg κ X.2 Y.2
    have h1 : (⁅(X : AffineLie 𝔤 κ hκ), (Y : AffineLie 𝔤 κ hκ)⁆).carrier.1 0 =
        ⁅X.1.carrier.1 0, Y.1.carrier.1 0⁆ := by
      change (loopBracket X.1.carrier.1 Y.1.carrier.1 + X.1.carrier.2.2 • loopDeriv Y.1.carrier.1 -
        Y.1.carrier.2.2 • loopDeriv X.1.carrier.1) 0 = _
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        loopDeriv_apply_zero, loopDeriv_apply_zero, smul_zero, smul_zero, add_zero, sub_zero,
        loopBracket_apply_zero X.2 Y.2]
    have h2 : ∀ A : End ℂ E, ⁅(1 : End ℂ E), A⁆ = 0 := fun A => by
      rw [Ring.lie_def, one_mul, mul_one, sub_self]
    have h3 : ∀ A : End ℂ E, ⁅A, (1 : End ℂ E)⁆ = 0 := fun A => by
      rw [Ring.lie_def, one_mul, mul_one, sub_self]
    rw [LieSubalgebra.coe_bracket, h0, h1, mul_zero, zero_smul, add_zero, LieHom.map_lie, add_lie,
      lie_add, lie_add, smul_lie, smul_lie, lie_smul, h2, h2, h3, smul_zero, smul_zero, add_zero,
      add_zero, add_zero]

variable (k) in
/-- **The Weyl module** `V^k(E)` of a `𝔤`-module `E`: the module of the affine Lie algebra induced
from the evaluation representation of `𝔤[t] ⊕ ℂC ⊕ ℂℓ₀` on `E` at the level `k`. -/
def WeylModule : Type _ := Ind (nonnegSub κ hκ) (evalRep hκ k ρ)

instance : AddCommGroup (WeylModule hκ k ρ) :=
  inferInstanceAs (AddCommGroup (Ind (nonnegSub κ hκ) (evalRep hκ k ρ)))

instance : Module ℂ (WeylModule hκ k ρ) :=
  inferInstanceAs (Module ℂ (Ind (nonnegSub κ hκ) (evalRep hκ k ρ)))

/-- The representation of the affine Lie algebra on the Weyl module. -/
def weylRep : AffineLie 𝔤 κ hκ →ₗ⁅ℂ⁆ End ℂ (WeylModule hκ k ρ) := indRep _ (evalRep hκ k ρ)

/-- The bottom `E → V^k(E)` of the Weyl module. -/
def weylBottom : E →ₗ[ℂ] WeylModule hκ k ρ := indBottom _ (evalRep hκ k ρ)

/-- **The bottom of the Weyl module is a copy of `E`.** -/
theorem weylBottom_injective : Function.Injective (weylBottom hκ (k := k) ρ) :=
    indBottom_injective _ _

/-- The action of the subalgebra `𝔤[t] ⊕ ℂC ⊕ ℂℓ₀` on the bottom. -/
theorem weylRep_bottom {X : AffineLie 𝔤 κ hκ} (hX : X ∈ nonnegSub κ hκ) (e : E) :
    weylRep hκ ρ X (weylBottom hκ (k := k) ρ e) =
      weylBottom hκ ρ (ρ (X.carrier.1 0) e + (k * X.carrier.2.1) • e) :=
  indRep_bottom _ (evalRep hκ k ρ) ⟨X, hX⟩ e

theorem weylRep_loop_bottom {n : ℤ} (hn : 0 ≤ n) (x : 𝔤) (e : E) :
    weylRep hκ ρ (ofLoop κ hκ x n) (weylBottom hκ (k := k) ρ e) =
      if n = 0 then weylBottom hκ ρ (ρ x e) else 0 := by
  rw [weylRep_bottom hκ ρ (ofLoop_mem_nonnegSub κ hκ x hn)]
  change weylBottom hκ ρ (ρ ((single n x : ℤ →₀ 𝔤) 0) e + (k * 0) • e) = _
  rw [mul_zero, zero_smul, add_zero]
  split_ifs with h
  · rw [h, single_eq_same]
  · rw [single_eq_of_ne (Ne.symm h), map_zero, LinearMap.zero_apply, map_zero]

/-- The derivation annihilates the bottom. -/
theorem weylRep_ell0_bottom (e : E) :
    weylRep hκ ρ (ell0 κ hκ) (weylBottom hκ (k := k) ρ e) = 0 := by
  rw [weylRep_bottom hκ ρ (ell0_mem_nonnegSub κ hκ)]
  change weylBottom hκ ρ (ρ ((0 : ℤ →₀ 𝔤) 0) e + (k * 0) • e) = _
  rw [mul_zero, zero_smul, add_zero, Finsupp.zero_apply, map_zero, LinearMap.zero_apply, map_zero]

theorem weyl_induction {S : Submodule ℂ (WeylModule hκ k ρ)} (h0 : ∀ e, weylBottom hκ ρ e ∈ S)
    (h1 : ∀ (z : AffineLie 𝔤 κ hκ), ∀ v ∈ S, weylRep hκ ρ z v ∈ S) : S = ⊤ :=
  ind_induction _ _ h0 h1

/-- The central element acts on the Weyl module by the level. -/
theorem weylRep_C : weylRep hκ ρ (AffineLie.C κ hκ) = k • (1 : End ℂ (WeylModule hκ k ρ)) := by
  refine LinearMap.eqLocus_eq_top.mp (weyl_induction hκ ρ (fun e => ?_) fun z v hv => ?_)
  · change weylRep hκ ρ (AffineLie.C κ hκ) (weylBottom hκ ρ e) = k • weylBottom hκ ρ e
    rw [weylRep_bottom hκ ρ (C_mem_nonnegSub κ hκ)]
    change weylBottom hκ ρ (ρ ((0 : ℤ →₀ 𝔤) 0) e + (k * 1) • e) = _
    rw [Finsupp.zero_apply, map_zero, LinearMap.zero_apply, zero_add, mul_one, map_smul]
  · have hv' : weylRep hκ ρ (AffineLie.C κ hκ) v = k • v := hv
    change weylRep hκ ρ (AffineLie.C κ hκ) (weylRep hκ ρ z v) = k • weylRep hκ ρ z v
    rw [rep_comm, C_lie, map_zero, LinearMap.zero_apply, add_zero, hv', map_smul]

/-- **The Weyl module is a smooth module of level `k`.** -/
def weylSmooth : SmoothModule κ k (WeylModule hκ k ρ) :=
  SmoothModule.ofRep hκ (weylRep hκ ρ) (weylRep_C hκ ρ) fun u => by
    have h : smoothVectors hκ (weylRep hκ (k := k) ρ) = ⊤ :=
      weyl_induction hκ ρ (fun e x => ⟨1, fun n hn => by
        rw [weylRep_loop_bottom hκ ρ (by omega), ite_eq_right (by omega)]⟩)
        fun z v hv => smoothVectors_stable hκ _ (weylRep_C hκ ρ) z hv
    rw [h]
    exact Submodule.mem_top

theorem weylSmooth_op (n : ℤ) (x : 𝔤) (u : WeylModule hκ k ρ) :
    (weylSmooth hκ ρ).op n x u = weylRep hκ ρ (ofLoop κ hκ x n) u := rfl

/-! ## §2  The basis -/

section Basis

variable {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℂ 𝔤)

/-- **The basis of a Weyl module**: the ordered words of the negative modes `bᵢ ⊗ t⁻ⁿ⁻¹` of a basis
of `𝔤`, acting on the bottom, identify the Weyl module with the direct sum of copies of `E` over the
finite multisets of such modes. -/
def weylEquiv : WeylModule hκ k ρ ≃ₗ[ℂ] (Multiset (ι ×ₗ ℕ) →₀ E) :=
  indEquiv _ _ (VacuumBasis.negComp_isCompl κ hκ b) (VacuumBasis.negBasis κ hκ b)

/-- The word `x₁ t⁻ⁿ¹⁻¹ ⋯ xᵣ t⁻ⁿʳ⁻¹` acting on a vector of the bottom. -/
def weylWord (L : List (ι ×ₗ ℕ)) : E →ₗ[ℂ] WeylModule hκ k ρ :=
  indWord _ _ (VacuumBasis.negBasis κ hκ b) L

theorem weylWord_nil (e : E) : weylWord hκ (k := k) ρ b [] e = weylBottom hκ ρ e := rfl

theorem weylWord_cons (a : ι ×ₗ ℕ) (L : List (ι ×ₗ ℕ)) (e : E) :
    weylWord hκ (k := k) ρ b (a :: L) e =
      weylRep hκ ρ (ofLoop κ hκ (b (ofLex a).1) (-((ofLex a).2 : ℤ) - 1))
        (weylWord hκ ρ b L e) := by
  refine (indWord_cons _ _ _ a L e).trans ?_
  rw [VacuumBasis.negBasis_apply]
  rfl

theorem weylEquiv_symm_single (m : Multiset (ι ×ₗ ℕ)) (e : E) :
    (weylEquiv hκ (k := k) ρ b).symm (single m e) = weylWord hκ ρ b (m.sort (· ≤ ·)) e :=
  indEquiv_symm_single _ _ _ _ m e

/-- The degree of a multiset of negative modes: `bᵢ ⊗ t⁻ⁿ⁻¹` has the degree `n + 1`. -/
def weylDegree (m : Multiset (ι ×ₗ ℕ)) : ℕ := (m.map fun a => (ofLex a).2 + 1).sum

omit [LinearOrder ι] in
theorem weylDegree_cons (a : ι ×ₗ ℕ) (m : Multiset (ι ×ₗ ℕ)) :
    weylDegree (a ::ₘ m) = (ofLex a).2 + 1 + weylDegree m := by
  rw [weylDegree, Multiset.map_cons, Multiset.sum_cons, weylDegree]

/-- The derivation acts on a word by minus its degree. -/
theorem weylRep_ell0_word (L : List (ι ×ₗ ℕ)) (e : E) :
    weylRep hκ ρ (ell0 κ hκ) (weylWord hκ (k := k) ρ b L e) =
      -((weylDegree (L : Multiset (ι ×ₗ ℕ)) : ℕ) : ℂ) • weylWord hκ ρ b L e := by
  induction L with
  | nil =>
    rw [weylWord_nil, weylRep_ell0_bottom]
    change 0 = -((0 : ℕ) : ℂ) • _
    rw [Nat.cast_zero, neg_zero, zero_smul]
  | cons a L ih =>
    rw [weylWord_cons, rep_comm, ih, ell0_lie_ofLoop, map_smul, map_smul, LinearMap.smul_apply,
      ← add_smul, ← Multiset.cons_coe, weylDegree_cons]
    congr 1
    push_cast
    ring

/-- The derivation in the basis. -/
theorem weylEquiv_ell0 (u : WeylModule hκ k ρ) (m : Multiset (ι ×ₗ ℕ)) :
    weylEquiv hκ ρ b (weylRep hκ ρ (ell0 κ hκ) u) m =
      -((weylDegree m : ℕ) : ℂ) • weylEquiv hκ ρ b u m := by
  obtain ⟨v, rfl⟩ := (weylEquiv hκ (k := k) ρ b).symm.surjective u
  rw [LinearEquiv.apply_symm_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply, smul_zero]
  | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw, smul_add]
  | single m' e =>
    rw [weylEquiv_symm_single, weylRep_ell0_word, Multiset.sort_eq, map_smul,
      ← weylEquiv_symm_single,
      LinearEquiv.apply_symm_apply, Finsupp.smul_apply]
    by_cases h : m' = m
    · rw [h]
    · rw [single_eq_of_ne (Ne.symm h), smul_zero, smul_zero]

end Basis

/-- **The homogeneous pieces of the Weyl module**: the eigenspaces of the derivation. -/
def weylPiece (d : ℤ) : Submodule ℂ (WeylModule hκ k ρ) :=
  Module.End.eigenspace (weylRep hκ ρ (ell0 κ hκ)) (-(d : ℂ))

theorem mem_weylPiece {d : ℤ} {u : WeylModule hκ k ρ} :
    u ∈ weylPiece hκ ρ d ↔ weylRep hκ ρ (ell0 κ hκ) u = -(d : ℂ) • u :=
  Module.End.mem_eigenspace_iff

/-- The modes of the currents shift the degree. -/
theorem weylSmooth_op_mem {d : ℤ} {u : WeylModule hκ k ρ} (hu : u ∈ weylPiece hκ ρ d) (n : ℤ)
    (x : 𝔤) : (weylSmooth hκ ρ).op n x u ∈ weylPiece hκ ρ (d - n) := by
  rw [mem_weylPiece] at hu ⊢
  rw [weylSmooth_op, rep_comm, hu, ell0_lie_ofLoop, map_smul, map_smul,
    LinearMap.smul_apply, ← add_smul]
  congr 1
  push_cast
  ring

theorem weylBottom_mem_piece (e : E) : weylBottom hκ (k := k) ρ e ∈ weylPiece hκ ρ 0 := by
  rw [mem_weylPiece, weylRep_ell0_bottom, Int.cast_zero, neg_zero, zero_smul]

/-- The coordinates of a homogeneous vector. -/
theorem weylEquiv_eq_zero {ι : Type*} [LinearOrder ι] (b : Module.Basis ι ℂ 𝔤) {d : ℤ}
    {u : WeylModule hκ k ρ} (hu : u ∈ weylPiece hκ ρ d) {m : Multiset (ι ×ₗ ℕ)}
    (hm : (weylDegree m : ℤ) ≠ d) : weylEquiv hκ ρ b u m = 0 := by
  have h := weylEquiv_ell0 hκ ρ b u m
  rw [(mem_weylPiece hκ ρ).mp hu, map_smul, Finsupp.smul_apply, ← sub_eq_zero, ← sub_smul] at h
  refine (smul_eq_zero.mp h).resolve_left fun e => hm ?_
  have e2 : ((weylDegree m : ℤ) : ℂ) = (d : ℂ) := by
    push_cast
    linear_combination e
  exact Int.cast_injective e2

theorem weylDegree_eq_zero {ι : Type*} {m : Multiset (ι ×ₗ ℕ)} (h : weylDegree m = 0) : m = 0 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m _ => rw [weylDegree_cons] at h; omega

/-- **There are no vectors of negative degree.** -/
theorem weylPiece_eq_bot {d : ℤ} (hd : d < 0) : weylPiece hκ (k := k) ρ d = ⊥ := by
  let b := Module.Basis.ofVectorSpace ℂ 𝔤
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  refine (Submodule.eq_bot_iff _).mpr fun u hu => (weylEquiv hκ (k := k) ρ b).injective ?_
  rw [map_zero]
  refine Finsupp.ext fun m => ?_
  exact weylEquiv_eq_zero hκ ρ b hu (by omega)

/-- **The vectors of degree zero are the bottom.** -/
theorem weylPiece_zero : weylPiece hκ (k := k) ρ 0 = LinearMap.range (weylBottom hκ ρ) := by
  let b := Module.Basis.ofVectorSpace ℂ 𝔤
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  refine le_antisymm (fun u hu => ⟨weylEquiv hκ ρ b u 0, ?_⟩) ?_
  · rintro _ ⟨e, rfl⟩
    exact weylBottom_mem_piece hκ ρ e
  · refine (weylEquiv hκ (k := k) ρ b).injective ?_
    have h1 : weylBottom hκ ρ (weylEquiv hκ ρ b u 0) =
        (weylEquiv hκ (k := k) ρ b).symm (single 0 (weylEquiv hκ ρ b u 0)) := by
      rw [weylEquiv_symm_single, Multiset.sort_zero, weylWord_nil]
    rw [h1, LinearEquiv.apply_symm_apply]
    refine Finsupp.ext fun m => ?_
    by_cases hm : m = 0
    · rw [hm, single_eq_same]
    · rw [single_eq_of_ne hm, weylEquiv_eq_zero hκ ρ b hu fun e =>
        hm (weylDegree_eq_zero (Int.natCast_eq_zero.mp e))]

/-- The homogeneous pieces span the Weyl module. -/
theorem iSup_weylPiece : ⨆ d : ℕ, weylPiece hκ (k := k) ρ d = ⊤ := by
  let b := Module.Basis.ofVectorSpace ℂ 𝔤
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  refine Submodule.eq_top_iff'.mpr fun u => ?_
  obtain ⟨v, rfl⟩ := (weylEquiv hκ (k := k) ρ b).symm.surjective u
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | single m e =>
    rw [weylEquiv_symm_single]
    refine Submodule.mem_iSup_of_mem (weylDegree m) ((mem_weylPiece hκ ρ).mpr ?_)
    rw [weylRep_ell0_word, Multiset.sort_eq, Int.cast_natCast]

/-- There are finitely many multisets of negative modes of a given degree. -/
theorem finite_weylDegree {ι : Type*} [Finite ι] (d : ℕ) :
    {m : Multiset (ι ×ₗ ℕ) | weylDegree m = d}.Finite := by
  classical
  cases nonempty_fintype ι
  let S : Finset (ι ×ₗ ℕ) := (Finset.univ ×ˢ Finset.range d).map toLex.toEmbedding
  refine (Set.finite_Icc 0 (d • S.val)).subset fun m hm => ⟨Multiset.zero_le m, ?_⟩
  have hle : ∀ a ∈ m, (ofLex a).2 + 1 ≤ d := fun a ha =>
    (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _
      (Multiset.mem_map_of_mem (fun a : ι ×ₗ ℕ => (ofLex a).2 + 1) ha)).trans hm.le
  have hcard : Multiset.card m ≤ d := by
    have h := Multiset.card_nsmul_le_sum (s := m.map fun a : ι ×ₗ ℕ => (ofLex a).2 + 1) (a := 1)
      fun x hx => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
        exact Nat.le_add_left 1 _
    rw [Multiset.card_map, smul_eq_mul, mul_one] at h
    exact h.trans hm.le
  refine Multiset.le_iff_count.mpr fun a => ?_
  by_cases ha : a ∈ m
  · have hS : a ∈ S.val := by
      refine Finset.mem_val.mpr (Finset.mem_map.mpr ⟨ofLex a, ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hle a ha)⟩
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem S.nodup hS, mul_one]
    exact (Multiset.count_le_card a m).trans hcard
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

/-- **The pieces are finite-dimensional** if `𝔤` and `E` are. -/
instance finite_weylPiece [FiniteDimensional ℂ 𝔤] [FiniteDimensional ℂ E] (d : ℕ) :
    FiniteDimensional ℂ (weylPiece hκ (k := k) ρ d) := by
  let b := Module.finBasis ℂ 𝔤
  have := (finite_weylDegree (ι := Fin (Module.finrank ℂ 𝔤)) d).to_subtype
  let f : weylPiece hκ (k := k) ρ d →ₗ[ℂ]
      ({m : Multiset (Fin (Module.finrank ℂ 𝔤) ×ₗ ℕ) | weylDegree m = d} → E) :=
    { toFun := fun u m => weylEquiv hκ ρ b u.1 m.1
      map_add' := fun u v => funext fun m => by
        change weylEquiv hκ ρ b (u.1 + v.1) m.1 = _
        rw [map_add]
        rfl
      map_smul' := fun c u => funext fun m => by
        change weylEquiv hκ ρ b (c • u.1) m.1 = _
        rw [map_smul]
        rfl }
  refine Module.Finite.of_injective f fun u v h => Subtype.ext ?_
  refine (weylEquiv hκ (k := k) ρ b).injective (Finsupp.ext fun m => ?_)
  by_cases hm : weylDegree m = d
  · exact congrFun h ⟨m, hm⟩
  · rw [weylEquiv_eq_zero hκ ρ b u.2 (by exact_mod_cast hm),
      weylEquiv_eq_zero hκ ρ b v.2 (by exact_mod_cast hm)]

/-- **The bottom generates the Weyl module under the currents**: a subspace that contains the bottom
and is stable under the modes of the currents is everything. -/
theorem weyl_current_induction {S : Submodule ℂ (WeylModule hκ k ρ)}
    (h0 : ∀ e, weylBottom hκ ρ e ∈ S)
    (h1 : ∀ (n : ℤ) (x : 𝔤), ∀ v ∈ S, (weylSmooth hκ ρ).op n x v ∈ S) : S = ⊤ := by
  let b := Module.Basis.ofVectorSpace ℂ 𝔤
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex ℂ 𝔤) :=
    WellOrderingRel.isWellOrder.linearOrder
  have hw : ∀ (L : List (Module.Basis.ofVectorSpaceIndex ℂ 𝔤 ×ₗ ℕ)) (e : E),
      weylWord hκ ρ b L e ∈ S := by
    intro L e
    induction L with
    | nil => exact h0 e
    | cons a L ih => rw [weylWord_cons]; exact h1 _ _ _ ih
  refine Submodule.eq_top_iff'.mpr fun u => ?_
  obtain ⟨v, rfl⟩ := (weylEquiv hκ (k := k) ρ b).symm.surjective u
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add v w hv hw => rw [map_add]; exact S.add_mem hv hw
  | single m e => rw [weylEquiv_symm_single]; exact hw _ e

/-! ## §3  The universal property -/

section Lift

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (A : SmoothModule κ k X)

/-- **The highest weight condition** for a map from a `𝔤`-module `E` to a smooth module: it
intertwines the zero modes, and its image is killed by the positive modes. -/
structure IsBottomMap (j : E →ₗ[ℂ] X) : Prop where
  zero_mode : ∀ (x : 𝔤) (e : E), A.op 0 x (j e) = j (ρ x e)
  positive : ∀ (n : ℤ) (x : 𝔤) (e : E), 0 < n → A.op n x (j e) = 0

theorem weylBottom_isBottomMap : IsBottomMap ρ (weylSmooth hκ (k := k) ρ) (weylBottom hκ ρ) where
  zero_mode x e := by rw [weylSmooth_op, weylRep_loop_bottom hκ ρ le_rfl, ite_eq_left rfl]
  positive n x e hn := by rw [weylSmooth_op, weylRep_loop_bottom hκ ρ hn.le,
    ite_eq_right (by omega)]

variable {ρ A} {j : E →ₗ[ℂ] X} (hj : IsBottomMap ρ A j)

/-- **The universal property of the Weyl module**: a map from `E` to a smooth module of level `k`
that intertwines the zero modes and whose image is killed by the positive modes extends to the Weyl
module. -/
def weylLift : WeylModule hκ k ρ →ₗ[ℂ] X :=
  loopEval X ∘ₗ indLift (loopRep hκ A.op A.comm) (Finsupp.lsingle 0 ∘ₗ j) fun Z e => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, lsingle_apply,
      loopRep_single_of_nonneg hκ A.op A.comm Z.2 fun n x hn => hj.positive n x e hn, hj.zero_mode]
    change _ = single 0 (j (ρ (Z.1.carrier.1 0) e + (k * Z.1.carrier.2.1) • e))
    rw [map_add, map_smul]

theorem weylLift_bottom (e : E) : weylLift hκ hj (weylBottom hκ ρ e) = j e := by
  refine (congrArg (loopEval X) (indLift_bottom _ _ _ e)).trans ?_
  rw [LinearMap.comp_apply, lsingle_apply, loopEval_single]

theorem weylLift_op (n : ℤ) (x : 𝔤) (u : WeylModule hκ k ρ) :
    weylLift hκ hj ((weylSmooth hκ ρ).op n x u) = A.op n x (weylLift hκ hj u) := by
  refine (congrArg (loopEval X) (indLift_rep _ _ _ (ofLoop κ hκ x n) u)).trans ?_
  rw [loopRep_ofLoop, loopEval_loopOp]
  rfl

/-- The extension is unique. -/
theorem weyl_ext {f f' : WeylModule hκ k ρ →ₗ[ℂ] X}
    (hf : ∀ (n : ℤ) (x : 𝔤) u, f ((weylSmooth hκ ρ).op n x u) = A.op n x (f u))
    (hf' : ∀ (n : ℤ) (x : 𝔤) u, f' ((weylSmooth hκ ρ).op n x u) = A.op n x (f' u))
    (h : ∀ e, f (weylBottom hκ ρ e) = f' (weylBottom hκ ρ e)) : f = f' := by
  refine LinearMap.eqLocus_eq_top.mp (weyl_current_induction hκ ρ h fun n x v hv => ?_)
  have hv' : f v = f' v := hv
  change f ((weylSmooth hκ ρ).op n x v) = f' ((weylSmooth hκ ρ).op n x v)
  rw [hf, hf', hv']

end Lift

/-! ## §4  The trivial representation -/

/-- The multiples of the vacuum vector are a copy of the trivial representation that is killed by
the positive modes. -/
theorem isBottomMap_vacuum : IsBottomMap (0 : 𝔤 →ₗ⁅ℂ⁆ End ℂ ℂ) (vacuumSmooth hκ k)
    (LinearMap.toSpanSingleton ℂ _ (vacuumVector κ hκ k)) where
  zero_mode x c := by
    rw [LinearMap.toSpanSingleton_apply, map_smul, vacuumSmooth_op,
      vacuum_pos_annihilate κ hκ k x 0 le_rfl, smul_zero]
    exact (map_zero (LinearMap.toSpanSingleton ℂ _ (vacuumVector κ hκ k))).symm
  positive n x c hn := by
    rw [LinearMap.toSpanSingleton_apply, map_smul, vacuumSmooth_op,
      vacuum_pos_annihilate κ hκ k x n hn.le, smul_zero]

/-- The bottom of the Weyl module of the trivial representation consists of vacuum vectors. -/
theorem weylBottom_mem_vacuumVectors (c : ℂ) :
    weylBottom hκ (k := k) (0 : 𝔤 →ₗ⁅ℂ⁆ End ℂ ℂ) c ∈ (weylSmooth hκ (k := k) 0).vacuumVectors :=
  fun n x hn => by
    rw [weylSmooth_op, weylRep_loop_bottom hκ 0 hn]
    exact (congrArg (fun c => if n = 0 then weylBottom hκ (0 : 𝔤 →ₗ⁅ℂ⁆ End ℂ ℂ) c else 0)
      (LinearMap.zero_apply c)).trans (by rw [map_zero, ite_self])

variable (k) in
/-- **The Weyl module of the trivial representation is the vacuum module.** -/
def weylVacuumEquiv : WeylModule hκ k (0 : 𝔤 →ₗ⁅ℂ⁆ End ℂ ℂ) ≃ₗ[ℂ] vacuumSpace κ hκ k :=
  let g := (vacuumHomEquiv hκ (weylSmooth hκ (k := k) 0)).symm
    ⟨_, weylBottom_mem_vacuumVectors hκ 1⟩
  have hg : g.1 (vacuumVector κ hκ k) = weylBottom hκ 0 1 :=
    congrArg Subtype.val ((vacuumHomEquiv hκ (weylSmooth hκ (k := k) 0)).apply_symm_apply _)
  LinearEquiv.ofLinearMap (weylLift hκ (isBottomMap_vacuum hκ)) g.1
    (vacuum_hom_ext hκ (vacuumSmooth hκ k)
      (fun n x u => (congrArg _ (g.2 n x u)).trans (weylLift_op hκ (isBottomMap_vacuum hκ) n x _))
      (fun _ _ _ => rfl)
      ((congrArg _ hg).trans ((weylLift_bottom hκ (isBottomMap_vacuum hκ) 1).trans (one_smul ℂ _))))
    (weyl_ext hκ (A := weylSmooth hκ (k := k) 0)
      (fun n x u => (congrArg g.1 (weylLift_op hκ (isBottomMap_vacuum hκ) n x u)).trans (g.2 n x _))
      (fun _ _ _ => rfl) fun c => by
        rw [LinearMap.comp_apply, weylLift_bottom, LinearMap.toSpanSingleton_apply, map_smul, hg,
          ← map_smul, smul_eq_mul, mul_one, LinearMap.id_apply])

/-- The equivalence intertwines the currents. -/
theorem weylVacuumEquiv_op (n : ℤ) (x : 𝔤) (u : WeylModule hκ k (0 : 𝔤 →ₗ⁅ℂ⁆ End ℂ ℂ)) :
    weylVacuumEquiv hκ k ((weylSmooth hκ 0).op n x u) =
      (vacuumSmooth hκ k).op n x (weylVacuumEquiv hκ k u) :=
  weylLift_op hκ (isBottomMap_vacuum hκ) n x u

/-- **At a noncritical level the Weyl module of the trivial representation is the adjoint module**
of the affine vertex algebra. -/
def weylAdjointEquiv [FiniteDimensional ℂ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : LieData κ ι) (hk : k + D.h ≠ 0) :
    ((weylSmooth D.invariant (k := k) (0 : 𝔤 →ₗ⁅ℂ⁆ End ℂ ℂ)).toWeakModule D hk).Equiv
      (adjointWeakModule (affineVOA D k hk)) where
  toLinearEquiv := weylVacuumEquiv D.invariant k
  map_mode := (homOfCurrents D hk (B := (weylSmooth D.invariant (k := k) 0).toWeakModule D hk)
    (B' := adjointWeakModule (affineVOA D k hk)) (weylVacuumEquiv D.invariant k).toLinearMap
    fun x n u => by
      rw [SmoothModule.toWeakModule_current]
      exact (weylVacuumEquiv_op D.invariant n x u).trans
        (currentState_smul D hk x n _).symm).map_act

end

end VOA.AffineGeneral
