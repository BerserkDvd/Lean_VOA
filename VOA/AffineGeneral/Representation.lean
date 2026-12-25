/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Foundations.AffineLie

/-!
# Representations of an affine Lie algebra from the modes of its currents

Let `𝔤` be a complex Lie algebra with an invariant form `κ`, and let operators `x₍ₙ₎`, linear in
`x ∈ 𝔤`, satisfy the relations of the affine Lie algebra at the level `k`,

  `[x₍ₘ₎, y₍ₙ₎] = [x, y]₍ₘ₊ₙ₎ + m k κ(x, y) δ_{m+n,0}`.

Together with an operator `d` with `[d, x₍ₙ₎] = n x₍ₙ₎` they give a representation of the affine Lie
algebra with its derivation `ℓ₀` (`AffineLie.repOfModes`).  In general there is no such operator.
But the currents also act on the loops with values in the space, by `x₍ₙ₎(u sʳ) = (x₍ₙ₎u) sⁿ⁺ʳ`, and
there the degree of the loops is one (`AffineLie.loopRep`).  The evaluation of the loops at `s = 1`
commutes with the currents.

So a vector `v` that is killed by the nonnegative modes receives a map from the vacuum module, with
`|0⟩ ↦ v`, that intertwines the currents (`AffineLie.vacuumEval`): the universal property of the
vacuum module, for the relations of the currents alone.

## Main declarations

* `AffineLie.repOfModes`, `repOfModes_ofLoop`, `repOfModes_C`, `repOfModes_ell0`.
* `AffineLie.loopRep`, `loopEval`, `loopRep_single_of_nonneg`.
* **`AffineLie.vacuumEval`**, `vacuumEval_vacuum`, `vacuumEval_rho` — the universal property.
-/

namespace VOA.AffineLie

open Module (End)
open Finsupp UniversalEnvelopingAlgebra

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤}
  (hκ : κ.IsInvariant) {k : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-! ## §1  Representations from modes and a degree operator -/

section Modes

variable (op : ℤ → 𝔤 →ₗ[ℂ] End ℂ M) (deg : End ℂ M)

/-- The action of the finite sums of loop modes. -/
def loopAction : (ℤ →₀ 𝔤) →ₗ[ℂ] End ℂ M := Finsupp.lsum ℂ op

@[simp] theorem loopAction_single (n : ℤ) (x : 𝔤) : loopAction op (single n x) = op n x := by
  simp only [loopAction, lsum_single]

variable (hop : ∀ (m n : ℤ) (x y : 𝔤), ⁅op m x, op n y⁆ = op (m + n) ⁅x, y⁆ +
    (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • (1 : End ℂ M))
  (hdeg : ∀ (n : ℤ) (x : 𝔤), ⁅deg, op n x⁆ = (n : ℂ) • op n x)

include hdeg in
theorem deg_loopAction (g : ℤ →₀ 𝔤) : ⁅deg, loopAction op g⁆ = loopAction op (loopDeriv g) := by
  induction g using Finsupp.induction_linear with
  | zero => rw [map_zero, lie_zero, map_zero, map_zero]
  | add g₁ g₂ h₁ h₂ => rw [map_add, lie_add, h₁, h₂, map_add, map_add]
  | single n y => rw [loopAction_single, loopDeriv_single, loopAction_single, hdeg, map_smul]

include hop in
theorem loopAction_lie (f g : ℤ →₀ 𝔤) : ⁅loopAction op f, loopAction op g⁆ =
    loopAction op (loopBracket f g) + (k * cocycle κ f g) • (1 : End ℂ M) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, add_lie, h₁, h₂]
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul]
    abel
  | single m x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, lie_add, h₁, h₂]
      simp only [map_add, mul_add, add_smul]
      abel
    | single n y =>
      rw [loopAction_single, loopAction_single, hop, loopBracket_single, loopAction_single,
        cocycle_single]
      split_ifs
      · congr 2
        ring
      · rw [mul_zero]

/-- The linear map of the representation. -/
def repLinear : AffineLie 𝔤 κ hκ →ₗ[ℂ] End ℂ M where
  toFun X := loopAction op X.carrier.1 + (k * X.carrier.2.1) • (1 : End ℂ M) + X.carrier.2.2 • deg
  map_add' X Y := by
    change loopAction op (X.carrier.1 + Y.carrier.1) + (k * (X.carrier.2.1 + Y.carrier.2.1)) • 1 +
      (X.carrier.2.2 + Y.carrier.2.2) • deg = _
    rw [map_add]
    module
  map_smul' r X := by
    change loopAction op (r • X.carrier.1) + (k * (r * X.carrier.2.1)) • 1 +
      (r * X.carrier.2.2) • deg = _
    rw [map_smul, RingHom.id_apply]
    module

theorem repLinear_apply (X : AffineLie 𝔤 κ hκ) : repLinear (k := k) hκ op deg X =
    loopAction op X.carrier.1 + (k * X.carrier.2.1) • (1 : End ℂ M) + X.carrier.2.2 • deg := rfl

/-- **The representation of the affine Lie algebra** given by the modes of the currents and a degree
operator, at the level `k`. -/
def repOfModes : AffineLie 𝔤 κ hκ →ₗ⁅ℂ⁆ End ℂ M :=
  { repLinear (k := k) hκ op deg with
    map_lie' := by
      intro X Y
      change repLinear (k := k) hκ op deg ⁅X, Y⁆ =
        ⁅repLinear (k := k) hκ op deg X, repLinear (k := k) hκ op deg Y⁆
      have h1 : ∀ A : End ℂ M, ⁅(1 : End ℂ M), A⁆ = 0 := fun A => by
        rw [Ring.lie_def, one_mul, mul_one, sub_self]
      have h2 : ∀ A : End ℂ M, ⁅A, (1 : End ℂ M)⁆ = 0 := fun A => by
        rw [Ring.lie_def, one_mul, mul_one, sub_self]
      have h3 : ⁅loopAction op X.carrier.1, deg⁆ = -loopAction op (loopDeriv X.carrier.1) := by
        rw [← lie_skew, deg_loopAction op deg hdeg]
      have hL : repLinear (k := k) hκ op deg ⁅X, Y⁆ =
          loopAction op (loopBracket X.carrier.1 Y.carrier.1 + X.carrier.2.2 •
            loopDeriv Y.carrier.1 -
            Y.carrier.2.2 • loopDeriv X.carrier.1) +
              (k * cocycle κ X.carrier.1 Y.carrier.1) • (1 : End ℂ M) + (0 : ℂ) • deg := rfl
      rw [hL, repLinear_apply, repLinear_apply]
      simp only [add_lie, lie_add, smul_lie, lie_smul, h1, h2, lie_self, smul_zero, add_zero,
        zero_smul, h3, deg_loopAction op deg hdeg, loopAction_lie op hop, map_sub,
          map_add, map_smul]
      module }

theorem repOfModes_apply (X : AffineLie 𝔤 κ hκ) : repOfModes hκ op deg hop hdeg X =
    loopAction op X.carrier.1 + (k * X.carrier.2.1) • (1 : End ℂ M) + X.carrier.2.2 • deg := rfl

theorem repOfModes_ofLoop (x : 𝔤) (n : ℤ) :
    repOfModes hκ op deg hop hdeg (ofLoop κ hκ x n) = op n x := by
  rw [repOfModes_apply]
  change loopAction op (single n x) + (k * 0) • (1 : End ℂ M) + (0 : ℂ) • deg = _
  rw [loopAction_single, mul_zero, zero_smul, zero_smul, add_zero, add_zero]

theorem repOfModes_C : repOfModes hκ op deg hop hdeg (C κ hκ) = k • (1 : End ℂ M) := by
  rw [repOfModes_apply]
  change loopAction op 0 + (k * 1) • (1 : End ℂ M) + (0 : ℂ) • deg = _
  rw [map_zero, mul_one, zero_smul, add_zero, zero_add]

theorem repOfModes_ell0 : repOfModes hκ op deg hop hdeg (ell0 κ hκ) = deg := by
  rw [repOfModes_apply]
  change loopAction op 0 + (k * 0) • (1 : End ℂ M) + (1 : ℂ) • deg = _
  rw [map_zero, mul_zero, zero_smul, one_smul, add_zero, zero_add]

end Modes

/-! ## §2  The action on the loops -/

section Loop

variable (op : ℤ → 𝔤 →ₗ[ℂ] End ℂ M)

/-- The modes on the loops with values in `M`: `x₍ₙ₎(u sʳ) = (x₍ₙ₎u) sⁿ⁺ʳ`. -/
def loopOp (n : ℤ) : 𝔤 →ₗ[ℂ] End ℂ (ℤ →₀ M) where
  toFun x := Finsupp.lsum ℂ fun r => Finsupp.lsingle (n + r) ∘ₗ op n x
  map_add' x y := by
    refine Finsupp.lhom_ext fun r u => ?_
    simp only [lsum_single, LinearMap.comp_apply, lsingle_apply, map_add, LinearMap.add_apply]
  map_smul' c x := by
    refine Finsupp.lhom_ext fun r u => ?_
    simp only [lsum_single, LinearMap.comp_apply, lsingle_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_single]

@[simp] theorem loopOp_single (n : ℤ) (x : 𝔤) (r : ℤ) (u : M) :
    loopOp op n x (single r u) = single (n + r) (op n x u) := by
  change (Finsupp.lsum ℂ fun r => Finsupp.lsingle (n + r) ∘ₗ op n x) (single r u) = _
  rw [lsum_single]
  rfl

variable (M) in
/-- The degree of the loops. -/
def loopDeg : End ℂ (ℤ →₀ M) := Finsupp.lsum ℂ fun r => (r : ℂ) • Finsupp.lsingle r

@[simp] theorem loopDeg_single (r : ℤ) (u : M) : loopDeg M (single r u) = (r : ℂ) • single r u := by
  rw [loopDeg, lsum_single]
  rfl

variable (hop : ∀ (m n : ℤ) (x y : 𝔤) (u : M), op m x (op n y u) = op n y (op m x u) +
  op (m + n) ⁅x, y⁆ u + (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • u)

include hop in
theorem loopOp_lie (m n : ℤ) (x y : 𝔤) : ⁅loopOp op m x, loopOp op n y⁆ =
    loopOp op (m + n) ⁅x, y⁆ +
      (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • (1 : End ℂ (ℤ →₀ M)) := by
  refine Finsupp.lhom_ext fun r u => ?_
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, loopOp_single, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply]
  rw [hop, single_add, single_add, show n + (m + r) = m + (n + r) by ring,
    show m + n + r = m + (n + r) by ring]
  split_ifs with h
  · rw [show m + (n + r) = r by omega, smul_single]
    abel
  · rw [zero_smul, zero_smul, single_zero]
    abel

theorem loopDeg_lie (n : ℤ) (x : 𝔤) :
    ⁅loopDeg M, loopOp op n x⁆ = (n : ℂ) • loopOp op n x := by
  refine Finsupp.lhom_ext fun r u => ?_
  rw [Ring.lie_def]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, loopOp_single, loopDeg_single, map_smul,
    LinearMap.smul_apply]
  push_cast
  module

/-- **The representation on the loops** with values in a space on which the currents act: the
derivation acts as the degree of the loops. -/
def loopRep : AffineLie 𝔤 κ hκ →ₗ⁅ℂ⁆ End ℂ (ℤ →₀ M) :=
  repOfModes hκ (loopOp op) (loopDeg M) (loopOp_lie op hop) (loopDeg_lie op)

theorem loopRep_ofLoop (x : 𝔤) (n : ℤ) : loopRep hκ op hop (ofLoop κ hκ x n) = loopOp op n x :=
  repOfModes_ofLoop hκ _ _ _ _ x n

variable (M) in
/-- The value of a loop at the point `1`. -/
def loopEval : (ℤ →₀ M) →ₗ[ℂ] M := Finsupp.lsum ℂ fun _ => LinearMap.id

@[simp] theorem loopEval_single (r : ℤ) (u : M) : loopEval M (single r u) = u := by
  rw [loopEval, lsum_single]
  rfl

theorem loopEval_loopOp (n : ℤ) (x : 𝔤) (z : ℤ →₀ M) :
    loopEval M (loopOp op n x z) = op n x (loopEval M z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single r u => rw [loopOp_single, loopEval_single, loopEval_single]

/-- The action of the enveloping algebra on the loops. -/
def envAct : UEnv 𝔤 κ hκ →ₐ[ℂ] End ℂ (ℤ →₀ M) :=
  UniversalEnvelopingAlgebra.lift ℂ (loopRep hκ op hop)

theorem envAct_ι (X : AffineLie 𝔤 κ hκ) (z : ℤ →₀ M) :
    envAct hκ op hop (ι ℂ X) z = loopRep hκ op hop X z := by
  rw [envAct, lift_ι_apply]

/-- **The evaluation** `a ↦ a v` of the enveloping algebra at a vector. -/
def envEval : M →ₗ[ℂ] UEnv 𝔤 κ hκ →ₗ[ℂ] M where
  toFun v :=
    { toFun := fun a => loopEval M (envAct hκ op hop a (single 0 v))
      map_add' := fun a b => by rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c a => by rw [map_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  map_add' v w := LinearMap.ext fun a => by
    change loopEval M (envAct hκ op hop a (single 0 (v + w))) = _
    rw [single_add, map_add, map_add]
    rfl
  map_smul' c v := LinearMap.ext fun a => by
    change loopEval M (envAct hκ op hop a (single 0 (c • v))) = _
    rw [← smul_single, map_smul, map_smul]
    rfl

theorem envEval_apply (v : M) (a : UEnv 𝔤 κ hκ) :
    envEval hκ op hop v a = loopEval M (envAct hκ op hop a (single 0 v)) := rfl

theorem envEval_one (v : M) : envEval hκ op hop v 1 = v := by
  rw [envEval_apply, map_one, Module.End.one_apply, loopEval_single]

theorem envEval_ofLoop_mul (v : M) (x : 𝔤) (n : ℤ) (a : UEnv 𝔤 κ hκ) :
    envEval hκ op hop v (ι ℂ (ofLoop κ hκ x n) * a) = op n x (envEval hκ op hop v a) := by
  rw [envEval_apply, envEval_apply, map_mul, Module.End.mul_apply, envAct_ι, loopRep_ofLoop,
    loopEval_loopOp]

/-- The action of an element with nonnegative loop modes on a vector that the positive modes
kill. -/
theorem loopRep_single_of_nonneg {X : AffineLie 𝔤 κ hκ} (hX : X ∈ nonnegSub κ hκ) {v : M}
    (hv : ∀ (n : ℤ) (x : 𝔤), 0 < n → op n x v = 0) :
    loopRep hκ op hop X (single 0 v) =
      single 0 (op 0 (X.carrier.1 0) v + (k * X.carrier.2.1) • v) := by
  have h1 : ∀ f : ℤ →₀ 𝔤, f ∈ supported 𝔤 ℂ (Set.Ici (0 : ℤ)) →
      loopAction (loopOp op) f (single 0 v) = single 0 (op 0 (f 0) v) := by
    intro f hf
    rw [loopAction, lsum_apply, Finsupp.sum, LinearMap.sum_apply]
    simp only [loopOp_single, add_zero]
    by_cases h0 : (0 : ℤ) ∈ f.support
    · rw [Finset.sum_eq_single_of_mem 0 h0]
      intro n hn hne
      have hn' : (0 : ℤ) ≤ n := hf hn
      rw [hv n _ (lt_of_le_of_ne hn' (Ne.symm hne)), single_zero]
    · rw [Finsupp.notMem_support_iff.mp h0, map_zero, LinearMap.zero_apply, single_zero]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn' : (0 : ℤ) ≤ n := hf hn
      have hne : (0 : ℤ) ≠ n := fun e => h0 (e ▸ hn)
      rw [hv n _ (lt_of_le_of_ne hn' hne), single_zero]
  rw [loopRep, repOfModes_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, loopDeg_single]
  rw [h1 _ hX, Int.cast_zero, zero_smul, smul_zero, add_zero, single_add, smul_single]

end Loop

/-! ## §3  The universal property of the vacuum module -/

section Vacuum

variable (op : ℤ → 𝔤 →ₗ[ℂ] End ℂ M)
  (hop : ∀ (m n : ℤ) (x y : 𝔤) (u : M), op m x (op n y u) = op n y (op m x u) +
    op (m + n) ⁅x, y⁆ u + (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • u)
  {v : M} (hv : ∀ (n : ℤ) (x : 𝔤), 0 ≤ n → op n x v = 0)

include hv in
theorem envAct_vacuumIdeal {a : UEnv 𝔤 κ hκ} (ha : a ∈ vacuumIdeal κ hκ k) :
    envAct hκ op hop a (single 0 v) = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    have h0 : ∀ X : AffineLie 𝔤 κ hκ, X ∈ nonnegSub κ hκ → loopRep hκ op hop X (single 0 v) =
        single 0 ((k * X.carrier.2.1) • v) := fun X hX => by
      rw [loopRep_single_of_nonneg hκ op hop hX fun n x hn => hv n x hn.le, hv 0 _ le_rfl, zero_add]
    rcases ha with ⟨x, n, hn, rfl⟩ | rfl | rfl
    · rw [envAct_ι, h0 _ (ofLoop_mem_nonnegSub κ hκ x hn)]
      change single 0 ((k * 0) • v) = 0
      rw [mul_zero, zero_smul, single_zero]
    · rw [map_sub, LinearMap.sub_apply, envAct_ι, h0 _ (C_mem_nonnegSub κ hκ), AlgHom.commutes,
        Module.algebraMap_end_apply, smul_single]
      change single 0 ((k * 1) • v) - single 0 (k • v) = 0
      rw [mul_one, sub_self]
    · rw [envAct_ι, h0 _ (ell0_mem_nonnegSub κ hκ)]
      change single 0 ((k * 0) • v) = 0
      rw [mul_zero, zero_smul, single_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_eq_mul, map_mul, Module.End.mul_apply, ha, map_zero]

/-- **The universal property of the vacuum module**: a vector killed by the nonnegative modes of
currents of level `k` receives a map from the vacuum module. -/
def vacuumEval : vacuumSpace κ hκ k →ₗ[ℂ] M :=
  ((vacuumIdeal κ hκ k).restrictScalars ℂ).liftQ (envEval hκ op hop v)
      (fun a ha => LinearMap.mem_ker.mpr (by
        rw [envEval_apply, envAct_vacuumIdeal hκ op hop hv ha, map_zero])) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (vacuumIdeal κ hκ k)).symm.toLinearMap

theorem vacuumEval_mk (a : UEnv 𝔤 κ hκ) :
    vacuumEval hκ op hop hv (Submodule.Quotient.mk a) = envEval hκ op hop v a := rfl

theorem vacuumEval_vacuum : vacuumEval hκ op hop hv (vacuumVector κ hκ k) = v :=
  envEval_one hκ op hop v

/-- The map intertwines the currents. -/
theorem vacuumEval_rho (n : ℤ) (x : 𝔤) (u : vacuumSpace κ hκ k) :
    vacuumEval hκ op hop hv (vacuumRho κ hκ k (ofLoop κ hκ x n) u) =
      op n x (vacuumEval hκ op hop hv u) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [vacuumRho_mk, vacuumEval_mk, vacuumEval_mk, envEval_ofLoop_mul]

end Vacuum

end

end VOA.AffineLie
