/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.SmoothEnergy
import VOA.Examples.MatrixEnergyOperator
import VOA.Examples.ShiftedModule

/-!
# The spectral flow of modules of affine Lie algebras

A *coweight* of a Lie algebra `𝔤` is an element `h` such that `ad h` is diagonalizable with integral
eigenvalues (`IsCoweight`); let `𝔤 = ⊕_q 𝔤_q`.  The **spectral flow** by `h` of a smooth module of
level `k` is the same space with the currents

  `x'₍ₙ₎ = x₍ₙ₊q₎ + δ_{n,0} k κ(h, x)`,   `x ∈ 𝔤_q`

(`SmoothModule.flow`).

* The flows by `h` and `−h` are inverse to each other, and the flow does not change the
  homomorphisms, the submodules and the irreducibility (`flow_neg_flow`, `homs_flow`, `flow_stable`,
  `flow_irreducible`).
* For the module of the vertex algebra `V^k(𝔤)` this is the spectral flow by the current `h(z)` in
  the sense of Li, defined with the operator `Δ(z)` (`toWeakModule_flow`).
* The energy of the spectral flow is `L₀ + h₍₀₎ + k κ(h, h)/2` (`flow_energy`).

## The spectral flow of the vacuum module

The elements `x ⊗ tⁿ` with `x ∈ 𝔤_q`, `n ≥ −q`, act on the vacuum vector by the scalars
`δ_{n,0} k κ(h, x)`.  The spectral flow of the vacuum module has the universal property of the
module with these relations (`flowVacuumHomEquiv`): it is that of the module induced from this
character of the subalgebra `⊕_q 𝔤_q ⊗ t^{−q}ℂ[t] ⊕ ℂC`, the conjugate of `𝔤[t] ⊕ ℂC` by `t^{−h}`.

*Remark.*  Let `𝔤` be the Lie algebra of a reductive group `G`, and `h` a coweight of `G`.  The
vacuum module is the space of global sections of the twisted `D`-module of delta functions at the
base point of the affine Grassmannian `G((t))/G[[t]]` (E. Frenkel and Gaitsgory,
arXiv:math/0303173), and its spectral flow is the one for the point `t^{−h}`.  This is not used
here.

## Main declarations

* `IsCoweight`, `IsCoweight.glue`.
* **`SmoothModule.flow`**, `SmoothModule.flow_op`, `flow_neg_flow`, `flow_flow_neg`, `homs_flow`,
  `flow_stable`.
* `flowVectors`, `vacuum_mem_flowVectors`, **`flowVacuumHomEquiv`**.
* `integralCharges_current`, **`toWeakModule_flow`**, `flow_irreducible`.
* **`flow_energy`**, `flow_energy_vacuum`.

## References
* H. Li, *The physics superselection principle in vertex operator algebra theory*, J. Algebra 196
  (1997) 436–457; arXiv:q-alg/9504026, under another title.
-/

namespace VOA.AffineGeneral

open Module (End)
open VOA.AffineLie VacuumCurrents

noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-! ## §1  Coweights -/

/-- **A coweight** of a Lie algebra: an element `h` such that `ad h` is diagonalizable with integral
eigenvalues. -/
def IsCoweight (h : 𝔤) : Prop := ⨆ q : ℤ, End.eigenspace (LieAlgebra.ad ℂ 𝔤 h) (q : ℂ) = ⊤

theorem mem_charge {h x : 𝔤} {q : ℤ} :
    x ∈ End.eigenspace (LieAlgebra.ad ℂ 𝔤 h) (q : ℂ) ↔ ⁅h, x⁆ = (q : ℂ) • x := by
  rw [End.mem_eigenspace_iff, LieAlgebra.ad_apply]

namespace IsCoweight

variable {h : 𝔤} (hh : IsCoweight h)

include hh

theorem isInternal :
    DirectSum.IsInternal fun q : ℤ => End.eigenspace (LieAlgebra.ad ℂ 𝔤 h) (q : ℂ) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨(End.eigenspaces_iSupIndep _).comp (f := fun q : ℤ => (q : ℂ)) Int.cast_injective, hh⟩

/-- A linear statement on `𝔤` holds if it holds on the elements of a given charge. -/
theorem induction {P : 𝔤 → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hq : ∀ (q : ℤ) (x : 𝔤), ⁅h, x⁆ = (q : ℂ) • x → P x) (x : 𝔤) : P x := by
  have hx : x ∈ ⨆ q : ℤ, End.eigenspace (LieAlgebra.ad ℂ 𝔤 h) (q : ℂ) := by
    rw [hh]
    exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := P) hx (fun q x hx =>
    hq q x (mem_charge.mp hx)) h0 hadd

/-- Two linear maps on `𝔤` that agree on the elements of a given charge are equal. -/
theorem ext {M : Type*} [AddCommGroup M] [Module ℂ M] {f f' : 𝔤 →ₗ[ℂ] M}
    (hf : ∀ (q : ℤ) (x : 𝔤), ⁅h, x⁆ = (q : ℂ) • x → f x = f' x) : f = f' :=
  LinearMap.ext fun x => hh.induction (P := fun x => f x = f' x) (by rw [map_zero, map_zero])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy]) hf x

/-- The opposite of a coweight is a coweight. -/
theorem neg : IsCoweight (-h) := by
  rw [IsCoweight, eq_top_iff, ← hh]
  refine iSup_le fun q x hx => ?_
  refine Submodule.mem_iSup_of_mem (-q) (mem_charge.mpr ?_)
  rw [neg_lie, mem_charge.mp hx, Int.cast_neg, neg_smul]

/-- The linear map with prescribed values on the elements of each charge. -/
def glue {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ℤ → 𝔤 →ₗ[ℂ] M) : 𝔤 →ₗ[ℂ] M :=
  (DirectSum.toModule ℂ ℤ M fun q : ℤ => f q ∘ₗ
    (End.eigenspace (LieAlgebra.ad ℂ 𝔤 h) (q : ℂ)).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hh.isInternal).symm.toLinearMap

theorem glue_of_mem {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ℤ → 𝔤 →ₗ[ℂ] M) {q : ℤ} {x : 𝔤}
    (hx : ⁅h, x⁆ = (q : ℂ) • x) : hh.glue f x = f q x := by
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hh.isInternal).symm x =
      DirectSum.lof ℂ ℤ (fun q : ℤ => End.eigenspace (LieAlgebra.ad ℂ 𝔤 h) (q : ℂ)) q
        ⟨x, mem_charge.mpr hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (fun q : ℤ => End.eigenspace (LieAlgebra.ad ℂ 𝔤 h) (q : ℂ)) q
      ⟨x, mem_charge.mpr hx⟩).symm
  change DirectSum.toModule ℂ ℤ M _ ((LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
    hh.isInternal).symm x) = _
  rw [h1, DirectSum.toModule_lof]
  rfl

end IsCoweight

/-! ## §2  The spectral flow of a smooth module -/

namespace SmoothModule

variable {κ : LinearMap.BilinForm ℂ 𝔤} {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X]
  (A : SmoothModule κ k X) {h : 𝔤} (hh : IsCoweight h)

/-- The modes of the currents after the spectral flow. -/
def flowOp (n : ℤ) : 𝔤 →ₗ[ℂ] End ℂ X :=
  hh.glue (fun q => A.op (n + q)) +
    (if n = 0 then k else 0) • (κ h).smulRight (1 : End ℂ X)

/-- **The currents after the spectral flow**: for `[h, x] = q x`,
`x'₍ₙ₎ = x₍ₙ₊q₎ + δ_{n,0} k κ(h, x)`. -/
theorem flowOp_apply (n : ℤ) {q : ℤ} {x : 𝔤} (hx : ⁅h, x⁆ = (q : ℂ) • x) (u : X) :
    A.flowOp hh n x u = A.op (n + q) x u + (if n = 0 then k * κ h x else 0) • u := by
  rw [flowOp, LinearMap.add_apply, LinearMap.add_apply, hh.glue_of_mem _ hx, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      Module.End.one_apply, smul_smul]
  congr 2
  split_ifs
  · rfl
  · rw [zero_mul]

variable (hκ : κ.IsInvariant)

include hκ in
/-- The invariant form pairs opposite charges. -/
theorem form_of_charge {q : ℤ} {x : 𝔤} (hx : ⁅h, x⁆ = (q : ℂ) • x) (hq : q ≠ 0) : κ h x = 0 := by
  have h1 := hκ.invariant h h x
  rw [lie_self, map_zero, LinearMap.zero_apply, hx, map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (Int.cast_ne_zero.mpr hq)

/-- **The spectral flow of a smooth module** by a coweight `h`: the same space, with the currents
`x'₍ₙ₎ = x₍ₙ₊q₎ + δ_{n,0} k κ(h, x)` for `[h, x] = q x`. -/
def flow : SmoothModule κ k X where
  op := A.flowOp hh
  comm m n x y u := by
    refine hh.induction (P := fun x => A.flowOp hh m x (A.flowOp hh n y u) =
      A.flowOp hh n y (A.flowOp hh m x u) + A.flowOp hh (m + n) ⁅x, y⁆ u +
        (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • u) ?_ (fun x x' hx hx' => ?_)
      (fun q x hx => ?_) x
    · simp
    · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx', add_lie, map_add, map_add,
        LinearMap.add_apply, map_add, LinearMap.add_apply]
      split_ifs
      · module
      · module
    refine hh.induction (P := fun y => A.flowOp hh m x (A.flowOp hh n y u) =
      A.flowOp hh n y (A.flowOp hh m x u) + A.flowOp hh (m + n) ⁅x, y⁆ u +
        (if m + n = 0 then (m : ℂ) * k * κ x y else 0) • u) ?_ (fun y y' hy hy' => ?_)
      (fun q' y hy => ?_) y
    · simp
    · rw [map_add, LinearMap.add_apply, map_add, hy, hy', lie_add, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply]
      split_ifs
      · module
      · module
    have hxy : ⁅h, ⁅x, y⁆⁆ = ((q + q' : ℤ) : ℂ) • ⁅x, y⁆ := by
      rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Int.cast_add, add_smul]
    rw [A.flowOp_apply hh n hy, A.flowOp_apply hh m hx, A.flowOp_apply hh m hx,
      A.flowOp_apply hh n hy, A.flowOp_apply hh (m + n) hxy, map_add, map_smul, map_add, map_smul,
      A.comm]
    have h1 : κ h ⁅x, y⁆ = (q : ℂ) * κ x y := by
      rw [← hκ.invariant, hx, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h2 : m + q + (n + q') = m + n + (q + q') := by ring
    rw [h1, h2]
    by_cases hκ0 : κ x y = 0
    · simp only [hκ0, mul_zero, ite_self, zero_smul, add_zero]
      module
    · have h3 : q + q' = 0 := by
        have h4 : ((q + q' : ℤ) : ℂ) * κ x y = 0 := by
          have h5 := hκ.invariant x h y
          rw [← lie_skew, hx, hy, map_neg, LinearMap.neg_apply, map_smul, map_smul,
            LinearMap.smul_apply,
            smul_eq_mul, smul_eq_mul] at h5
          push_cast
          linear_combination -h5
        exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hκ0)
      rw [h3, add_zero]
      by_cases hmn : m + n = 0
      · rw [ite_eq_left hmn, ite_eq_left hmn, ite_eq_left hmn]
        push_cast
        module
      · rw [ite_eq_right hmn, ite_eq_right hmn, ite_eq_right hmn]
        module
  smooth x u := by
    refine hh.induction (P := fun x => ∃ N : ℤ, ∀ n : ℤ, N ≤ n → A.flowOp hh n x u = 0)
      ⟨0, fun n _ => by
      rw [map_zero, LinearMap.zero_apply]⟩ (fun x y hx hy => ?_) (fun q x hx => ?_) x
    · obtain ⟨N, hN⟩ := hx
      obtain ⟨N', hN'⟩ := hy
      exact ⟨max N N', fun n hn => by
        rw [map_add, LinearMap.add_apply, hN n ((le_max_left _ _).trans hn),
          hN' n ((le_max_right _ _).trans hn), add_zero]⟩
    · obtain ⟨N, hN⟩ := A.smooth x u
      refine ⟨max (N - q) 1, fun n hn => ?_⟩
      have h1 := (le_max_left _ _).trans hn
      have h2 := (le_max_right _ _).trans hn
      rw [A.flowOp_apply hh n hx, hN _ (by omega), ite_eq_right (by omega), zero_smul, add_zero]

theorem flow_op (n : ℤ) {q : ℤ} {x : 𝔤} (hx : ⁅h, x⁆ = (q : ℂ) • x) (u : X) :
    (A.flow hh hκ).op n x u = A.op (n + q) x u + (if n = 0 then k * κ h x else 0) • u :=
  A.flowOp_apply hh n hx u

/-- Two smooth modules with the same currents of each charge are equal. -/
theorem ext_of_charge {B : SmoothModule κ k X} (hh : IsCoweight h)
    (hAB : ∀ (n q : ℤ) (x : 𝔤), ⁅h, x⁆ = (q : ℂ) • x → ∀ u, A.op n x u = B.op n x u) : A = B :=
  SmoothModule.ext (funext fun n => hh.ext fun q x hx => LinearMap.ext fun u => hAB n q x hx u)

/-- **The spectral flows by opposite coweights are inverse to each other.** -/
theorem flow_neg_flow : (A.flow hh hκ).flow hh.neg hκ = A := by
  refine ext_of_charge _ hh fun n q x hx u => ?_
  have hx' : ⁅-h, x⁆ = ((-q : ℤ) : ℂ) • x := by rw [neg_lie, hx, Int.cast_neg, neg_smul]
  rw [flow_op _ _ hκ n hx', flow_op _ _ hκ _ hx, neg_add_cancel_right, map_neg, LinearMap.neg_apply]
  by_cases hq : q = 0
  · subst hq
    rw [neg_zero, add_zero]
    split_ifs
    · module
    · module
  · rw [form_of_charge hκ hx hq, neg_zero, mul_zero, ite_self, ite_self, zero_smul,
    add_zero, add_zero]

/-- The flow by `-h` followed by the flow by `h`. -/
theorem flow_flow_neg : (A.flow hh.neg hκ).flow hh hκ = A := by
  refine ext_of_charge _ hh fun n q x hx u => ?_
  have hx' : ⁅-h, x⁆ = ((-q : ℤ) : ℂ) • x := by rw [neg_lie, hx, Int.cast_neg, neg_smul]
  rw [flow_op _ _ hκ n hx, flow_op _ _ hκ _ hx', add_neg_cancel_right, map_neg, LinearMap.neg_apply]
  by_cases hq : q = 0
  · subst hq
    rw [add_zero]
    split_ifs
    · module
    · module
  · rw [form_of_charge hκ hx hq, neg_zero, mul_zero, ite_self, ite_self, zero_smul,
    add_zero, add_zero]

variable {X' : Type*} [AddCommGroup X'] [Module ℂ X'] {A} {B : SmoothModule κ k X'}

theorem homs_le_flow : A.homs B ≤ (A.flow hh hκ).homs (B.flow hh hκ) := fun f hf n x u => by
  refine hh.induction (P := fun x => f ((A.flow hh hκ).op n x u) = (B.flow hh hκ).op n x (f u))
    (by simp) (fun x y hx hy => ?_) (fun q x hx => ?_) x
  · rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy, LinearMap.add_apply]
  · rw [flow_op _ _ hκ n hx, flow_op _ _ hκ n hx, map_add, map_smul, hf]

/-- **The spectral flow does not change the homomorphisms.** -/
theorem homs_flow : (A.flow hh hκ).homs (B.flow hh hκ) = A.homs B := by
  refine le_antisymm ?_ (homs_le_flow hh hκ)
  have h1 := homs_le_flow (A := A.flow hh hκ) (B := B.flow hh hκ) hh.neg hκ
  rwa [A.flow_neg_flow, B.flow_neg_flow] at h1

/-- A subspace that is stable under the currents is stable under the currents of the spectral
flow. -/
theorem flow_stable {S : Submodule ℂ X} (hS : ∀ (n : ℤ) (x : 𝔤), ∀ u ∈ S, A.op n x u ∈ S) (n : ℤ)
    (x : 𝔤) (u : X) (hu : u ∈ S) : (A.flow hh hκ).op n x u ∈ S := by
  refine hh.induction (P := fun x => (A.flow hh hκ).op n x u ∈ S)
    (by rw [map_zero, LinearMap.zero_apply]; exact S.zero_mem) (fun x y hx hy => ?_)
    (fun q x hx => ?_) x
  · rw [map_add, LinearMap.add_apply]
    exact S.add_mem hx hy
  · rw [flow_op _ _ hκ n hx]
    exact S.add_mem (hS _ _ _ hu) (S.smul_mem _ hu)

end SmoothModule

/-! ## §3  The spectral flow of the vacuum module -/

section Vacuum

variable {κ : LinearMap.BilinForm ℂ 𝔤} (hκ : κ.IsInvariant) (k : ℂ) {h : 𝔤} (hh : IsCoweight h)

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (B : SmoothModule κ k X)

variable (h) in
/-- **The relations of the vacuum vector of the spectral flow**: the vectors on which the elements
`x ⊗ tⁿ` with `[h, x] = q x` and `n ≥ −q` act by zero, except for `n = 0`, where they act by the
scalar `k κ(h, x)`. -/
def flowVectors : Submodule ℂ X where
  carrier := {v | ∀ (n q : ℤ) (x : 𝔤), ⁅h, x⁆ = (q : ℂ) • x → 0 ≤ n + q →
    B.op n x v = (if n = 0 then k * κ h x else 0) • v}
  zero_mem' _ _ _ _ _ := by rw [map_zero, smul_zero]
  add_mem' hu hv n q x hx hn := by rw [map_add, hu n q x hx hn, hv n q x hx hn, smul_add]
  smul_mem' c _ hu n q x hx hn := by rw [map_smul, hu n q x hx hn, smul_comm]

theorem vacuumVectors_flow : (B.flow hh.neg hκ).vacuumVectors = flowVectors k h B := by
  ext v
  refine ⟨fun hv n q x hx hn => ?_, fun hv n x hn => ?_⟩
  · have hx' : ⁅-h, x⁆ = ((-q : ℤ) : ℂ) • x := by rw [neg_lie, hx, Int.cast_neg, neg_smul]
    have h1 := hv (n + q) x hn
    rw [SmoothModule.flow_op _ _ hκ _ hx', add_neg_cancel_right, map_neg, LinearMap.neg_apply] at h1
    rw [eq_neg_of_add_eq_zero_left h1, ← neg_smul]
    congr 1
    by_cases hq : q = 0
    · rw [hq, add_zero]
      split_ifs
      · ring
      · ring
    · rw [SmoothModule.form_of_charge hκ hx hq, neg_zero, mul_zero, ite_self, ite_self, neg_zero]
  · refine hh.induction (P := fun x => (B.flow hh.neg hκ).op n x v = 0)
      (by rw [map_zero, LinearMap.zero_apply])
      (fun x y hx hy => ?_) (fun q x hx => ?_) x
    · rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    · have hx' : ⁅-h, x⁆ = ((-q : ℤ) : ℂ) • x := by rw [neg_lie, hx, Int.cast_neg, neg_smul]
      rw [SmoothModule.flow_op _ _ hκ _ hx', hv _ q x hx (by omega), ← add_smul, map_neg,
        LinearMap.neg_apply]
      by_cases hq : q = 0
      · rw [hq, neg_zero, add_zero]
        split_ifs
        · rw [mul_neg, add_neg_cancel, zero_smul]
        · rw [add_zero, zero_smul]
      · rw [SmoothModule.form_of_charge hκ hx hq, neg_zero, mul_zero, ite_self, ite_self, add_zero,
          zero_smul]

/-- **The universal property of the spectral flow of the vacuum module**: the homomorphisms to a
smooth module `B` are the vectors of `B` with the relations of the vacuum vector, by the value on
the vacuum vector.  This is the universal property of the module induced from the character
`x ⊗ tⁿ ↦ δ_{n,0} k κ(h, x)` of the subalgebra `⊕_q 𝔤_q ⊗ t^{−q} ℂ[t]`, the conjugate of `𝔤[t]` by
`t^{−h}`. -/
def flowVacuumHomEquiv :
    ((vacuumSmooth hκ k).flow hh hκ).homs B ≃ₗ[ℂ] flowVectors k h B :=
  (LinearEquiv.ofEq _ _ (by
    conv_lhs => rw [← B.flow_flow_neg hh hκ]
    rw [SmoothModule.homs_flow])).trans
    ((vacuumHomEquiv hκ (B.flow hh.neg hκ)).trans (LinearEquiv.ofEq
      _ _ (vacuumVectors_flow hκ k hh B)))

theorem flowVacuumHomEquiv_apply (f : ((vacuumSmooth hκ k).flow hh hκ).homs B) :
    (flowVacuumHomEquiv hκ k hh B f : X) = f.1 (vacuumVector κ hκ k) := rfl

/-- The vacuum vector satisfies the relations. -/
theorem vacuum_mem_flowVectors :
    vacuumVector κ hκ k ∈ flowVectors k h ((vacuumSmooth hκ k).flow hh hκ) :=
  (flowVacuumHomEquiv hκ k hh _ ⟨LinearMap.id, fun _ _ _ => rfl⟩).2

end Vacuum

/-! ## §4  The spectral flow of weak modules of the affine vertex algebra -/

section Weak

variable [FiniteDimensional ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι]
  [DecidableEq ι] (D : LieData κ ι) {k : ℂ} (hk : k + D.h ≠ 0) {h : 𝔤} (hh : IsCoweight h)

include hh in
/-- **The current of a coweight has integral charges** in the affine vertex algebra. -/
theorem integralCharges_current :
    WeakModule.IntegralCharges (affineVOA D k hk) (currentState D k h) where
  weight := currentState_mem_grading D k h
  self := by
    have h1 := currentState_product D hk h h 0
    rwa [ite_eq_left rfl, lie_self, map_zero] at h1
  span := by
    refine affineVOA_generatedBy D hk _ ?_ ?_
    · refine Submodule.mem_iSup_of_mem 0 ?_
      rw [End.mem_eigenspace_iff, Int.cast_zero, zero_smul]
      exact ((affineVOA D k hk).creation (currentState D k h)).2 0 le_rfl
    · rintro _ ⟨x, rfl⟩ n u hu
      rw [currentState_smul]
      refine Submodule.iSup_induction _ (motive := fun u => (universal D k).op n x u ∈
        ⨆ q : ℤ, End.eigenspace (mode ((affineVOA D k hk).Y (currentState D k h)) 0) (q : ℂ)) hu
        (fun q' u hu => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
        fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv
      refine hh.induction (P := fun x => (universal D k).op n x u ∈
        ⨆ q : ℤ, End.eigenspace (mode ((affineVOA D k hk).Y (currentState D k h)) 0) (q : ℂ))
        (by rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _) (fun x y hx hy => by
          rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy) (fun q x hx => ?_) x
      refine Submodule.mem_iSup_of_mem (q' + q) ?_
      have h0 : ∀ v, mode ((affineVOA D k hk).Y (currentState D k h)) 0 v =
        (universal D k).op 0 h v :=
        currentState_smul D hk h 0
      rw [End.mem_eigenspace_iff, h0] at hu ⊢
      rw [(universal D k).comm, hu, hx, map_smul, map_smul, LinearMap.smul_apply, zero_add,
        Int.cast_zero,
        zero_mul, zero_mul, ite_self, zero_smul, add_zero, ← add_smul, Int.cast_add]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (A : SmoothModule κ k X)

/-- **The two definitions of the spectral flow agree**: the spectral flow of a weak module of the
affine vertex algebra by the current of a coweight, defined with Li's operator `Δ(z)`, is the module
with the currents `x'₍ₙ₎ = x₍ₙ₊q₎ + δ_{n,0} k κ(h, x)`. -/
theorem toWeakModule_flow : (A.toWeakModule D hk).flow (integralCharges_current D hk hh) =
    (A.flow hh D.invariant).toWeakModule D hk := by
  rw [← SmoothModule.toWeakModule_ofWeakModule D hk
    ((A.toWeakModule D hk).flow (integralCharges_current D hk hh))]
  congr 1
  refine SmoothModule.ext_of_charge _ hh fun n q x hx u => ?_
  rw [SmoothModule.ofWeakModule_op, SmoothModule.flow_op _ _ _ n hx]
  have hp := currentState_product D hk h x
  have hq : currentState D k x ∈
      End.eigenspace (mode ((affineVOA D k hk).Y (currentState D k h)) 0) (q : ℂ) := by
    have h1 := hp 0
    rw [ite_eq_left rfl, hx, map_smul] at h1
    exact End.mem_eigenspace_iff.mpr h1
  have hhigh : ∀ m : ℕ, mode ((affineVOA D k hk).Y (currentState D k h)) ((m : ℤ) + 2)
      (currentState D k x) = 0 := fun m => by
    have h1 := hp (m + 2)
    rwa [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_add, Nat.cast_ofNat] at h1
  have hone : mode ((affineVOA D k hk).Y (currentState D k h)) 1 (currentState D k x) =
      (k * κ h x) • (affineVOA D k hk).vacuum := by
    have h1 := hp 1
    rwa [ite_eq_right one_ne_zero, ite_eq_left rfl, Nat.cast_one] at h1
  by_cases hq0 : q = 0
  · subst hq0
    rw [WeakModule.flow_mode_of_current _ _ hq hone hhigh, A.toWeakModule_current, add_zero]
    split_ifs
    · rfl
    · rw [zero_smul]
  · rw [WeakModule.flow_mode_of_primary _ _ hq fun m => ?_, A.toWeakModule_current,
      SmoothModule.form_of_charge D.invariant hx hq0, mul_zero, ite_self, zero_smul, add_zero]
    rcases m with _ | m
    · rw [Nat.cast_zero, zero_add, hone, SmoothModule.form_of_charge D.invariant hx hq0, mul_zero,
        zero_smul]
    · have h1 := hhigh m
      rwa [show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by push_cast; ring]

/-- **The spectral flow of an irreducible module is irreducible.** -/
theorem flow_irreducible (hA : (A.toWeakModule D hk).IsIrreducible) :
    ((A.flow hh D.invariant).toWeakModule D hk).IsIrreducible := by
  rw [← toWeakModule_flow]
  exact hA.flow _

/-- **The energy of the spectral flow** is `L₀ + h₍₀₎ + k κ(h, h)/2`. -/
theorem flow_energy (u : X) : (A.flow hh D.invariant).energy D hk u =
    A.energy D hk u + A.op 0 h u + (k * κ h h / 2) • u := by
  have hω : ∀ m : ℕ, mode ((affineVOA D k hk).Y (currentState D k h)) m
      (affineVOA D k hk).conformalVector = if m = 1 then currentState D k h else 0 := fun m => by
    refine (currentState_smul D hk h m _).trans ?_
    refine (congrArg ((universal D k).op m h) (universal_sugawara D k)).trans ?_
    exact op_sugawara D (universal D k) hk h m
  have hp := currentState_product D hk h h
  have key := (A.toWeakModule D hk).flow_mode_conformal (integralCharges_current D hk hh)
    (c := k * κ h h) (by simpa using! hω 0) (by simpa using! hω 1)
    (fun m => by have := hω (m + 2); rwa [ite_eq_right (by omega), Nat.cast_add,
      Nat.cast_ofNat] at this)
    (by have := hp 1; rwa [ite_eq_right one_ne_zero, ite_eq_left rfl, Nat.cast_one] at this)
    (fun m => by
      have := hp (m + 2)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_add,
        Nat.cast_ofNat] at this) 1 u
  rw [toWeakModule_flow, ite_eq_left rfl, sub_self, A.toWeakModule_current] at key
  exact key

/-- The energy of the vacuum vector of the spectral flow of the vacuum module. -/
theorem flow_energy_vacuum : ((vacuumSmooth D.invariant k).flow hh D.invariant).energy D hk
    (vacuumVector κ D.invariant k) = (k * κ h h / 2) • vacuumVector κ D.invariant k := by
  have h0 : ∀ (n : ℤ) (x : 𝔤), 0 ≤ n →
      (vacuumSmooth D.invariant k).op n x (vacuumVector κ D.invariant k) = 0 := fun n x hn =>
    vacuum_pos_annihilate κ D.invariant k x n hn
  rw [flow_energy, SmoothModule.energy_primary D hk _ fun n hn x => h0 n x hn.le, h0 0 h le_rfl]
  simp only [h0 0 _ le_rfl, map_zero, Finset.sum_const_zero, smul_zero, zero_add]

end Weak

end

end VOA.AffineGeneral
