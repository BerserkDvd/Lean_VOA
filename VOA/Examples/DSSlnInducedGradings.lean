/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedCohomology
import VOA.Examples.DSSlnShiftedKernel

/-!
# Gradings on the complex of an induced module

Let `I` be an induced module of the complex of `𝔰𝔩_N` with the bottom `E` (`Examples.DSSlnInduced`).
Its hatted span consists of the vectors `R f v`, `f ∈ E`, with `v` in the span of the monomials in
the hatted currents of the lower triangular matrices and the ghosts `c`.  An operator that is
shifted by the creation modes in the same way on the complexes of the algebra and of the module acts
on `R f v` as on `v`, plus its value on `f` (`Induced.shift_R`, `Induced.shift_R₃`).  This applies
to the depth (`Induced.Dρ_R`), to the energy (`Induced.om_R`), and to the energy plus the weight of
the coweight that the differential with a shifted character preserves
(`Induced.WeightBasis.flowDeg_R`).

A *weight basis* of the bottom (`Induced.WeightBasis`) is a basis of vectors on which the depth and
the weight of this coweight take the values `c₀ + δ_j` and `c₁ + ε_j` with natural numbers `δ_j`,
`ε_j`.

## Main declarations

* `Induced.shift_R`, `Induced.Dρ_R`, `Induced.stress`, `Induced.om_R`.
* `Induced.exists_components`, `Induced.components_eq_zero`, `Induced.components_killed`.
* `Induced.R_op₃`, `Induced.shift_R₃`, **`Induced.WeightBasis`**, `WeightBasis.flowDeg_R`.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)
open scoped TensorProduct

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §1  Gradings -/

/-- **Operators that are shifted by the creation modes** in the same way on the two complexes: on
the vectors `R f v` they are the sum of the operator on `v` and of its value on the bottom vector
`f`. -/
theorem shift_R {Z₀ : End ℂ M₀} {Z : End ℂ M} {δ : Sp N × ℕ → ℂ}
    (h₀ : ∀ x, Shift Z₀ (op W₀ D₀.gen₂ x) (δ x)) (h : ∀ x, Shift Z (op W D.gen₂ x) (δ x))
    (hvac : Z₀ W₀.vacuum = 0) {f : E} {c : ℂ} (hbot : Z (I.bot f) = c • I.bot f) {v : M₀}
    (hv : v ∈ D₀.hatSpan) : Z (I.R f v) = I.R f (Z₀ v) + c • I.R f v := by
  refine Submodule.span_induction (p := fun v _ => Z (I.R f v) = I.R f (Z₀ v) + c • I.R f v)
    ?_ ?_ ?_ ?_ (D₀.hatSpan_le_span_st hv)
  · rintro _ ⟨w, rfl⟩
    induction w with
    | nil =>
      rw [st_nil, hvac, map_zero, zero_add]
      exact hbot
    | cons x w ih =>
      rw [st_cons, I.R_op, h x, ih, h₀ x, map_add, map_add, map_smul, map_smul, I.R_op, I.R_op]
      abel
  · simp only [map_zero, smul_zero, add_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]
    abel
  · intro r a _ ha
    rw [map_smul, map_smul, ha, map_smul, map_smul, smul_add, smul_comm c r]

/-- The principal grading on the vectors `R f v`. -/
theorem Dρ_R {f : E} {c : ℂ} (hf : ∑ t : Fin N, (t.val : ℂ) • I.e t t f = c • f) {v : M₀}
    (hv : v ∈ D₀.hatSpan) : D.Dρ (I.R f v) = I.R f (D₀.Dρ v) + c • I.R f v := by
  refine I.shift_R D₀.shift_op D.shift_op D₀.Dρ_vacuum ?_ hv
  rw [Dρ_eq_sum]
  have h : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (I.bot f) = I.bot (I.e t t f) := fun t => by
    have h1 := I.Jhat_bot t t 0 f
    rwa [Nat.cast_zero, ite_eq_left rfl] at h1
  simp only [h]
  have h2 := congrArg (I.R.flip W₀.vacuum) hf
  simp only [map_sum, map_smul, LinearMap.flip_apply] at h2
  exact h2

/-- A stress tensor for the currents of the algebra gives one for those of the extension. -/
theorem stress {S₀ : M₀} (hS : D₀.Stress S₀) : D.Stress (I.ι S₀) where
  even := I.ι_parity 0 _ hS.even
  J_S r s j := by
    rw [← I.ι_J, ← I.ι_mode, hS.J_S]
    split_ifs
    · rfl
    · exact map_zero _
  b_S r s j := by rw [← I.ι_b, ← I.ι_mode, hS.b_S, map_zero]
  c_S r s j := by rw [← I.ι_c, ← I.ι_mode, hS.c_S, map_zero]

/-- The energy on the vectors `R f v`, if the stress tensor of the currents is a scalar on `f`. -/
theorem om_R {S₀ : M₀} (hS : D₀.Stress S₀) {f : E} {c : ℂ}
    (hf : mode (W.Y (I.ι S₀)) 1 (I.bot f) = c • I.bot f) {v : M₀} (hv : v ∈ D₀.hatSpan) :
    mode (W.Y (D.om (I.ι S₀))) 1 (I.R f v) =
      I.R f (mode (W₀.Y (D₀.om S₀)) 1 v) + c • I.R f v := by
  refine I.shift_R hS.shift_om_op (I.stress hS).shift_om_op ((W₀.creation _).2 1 zero_le_one) ?_ hv
  have h1 : I.ι D₀.Gst = D.Gst := by
    have h2 : ∀ r s, I.ι (D₀.B r s (D₀.H.T (D₀.c r s))) = D.B r s (D.H.T (D.c r s)) := fun r s => by
      rw [B, I.ι_mode, I.ι_b, I.ι_T, I.ι_c]
    simp only [Gst, map_neg, map_sum, h2]
  have h3 : mode (W.Y D.Gst) 1 (I.bot f) = 0 := by
    rw [bot, ← h1, ← I.mem_full.mp (I.Gst_mem_full f), (W₀.creation _).2 1 zero_le_one, map_zero]
  rw [om, map_add, mode_add, LinearMap.add_apply, hf, h3, add_zero]

/-! ## §2  The components on the bottom -/

variable {J : Type*} [Fintype J] (b : Module.Basis J ℂ E)

/-- The components of a vector of the span on the bottom. -/
theorem exists_components {y : M} (hy : y ∈ I.hatX) :
    ∃ v : J → M₀, (∀ j, v j ∈ D₀.hatSpan) ∧ ∑ j, I.R (b j) (v j) = y := by
  refine Submodule.iSup_induction _ (motive := fun y => ∃ v : J → M₀, (∀ j, v j ∈ D₀.hatSpan) ∧
    ∑ j, I.R (b j) (v j) = y) hy (fun f x hx => ?_) ⟨0, fun _ => Submodule.zero_mem _, by simp⟩ ?_
  · obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨fun j => b.repr f j • v, fun j => Submodule.smul_mem _ _ hv, by
      rw [I.R_eq_sum b]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _⟩
  · rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨fun j => v j + w j, fun j => Submodule.add_mem _ (hv j) (hw j), by
      simp only [map_add, Finset.sum_add_distrib]⟩

/-- The components are unique. -/
theorem components_eq_zero {v : J → M₀} (h : ∑ j, I.R (b j) (v j) = 0) (j : J) : v j = 0 := by
  classical
  have h1 : TensorProduct.lift I.R (∑ j, b j ⊗ₜ[ℂ] v j) = 0 := by
    simp only [map_sum, TensorProduct.lift.tmul]
    exact h
  have h2 : ∑ j, b j ⊗ₜ[ℂ] v j = 0 := I.R_injective (by rw [h1, map_zero])
  have h3 := congrArg (TensorProduct.lid ℂ M₀ ∘ (b.coord j).rTensor M₀) h2
  simp only [Function.comp_apply, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    Module.Basis.coord_apply, Module.Basis.repr_self, map_zero] at h3
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [Finsupp.single_eq_of_ne hij.symm, zero_smul])
    (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, one_smul] at h3
  exact h3

/-- Let an operator act on the vectors `R (b j) v` through operators `T₀ j` on `v`.  If it kills a
vector, the operators `T₀ j` kill its components. -/
theorem components_killed {T : End ℂ M} {T₀ : J → End ℂ M₀}
    (hT : ∀ j, ∀ x ∈ D₀.hatSpan, T (I.R (b j) x) = I.R (b j) (T₀ j x)) {v : J → M₀}
    (hv : ∀ j, v j ∈ D₀.hatSpan) (h : T (∑ j, I.R (b j) (v j)) = 0) (j : J) : T₀ j (v j) = 0 := by
  refine I.components_eq_zero b (v := fun j => T₀ j (v j)) ?_ j
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun j _ => (hT j _ (hv j)).symm

/-! ## §3  The letters of a shifted character -/

/-- The creation modes of the hatted currents and of the ghosts `c` commute with `R f`. -/
theorem R_op₃ (f : E) (x : Sp N × ℕ) (v : M₀) :
    I.R f (op W₀ D₀.gen₃ x v) = op W D.gen₃ x (I.R f v) := by
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ => rw [D₀.op_e₃, D.op_e₃, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | b γ => rw [D₀.op_b₃, D.op_b₃, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | x γ => exact I.R_Jhat f _ _ n v
  | c γ => exact I.R_c f _ _ _ v
  | p d => exact I.R_Jhat f _ _ n v

/-- **Operators that are shifted by the creation modes** of the hatted currents and of the ghosts
`c` in the same way on the two complexes. -/
theorem shift_R₃ (hF : D₀.Free) {Z₀ : End ℂ M₀} {Z : End ℂ M} {δ : Sp N × ℕ → ℂ}
    (h₀ : ∀ x, Shift Z₀ (op W₀ D₀.gen₃ x) (δ x)) (h : ∀ x, Shift Z (op W D.gen₃ x) (δ x))
    (hvac : Z₀ W₀.vacuum = 0) {f : E} {c : ℂ} (hbot : Z (I.bot f) = c • I.bot f) {v : M₀}
    (hv : v ∈ D₀.hatSpan) : Z (I.R f v) = I.R f (Z₀ v) + c • I.R f v := by
  obtain ⟨ρ, hρ⟩ := D₀.mem_F₃ hF.trace hv
  refine Submodule.span_induction (p := fun v _ => Z (I.R f v) = I.R f (Z₀ v) + c • I.R f v)
    ?_ ?_ ?_ ?_ hρ
  · rintro _ ⟨w, -, rfl⟩
    induction w with
    | nil =>
      rw [st_nil, hvac, map_zero, zero_add]
      exact hbot
    | cons x w ih =>
      rw [st_cons, I.R_op₃, h x, ih, h₀ x, map_add, map_add, map_smul, map_smul, I.R_op₃, I.R_op₃]
      abel
  · simp only [map_zero, smul_zero, add_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]
    abel
  · intro r a _ ha
    rw [map_smul, map_smul, ha, map_smul, map_smul, smul_add, smul_comm c r]

variable {b} {σ : Fin N → ℕ} {S₀ : M₀} {e₀ c₀ c₁ : ℂ} {δ ε : J → ℕ}

variable (b σ S₀ e₀ c₀ c₁ δ ε) in
/-- **A weight basis of the bottom**: the stress tensor of the currents is the scalar `e₀` on the
bottom, and the basis consists of eigenvectors of the depth, with the eigenvalues `c₀ + δ_j`, and of
the coweight of the grading that the differential preserves, with the eigenvalues `c₁ + ε_j`. -/
structure WeightBasis : Prop where
  energy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f
  depth : ∀ j, ∑ t : Fin N, (t.val : ℂ) • I.e t t (b j) = (c₀ + δ j) • b j
  flow : ∀ j, ∑ t : Fin N, (flowHt σ t.val : ℂ) • I.e t t (b j) = (c₁ + ε j) • b j

namespace WeightBasis

variable {I} (H : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε)

include H

omit [Fintype J] in
/-- The depth of the vectors `R (b j) v`. -/
theorem Dρ_R (j : J) {v : M₀} (hv : v ∈ D₀.hatSpan) :
    (D.Dρ - c₀ • 1) (I.R (b j) v) = I.R (b j) ((D₀.Dρ + (δ j : ℂ) • 1) v) := by
  rw [LinearMap.sub_apply, I.Dρ_R (H.depth j) hv, LinearMap.add_apply, map_add,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply,
    map_smul]
  module

omit [Fintype J] in
/-- **The energy plus the weight** of the vectors `R (b j) v`. -/
theorem flowDeg_R (hF : D₀.Free) (hS : D₀.Stress S₀) (j : J) {v : M₀} (hv : v ∈ D₀.hatSpan) :
    (D.flowDeg σ (I.ι S₀) - (e₀ + c₁) • 1) (I.R (b j) v) =
      I.R (b j) ((D₀.flowDeg σ S₀ + (ε j : ℂ) • 1) v) := by
  have h1 : D.flowDeg σ (I.ι S₀) (I.bot (b j)) = (e₀ + c₁ + ε j) • I.bot (b j) := by
    have h2 := I.om_R hS (H.energy (b j)) D₀.vacuum_mem_hatSpan
    rw [(W₀.creation _).2 1 zero_le_one, map_zero, zero_add] at h2
    have h3 : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) 0 (I.bot (b j)) = I.bot (I.e t t (b j)) :=
      fun t => by
        have h1 := I.Jhat_bot t t 0 (b j)
        rwa [Nat.cast_zero, ite_eq_left rfl] at h1
    have h4 := congrArg (I.R.flip W₀.vacuum) (H.flow j)
    simp only [map_sum, map_smul, LinearMap.flip_apply] at h4
    rw [Data.flowDeg, LinearMap.add_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, h3]
    change mode (W.Y (D.om (I.ι S₀))) 1 (I.R (b j) W₀.vacuum) +
      ∑ t : Fin N, (flowHt σ t.val : ℂ) • I.R (I.e t t (b j)) W₀.vacuum = _
    rw [h2, h4]
    change _ = _ • I.R (b j) W₀.vacuum
    module
  rw [LinearMap.sub_apply, I.shift_R₃ hF (hS.shift_flowDeg_op σ) ((I.stress hS).shift_flowDeg_op σ)
    (D₀.flowDeg_vacuum σ S₀) h1 hv, LinearMap.add_apply, map_add, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_smul]
  module

end WeightBasis

end Data.Induced

end

end VOA.DSSln
