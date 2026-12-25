/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.ChevalleyInvolution
import VOA.Examples.MatrixSingularVectors

/-!
# Linear forms of a given weight and highest weight vectors

Let currents of `𝔰𝔩_n` at an irrational level act on a graded space `X`, with finite-dimensional
pieces and integral weights (`MatrixCurrent.IntegralGrading`), and let `ℓ` be a linear form on `X`
that vanishes on the images of the negative modes of the currents and of the zero modes of the
strictly lower triangular matrices, and that has the weight `μ` for the zero modes of the diagonal
matrices.

**Theorem** (`MatrixCurrent.IntegralGrading.eq_zero_of_highest`).  If `ℓ` vanishes on the highest
weight vectors of weight `μ`, then `ℓ = 0`.

Such a form is given by a highest weight vector of weight `μ` of a second module, with a pairing of
the two modules for which the currents are adjoint up to the Chevalley involution.  So the pairing
of the highest weight vectors of a weight in the two modules is nondegenerate if that of the modules
is (`MatrixCurrent.IntegralGrading.pairing_eq_zero`).

## The proof

A highest weight vector `h` of a weight `ξ` lies in a space of singular vectors that is stable under
the zero modes and on which `ℓ` vanishes: the span of the vectors obtained from `h` with the
lowering operators (`Action.IsHighest.exists_stable_ker`).  For `ξ = μ` one has `ℓ(h) = 0` by
assumption, and otherwise by the weights.  The words in the creation modes on these spaces span a
subspace that is stable under all currents and contains all highest weight vectors, so it is `X`
(`IntegralGrading.eq_top`).

## Main declarations

* `TypeAWeyl.Action.IsHighest.exists_stable_ker`.
* **`MatrixCurrent.IntegralGrading.eq_zero_of_highest`**,
  **`MatrixCurrent.IntegralGrading.pairing_eq_zero`**.
-/

namespace VOA

open Module (End)

noncomputable section

namespace TypeAWeyl.Action

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Action n M}

/-- **A linear form that vanishes on the images of the lowering operators** and on a highest weight
vector vanishes on a stable subspace that contains this vector. -/
theorem IsHighest.exists_stable_ker {w : Fin n → ℤ} {v : M} (hv : A.IsHighest w v)
    {G : Submodule ℂ M} (hG : A.Stable G) (hvG : v ∈ G) {ℓ : M →ₗ[ℂ] ℂ} (h0 : ℓ v = 0)
    (hℓ : ∀ i j, j < i → ∀ x ∈ G, ℓ (A.E i j x) = 0) :
    ∃ T : Submodule ℂ M, A.Stable T ∧ v ∈ T ∧ T ≤ G ∧ T ≤ LinearMap.ker ℓ := by
  have hle : ⨆ u, A.reverse.raised (w ∘ Fin.rev) v u ≤ G := iSup_raised_le hG.reverse hvG
  refine ⟨⨆ u, A.reverse.raised (w ∘ Fin.rev) v u, fun i j f hf => ?_, ?_, hle, ?_⟩
  · have h := stable_iSup_raised hv.reverse i.rev j.rev f hf
    rwa [reverse_E, Fin.rev_rev, Fin.rev_rev] at h
  · exact Submodule.mem_iSup_of_mem (w ∘ Fin.rev) (Submodule.subset_span Raised.base)
  · refine iSup_le fun u => Submodule.span_le.mpr fun x hx => ?_
    cases hx with
    | base => exact h0
    | @step u x i j hij hx =>
      exact hℓ i.rev j.rev (Fin.rev_lt_rev.mpr hij) x
        (hle (Submodule.mem_iSup_of_mem u (Submodule.subset_span hx)))

end TypeAWeyl.Action

namespace AffineGeneral.MatrixCurrent

open LieAlgebra.SpecialLinear VacuumCurrents TypeAWeyl

variable {n : ℕ} [NeZero n] {k : ℂ} {X : Type*} [AddCommGroup X] [Module ℂ X] {v₀ : X}
  {A : VacuumCurrents (form (Fin n)) k v₀}

/-- A subspace that is stable under the zero modes of the matrix units is stable under all zero
modes. -/
theorem zero_mode_mem_of_stable {T : Submodule ℂ X} (hT : (matrixAction A).Stable T)
    (x : sl (Fin n) ℂ) {u : X} (hu : u ∈ T) : A.op 0 x u ∈ T := by
  rw [← proj_sl x, ← expand x.val, map_sum, map_sum, LinearMap.sum_apply]
  refine T.sum_mem fun p _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact T.smul_mem _ (hT p.1 p.2 u hu)

variable [Nontrivial (Fin n)] {G : ℕ → Submodule ℂ X}

/-- **A linear form of weight `μ` is determined by its values on the highest weight vectors of
weight `μ`**, at an irrational level: let `ℓ` vanish on the images of the negative modes and of the
zero modes of the strictly lower triangular matrices, and let it have the weight `μ`.  If it
vanishes on the highest weight vectors of weight `μ`, it is zero. -/
theorem IntegralGrading.eq_zero_of_highest (h : IntegralGrading A G)
    (hirr : ∀ q : ℚ, k ≠ q) {ℓ : X →ₗ[ℂ] ℂ} {μ : Fin n → ℤ}
    (hneg : ∀ m : ℤ, m < 0 → ∀ x u, ℓ (A.op m x u) = 0)
    (hlow : ∀ i j, j < i → ∀ u, ℓ (A.op 0 (matrixRoot i j) u) = 0)
    (hwt : ∀ t u, ℓ (A.op 0 (axis t) u) = ((μ t : ℂ) - mean μ) * ℓ u)
    (h0 : ∀ u ∈ highest A μ, ℓ u = 0) : ℓ = 0 := by
  -- the largest space of singular vectors that is stable under the zero modes and killed by `ℓ`
  let 𝒮 : Set (Submodule ℂ X) :=
    {T | T ≤ singular A ∧ (∀ x, ∀ u ∈ T, A.op 0 x u ∈ T) ∧ T ≤ LinearMap.ker ℓ}
  have hS1 : sSup 𝒮 ≤ singular A := sSup_le fun T hT => hT.1
  have hS2 : ∀ x, ∀ u ∈ sSup 𝒮, A.op 0 x u ∈ sSup 𝒮 := fun x =>
    (sSup_le fun T hT u hu => (le_sSup hT) (hT.2.1 x u hu) :
      sSup 𝒮 ≤ (sSup 𝒮).comap (A.op 0 x))
  have hS3 : sSup 𝒮 ≤ LinearMap.ker ℓ := sSup_le fun T hT => hT.2.2
  have hS4 : ∀ ξ : Fin n → ℤ, highest A ξ ≤ sSup 𝒮 := by
    intro ξ u hu
    have hu0 : ℓ u = 0 := by
      by_cases hξ : ∀ t, (ξ t : ℂ) - mean ξ = (μ t : ℂ) - mean μ
      · exact h0 u ⟨hu.1, hu.2.1, fun t => (hu.2.2 t).trans (by rw [hξ t])⟩
      · obtain ⟨t, ht⟩ := not_forall.mp hξ
        have h1 := hwt t u
        rw [hu.2.2 t, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr ht)
    have hst : ((matrixAction A).shift (mean ξ)).Stable (singular A) :=
      (stable_shift _).mpr fun i j v hv => singular_zero_mode hv _
    obtain ⟨T, hT, huT, hTs, hTl⟩ := (isHighest_of_mem_highest hu).exists_stable_ker hst hu.1 hu0
      fun i j hij x _ => by
        rw [Action.shift_E, ite_eq_right hij.ne', zero_smul, add_zero]
        exact hlow i j hij x
    have hT𝒮 : T ∈ 𝒮 :=
      ⟨hTs, fun x v hv => zero_mode_mem_of_stable ((stable_shift _).mp hT) x hv, hTl⟩
    exact le_sSup hT𝒮 huT
  -- the words in the creation modes on this space
  let P : Submodule ℂ X := Submodule.span ℂ
    {x | ∃ (l : List (sl (Fin n) ℂ × ℕ)), ∃ u ∈ sSup 𝒮, x = (creations A).creWord l u}
  have hP0 : sSup 𝒮 ≤ P := fun u hu => Submodule.subset_span ⟨[], u, hu, rfl⟩
  have hP1 : ∀ (m : ℕ) x, ∀ u ∈ P, A.op (-(m : ℤ) - 1) x u ∈ P := fun m x u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨l, u, hu, rfl⟩ := hu
      exact Submodule.subset_span ⟨(x, m) :: l, u, hu, rfl⟩
    | zero => rw [map_zero]; exact P.zero_mem
    | add u v _ _ hu hv => rw [map_add]; exact P.add_mem hu hv
    | smul a u _ hu => rw [map_smul]; exact P.smul_mem a hu
  have hP : P = ⊤ := h.eq_top hirr (fun m x u hu => by
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨l, u, hu, rfl⟩ := hu
        exact (op_creWord_mem hS1 hS2 hP0 hP1 l u hu).2 m x
      | zero => rw [map_zero]; exact P.zero_mem
      | add u v _ _ hu hv => rw [map_add]; exact P.add_mem hu hv
      | smul a u _ hu => rw [map_smul]; exact P.smul_mem a hu)
    fun ξ _ => (hS4 ξ).trans hP0
  refine LinearMap.ker_eq_top.mp (eq_top_iff.mpr (hP.ge.trans (Submodule.span_le.mpr ?_)))
  rintro _ ⟨l, u, hu, rfl⟩
  cases l with
  | nil => exact hS3 hu
  | cons a l => exact hneg _ (by omega) a.1 _

/-- **Contravariant pairings are nondegenerate on the highest weight vectors**, at an irrational
level: let `Q` be a pairing of a space `Y` with `X` for which the currents are adjoint up to the
Chevalley involution.  If a highest weight vector `U` of weight `μ` of `Y` pairs to zero with the
highest weight vectors of weight `μ` of `X`, it pairs to zero with all vectors of `X`. -/
theorem IntegralGrading.pairing_eq_zero (h : IntegralGrading A G)
    (hirr : ∀ q : ℚ, k ≠ q) {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {l : ℂ} {y₀ : Y}
    {A' : VacuumCurrents (form (Fin n)) l y₀} {Q : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ}
    (hQ : ∀ (m : ℤ) x u v, Q (A'.op m x u) v = -Q u (A.op (-m) (chevalley _ x) v)) {μ : Fin n → ℤ}
    {U : Y} (hU : U ∈ highest A' μ) (h0 : ∀ v ∈ highest A μ, Q U v = 0) : Q U = 0 := by
  -- the adjoint of a current
  have hadj : ∀ (m : ℤ) x v, Q U (A.op m x v) = -Q (A'.op (-m) (chevalley _ x) U) v :=
    fun m x v => by rw [hQ, neg_neg, neg_neg, chevalley_chevalley]
  refine h.eq_zero_of_highest (μ := μ) hirr (fun m hm x v => ?_) (fun i j hij v => ?_)
    (fun t v => ?_) h0
  · rw [hadj, hU.1 (-m) (by omega), map_zero, LinearMap.zero_apply, neg_zero]
  · rw [hadj, neg_zero, chevalley_root, map_neg, LinearMap.neg_apply, hU.2.1 j i hij 0 le_rfl,
      neg_zero, map_zero, LinearMap.zero_apply, neg_zero]
  · rw [hadj, neg_zero, chevalley_axis, map_neg, LinearMap.neg_apply, hU.2.2 t, map_neg,
      LinearMap.neg_apply, neg_neg, map_smul, LinearMap.smul_apply, smul_eq_mul]

end AffineGeneral.MatrixCurrent

end

end VOA
