/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Representation.MatrixWeightBasis

/-!
# Highest weight vectors in a tensor product

Let the matrix units `E_ij` of `𝔤𝔩_n` act on two spaces `M`, `M'`.  They act on `M ⊗ M'` by
`E_ij ⊗ 1 + 1 ⊗ E_ij` (`Action.tensor`).  For a subspace `G` of `M'` let `M ⊗ G` be its image in
`M ⊗ M'` (`Action.tensorRange`).

**Theorem** (`Action.Irreducible.finrank_highest_tensor`).  Let `M` be irreducible and
finite-dimensional with the highest weight `λ`, let `G` be stable and finite-dimensional, and let
`μ` be a dominant weight.  The number of linearly independent highest weight vectors of weight `μ`
in `M ⊗ G` is

  `∑_τ sgn(τ) dim G[μ + ρ − (λ + ρ)∘τ]`,  `ρ = −(0, 1, …, n − 1)`,

with the weight spaces `G[ξ]` of `G`.

The proof: Weyl's formula (`Representation.MatrixWeylMultiplicity`) gives the number as an
alternating sum of the dimensions of the weight spaces of `M ⊗ G`; these are sums over a weight
basis of `M` (`Action.finrank_space_tensor`), and the character of `M`
(`Action.Irreducible.sum_character_fun`) gives the result.

## Main declarations

* `Action.tensor`, `Action.tensorRange`, `Action.Stable.tensorRange`,
  `Action.mem_tensorRange_eigenspace`.
* `Action.finrank_space_tensor`.
* **`Action.Irreducible.finrank_highest_tensor`**.
-/

namespace VOA.TypeAWeyl.Action

open Finset Equiv
open Module (End finrank)
open scoped TensorProduct

noncomputable section

variable {n : ℕ} {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- **The tensor product** of two actions of the matrix units. -/
def tensor (A : Action n M) (A' : Action n M') : Action n (M ⊗[ℂ] M') where
  E i j := (A.E i j).rTensor M' + (A'.E i j).lTensor M
  comm i j k l v := by
    induction v with
    | add u v hu hv =>
      simp only [map_add, hu, hv]
      split_ifs <;> abel
    | tmul x y =>
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add]
      rw [A.comm i j k l x, A'.comm i j k l y]
      split_ifs <;> simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_zero, zero_sub, add_zero,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg] <;> abel

theorem tensor_E_tmul (A : Action n M) (A' : Action n M') (i j : Fin n) (x : M) (y : M') :
    (A.tensor A').E i j (x ⊗ₜ[ℂ] y) = A.E i j x ⊗ₜ y + x ⊗ₜ A'.E i j y := rfl

variable (M) in
/-- **The tensors with the second factor in a subspace.** -/
def tensorRange (G : Submodule ℂ M') : Submodule ℂ (M ⊗[ℂ] M') :=
  LinearMap.range (G.subtype.lTensor M)

instance [FiniteDimensional ℂ M] (G : Submodule ℂ M') [FiniteDimensional ℂ G] :
    FiniteDimensional ℂ (tensorRange M G) :=
  inferInstanceAs (FiniteDimensional ℂ (LinearMap.range (G.subtype.lTensor M)))

theorem tmul_mem_tensorRange {G : Submodule ℂ M'} (x : M) {y : M'} (hy : y ∈ G) :
    x ⊗ₜ[ℂ] y ∈ tensorRange M G := ⟨x ⊗ₜ ⟨y, hy⟩, rfl⟩

theorem tensorRange_le {G : Submodule ℂ M'} {P : Submodule ℂ (M ⊗[ℂ] M')}
    (h : ∀ x : M, ∀ y ∈ G, x ⊗ₜ[ℂ] y ∈ P) : tensorRange M G ≤ P := by
  rintro _ ⟨s, rfl⟩
  induction s with
  | add s s' hs hs' => rw [map_add]; exact P.add_mem hs hs'
  | tmul x y => exact h x y.1 y.2

theorem Stable.tensorRange (A : Action n M) {A' : Action n M'} {G : Submodule ℂ M'}
    (hG : A'.Stable G) : (A.tensor A').Stable (tensorRange M G) := fun i j v hv =>
  tensorRange_le (P := (Action.tensorRange M G).comap ((A.tensor A').E i j)) (fun x y hy => by
    rw [Submodule.mem_comap, tensor_E_tmul]
    exact Submodule.add_mem _ (tmul_mem_tensorRange _ hy) (tmul_mem_tensorRange _ (hG i j y hy))) hv

section Basis

variable {J : Type*} (b : Module.Basis J ℂ M)

/-- The coordinates of a tensor in a basis of the first factor. -/
def coordL (j : J) : M ⊗[ℂ] M' →ₗ[ℂ] M' :=
  (TensorProduct.lid ℂ M').toLinearMap ∘ₗ (b.coord j).rTensor M'

theorem coordL_tmul (j : J) (x : M) (y : M') : coordL b j (x ⊗ₜ[ℂ] y) = b.repr x j • y := by
  rw [coordL, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  exact TensorProduct.lid_tmul _ _

theorem sum_coordL [Fintype J] (t : M ⊗[ℂ] M') : ∑ j, b j ⊗ₜ[ℂ] coordL b j t = t := by
  induction t with
  | add t t' h h' =>
    simp only [map_add, TensorProduct.tmul_add, sum_add_distrib, h, h']
  | tmul x y =>
    have h1 : ∀ j, b j ⊗ₜ[ℂ] coordL b j (x ⊗ₜ[ℂ] y) = (b.repr x j • b j) ⊗ₜ[ℂ] y := fun j => by
      rw [coordL_tmul, TensorProduct.smul_tmul]
    rw [sum_congr rfl fun j _ => h1 j, ← TensorProduct.sum_tmul, b.sum_repr]

theorem coordL_sum [Fintype J] (y : J → M') (j : J) : coordL b j (∑ i, b i ⊗ₜ[ℂ] y i) = y j := by
  rw [map_sum, sum_eq_single j]
  · rw [coordL_tmul, b.repr_self, Finsupp.single_eq_same, one_smul]
  · intro i _ hij
    rw [coordL_tmul, b.repr_self, Finsupp.single_eq_of_ne' hij, zero_smul]
  · exact fun h => absurd (mem_univ j) h

theorem coordL_mem {G : Submodule ℂ M'} {t : M ⊗[ℂ] M'} (ht : t ∈ tensorRange M G) (j : J) :
    coordL b j t ∈ G :=
  tensorRange_le (P := G.comap (coordL b j)) (fun x y hy => by
    rw [Submodule.mem_comap, coordL_tmul]
    exact G.smul_mem _ hy) ht

theorem coordL_lTensor (T : End ℂ M') (t : M ⊗[ℂ] M') (j : J) :
    coordL b j (T.lTensor M t) = T (coordL b j t) := by
  induction t with
  | add t t' h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul x y => rw [LinearMap.lTensor_tmul, coordL_tmul, coordL_tmul, map_smul]

/-- The tensors with the second factor in an eigenspace are the eigenvectors. -/
theorem mem_tensorRange_eigenspace [FiniteDimensional ℂ M] {T : End ℂ M'} {a : ℂ}
    {t : M ⊗[ℂ] M'} : t ∈ tensorRange M (T.eigenspace a) ↔ T.lTensor M t = a • t := by
  constructor
  · intro ht
    refine End.mem_eigenspace_iff.mp (tensorRange_le (P := End.eigenspace (T.lTensor M) a)
      (fun x y hy => End.mem_eigenspace_iff.mpr ?_) ht)
    rw [LinearMap.lTensor_tmul, End.mem_eigenspace_iff.mp hy, TensorProduct.tmul_smul]
  · intro h
    have hb := Module.finBasis ℂ M
    rw [← sum_coordL hb t]
    refine Submodule.sum_mem _ fun j _ => tmul_mem_tensorRange _ (End.mem_eigenspace_iff.mpr ?_)
    rw [← coordL_lTensor, h, map_smul]

variable {b} {A : Action n M} {A' : Action n M'} {η : J → Fin n → ℤ}
  (hη : ∀ j, b j ∈ A.space ⊤ (η j))

include hη in
theorem coordL_E (i : Fin n) (t : M ⊗[ℂ] M') (j : J) :
    coordL b j ((A.tensor A').E i i t) = (η j i : ℂ) • coordL b j t + A'.E i i (coordL b j t) := by
  have h1 : ∀ x : M, b.repr (A.E i i x) j = (η j i : ℂ) * b.repr x j := fun x => by
    have h2 : (b.coord j) ∘ₗ A.E i i = (η j i : ℂ) • b.coord j := b.ext fun l => by
      rw [LinearMap.comp_apply, (hη l).2 i, map_smul, LinearMap.smul_apply, b.coord_apply,
        b.repr_self, smul_eq_mul, smul_eq_mul]
      by_cases h : l = j
      · rw [h]
      · rw [Finsupp.single_eq_of_ne' h, mul_zero, mul_zero]
    exact LinearMap.congr_fun h2 x
  induction t with
  | add t t' h h' => simp only [map_add, h, h', smul_add]; abel
  | tmul x y =>
    rw [tensor_E_tmul, map_add, coordL_tmul, coordL_tmul, coordL_tmul, h1, map_smul, mul_smul]

include hη in
theorem mem_space_tensor [Finite J] {G : Submodule ℂ M'} {x : Fin n → ℤ} {t : M ⊗[ℂ] M'} :
    t ∈ (A.tensor A').space (tensorRange M G) x ↔ ∀ j, coordL b j t ∈ A'.space G (x - η j) := by
  have := Fintype.ofFinite J
  constructor
  · intro ht j
    refine ⟨coordL_mem b ht.1 j, fun i => ?_⟩
    have h1 := congrArg (coordL b j) (ht.2 i)
    rw [coordL_E hη, map_smul] at h1
    rw [eq_sub_of_add_eq' h1, ← sub_smul, Pi.sub_apply]
    push_cast
    rfl
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · rw [← sum_coordL b t]
      exact Submodule.sum_mem _ fun j _ => tmul_mem_tensorRange _ (h j).1
    · rw [← sum_coordL b ((A.tensor A').E i i t), ← sum_coordL b ((x i : ℂ) • t)]
      refine sum_congr rfl fun j _ => ?_
      rw [coordL_E hη, (h j).2 i, map_smul, ← add_smul, Pi.sub_apply]
      push_cast
      rw [add_sub_cancel]

variable (A A') in
include hη in
/-- **The dimensions of the weight spaces of a tensor product**, by a weight basis of the first
factor. -/
theorem finrank_space_tensor [Fintype J] (G : Submodule ℂ M') [FiniteDimensional ℂ G]
    (x : Fin n → ℤ) :
    finrank ℂ ((A.tensor A').space (tensorRange M G) x) =
      ∑ j, finrank ℂ (A'.space G (x - η j)) := by
  have hfin : ∀ y, FiniteDimensional ℂ (A'.space G y) := fun y =>
    Submodule.finiteDimensional_of_le fun v hv => hv.1
  let f : (A.tensor A').space (tensorRange M G) x ≃ₗ[ℂ] ((j : J) → A'.space G (x - η j)) :=
    { toFun := fun t j => ⟨coordL b j t.1, (mem_space_tensor hη).mp t.2 j⟩
      map_add' := fun t t' => funext fun j => Subtype.ext (map_add _ _ _)
      map_smul' := fun c t => funext fun j => Subtype.ext (map_smul _ _ _)
      invFun := fun y => ⟨∑ j, b j ⊗ₜ[ℂ] (y j : M'), (mem_space_tensor hη).mpr fun j => by
        rw [coordL_sum b fun j => (y j : M')]
        exact (y j).2⟩
      left_inv := fun t => Subtype.ext (sum_coordL b t.1)
      right_inv := fun y => funext fun j => Subtype.ext (coordL_sum b (fun j => (y j : M')) j) }
  rw [f.finrank_eq, Module.finrank_pi_fintype]

end Basis

/-- **The highest weight vectors of a tensor product** with an irreducible representation of highest
weight `λ`: their number is an alternating sum of the dimensions of the weight spaces of the second
factor. -/
theorem Irreducible.finrank_highest_tensor [FiniteDimensional ℂ M] {A : Action n M}
    (hA : A.Irreducible) {lam : Fin n → ℤ} {v : M} (hv : A.IsHighest lam v) (h0 : v ≠ 0)
    {A' : Action n M'} {G : Submodule ℂ M'} [FiniteDimensional ℂ G] (hG : A'.Stable G)
    {μ : Fin n → ℤ} (hμ : ∀ i j : Fin n, i < j → μ j ≤ μ i) :
    (finrank ℂ ((A.tensor A').highest (tensorRange M G) μ) : ℤ) =
      ∑ τ : Perm (Fin n), (Perm.sign τ : ℤ) *
        (finrank ℂ (A'.space G (μ - ((lam - stair n) ∘ τ + stair n))) : ℤ) := by
  obtain ⟨J, _, b, η, j₀, hη, -, -, -, hcount⟩ := hA.exists_weight_basis hv h0
  rw [(hG.tensorRange A).finrank_highest hμ,
    ← hA.sum_character_fun hv h0 fun ξ => (finrank ℂ (A'.space G (μ - ξ)) : ℤ)]
  refine sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  rw [finrank_space_tensor A A' hη G, Nat.cast_sum,
    ← hcount fun ξ => (finrank ℂ (A'.space G (μ - (ξ + weight σ))) : ℤ)]
  refine sum_congr rfl fun j _ => ?_
  rw [show μ - (η j + weight σ) = μ - weight σ - η j by abel]

end

end VOA.TypeAWeyl.Action
