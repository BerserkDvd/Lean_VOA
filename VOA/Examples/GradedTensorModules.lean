/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedComparison
import VOA.Examples.TypeACosetEnergy

/-!
# The grading of a tensor product of two graded modules

Let `M`, `M'` be graded modules of two vertex operator algebras.  Their tensor product is contained
in the tensor product of the two square-zero extensions (`WeakModule.tenIn`), which is graded.  This
defines the homogeneous pieces of `M ⊗ M'` (`WeakModule.tenPiece`).

* The product of two homogeneous vectors is homogeneous (`WeakModule.tmul_mem_tenPiece`), and the
  pieces span `M ⊗ M'` if the degrees of `M` and `M'` are natural numbers
  (`WeakModule.iSup_tenPiece`).
* The sum of the degree operators of `M` and `M'` is the degree on the pieces
  (`WeakModule.sumOp_tenPiece`), and its eigenvectors are homogeneous
  (`WeakModule.mem_tenPiece_of_sumOp`).

## Main declarations

* `WeakModule.tenIn`, `WeakModule.tenPiece`.
* `WeakModule.tmul_mem_tenPiece`, `WeakModule.iSup_tenPiece`, `WeakModule.sumOp_tenPiece`,
  `WeakModule.mem_tenPiece_of_sumOp`, `WeakModule.tenIn_sumOp`.
-/

namespace VOA.WeakModule

open Module (End)
open DSSln Sl2SemiInfinite
open scoped TensorProduct

noncomputable section

/-- A subspace that contains the tensors of the vectors of nonnegative degrees contains all
tensors. -/
theorem tmul_mem_of_pieces {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {G : ℤ → Submodule ℂ X} {H : ℤ → Submodule ℂ Y} (hG : ∀ a < 0, G a = ⊥) (hH : ∀ b < 0, H b = ⊥)
    {S : Submodule ℂ (X ⊗[ℂ] Y)} (h : ∀ a b : ℕ, ∀ x ∈ G a, ∀ y ∈ H b, x ⊗ₜ[ℂ] y ∈ S)
      {x : X} {y : Y}
    (hx : x ∈ ⨆ a, G a) (hy : y ∈ ⨆ b, H b) : x ⊗ₜ[ℂ] y ∈ S := by
  induction hx using Submodule.iSup_induction' with
  | zero =>
    rw [TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  | add x x' _ _ h h' =>
    rw [TensorProduct.add_tmul]
    exact Submodule.add_mem _ h h'
  | mem a x hx =>
    rcases lt_or_ge a 0 with ha | ha
    · rw [hG a ha, Submodule.mem_bot] at hx
      rw [hx, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    induction hy using Submodule.iSup_induction' with
    | zero =>
      rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    | add y y' _ _ h h' =>
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ h h'
    | mem b y hy =>
      rcases lt_or_ge b 0 with hb | hb
      · rw [hH b hb, Submodule.mem_bot] at hy
        rw [hy, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb
      exact h a b x hx y hy

variable {𝒱 M 𝒱' M' : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup 𝒱'] [Module ℂ 𝒱'] [AddCommGroup M'] [Module ℂ M']
  {W : VertexOperatorAlgebra 𝒱} {W' : VertexOperatorAlgebra 𝒱'} {A : WeakModule W M}
  {A' : WeakModule W' M'} (G : A.Graded) (G' : A'.Graded)

/-- The inclusion of the tensor product of two modules in the tensor product of the extensions. -/
def tenIn (𝒱 M 𝒱' M' : Type*) [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup 𝒱'] [Module ℂ 𝒱'] [AddCommGroup M'] [Module ℂ M'] :
    M ⊗[ℂ] M' →ₗ[ℂ] (𝒱 × M) ⊗[ℂ] (𝒱' × M') :=
  (LinearMap.inr ℂ 𝒱 M).rTensor (𝒱' × M') ∘ₗ (LinearMap.inr ℂ 𝒱' M').lTensor M

theorem tenIn_tmul (x : M) (y : M') :
    tenIn 𝒱 M 𝒱' M' (x ⊗ₜ[ℂ] y) = ((0 : 𝒱), x) ⊗ₜ[ℂ] ((0 : 𝒱'), y) := rfl

theorem tenIn_injective : Function.Injective (tenIn 𝒱 M 𝒱' M') :=
  Function.LeftInverse.injective
    (g := (LinearMap.snd ℂ 𝒱' M').lTensor M ∘ₗ (LinearMap.snd ℂ 𝒱 M).rTensor (𝒱' × M')) fun u => by
    induction u with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y => rfl

/-- **The homogeneous pieces** of the tensor product of two graded modules. -/
def tenPiece (d : ℕ) : Submodule ℂ (M ⊗[ℂ] M') :=
  (TensorVA.tenGrading G.extension.toSuper G'.extension.toSuper ((d : ℕ) : ℂ)).comap
    (tenIn 𝒱 M 𝒱' M')

theorem inr_mem_grading {a : ℕ} {x : M} (hx : x ∈ G.piece a) :
    ((0 : 𝒱), x) ∈ G.extension.toSuper.grading ((a : ℕ) : ℂ) := by
  change _ ∈ G.extension.gradingC _
  rw [← Int.cast_natCast, PreVertexAlgebra.gradingC_intCast]
  exact ⟨Submodule.zero_mem _, hx⟩

theorem inl_mem_grading {h : ℂ} {x : 𝒱} (hx : x ∈ W.toPreVertexAlgebra.toSuper.grading h) :
    (x, (0 : M)) ∈ G.extension.toSuper.grading h := by
  change x ∈ W.toPreVertexAlgebra.gradingC h at hx
  change _ ∈ G.extension.gradingC h
  by_cases hi : ∃ m : ℤ, (m : ℂ) = h
  · obtain ⟨m, rfl⟩ := hi
    rw [PreVertexAlgebra.gradingC_intCast] at hx ⊢
    exact ⟨hx, Submodule.zero_mem _⟩
  · rw [PreVertexAlgebra.gradingC_of_not_int _ hi, Submodule.mem_bot] at hx
    rw [hx]
    exact Submodule.zero_mem _

/-- **The tensor product of two homogeneous vectors is homogeneous.** -/
theorem tmul_mem_tenPiece {a b : ℕ} {x : M} {y : M'} (hx : x ∈ G.piece a) (hy : y ∈ G'.piece b) :
    x ⊗ₜ[ℂ] y ∈ tenPiece G G' (a + b) := by
  rw [tenPiece, Submodule.mem_comap, tenIn_tmul, Nat.cast_add]
  exact tmul_mem_tenGrading_add _ _ (inr_mem_grading G hx) (inr_mem_grading G' hy)

/-- **The pieces span the tensor product.** -/
theorem iSup_tenPiece (hG : ∀ a < 0, G.piece a = ⊥) (hG' : ∀ a < 0, G'.piece a = ⊥) :
    ⨆ d, tenPiece G G' d = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  induction u with
  | add u u' hu hu' => exact Submodule.add_mem _ hu hu'
  | tmul x y =>
    have hx : x ∈ ⨆ a, G.piece a := by
      rw [G.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    have hy : y ∈ ⨆ b, G'.piece b := by
      rw [G'.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    exact tmul_mem_of_pieces hG hG' (fun a b x hx y hy =>
      Submodule.mem_iSup_of_mem (a + b) (tmul_mem_tenPiece G G' hx hy)) hx hy

variable {S : End ℂ M} {T : End ℂ M'} (hS : ∀ (d : ℤ), ∀ x ∈ G.piece d, S x = (d : ℂ) • x)
  (hT : ∀ (d : ℤ), ∀ y ∈ G'.piece d, T y = (d : ℂ) • y)

include hS in
/-- The degree operator of the extension. -/
theorem prodMap_of_mem_grading (h : ℂ) (x : 𝒱 × M) (hx : x ∈ G.extension.toSuper.grading h) :
    LinearMap.prodMap (mode (W.Y W.conformalVector) 1) S x = h • x := by
  change x ∈ G.extension.gradingC h at hx
  by_cases hi' : ∃ m : ℤ, (m : ℂ) = h
  · obtain ⟨m, rfl⟩ := hi'
    rw [PreVertexAlgebra.gradingC_intCast] at hx
    exact Prod.ext (W.L0_grading x.1 hx.1) (hS m x.2 hx.2)
  · rw [PreVertexAlgebra.gradingC_of_not_int _ hi'] at hx
    rw [(Submodule.mem_bot ℂ).mp hx, map_zero, smul_zero]

include hS hT in
/-- **The sum of the degree operators** is the degree on the pieces. -/
theorem sumOp_tenPiece {d : ℕ} {u : M ⊗[ℂ] M'} (hu : u ∈ tenPiece G G' d) :
    sumOp S T u = (d : ℂ) • u := by
  refine tenIn_injective (𝒱 := 𝒱) (𝒱' := 𝒱') ?_
  rw [map_smul, ← sumOp_of_mem_tenGrading G.extension.toSuper G'.extension.toSuper
    (prodMap_of_mem_grading G hS) (prodMap_of_mem_grading G' hT) hu]
  clear hu
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    rw [sumOp_tmul, map_add, tenIn_tmul, tenIn_tmul, tenIn_tmul, sumOp_tmul]
    refine congrArg₂ (fun a b => a ⊗ₜ[ℂ] ((0 : 𝒱'), y) + ((0 : 𝒱), x) ⊗ₜ[ℂ] b) ?_ ?_
    · exact Prod.ext (map_zero (mode (W.Y W.conformalVector) 1)).symm rfl
    · exact Prod.ext (map_zero (mode (W'.Y W'.conformalVector) 1)).symm rfl

include hS hT in
/-- **The eigenvectors of the sum of the degree operators are homogeneous.** -/
theorem mem_tenPiece_of_sumOp (hG : ∀ a < 0, G.piece a = ⊥) (hG' : ∀ a < 0, G'.piece a = ⊥) {d : ℕ}
    {u : M ⊗[ℂ] M'} (hu : sumOp S T u = (d : ℂ) • u) : u ∈ tenPiece G G' d :=
  GradedCount.mem_of_eigen (a := 0) (iSup_tenPiece G G' hG hG')
    (fun d _ h => (sumOp_tenPiece G G' hS hT h).trans (by rw [add_zero])) (by rw [hu, add_zero])

/-- The modes of a state of the algebra on the module, in the extension. -/
theorem extension_mode_inr (a : 𝒱) (m : ℤ) (x : M) :
    mode (G.extension.toSuper.Y (a, (0 : M))) m ((0 : 𝒱), x) = (0, mode (A.YM a) m x) :=
  (G.extension_mode_inl a ((0 : 𝒱), x) m).trans (Prod.ext (map_zero _) rfl)

/-- The modes of two states of the algebras, on the tensor product of the modules and on that of the
extensions. -/
theorem tenIn_sumOp (a : 𝒱) (b : 𝒱') (m : ℤ) (u : M ⊗[ℂ] M') :
    tenIn 𝒱 M 𝒱' M' (sumOp (mode (A.YM a) m) (mode (A'.YM b) m) u) =
      sumOp (mode (G.extension.toSuper.Y (a, (0 : M))) m)
        (mode (G'.extension.toSuper.Y (b, (0 : M'))) m) (tenIn 𝒱 M 𝒱' M' u) := by
  induction u with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    rw [sumOp_tmul, map_add, tenIn_tmul, tenIn_tmul, tenIn_tmul, sumOp_tmul]
    refine congrArg₂ (fun a b => a ⊗ₜ[ℂ] ((0 : 𝒱'), y) + ((0 : 𝒱), x) ⊗ₜ[ℂ] b) ?_ ?_
    · exact (extension_mode_inr G a m x).symm
    · exact (extension_mode_inr G' b m y).symm

end

end VOA.WeakModule
