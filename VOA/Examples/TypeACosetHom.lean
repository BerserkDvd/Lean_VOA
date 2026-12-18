/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.TypeACosetRelative
import VOA.Examples.DSSlnTensorMiuraHom
import VOA.Examples.LevelOneRelativeHom

/-!
# The polynomial of a vector of the diagonal coset of `𝔰𝔩_N`: vacuum and products

For `N = n + 2`, `k + N ≠ 0`, `k + N + 1 ≠ 0`, the map `cosetPhi` of
`Examples.TypeACosetRelative`, from the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` to the polynomials in
`N` bosons, takes the vacuum to `1` (`cosetPhi_vacuum`) and the products of the coset to the
products of the bosons at level `α + 1 = (k + N) / (k + N + 1)` (`cosetPhi_mode`).

It is the composition of three maps that preserve the products: the embedding of
`V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` in the complex (`cosetEmb_mode`), the Miura map on the closed vectors
(`cosetMiura_mode`, from `Examples.DSSlnTensorMiuraHom`), and the inverse of the action of the
polynomials through the relative bosons (`Examples.LevelOneRelativeHom`).

## Main declarations

* `DSSln.bosonL1SVA`, `cosetMiura_mode`.
* `DSSln.centred_mode` — the polynomials without the sum of the bosons are closed under the
  products.
* `DSSln.cosetPhi_vacuum`, **`cosetPhi_mode`**.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura
open scoped TensorProduct
open Module (End)

noncomputable section

/-- **The polynomials without the sum of the bosons are closed under the products.** -/
theorem centred_mode {N : ℕ} (α : ℂ) (hα : α + 1 ≠ 0) {P Q : FockN N} (hP : P ∈ centred N)
    (hQ : Q ∈ centred N) (m : ℤ) : mode ((FV α hα N).Y P) m Q ∈ centred N := by
  rw [mem_centred, ← Miura.mem_commutant_gen_one_iff N α hα] at hP hQ ⊢
  exact ModeCommutant.smul_mem hP m hQ

variable (n : ℕ) (k : ℂ) (hk : k + (slD n).h ≠ 0)

include hk in
theorem coset_kappa_ne' : k + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0 := by
  rw [sub_add_cancel]
  exact coset_kappa_ne n k hk

/-- The bosons at level `k + N` tensored with `L₁(𝔰𝔩_N)`, as a super vertex algebra. -/
abbrev bosonL1SVA : SuperVertexAlgebra (FockN (n + 2) ⊗[ℂ] L1Space n) :=
  TensorVA.tensorSVA (FV (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) (n + 2)) (l1SVA n)
    (Sl2CosetConcrete.voaParityCompatible
      (Miura.ambient (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) (n + 2)))
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n))
    (Sl2CosetConcrete.voaTensorGradingHyp
      (Miura.ambient (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) (n + 2)) (l1VOA n))

/-- **The Miura map of the complex of the coset preserves the products of the closed
vectors.** -/
theorem cosetMiura_mode {z₁ z₂ : (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n}
    (h₁ : (cosetData n k hk).Q 0 z₁ = 0) (h₂ : (cosetData n k hk).Q 0 z₂ = 0) (m : ℤ) :
    cosetMiura n k hk (mode ((cosetSVA n k hk).Y z₁) m z₂) =
      mode ((bosonL1SVA n k hk).Y (cosetMiura n k hk z₁)) m (cosetMiura n k hk z₂) :=
  Data.cohMiura_mode (dsSVA n k hk) (l1SVA n) (dsSVA_compatible n k hk)
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk) (dsData n k hk)
    (Sl2CosetConcrete.voaTranslation (l1VOA n)) 1 (l1J n) (l1J_even n) (l1J_l1J n)
    (dsData_free n k hk) (fun y => DSMor.mem_parity_zero_toSuper _ y) (coset_kappa_ne' n k hk)
    _ _ h₁ h₂ m

theorem dsSVA_vacuum :
    (dsSVA n k hk).vacuum = vacuumA (slD n) k ⊗ₜ[ℂ] (ghM n).W.vacuum := rfl

/-- The vacuum of the complex of the coset is closed. -/
theorem cosetData_Q_vacuum :
    (cosetData n k hk).Q 0 ((cosetSVA n k hk).vacuum) = 0 :=
  (cosetData n k hk).Q_vacuum 0

/-- The Miura image of the vacuum of the complex of the coset. -/
theorem cosetMiura_vacuum :
    cosetMiura n k hk ((dsSVA n k hk).vacuum ⊗ₜ[ℂ] (l1VOA n).vacuum) =
      (1 : FockN (n + 2)) ⊗ₜ[ℂ] (l1VOA n).vacuum := by
  have hmem : (dsSVA n k hk).vacuum ⊗ₜ[ℂ] (l1VOA n).vacuum ∈
      (dsData n k hk).hatTen (L1Space n) :=
    (dsData n k hk).tmul_mem_hatTen (dsData n k hk).vacuum_mem_hatSpan _
  refine (Data.cohMiura_of_mem_hatTen _ _ _ _ _ _ _ _ _ _ _ _ hmem
    (cosetData_Q_vacuum n k hk)).trans ?_
  rw [Data.miuraTen_tmul, (dsData n k hk).miura_vacuum (dsData_free n k hk)]

variable (hk1 : k + ((n + 2 : ℕ) : ℂ) + 1 ≠ 0)

/-- **The polynomial of the vacuum of the coset is `1`.** -/
theorem cosetPhi_vacuum (w : ((universal (slD n) k).tensor (l1Cur n)).invariants)
    (hw : w.1 = vacuumA (slD n) k ⊗ₜ[ℂ] (l1VOA n).vacuum) : cosetPhi n k hk hk1 w = 1 := by
  have h1 : cosetMiura n k hk (cosetEmb n k w.1) =
      (1 : FockN (n + 2)) ⊗ₜ[ℂ] (l1VOA n).vacuum :=
    (congrArg (fun x => cosetMiura n k hk (cosetEmb n k x)) hw).trans (cosetMiura_vacuum n k hk)
  have h2 : relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (1 : FockN (n + 2))
      (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) = (1 : FockN (n + 2)) ⊗ₜ[ℂ] (l1VOA n).vacuum := by
    rw [map_one, Module.End.one_apply]
  exact (eq_cosetPhi n k hk hk1 (mem_centred.mpr fun l => Derivation.map_one_eq_zero _)
    (h2.trans h1.symm)).symm

variable (α : ℂ) (hα : α + 1 ≠ 0)
  (hrel : (α + 1) * (k + ((n + 2 : ℕ) : ℂ) + 1) = k + ((n + 2 : ℕ) : ℂ))

include hk1 hrel in
/-- The products of the polynomials in the relative bosons, in the bosons at level `k + N`
tensored with `L₁(𝔰𝔩_N)`. -/
theorem relOp_mode_coset {P : FockN (n + 2)} (hP : P ∈ centred (n + 2)) (m : ℤ)
    (Q : FockN (n + 2)) :
    relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (mode ((FV α hα (n + 2)).Y P) m Q)
        (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) =
      mode ((bosonL1SVA n k hk).Y
          (relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) P (1 ⊗ₜ[ℂ] (l1VOA n).vacuum))) m
        (relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) Q (1 ⊗ₜ[ℂ] (l1VOA n).vacuum)) :=
  relOp_mode (l1_cartanModel n) (k + ((n + 2 : ℕ) : ℂ)) (coset_kappa_ne' n k hk)
    (Sl2CosetConcrete.voaParityCompatible
      (Miura.ambient (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) (n + 2)))
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n))
    (Sl2CosetConcrete.voaTensorGradingHyp
      (Miura.ambient (k + ((n + 2 : ℕ) : ℂ) - 1) (coset_kappa_ne' n k hk) (n + 2)) (l1VOA n))
    hα hrel (coset_kappa_ne n k hk) hk1 (mem_centred.mp hP) m Q

include hrel in
/-- **The polynomial of a product of two vectors of the coset is the product of their
polynomials** in the bosons at level `α + 1 = (k + N) / (k + N + 1)`. -/
theorem cosetPhi_mode (u v w : ((universal (slD n) k).tensor (l1Cur n)).invariants) (m : ℤ)
    (hw : w.1 = mode ((ambient (affineVOA (slD n) k hk) (l1VOA n)).Y u.1) m v.1) :
    cosetPhi n k hk hk1 w =
      mode ((FV α hα (n + 2)).Y (cosetPhi n k hk hk1 u)) m (cosetPhi n k hk hk1 v) := by
  have e1 := relOp_mode_coset n k hk hk1 α hα hrel (cosetPhi_mem_centred n k hk hk1 u) m
    (cosetPhi n k hk hk1 v)
  have e2 : mode ((bosonL1SVA n k hk).Y
        (relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (cosetPhi n k hk hk1 u)
          (1 ⊗ₜ[ℂ] (l1VOA n).vacuum))) m
      (relOp (k + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (cosetPhi n k hk hk1 v)
        (1 ⊗ₜ[ℂ] (l1VOA n).vacuum)) =
      mode ((bosonL1SVA n k hk).Y (cosetMiura n k hk (cosetEmb n k u.1))) m
        (cosetMiura n k hk (cosetEmb n k v.1)) :=
    congrArg₂ (fun a b : FockN (n + 2) ⊗[ℂ] L1Space n => mode ((bosonL1SVA n k hk).Y a) m b)
      (relOp_cosetPhi n k hk hk1 u) (relOp_cosetPhi n k hk hk1 v)
  have e3 : cosetMiura n k hk (cosetEmb n k w.1) =
      cosetMiura n k hk (mode ((cosetSVA n k hk).Y (cosetEmb n k u.1)) m (cosetEmb n k v.1)) :=
    (congrArg (fun x => cosetMiura n k hk (cosetEmb n k x)) hw).trans
      (congrArg (cosetMiura n k hk) (cosetEmb_mode n k hk u.1 v.1 m))
  have e4 := cosetMiura_mode n k hk (cosetEmb_closed n k hk u.2) (cosetEmb_closed n k hk v.2) m
  exact (eq_cosetPhi n k hk hk1 (centred_mode α hα (cosetPhi_mem_centred n k hk hk1 u)
    (cosetPhi_mem_centred n k hk hk1 v) m) (e1.trans (e2.trans (e3.trans e4).symm))).symm

end

end VOA.DSSln
