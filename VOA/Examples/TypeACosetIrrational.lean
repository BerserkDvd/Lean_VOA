/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnShiftedCount
import VOA.Examples.TypeACosetEnergy
import VOA.Examples.TypeACosetWAlgebra
import VOA.Examples.WNHighestWeight

/-!
# The coset is `W_N` at every irrational level

Let `N = n + 2`.  `Examples.TypeACosetWAlgebra` identifies the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` with
`W_N` at the parameter `α = −1/(k + N + 1)`, for every level `k` that is not a rational number and
for which `1 + 1/(k + N)` is not an exceptional parameter of the screening operators.  By
`Examples.DSSlnShiftedCount` no irrational parameter is exceptional.  So the coset is `W_N` **at
every irrational level** (`exists_cosetEquivW_of_irrational`), and it is the Drinfeld–Sokolov
reduction of `V^ℓ(𝔰𝔩_N)` at the level `ℓ` with `(ℓ + N)(k + N + 1) = k + N`
(`exists_cosetEquivDS_of_irrational`).

The structure `CosetIsW` collects what this says about the Miura images of the vectors of the coset,
for a general level-one algebra in place of `L₁(𝔰𝔩_N)`.

## Main declarations

* **`CosetIsW`**, `CosetIsW.irrational`.
* `relOp_cosetW`, `lowInjective_of_nonrational`, `cosetEquivW_isVOAHom`.
* `cosetAlpha_irrational`, `level_parameter`, **`coset_isW`**.
* **`exists_cosetEquivW_of_irrational`**, **`exists_cosetEquivDS_of_irrational`**.
* `exists_irrational_level` — every irrational parameter belongs to an irrational level.

## References
* T. Arakawa, T. Creutzig and A. Linshaw, *W-algebras as coset vertex algebras*, Invent. Math. 218
  (2019) 145–195, arXiv:1801.03822, Theorem 8.7, for every simply laced Lie algebra and every level
  `k` with `k + h^∨` not a rational number `≤ 0`.
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN Miura TypeAWeyl WeakModule TraceFactor
open scoped TensorProduct
open Module (End)

noncomputable section

section General

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (MatrixCurrent.form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)
  (k : ℂ) (hk : k + (slD n).h ≠ 0)

/-! ## §1  The coset as `W_N` -/

/-- **The coset of `V^k(𝔰𝔩_N) ⊗ W` is `W_N` at the parameter `α`**, `(α + 1)(k + N + 1) = k + N`:
the Miura images of the vectors of the coset are the states of `W_N`, as polynomials in the relative
bosons, and the image of the conformal vector of the coset is that of `W_N`. -/
structure CosetIsW (α : ℂ) (hα : α + 1 ≠ 0) : Prop where
  /-- The relation of the parameter with the level. -/
  level : (α + 1) * (k + ((n + 2 : ℕ) : ℂ) + 1) = k + ((n + 2 : ℕ) : ℂ)
  /-- The states of `W_N` do not contain the sum of the bosons. -/
  centred : wSubmodule α hα (n + 2) ≤ HeisenbergN.centred (n + 2)
  /-- Every state of `W_N` is the image of a vector of the coset. -/
  onto : ∀ P ∈ wSubmodule α hα (n + 2), ∃ a : ((baseFactor C).diag k).invariants,
    relOp (k + ((n + 2 : ℕ) : ℂ)) B P (1 ⊗ₜ[ℂ] W.vacuum) =
      (baseFactor C).miura k hk (SecondFactor.emb V k a.1)
  /-- The image of a vector of the coset is a state of `W_N`. -/
  mem : ∀ a ∈ ((baseFactor C).diag k).invariants, ∃ x : WState α hα n,
    relOp (k + ((n + 2 : ℕ) : ℂ)) B (wPoly α hα n x) (1 ⊗ₜ[ℂ] W.vacuum) =
      (baseFactor C).miura k hk (SecondFactor.emb V k a)
  /-- The conformal vector of the coset lies in the coset. -/
  vector_mem : cosetVector C k hk ∈ ((baseFactor C).diag k).invariants
  /-- The image of the conformal vector is the conformal vector of `W_N`. -/
  vector : relOp (k + ((n + 2 : ℕ) : ℂ)) B
    (((wAlgebra α hα (n + 2) (by omega)).conformalVector : (subalgebra α hα (n + 2)).carrier) :
      FockN (n + 2)) (1 ⊗ₜ[ℂ] W.vacuum) =
        (baseFactor C).miura k hk (SecondFactor.emb V k (cosetVector C k hk))

variable {C k hk} in
/-- The parameter is irrational at an irrational level. -/
theorem CosetIsW.irrational {α : ℂ} {hα : α + 1 ≠ 0} (hW : CosetIsW C k hk α hα)
    (hirr : ∀ q : ℚ, k ≠ q) (x : ℚ) : α + 1 ≠ x := fun hx => by
  have h := hW.level
  rw [hx] at h
  by_cases h1 : x = 1
  · rw [h1, Rat.cast_one, one_mul] at h
    exact one_ne_zero (by linear_combination h : (1 : ℂ) = 0)
  · have h2 : (1 : ℂ) - x ≠ 0 := fun h3 => h1 (by exact_mod_cast (sub_eq_zero.mp h3).symm)
    refine hirr (x / (1 - x) - (n + 2 : ℕ)) ?_
    push_cast at h ⊢
    rw [eq_sub_iff_add_eq, eq_div_iff h2]
    linear_combination -h

end General

/-! ## §2  The states of `W_N` come from the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` -/

section States

variable {n : ℕ} (k : TraceLevel n)

/-- The polynomial of a vector of the coset, in the notation of
`Examples.TypeACosetCoefficients`. -/
theorem relOp_cosetW (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) :
    relOp (k.val + ((n + 2 : ℕ) : ℂ)) (l1Cur n) (cosetW k a) (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) =
      (baseFactor (l1_cartanModel n)).miura k.val (traceLevel_shift k)
        (SecondFactor.emb (L1Space n) k.val a.1) :=
  relOp_cosetPhi n k.val (traceLevel_shift k) (traceLevel_shift_one k) a

theorem cosetW_mem_centred (a : ((universal (slD n) k.val).tensor (l1Cur n)).invariants) :
    cosetW k a ∈ centred (n + 2) :=
  cosetPhi_mem_centred n k.val (traceLevel_shift k) (traceLevel_shift_one k) a

section Onto

variable (hinj : LowInjective k)
  (hβ : (cosetAlpha k + 1)⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))

include hinj hβ

theorem coset_wSubmodule_le_centred :
    wSubmodule (cosetAlpha k) (cosetAlpha_ne k) (n + 2) ≤ centred (n + 2) := fun _ hP =>
  (exists_cosetW_eq_of_wSubmodule k hinj hβ hP).elim fun a ha => ha ▸ cosetW_mem_centred k a

/-- The Miura image of the conformal vector of the coset is the conformal vector of `W_N`. -/
theorem relOp_conformalVector :
    relOp (k.val + ((n + 2 : ℕ) : ℂ)) (l1Cur n)
      (((wAlgebra (cosetAlpha k) (cosetAlpha_ne k) (n + 2) (by omega)).conformalVector :
        (subalgebra (cosetAlpha k) (cosetAlpha_ne k) (n + 2)).carrier) : FockN (n + 2))
        (1 ⊗ₜ[ℂ] (l1VOA n).vacuum) =
      (baseFactor (l1_cartanModel n)).miura k.val (traceLevel_shift k)
        (SecondFactor.emb (L1Space n) k.val
          (cosetVector (l1_cartanModel n) k.val (traceLevel_shift k))) :=
  (congrArg (fun P : FockN (n + 2) =>
    relOp (k.val + ((n + 2 : ℕ) : ℂ)) (l1Cur n) P (1 ⊗ₜ[ℂ] (l1VOA n).vacuum))
      (congrArg (fun x : ModeCommutant.commutant
        (Miura.algebra (cosetAlpha k) (cosetAlpha_ne k) (n + 2))
          {Miura.genS (cosetAlpha k) (cosetAlpha_ne k) (n + 2) 1} =>
            ((x : (subalgebra (cosetAlpha k) (cosetAlpha_ne k) (n + 2)).carrier) : FockN (n + 2)))
        (cosetEquivW_conformalVector k hinj hβ)).symm).trans (relOp_cosetW k _)

end Onto

/-- At a level that is not rational the map to the bosons is injective in the weights up to `N`. -/
theorem lowInjective_of_nonrational (hz : ∀ a : ℚ, k.val ≠ a) : LowInjective k := by
  have hc : (Fintype.card (Fin (n + 2)) : ℂ) = (n : ℂ) + 2 := by
    rw [Fintype.card_fin]
    push_cast
    ring
  refine lowInjective_of_complete k (nonresonant_of_nonrational fun a e => ?_)
    (complete_of_arithmetic k fun q hq _ m e => ?_)
  · refine nonrational_shift hz (1 + ((n + 2 : ℕ) : ℚ)) a ?_
    push_cast
    linear_combination e - hc
  · have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine nonrational_shift hz ((n + 2 : ℕ) : ℚ) ((m : ℚ) / (2 * q)) ?_
    push_cast
    rw [eq_div_iff (mul_ne_zero (by norm_num) hq')]
    linear_combination e - 2 * (q : ℂ) * hc

/-- The isomorphism of the coset with `W_N` as a homomorphism of vertex algebras. -/
theorem cosetEquivW_isVOAHom (hβ : (cosetAlpha k + 1)⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2))
    (hinj : LowInjective k) :
    IsVOAHom (cosetVOA k) (wAlgebra (cosetAlpha k) (cosetAlpha_ne k) (n + 2) (by omega))
      (cosetEquivW k hinj hβ).toLinearMap :=
  ⟨cosetEquivW_vacuum k hinj hβ, cosetEquivW_smul k hinj hβ⟩

end States

/-! ## §3  The irrational levels -/

section Level

variable {n : ℕ} {k : TraceLevel n} (hk : ∀ q : ℚ, k.val ≠ q)

include hk

theorem level_add_one_ne (q : ℚ) : k.val + 1 ≠ q := fun hq => hk (q - 1) (by
  push_cast
  linear_combination hq)

theorem cosetAlpha_irrational (x : ℚ) : cosetAlpha k + 1 ≠ x := fun hx => by
  have h := cosetAlpha_rel k
  rw [hx] at h
  by_cases h1 : x = 1
  · rw [h1, Rat.cast_one, one_mul] at h
    exact one_ne_zero (by linear_combination h : (1 : ℂ) = 0)
  · have h2 : (1 : ℂ) - x ≠ 0 := fun h3 => h1 (by exact_mod_cast (sub_eq_zero.mp h3).symm)
    refine hk (x / (1 - x) - (n + 2 : ℕ)) ?_
    push_cast at h ⊢
    rw [eq_sub_iff_add_eq, eq_div_iff h2]
    linear_combination -h

/-- At an irrational level the parameter of the screening operators is not exceptional. -/
theorem level_parameter : (cosetAlpha k + 1)⁻¹ ∉ exceptionalUpTo (n + 2) (n + 2) :=
  notMem_exceptionalUpTo_of_irrational (cosetAlpha_irrational hk) (n + 2)

/-- **The coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is `W_N` at every irrational level**, by the Miura map. -/
theorem coset_isW : CosetIsW (l1_cartanModel n) k.val (traceLevel_shift k) (cosetAlpha k)
    (cosetAlpha_ne k) where
  level := cosetAlpha_rel k
  centred := coset_wSubmodule_le_centred k (lowInjective_of_nonrational k hk) (level_parameter hk)
  onto _ hP := (exists_cosetW_eq_of_wSubmodule k (lowInjective_of_nonrational k hk)
    (level_parameter hk) hP).elim fun a ha => ⟨a, ha ▸ relOp_cosetW k a⟩
  mem a ha := ⟨cosetEquivW k (lowInjective_of_nonrational k hk) (level_parameter hk) ⟨a, ha⟩,
    relOp_cosetW k ⟨a, ha⟩⟩
  vector_mem := (cosetVOA k).conformalVector.2
  vector := relOp_conformalVector k (lowInjective_of_nonrational k hk) (level_parameter hk)

/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Miura algebra `W_N` at every irrational
level** `k`, `N = n + 2`, at `α = −1/(k + N + 1)`: there is a linear isomorphism from the coset onto
the commutant of `W^(1)` in the Miura algebra that preserves the vacuum, all the products, the
conformal weights and the conformal vector.  Every irrational number is a level of `TraceLevel n`
(`TraceFactor.nonrational_basis`). -/
theorem exists_cosetEquivW_of_irrational (α : ℂ) (hα : α + 1 ≠ 0)
    (h : α * (k.val + ((n + 2 : ℕ) : ℂ) + 1) = -1) :
    ∃ e : ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
        ModeCommutant.commutant (Miura.algebra α hα (n + 2)) {Miura.genS α hα (n + 2) 1},
      e (cosetVOA k).vacuum = (Miura.wAlgebra α hα (n + 2) (by omega)).vacuum ∧
      (∀ u m v, e ((cosetVOA k).smul u m v) =
        (Miura.wAlgebra α hα (n + 2) (by omega)).smul (e u) m (e v)) ∧
      (∀ (j : ℤ) u, u ∈ (cosetVOA k).grading j →
        e u ∈ (Miura.wAlgebra α hα (n + 2) (by omega)).grading j) ∧
      e (cosetVOA k).conformalVector =
        (Miura.wAlgebra α hα (n + 2) (by omega)).conformalVector :=
  exists_cosetEquivW k (lowInjective_of_nonrational k hk)
    (cosetAlpha_inv k ▸ level_parameter hk) α hα h

/-- **The diagonal coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` is the Drinfeld–Sokolov reduction of
`V^ℓ(𝔰𝔩_N)` at every irrational level** `k`, for the level `ℓ` with
`(ℓ + N)(k + N + 1) = k + N`: there is a linear isomorphism from the coset onto the cohomology of
the complex of `Examples.DSSlnAffine` that preserves the vacuum and all the products. -/
theorem exists_cosetEquivDS_of_irrational (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0)
    (h : (ℓ + ((n + 2 : ℕ) : ℂ)) * (k.val + ((n + 2 : ℕ) : ℂ) + 1) =
      k.val + ((n + 2 : ℕ) : ℂ)) :
    ∃ e : ((universal (slD n) k.val).tensor (l1Cur n)).invariants ≃ₗ[ℂ]
        (dsDifferential n ℓ hℓ).Coh,
      e (cosetVOA k).vacuum = (dsDifferential n ℓ hℓ).vacuum ∧
      ∀ u m v, e ((cosetVOA k).smul u m v) = (dsDifferential n ℓ hℓ).smul (e u) m (e v) :=
  exists_cosetEquivDS k (lowInjective_of_nonrational k hk) (cosetAlpha_inv k ▸ level_parameter hk) ℓ
    hℓ h

end Level

/-- **Every irrational parameter belongs to an irrational level** of the coset construction:
`k = −1/α − N − 1`. -/
theorem exists_irrational_level (n : ℕ) {α : ℂ} (hα : ∀ x : ℚ, α + 1 ≠ x) :
    ∃ k : TraceLevel n, (∀ q : ℚ, k.val ≠ q) ∧ cosetAlpha k = α := by
  have h0 : α ≠ 0 := fun h => hα 1 (by rw [h, zero_add, Rat.cast_one])
  have hz : ∀ q : ℚ, -α⁻¹ - ((n + 2 : ℕ) : ℂ) - 1 ≠ q := fun q hq => by
    have h1 : α⁻¹ = ((-(q + (n + 2 : ℕ) + 1) : ℚ) : ℂ) := by
      push_cast at hq ⊢
      linear_combination -hq
    refine hα ((-(q + (n + 2 : ℕ) + 1))⁻¹ + 1) ?_
    rw [Rat.cast_add, Rat.cast_inv, ← h1, inv_inv, Rat.cast_one]
  obtain ⟨k, hk, -⟩ := nonrational_basis n hz
  refine ⟨k, fun q => hk ▸ hz q, ?_⟩
  rw [cosetAlpha, hk, show -α⁻¹ - ((n + 2 : ℕ) : ℂ) - 1 + ((n + 2 : ℕ) : ℂ) + 1 = -α⁻¹ by ring,
    inv_neg, inv_inv, neg_neg]

end

end VOA.DSSln
