/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnInducedModule
import VOA.Examples.DSSlnScreeningLift
import VOA.Examples.DSSlnStress
import VOA.Examples.WNGeneric

/-!
# The number of the monomials for a shifted character

The reduction of an induced module of the complex of `𝔰𝔩_N` with the character shifted by a dominant
weight `ν` has a basis labelled by a basis of the bottom and by the monomials in the letters that
are not paired by the shifted character (`Examples.DSSlnInducedVanishing`).  The theorem of this
file:

* **the number of these monomials of degree `d` is the dimension of the piece of degree `d` of the
  degenerate module `T_ν` of `W_N`** (`DSSln.card_kerSlot`).

It is a statement about sets of letters.  The proof considers the complex of the algebra itself, at
an irrational level.  The Miura map takes the closed vectors of ghost number zero for the shifted
character onto the joint kernel `T_ν` of the screening operators
(`Data.Stress.exists_closed_of_degenerate`), it is injective on them, and it preserves the degrees;
so the number is the dimension of the piece of `T_ν` at every irrational level
(`DSSln.Data.card_kerSlot`).  At a generic level this is the dimension at `α = 0`
(`Examples.WNGeneric`).

It follows that the graded dimensions of `T_ν` are those at `α = 0` **at every irrational level**
(`Miura.finrank_degenerate_of_irrational`).  For `ν = 0` this says that no irrational parameter is
exceptional for the screening operators, so by `Examples.MiuraScreeningKernel` the algebra `W_N` is
their joint kernel at every irrational level (`Miura.screeningKernel_eq_wSubmodule_of_irrational`).

## Main declarations

* `DSSln.Data.exact_of_Gh_ne` — the cohomology of the complex of the algebra is concentrated.
* `DSSln.Data.degenerate_le_map`, `DSSln.Data.miuraX_mem_degenerate`.
* `DSSln.Data.card_kerSlot`, `DSSln.exists_reduction_level`, **`DSSln.card_kerSlot`**.
* **`Miura.finrank_degenerate_of_irrational`**.
* `Miura.notMem_exceptionalUpTo_of_irrational`,
  **`Miura.screeningKernel_eq_wSubmodule_of_irrational`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN Miura
open Module (End finrank)
open scoped TensorProduct

noncomputable section

namespace Data

section Self

variable {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- The basis of the bottom. -/
def selfBasis : Module.Basis Unit ℂ ℂ := Module.Basis.singleton Unit ℂ

theorem self_miuraX (hF : D.Free) (v : M) :
    D.self.miuraX hF (selfBasis.coord ()) v = D.miura hF v := by
  have h := D.self.miuraX_R hF (selfBasis.coord ()) (1 : ℂ) v
  have h1 : selfBasis.coord () (1 : ℂ) = 1 := by simp [selfBasis]
  change D.self.miuraX hF (selfBasis.coord ()) ((1 : ℂ) • v) = _ at h
  rwa [one_smul, h1, one_smul] at h

theorem self_weights : D.self.Weights selfBasis (fun _ => 0) 0 () (fun _ => 0) where
  depth j := by simp [self]
  zero j := by simp
  diag t := by simp [self]
  upper r s _ := by simp [self]

theorem self_weightBasis (σ : Fin N → ℕ) (S : M) :
    D.self.WeightBasis selfBasis σ S 0 0 0 (fun _ => 0) (fun _ => 0) where
  energy f := by
    rw [zero_smul]
    change mode (W.Y S) 1 (f • W.vacuum) = 0
    rw [map_smul, (W.creation _).2 1 zero_le_one, smul_zero]
  depth j := by simp [self]
  flow j := by simp [self]

/-- **The cohomology of the complex with a shifted character is concentrated in ghost number zero**,
for every shift: a closed vector of a ghost number `g ≠ 0` is exact. -/
theorem exact_of_Gh_ne {S : M} (hS : D.Stress S) (hF : D.Free) (σ : Fin N → ℕ) {g : ℂ} (hg : g ≠ 0)
    {v : M} (hv : D.Qt 1 σ v = 0) (hGh : D.Gh v = g • v) : ∃ w, D.Qt 1 σ w = v := by
  obtain ⟨w, -, h⟩ := (D.self_weightBasis σ S).concentrated hF hS v
    (D.self_space_eq_top ▸ Submodule.mem_top) hv g hg hGh
  exact ⟨w, h⟩

end Self

/-! ## §1  The count at an irrational level -/

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D : Data W (n + 2) ℓ} {S : M} (hS : D.Stress S) (hF : D.Free)
  (hα : ℓ + ((n + 2 : ℕ) : ℂ) - 1 + 1 ≠ 0) {ν : Fin (n + 2) → ℤ}
  (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) (hκ : ∀ q : ℚ, ℓ ≠ q)

include hS hF hν hκ in
/-- The degenerate module is contained in the image of the closed vectors of ghost number zero. -/
theorem degenerate_le_map : degenerate (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν ≤
    (D.self.hatClosedX (charModes ν)).map (D.self.miuraX hF (selfBasis.coord ())) := fun P hP => by
  obtain ⟨y, hy, hg, hQ, hm⟩ := hS.exists_closed_of_degenerate hF (by omega) hκ
    (charModes_eq hν) hP
  exact ⟨y, ⟨D.self_hatX.symm ▸ hy, hQ, hg⟩, by rw [D.self_miuraX hF, hm]⟩

include hF hα hν in
theorem miuraX_mem_degenerate {y : M} (hy : y ∈ D.self.hatClosedX (charModes ν)) :
    D.self.miuraX hF (selfBasis.coord ()) y ∈ degenerate (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν := by
  rw [D.self_miuraX hF]
  exact miura_mem_degenerate ν hF (kappa_ne hα) (charModes_eq hν) (D.self_hatX ▸ hy.1) hy.2.1

/-- The basis vectors of a degree of the reduction, for a one-dimensional bottom of degree zero. -/
theorem card_closedDeg_unit {N : ℕ} (σ : Fin N → ℕ) (d : ℕ) :
    Nat.card {p : Unit × (KerSlot σ →₀ ℕ) // closedDeg σ (fun _ => 0) p = d} =
      Nat.card {ζ : KerSlot σ →₀ ℕ // kerDeg σ 2 ζ = d} :=
  Nat.card_congr
    { toFun := fun p => ⟨p.1.2, by
        have h := p.2
        rwa [closedDeg, Nat.zero_add] at h⟩
      invFun := fun ζ => ⟨((), ζ.1), by
        rw [closedDeg, Nat.zero_add]
        exact ζ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include hS hF hα hν hκ in
/-- **The number of the monomials of a degree** is the dimension of the piece of this degree of the
degenerate module, at every irrational level. -/
theorem card_kerSlot (d : ℕ) :
    Nat.card {ζ : KerSlot (charModes ν) →₀ ℕ // kerDeg (charModes ν) 2 ζ = d} =
      finrank ℂ (degenerate (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν ⊓ gradingWN (n + 2) d :
        Submodule ℂ (FockN (n + 2))) := by
  have H := D.self_weights
  have HB := D.self_weightBasis (charModes ν) S
  have hle := H.piece_le_of_le HB rfl hF hS (degenerate_le_map hS hF hν hκ) d
  -- the closed vectors of degree `d` and their images
  obtain ⟨s, hs, hs', hspan⟩ := HB.exists_closed_basis hF hS
  obtain ⟨hfin, hcard⟩ := GradedFamilies.finrank_inf_eigenspace hs (fun p => (hs' p).2)
    (fun p => (hs' p).1) hspan d (finite_closedDeg (charModes ν) (fun _ : Unit => 0) d)
  change Module.Finite ℂ (D.self.pieceX (charModes ν) S (0 + 0) d) at hfin
  change finrank ℂ (D.self.pieceX (charModes ν) S (0 + 0) d) = _ at hcard
  set C := D.self.pieceX (charModes ν) S (0 + 0) d with hC
  set f := D.self.miuraX hF (selfBasis.coord ()) with hf
  have hmem : ∀ y ∈ C, y ∈ D.hatSpan ∧ D.Qt 1 (charModes ν) y = 0 ∧ D.Gh y = 0 := fun y hy =>
    ⟨D.self_hatX ▸ hy.1.1, hy.1.2.1, hy.1.2.2⟩
  have heq : C.map f = degenerate (ℓ + ((n + 2 : ℕ) : ℂ) - 1) ν ⊓ gradingWN (n + 2) d := by
    refine le_antisymm ?_ hle
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨miuraX_mem_degenerate hF hα hν hy.1,
      H.miuraX_mem_gradingWN HB rfl hF hS hy.1.1 (End.mem_eigenspace_iff.mp hy.2)⟩
  have hinj : Function.Injective (f.domRestrict C) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨y, hy⟩ h0
    refine Subtype.ext (hS.eq_zero_of_miura hF hκ (hmem y hy).1 (hmem y hy).2.2
      (hmem y hy).2.1 ?_)
    have h1 : f y = 0 := LinearMap.mem_ker.mp h0
    rwa [hf, D.self_miuraX hF] at h1
  rw [← heq, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hcard,
    card_closedDeg_unit]

end Data

/-! ## §2  The count -/

/-- The level `ℓ = α + 1 − N` of the reduction with an irrational parameter `α` is irrational. -/
theorem exists_reduction_level {α : ℂ} (hκ : ∀ x : ℚ, α + 1 ≠ x) (n : ℕ) :
    ∃ ℓ : ℂ, ℓ + ((n + 2 : ℕ) : ℂ) - 1 = α ∧ ℓ + (slD n).h ≠ 0 ∧ ∀ q : ℚ, ℓ ≠ q := by
  obtain ⟨ℓ, rfl, hℓ⟩ := DSSln.exists_level α (fun h => hκ 0 (by rw [h, Rat.cast_zero])) n
  refine ⟨ℓ, rfl, hℓ, fun q h => hκ (q + (n + 2 : ℕ)) ?_⟩
  push_cast at h ⊢
  linear_combination h

variable {n : ℕ} {ν : Fin (n + 2) → ℤ}

/-- **The number of the monomials for the character shifted by a dominant weight** `ν`: in every
degree it is the dimension of the piece of this degree of the degenerate module `T_ν` of `W_N`. -/
theorem card_kerSlot (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a) (d : ℕ) :
    Nat.card {ζ : KerSlot (charModes ν) →₀ ℕ // kerDeg (charModes ν) 2 ζ = d} =
      finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := by
  obtain ⟨α, hκ, hE⟩ := exists_generic_parameter hν
  obtain ⟨ℓ, rfl, hℓ, hirr⟩ := exists_reduction_level hκ n
  rw [Data.card_kerSlot (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ) (alpha_ne n ℓ hℓ) hν hirr,
    finrank_degenerate_eq (alpha_ne n ℓ hℓ) hE]

end

end VOA.DSSln

/-! ## §3  The dimensions at every irrational level -/

namespace VOA.Miura

open DSSln HeisenbergN
open Module (finrank)

variable {n : ℕ} {α : ℂ} (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν : Fin (n + 2) → ℤ}
  (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)

include hκ hν

/-- **The graded dimensions of the degenerate module are those at `α = 0`**, for a dominant weight
at every irrational parameter. -/
theorem finrank_degenerate_of_irrational (d : ℕ) :
    finrank ℂ (degenerate α ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) =
      finrank ℂ (degenerate 0 ν ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) := by
  obtain ⟨ℓ, rfl, hℓ, hirr⟩ := exists_reduction_level hκ n
  rw [← card_kerSlot hν, Data.card_kerSlot (dsData_stress n ℓ hℓ) (dsData_free n ℓ hℓ)
    (alpha_ne n ℓ hℓ) hν hirr]

omit hκ hν

/-! ## §4  The kernel of the screening operators at every irrational level -/

/-- For `ν = 0` the degenerate module is the joint kernel of the screening operators on the
polynomials without the sum of the bosons. -/
theorem degenerate_zero_inf (α : ℂ) (d : ℕ) :
    degenerate α (0 : Fin (n + 2) → ℤ) ⊓ gradingWN (n + 2) d =
      screeningKernel (n + 2) (α + 1)⁻¹ d := by
  ext P
  rw [Submodule.mem_inf, mem_degenerate, mem_screeningKernel]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h3, h1, fun i i' hi => ?_⟩
    have h := h2 (Fin.rev i') (Fin.rev i) (by rw [Fin.val_rev, Fin.val_rev]; omega)
    rwa [pairQ_eq_pairCharge, Fin.rev_rev, Fin.rev_rev, Pi.zero_apply, Pi.zero_apply,
      sub_zero] at h
  · rintro ⟨h3, h1, h2⟩
    refine ⟨⟨h1, fun a b hab => ?_⟩, h3⟩
    rw [pairQ_eq_pairCharge, Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact h2 _ _ (by rw [Fin.val_rev, Fin.val_rev]; omega)

include hκ

/-- **An irrational parameter is not exceptional**: the joint kernel of the screening operators at
`(α + 1)⁻¹` has in every degree the dimension that it has at the parameter `1`. -/
theorem notMem_exceptionalAt_of_irrational (d : ℕ) : (α + 1)⁻¹ ∉ exceptionalAt (n + 2) d := by
  intro h
  have h1 := finrank_degenerate_of_irrational (n := n) hκ (ν := 0) (fun _ _ _ => le_rfl) d
  rw [degenerate_zero_inf, degenerate_zero_inf, zero_add, inv_one] at h1
  exact absurd h1.le (not_le.mpr h)

theorem notMem_exceptionalUpTo_of_irrational (D : ℕ) :
    (α + 1)⁻¹ ∉ exceptionalUpTo (n + 2) D := fun h => by
  obtain ⟨d, -, hd⟩ := Set.mem_iUnion₂.mp h
  exact notMem_exceptionalAt_of_irrational hκ d hd

/-- **`W_N` is the joint kernel of the screening operators** on the polynomials without the sum of
the bosons, at every irrational parameter `κ = α + 1`. -/
theorem screeningKernel_eq_wSubmodule_of_irrational {hα : α + 1 ≠ 0} (d : ℕ) :
    screeningKernel (n + 2) (α + 1)⁻¹ d = wSubmodule α hα (n + 2) ⊓ gradingWN (n + 2) d :=
  screeningKernel_eq_wSubmodule_at α hα n (notMem_exceptionalAt_of_irrational hκ d)

end VOA.Miura
