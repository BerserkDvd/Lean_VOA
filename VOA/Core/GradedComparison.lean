/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.GradedCount
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The range of an injective map between graded spaces

Let `X` and `Y` be spaces graded by the natural numbers with operators that are the degree plus a
constant, and let `Φ : X → Y` be an injective linear map that intertwines these operators.  Let `T`
be a subspace of the range of `Φ` that contains a nonzero vector of degree zero, and let `D₀` be the
lowest degree of `X`.

**Theorem** (`GradedCount.range_eq_of_degree`).  If the piece of degree `D₀ + d` of `X` has at most
the dimension of the piece of degree `d` of `T`, for every `d`, then `T` is the range of `Φ`.

## Main declarations

* `GradedCount.mem_of_eigen`, `GradedCount.exists_degree` — the eigenvectors of a degree operator.
* `GradedCount.mem_lowest`, `GradedCount.map_piece` — the map lowers the degree by the lowest degree
  of the source.
* **`GradedCount.range_eq_of_degree`**.
-/

namespace VOA.GradedCount

open Module (End finrank)

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {G : ℕ → Submodule ℂ X} {E : End ℂ X} {a : ℂ}

/-- **The eigenvectors of a degree operator are homogeneous**, if the homogeneous pieces span the
space. -/
theorem mem_of_eigen (hG : ⨆ d, G d = ⊤) (hE : ∀ d, ∀ x ∈ G d, E x = ((d : ℂ) + a) • x) {d : ℕ}
    {x : X} (hx : E x = ((d : ℂ) + a) • x) : x ∈ G d := by
  have h1 : x ∈ ⨆ e, E.eigenspace ((d : ℂ) + a) ⊓ G e :=
    le_iSup_inf hG (c := fun e : ℕ => (e : ℂ) + a)
      (fun _ _ h => Nat.cast_injective (add_right_cancel h)) hE (fun y hy => by
        rw [End.mem_eigenspace_iff] at hy ⊢
        rw [hy, map_smul, hy]) (End.mem_eigenspace_iff.mpr hx)
  refine (iSup_le fun e => ?_ : ⨆ e, E.eigenspace ((d : ℂ) + a) ⊓ G e ≤ G d) h1
  rintro y ⟨hy, hye⟩
  by_cases h0 : y = 0
  · rw [h0]
    exact Submodule.zero_mem _
  · have h2 := (hE e y hye).symm.trans (End.mem_eigenspace_iff.mp hy)
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left h0, sub_eq_zero] at h2
    rwa [← Nat.cast_injective (add_right_cancel h2)]

/-- The eigenvalues of a degree operator are the degrees. -/
theorem exists_degree (hG : ⨆ d, G d = ⊤) (hE : ∀ d, ∀ x ∈ G d, E x = ((d : ℂ) + a) • x) {c : ℂ}
    {x : X} (hx : E x = c • x) (h0 : x ≠ 0) : ∃ d : ℕ, c = d + a := by
  by_contra hcon
  refine h0 ?_
  have h1 : x ∈ ⨆ e, E.eigenspace c ⊓ G e :=
    le_iSup_inf hG (c := fun e : ℕ => (e : ℂ) + a)
      (fun _ _ h => Nat.cast_injective (add_right_cancel h)) hE (fun y hy => by
        rw [End.mem_eigenspace_iff] at hy ⊢
        rw [hy, map_smul, hy]) (End.mem_eigenspace_iff.mpr hx)
  have h2 : ⨆ e, E.eigenspace c ⊓ G e ≤ ⊥ := iSup_le fun e => by
    rintro y ⟨hy, hye⟩
    have h2 := (hE e y hye).symm.trans (End.mem_eigenspace_iff.mp hy)
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h2
    exact (Submodule.mem_bot ℂ).mpr (h2.resolve_left fun h => hcon ⟨e, h.symm⟩)
  exact (Submodule.mem_bot ℂ).mp (h2 h1)

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {H : ℕ → Submodule ℂ Y} {E' : End ℂ Y} {b : ℂ}
  {Φ : X →ₗ[ℂ] Y}

section Lowest

variable (hG : ⨆ d, G d = ⊤) (hH : ⨆ d, H d = ⊤) (hE : ∀ d, ∀ x ∈ G d, E x = ((d : ℂ) + a) • x)
  (hE' : ∀ d, ∀ y ∈ H d, E' y = ((d : ℂ) + b) • y) (hΦ : ∀ x, Φ (E x) = E' (Φ x))
  (hinj : Function.Injective Φ) {D₀ : ℕ} (hlow : ∀ d < D₀, G d = ⊥) (hD : G D₀ ≠ ⊥)

include hG hH hE hE' hΦ hinj hlow hD

/-- **The preimage of a vector of degree zero** under an injective map between graded spaces has the
lowest degree `D₀` of the source. -/
theorem mem_lowest {x₀ : X} (h0 : Φ x₀ ∈ H 0) (hx₀ : x₀ ≠ 0) : x₀ ∈ G D₀ ∧ b = D₀ + a := by
  have h1 : E x₀ = b • x₀ := hinj (by
    rw [hΦ, hE' 0 _ h0, Nat.cast_zero, zero_add, map_smul])
  obtain ⟨D₁, hD₁⟩ := exists_degree hG hE h1 hx₀
  have h2 : x₀ ∈ G D₁ := mem_of_eigen hG hE (by rw [h1, hD₁])
  have h3 : D₀ ≤ D₁ := by
    by_contra hlt
    rw [hlow D₁ (by omega), Submodule.mem_bot] at h2
    exact hx₀ h2
  obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have h4 : E' (Φ x₁) = ((D₀ : ℂ) + a) • Φ x₁ := by rw [← hΦ, hE D₀ _ hx₁, map_smul]
  obtain ⟨d₁, hd₁⟩ := exists_degree hH hE' h4 fun h => hx₁0 (hinj (h.trans (map_zero Φ).symm))
  have h5 : D₀ = D₁ := by
    rw [hD₁, ← add_assoc] at hd₁
    have h6 := add_right_cancel hd₁
    have h7 : D₀ = d₁ + D₁ := by exact_mod_cast h6
    omega
  exact ⟨h5 ▸ h2, by rw [hD₁, h5]⟩

/-- **The pieces of the source are the pieces of the range**, for an injective map between graded
spaces whose range contains a nonzero vector of degree zero, with the degrees shifted by the lowest
degree `D₀` of the source. -/
theorem map_piece {x₀ : X} (h0 : Φ x₀ ∈ H 0) (hx₀ : x₀ ≠ 0) (d : ℕ) :
    (G (D₀ + d)).map Φ = LinearMap.range Φ ⊓ H d := by
  have hb := (mem_lowest hG hH hE hE' hΦ hinj hlow hD h0 hx₀).2
  have hc : ((D₀ + d : ℕ) : ℂ) + a = d + b := by
    rw [hb]
    push_cast
    ring
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨LinearMap.mem_range_self Φ x, mem_of_eigen hH hE' (by
      rw [← hΦ, hE _ _ hx, map_smul, hc])⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, mem_of_eigen hG hE (hinj (by rw [hΦ, hE' d _ hx, map_smul, hc])), rfl⟩

/-- **The range of an injective map between graded spaces**: if `T` is contained in the range,
contains a nonzero vector of degree zero, and its pieces are not smaller than those of the source,
with the degrees shifted by the lowest degree `D₀` of the source, then `T` is the range. -/
theorem range_eq_of_degree (hfin : ∀ d, FiniteDimensional ℂ (G d)) {T : Submodule ℂ Y}
    (hT : T ≤ LinearMap.range Φ) {y₀ : Y} (hy : y₀ ∈ T) (hy0 : y₀ ∈ H 0) (hne : y₀ ≠ 0)
    (hdim : ∀ d, finrank ℂ (G (D₀ + d)) ≤ finrank ℂ (T ⊓ H d : Submodule ℂ Y)) :
    LinearMap.range Φ = T := by
  obtain ⟨x₀, rfl⟩ := hT hy
  have hmap := map_piece hG hH hE hE' hΦ hinj hlow hD hy0 fun h => hne (by rw [h, map_zero])
  -- the pieces of `T` are the images of the pieces of the source
  have hpiece : ∀ d, T ⊓ H d = (G (D₀ + d)).map Φ := fun d => by
    have := hfin (D₀ + d)
    refine Submodule.eq_of_le_of_finrank_le ((inf_le_inf_right _ hT).trans (hmap d).ge) ?_
    rw [← (Submodule.equivMapOfInjective Φ hinj (G (D₀ + d))).finrank_eq]
    exact hdim d
  refine le_antisymm ?_ hT
  rw [LinearMap.range_eq_map, ← hG, Submodule.map_iSup]
  refine iSup_le fun D => ?_
  rcases lt_or_ge D D₀ with h | h
  · rw [hlow D h, Submodule.map_bot]
    exact bot_le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← hpiece d]
    exact inf_le_left

end Lowest

end VOA.GradedCount
