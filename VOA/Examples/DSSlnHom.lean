/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnGhostNumber

/-!
# Homomorphisms of Drinfeld–Sokolov complexes

Let `D₀` and `D` be the data of the complex of `𝔰𝔩_N` in two vertex superalgebras
(`Examples.DSSlnComplex`): currents `J_rs` and ghosts `b_rs, c^rs`, `r < s`.  A *homomorphism* from
`D₀` to `D` is a homomorphism of the vertex superalgebras that takes the currents and the ghosts of
`D₀` to those of `D` (`Data.Hom`).  It takes the hatted currents, the ghost number current and the
state of the differential to the corresponding ones, so it commutes with the differentials and with
the ghost number.

The examples are the identity (`Hom.id`) and the inclusion of a vertex superalgebra into its
square-zero extension by a module (`Examples.DSSlnInduced`).  A statement on the action of the
states of `D₀` on the space of `D` is a statement on the algebra itself in the first case, and on
its modules in the second one.

## Main declarations

* **`DSSln.Data.Hom`**, `Hom.id`.
* `Hom.ι_T`, `Hom.ι_Jhat`, `Hom.ι_g`, `Hom.ι_gen₂`, **`Hom.ι_Q`**, `Hom.ι_sgn`, `Hom.ι_Gh`.
* `Data.Gh_mode` — the ghost number is a derivation of the products.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)

noncomputable section

namespace Data

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}

/-- **A homomorphism of Drinfeld–Sokolov complexes**: an even linear map between the vertex
superalgebras that preserves the vacuum and all products and takes the currents and the ghosts to
the currents and the ghosts. -/
structure Hom (D₀ : Data W₀ N ℓ) (D : Data W N ℓ) where
  /-- The linear map. -/
  ι : M₀ →ₗ[ℂ] M
  ι_vacuum : ι W₀.vacuum = W.vacuum
  ι_mode : ∀ a n b, ι (mode (W₀.Y a) n b) = mode (W.Y (ι a)) n (ι b)
  ι_parity : ∀ p, ∀ a ∈ W₀.parity p, ι a ∈ W.parity p
  ι_J : ∀ r s, ι (D₀.J r s) = D.J r s
  ι_b : ∀ r s, ι (D₀.b r s) = D.b r s
  ι_c : ∀ r s, ι (D₀.c r s) = D.c r s

/-- The ghost number of a mode of a state on a vector. -/
theorem Gh_mode (D : Data W N ℓ) (a v : M) (n : ℤ) :
    D.Gh (mode (W.Y a) n v) = mode (W.Y (D.Gh a)) n v + mode (W.Y a) n (D.Gh v) := by
  have key : ∀ {q : ZMod 2} {a : M}, a ∈ W.parity q →
      D.Gh (mode (W.Y a) n v) = mode (W.Y (D.Gh a)) n v + mode (W.Y a) n (D.Gh v) := by
    intro q a ha
    have h := zero_mode_comm D.H D.g_even ha n v
    rw [koszul_zero_left, one_smul] at h
    rw [Gh_apply, Gh_apply, Gh_apply, h, map_neg, mode_neg, LinearMap.neg_apply, map_neg]
    abel
  obtain ⟨u, hu, w, hw, rfl⟩ := (BRST.parGrading W).exists_parity_decomp a
  simp only [map_add, mode_add, LinearMap.add_apply, key hu, key hw]
  abel

namespace Hom

/-- The identity of a complex. -/
def id (D : Data W N ℓ) : D.Hom D where
  ι := LinearMap.id
  ι_vacuum := rfl
  ι_mode _ _ _ := rfl
  ι_parity _ _ h := h
  ι_J _ _ := rfl
  ι_b _ _ := rfl
  ι_c _ _ := rfl

variable {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} (φ : D₀.Hom D)

theorem ι_T (a : M₀) : φ.ι (D₀.H.T a) = D.H.T (φ.ι a) := by
  rw [T_eq, T_eq, φ.ι_mode, φ.ι_vacuum]

theorem ι_Bc (a b d e : Fin N) : φ.ι (D₀.B a b (D₀.c d e)) = D.B a b (D.c d e) := by
  rw [B, φ.ι_mode, φ.ι_b, φ.ι_c]

theorem ι_Gam (r s : Fin N) : φ.ι (D₀.Gam r s) = D.Gam r s := by
  simp only [Gam, map_sub, map_sum, φ.ι_Bc]

theorem ι_Jhat (r s : Fin N) : φ.ι (D₀.Jhat r s) = D.Jhat r s := by
  rw [Jhat, map_add, φ.ι_J, φ.ι_Gam, Jhat]

theorem ι_g : φ.ι D₀.g = D.g := by
  simp only [g, map_sum, φ.ι_Bc]

theorem ι_hd (p m : ℕ) : φ.ι (hd D₀.Jhat p m) = hd D.Jhat p m := by
  rw [map_hd]
  simp only [φ.ι_Jhat]

theorem ι_gen₂ (s : Sp N) : φ.ι (D₀.gen₂ s) = D.gen₂ s := by
  cases s with
  | e γ => exact map_zero _
  | b γ => exact map_zero _
  | x γ => exact φ.ι_hd _ _
  | c γ => exact φ.ι_c _ _
  | p d => exact φ.ι_hd _ _

theorem ι_q (χ : ℂ) : φ.ι (D₀.q χ) = D.q χ := by
  have h1 : ∀ r s, φ.ι (mode (W₀.Y (D₀.Jchi χ r s)) (-1) (D₀.c r s)) =
      mode (W.Y (D.Jchi χ r s)) (-1) (D.c r s) := fun r s => by
    rw [φ.ι_mode, φ.ι_c, Jchi, map_add, map_smul, φ.ι_J, φ.ι_vacuum, Jchi]
  have h2 : ∀ i j k, φ.ι (D₀.C i j (D₀.C j k (D₀.b i k))) = D.C i j (D.C j k (D.b i k)) :=
    fun i j k => by rw [C, φ.ι_mode, C, φ.ι_mode, φ.ι_c, φ.ι_c, φ.ι_b]
  simp only [q, cub, map_sub, map_sum, h1, h2]

/-- **A homomorphism commutes with the differentials.** -/
theorem ι_Q (χ : ℂ) (v : M₀) : φ.ι (D₀.Q χ v) = D.Q χ (φ.ι v) := by
  rw [Q, φ.ι_mode, φ.ι_q, Q]

theorem ι_sgn (a : M₀) : φ.ι (BRST.sgn W₀ a) = BRST.sgn W (φ.ι a) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (BRST.parGrading W₀).exists_parity_decomp a
  rw [map_add, map_add, map_add, map_add, BRST.sgn_homog hu, BRST.sgn_homog hv,
    BRST.sgn_homog (φ.ι_parity 0 u hu), BRST.sgn_homog (φ.ι_parity 1 v hv), map_smul, map_smul]

/-- A homomorphism commutes with the ghost number. -/
theorem ι_Gh (a : M₀) : φ.ι (D₀.Gh a) = D.Gh (φ.ι a) := by
  rw [Gh_apply, Gh_apply, map_neg, φ.ι_mode, φ.ι_g]

include φ in
theorem trace (htr : ∑ t, D₀.J t t = 0) : ∑ t, D.J t t = 0 := by
  rw [← map_zero φ.ι, ← htr, map_sum]
  exact Finset.sum_congr rfl fun t _ => (φ.ι_J t t).symm

end Hom

end Data

end

end VOA.DSSln
