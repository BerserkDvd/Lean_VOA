/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnScreeningKoszul
import VOA.Examples.HeisenbergNVertexOperator

/-!
# The Miura images of closed vectors are killed by the screening operators

Let the Drinfeld–Sokolov complex of `𝔰𝔩_N` be freely generated, at a level `ℓ` with
`ℓ + N ≠ 0`.  For a simple root `(i, i+1)` the *screening operator* is the zero mode
`vop q β 0` of the vertex operator of `Examples.HeisenbergNVertexOperator` on the bosons at
level `ℓ + N`, with `β = 1/(ℓ + N)` and with the charges `q` of the ghost `c^{i,i+1}` under
the diagonal hatted currents (`scrCharge`): `q = e_j − e_{j+1}` for the bosons
`j = N − 2 − i`, `j + 1`.

**Theorem** (`DSSln.Data.vop_miura_eq_zero`).  If `s` lies in the span of the monomials in the
hatted generators and `Q s = 0`, the screening operators kill the Miura image of `s`.

## The proof

Let `b = b_{i,i+1}`.  The operator

  `Λ v = ∑_{n ≥ 0} V₍₋ₙ₋₁₎ (miuraK (b₍ₙ₎ v))`

(`lam`; the sum is finite on every vector) reads the coefficient of the ghost `c^{i,i+1}` in a
vector of depth one and replaces the ghost by the vertex operator.  On the span of the hatted
monomials:

* it kills the eigenvectors of the principal grading of depth different from one
  (`lam_eq_zero_of_eigen`);
* it intertwines the creation modes of the diagonal hatted currents with the bosons (`lam_Hd`,
  `lam_Jhat_diag`), because the commutator of such a mode with `b₍ₙ₎` and with `V₍ⱼ₎` is the
  same multiple of `b₍ₙ₋ₘ₋₁₎` and of `V₍ⱼ₋ₘ₋₁₎`;
* on a vector `s₀` of depth zero, `Λ (c^{ab}₍ⱼ₎ s₀)` is `V₍ⱼ₎ (miura s₀)` for the ghost of the
  root and zero for the others, for every `j` (`scrInt_of_depth_zero`);
* it kills `Q₀` of the vectors of depth one (`lam_Q_zero_st`): by the formula of Arakawa and
  Molev, `Q₀ Ĵ_{t+1,t} = :(Ĵ_tt − Ĵ_{t+1,t+1}) c^{t,t+1}: + (ℓ + N) ∂c^{t,t+1}`, and the
  normally ordered product of the boson `q·φ` with the vertex operator is `(ℓ + N)` times its
  derivative (`HeisenbergN.vop_nprod`).

Since `Q = Q₀ + Q'`, with `Q₀` of depth zero and `Q'` the sum of the zero modes of the ghosts
of the simple roots, `Λ (Q v) = V₍₀₎ (miura v)` for every `v` in the span (`lam_Q_one`).

## Main declarations

* `DSSln.scrCharge`, `sum_thetaHd_scrCharge` — the charges.
* `DSSln.Data.lam`, `lam_eq_sum`, `lam_eq_zero_of_eigen`, `lam_Hd`, `lam_c_neg`.
* `DSSln.Data.ScrInt`, `scrInt_of_depth_zero`, `lam_Q_zero_Jhat`, `lam_Q_zero_st`.
* `DSSln.Data.lam_Q_one`, **`vop_miura_eq_zero`.**
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc Sl2SemiInfinite HeisenbergN MvPolynomial

noncomputable section

variable {N : ℕ}

/-! ## §1  The charges -/

/-- The charges of the ghost `c^{i,i'}` under the images of the diagonal hatted currents: one
on the boson of `i'`, minus one on the boson of `i`. -/
def scrCharge (i i' : Fin N) (a : Fin N) : ℂ := theta i' a - theta i a

theorem bpoly_eq_linX (θ : Fin N → ℂ) (n : ℕ) : bpoly θ n = linX θ n := rfl

theorem oscθ_eq_oscQ (κ : ℂ) (θ : Fin N → ℂ) (m : ℤ) : oscθ κ θ m = oscQ κ θ m := rfl

theorem sum_thetaHd_theta (m : ℕ) (s : Fin N) :
    ∑ a : Fin N, thetaHd m a * theta s a = ∑ t : Fin N, ind m t * kd N t t s s := by
  simp only [thetaHd, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t.val < m
  · simp only [ite_eq_left h]
    rw [ind, ite_eq_left h, one_mul, sum_theta_mul]
  · simp only [ite_eq_right h, zero_mul, Finset.sum_const_zero]
    rw [ind, ite_eq_right h, zero_mul]

/-- The pairing of the charges with the image of a sum of diagonal hatted currents. -/
theorem sum_thetaHd_scrCharge (m : ℕ) (i i' : Fin N) :
    ∑ a : Fin N, thetaHd m a * scrCharge i i' a = ind m i' - ind m i := by
  simp only [scrCharge, mul_sub, Finset.sum_sub_distrib, sum_thetaHd_theta]
  rw [← Finset.sum_sub_distrib]
  have hk : ∀ t s : Fin N, kd N t t s s = (if t = s then (1 : ℂ) else 0) - (N : ℂ)⁻¹ := by
    intro t s
    rw [kd, ite_eq_left (show t = t ∧ s = s from ⟨rfl, rfl⟩)]
    by_cases h : t = s
    · rw [ite_eq_left ⟨h, h.symm⟩, ite_eq_left h]
    · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h]
  have hm : ∀ t s : Fin N, ind m t * (if t = s then (1 : ℂ) else 0) =
      if t = s then ind m t else 0 := by
    intro t s
    by_cases h : t = s
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have e : ∀ t : Fin N, ind m t * kd N t t i' i' - ind m t * kd N t t i i =
      (if t = i' then ind m t else 0) - (if t = i then ind m t else 0) := by
    intro t
    rw [hk, hk, mul_sub, mul_sub, hm, hm]
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem bpoly_theta_sub (t t' : Fin N) (r : ℕ) :
    bpoly (theta t) r - bpoly (theta t') r = -linX (scrCharge t t') r := by
  simp only [bpoly, linX, scrCharge, sub_smul, Finset.sum_sub_distrib]
  ring

theorem oscθ_theta_sub (κ : ℂ) (t t' : Fin N) (r : ℤ) (p : FockN N) :
    oscθ κ (theta t) r p - oscθ κ (theta t') r p = -oscQ κ (scrCharge t t') r p := by
  simp only [oscθ, oscQ, scrCharge, sub_smul, Finset.sum_sub_distrib, LinearMap.sub_apply]
  abel

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ) (hF : D.Free) (i i' : Fin N)

/-! ## §2  The operator `Λ` -/

/-- The terms of the sum that defines `Λ`. -/
def lamTerm (v : M) (n : ℕ) : FockN N :=
  vop (scrCharge i i') (ℓ + N)⁻¹ (-(n : ℤ) - 1) (D.miuraK hF (mode (W.Y (D.b i i')) n v))

theorem b_mode_eventually (v : M) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → mode (W.Y (D.b i i')) n v = 0 := by
  obtain ⟨K, hK⟩ := W.regularity (D.b i i') v
  exact ⟨K.toNat, fun n hn => hK n (by omega)⟩

theorem lamTerm_eq_zero {v : M} {n : ℕ} (h : mode (W.Y (D.b i i')) n v = 0) :
    D.lamTerm hF i i' v n = 0 := by
  rw [lamTerm, h, map_zero, map_zero]

/-- The sum of the terms. -/
def lamFun (v : M) : FockN N := ∑ᶠ n : ℕ, D.lamTerm hF i i' v n

theorem lamFun_eq_sum (v : M) (K : ℕ)
    (hK : ∀ n : ℕ, K ≤ n → mode (W.Y (D.b i i')) n v = 0) :
    D.lamFun hF i i' v = ∑ n ∈ Finset.range K, D.lamTerm hF i i' v n := by
  rw [lamFun]
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hn (D.lamTerm_eq_zero hF i i' (hK n (not_lt.mp h)))

/-- **The operator `Λ`**: `Λ v = ∑ₙ V₍₋ₙ₋₁₎ (miuraK (b₍ₙ₎ v))`. -/
def lam : M →ₗ[ℂ] FockN N where
  toFun := D.lamFun hF i i'
  map_add' u v := by
    obtain ⟨K₁, h₁⟩ := D.b_mode_eventually i i' u
    obtain ⟨K₂, h₂⟩ := D.b_mode_eventually i i' v
    have hu : ∀ n : ℕ, max K₁ K₂ ≤ n → mode (W.Y (D.b i i')) n u = 0 :=
      fun n hn => h₁ n (le_trans (le_max_left _ _) hn)
    have hv : ∀ n : ℕ, max K₁ K₂ ≤ n → mode (W.Y (D.b i i')) n v = 0 :=
      fun n hn => h₂ n (le_trans (le_max_right _ _) hn)
    rw [D.lamFun_eq_sum hF i i' (u + v) (max K₁ K₂)
        (fun n hn => by rw [map_add, hu n hn, hv n hn, add_zero]),
      D.lamFun_eq_sum hF i i' u _ hu, D.lamFun_eq_sum hF i i' v _ hv,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [lamTerm, map_add]
  map_smul' c v := by
    obtain ⟨K, h⟩ := D.b_mode_eventually i i' v
    rw [D.lamFun_eq_sum hF i i' (c • v) K (fun n hn => by rw [map_smul, h n hn, smul_zero]),
      D.lamFun_eq_sum hF i i' v K h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [lamTerm, map_smul, RingHom.id_apply]

theorem lam_eq_sum (v : M) (K : ℕ) (hK : ∀ n : ℕ, K ≤ n → mode (W.Y (D.b i i')) n v = 0) :
    D.lam hF i i' v = ∑ n ∈ Finset.range K, D.lamTerm hF i i' v n :=
  D.lamFun_eq_sum hF i i' v K hK

variable {i i'}

/-- **`Λ` kills the eigenvectors of the principal grading of depth different from one.** -/
theorem lam_eq_zero_of_eigen (hi : i'.val = i.val + 1) {v : M} (hv : v ∈ D.hatSpan) {δ : ℂ}
    (hδ : δ ≠ 1) (he : D.Dρ v = δ • v) : D.lam hF i i' v = 0 := by
  have hlt : i < i' := by
    rw [Fin.lt_def]
    omega
  obtain ⟨K, hK⟩ := D.b_mode_eventually i i' v
  rw [D.lam_eq_sum hF i i' v K hK]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hz := b_mode_mem_bSpan hF hi hv (n : ℤ)
  have he' := (D.shift_b i i' (n : ℤ)).apply_eigen he
  have h0 := D.miuraK_Dρ hF hlt hz
  rw [he', map_smul] at h0
  have hne : δ + ((i.val : ℂ) - i'.val) ≠ 0 := by
    rw [hi]
    push_cast
    intro h
    apply hδ
    linear_combination h
  rw [lamTerm, (smul_eq_zero.mp h0).resolve_left hne, map_zero]

/-- **`Λ` intertwines the creation modes of the sums of diagonal hatted currents** with the
multiplication by the creation polynomials of their images. -/
theorem lam_Hd (hi : i'.val = i.val + 1) (m' n : ℕ) {v : M} (hv : v ∈ D.hatSpan) :
    D.lam hF i i' (mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) v) =
      bpoly (thetaHd m') n * D.lam hF i i' v := by
  have hlt : i < i' := by
    rw [Fin.lt_def]
    omega
  obtain ⟨K, hK⟩ := D.b_mode_eventually i i' v
  have hcomm : ∀ k : ℤ, mode (W.Y (D.b i i')) k (mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) v) =
      mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) (mode (W.Y (D.b i i')) k v) -
        (ind m' i - ind m' i') • mode (W.Y (D.b i i')) (-(n : ℤ) - 1 + k) v := by
    intro k
    have h := D.comm_hd_b hi 0 m' (-(n : ℤ) - 1) k v
    rw [ite_eq_left rfl] at h
    exact eq_sub_of_add_eq h.symm
  have hterm : ∀ k : ℕ, D.lamTerm hF i i' (mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) v) k =
      vop (scrCharge i i') (ℓ + N)⁻¹ (-(k : ℤ) - 1)
          (bpoly (thetaHd m') n * D.miuraK hF (mode (W.Y (D.b i i')) k v)) -
        (ind m' i - ind m' i') • vop (scrCharge i i') (ℓ + N)⁻¹ (-(k : ℤ) - 1)
          (D.miuraK hF (mode (W.Y (D.b i i')) (-(n : ℤ) - 1 + k) v)) := by
    intro k
    rw [lamTerm, hcomm, map_sub, map_smul, map_sub, map_smul,
      D.miuraK_Hd hF hi m' n (b_mode_mem_bSpan hF hi hv k)]
  have hK' : ∀ k : ℕ, K + (n + 1) ≤ k →
      mode (W.Y (D.b i i')) k (mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) v) = 0 := by
    intro k hk
    rw [hcomm, hK k (by omega), map_zero,
      show -(n : ℤ) - 1 + (k : ℤ) = ((k - (n + 1) : ℕ) : ℤ) by omega,
      hK (k - (n + 1)) (by omega), smul_zero, sub_zero]
  have h1 : ∑ k ∈ Finset.range (K + (n + 1)), vop (scrCharge i i') (ℓ + N)⁻¹ (-(k : ℤ) - 1)
        (bpoly (thetaHd m') n * D.miuraK hF (mode (W.Y (D.b i i')) k v)) =
      ∑ k ∈ Finset.range K, vop (scrCharge i i') (ℓ + N)⁻¹ (-(k : ℤ) - 1)
        (bpoly (thetaHd m') n * D.miuraK hF (mode (W.Y (D.b i i')) k v)) := by
    rw [Finset.sum_range_add, add_eq_left]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hK (K + j) (by omega), map_zero, mul_zero, map_zero]
  have h2 : ∑ k ∈ Finset.range (K + (n + 1)), vop (scrCharge i i') (ℓ + N)⁻¹ (-(k : ℤ) - 1)
        (D.miuraK hF (mode (W.Y (D.b i i')) (-(n : ℤ) - 1 + k) v)) =
      ∑ j ∈ Finset.range K, vop (scrCharge i i') (ℓ + N)⁻¹ (-(j : ℤ) - 1 - n - 1)
        (D.miuraK hF (mode (W.Y (D.b i i')) j v)) := by
    rw [add_comm K (n + 1), Finset.sum_range_add, add_eq_right.mpr]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show -(n : ℤ) - 1 + ((n + 1 + j : ℕ) : ℤ) = (j : ℤ) by push_cast; ring,
        show -((n + 1 + j : ℕ) : ℤ) - 1 = -(j : ℤ) - 1 - n - 1 by push_cast; ring]
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [show -(n : ℤ) - 1 + (k : ℤ) = -((n - k : ℕ) : ℤ) - 1 by omega,
        D.miuraK_bCre hF hlt (mem_bCre (n - k) hv), map_zero]
  have hR : ∀ k ∈ Finset.range K, bpoly (thetaHd m') n * D.lamTerm hF i i' v k =
      vop (scrCharge i i') (ℓ + N)⁻¹ (-(k : ℤ) - 1)
          (bpoly (thetaHd m') n * D.miuraK hF (mode (W.Y (D.b i i')) k v)) -
        (ind m' i - ind m' i') • vop (scrCharge i i') (ℓ + N)⁻¹ (-(k : ℤ) - 1 - n - 1)
          (D.miuraK hF (mode (W.Y (D.b i i')) k v)) := by
    intro k _
    rw [lamTerm, bpoly_eq_linX, vop_linX_mul, sum_thetaHd_scrCharge]
    module
  rw [D.lam_eq_sum hF i i' _ (K + (n + 1)) hK', D.lam_eq_sum hF i i' v K hK,
    Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.smul_sum, h1, h2,
    Finset.mul_sum, Finset.sum_congr rfl hR, Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- `Λ` intertwines the creation modes of a diagonal hatted current. -/
theorem lam_Jhat_diag (hi : i'.val = i.val + 1) (t : Fin N) (r : ℕ) {v : M}
    (hv : v ∈ D.hatSpan) :
    D.lam hF i i' (mode (W.Y (D.Jhat t t)) (-(r : ℤ) - 1) v) =
      bpoly (theta t) r * D.lam hF i i' v := by
  have e : D.Jhat t t = D.Hd (t.val + 1) - D.Hd t.val := by
    have h := hd_sub D.Jhat (le_refl t)
    rw [Nat.sub_self] at h
    exact h
  have e2 : bpoly (theta t) r = bpoly (thetaHd (t.val + 1)) r - bpoly (thetaHd t.val) r := by
    simp only [bpoly, ← Finset.sum_sub_distrib, ← sub_smul, ← theta_eq_sub]
  rw [e, map_sub, mode_sub, LinearMap.sub_apply, map_sub, D.lam_Hd hF hi _ r hv,
    D.lam_Hd hF hi _ r hv, e2, sub_mul]

/-- **`Λ` on a creation mode of a ghost `c`**: the vertex operator for the ghost of the root,
zero for the others. -/
theorem lam_c_neg (hi : i'.val = i.val + 1) (a b : Fin N) (n : ℕ) {v : M}
    (hv : v ∈ D.hatSpan) :
    D.lam hF i i' (mode (W.Y (D.c a b)) (-(n : ℤ) - 1) v) =
      if a = i ∧ b = i' then
        vop (scrCharge i i') (ℓ + N)⁻¹ (-(n : ℤ) - 1) (D.miura hF v) else 0 := by
  have hlt : i < i' := by
    rw [Fin.lt_def]
    omega
  obtain ⟨K, hK⟩ := D.b_mode_eventually i i' v
  have hterm : ∀ k : ℕ, D.lamTerm hF i i' (mode (W.Y (D.c a b)) (-(n : ℤ) - 1) v) k =
      if k = n ∧ a = i ∧ b = i' then
        vop (scrCharge i i') (ℓ + N)⁻¹ (-(n : ℤ) - 1) (D.miura hF v) else 0 := by
    intro k
    rw [lamTerm, D.anti_b_c i i' a b k (-(n : ℤ) - 1) v, map_add, map_neg,
      D.miuraK_c hF hlt a b n (b_mode_mem_bSpan hF hi hv k), neg_zero, zero_add]
    by_cases hc : k = n ∧ a = i ∧ b = i'
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      rw [ite_eq_left ⟨by ring, rfl, rfl, hlt⟩, ite_eq_left ⟨rfl, rfl, rfl⟩,
        D.miuraK_eq_miura hF hv]
    · rw [ite_eq_right (fun hh => hc ⟨by omega, hh.2.1.symm, hh.2.2.1.symm⟩), map_zero,
        map_zero, ite_eq_right hc]
  have hK' : ∀ k : ℕ, max K (n + 1) ≤ k →
      mode (W.Y (D.b i i')) k (mode (W.Y (D.c a b)) (-(n : ℤ) - 1) v) = 0 := by
    intro k hk
    have h1 := le_trans (le_max_left K (n + 1)) hk
    have h2 := le_trans (le_max_right K (n + 1)) hk
    rw [D.anti_b_c i i' a b k (-(n : ℤ) - 1) v, hK k h1, map_zero, neg_zero, zero_add,
      ite_eq_right (fun hh => by omega)]
  rw [D.lam_eq_sum hF i i' _ _ hK', Finset.sum_congr rfl fun k _ => hterm k]
  by_cases hc : a = i ∧ b = i'
  · rw [ite_eq_left hc, Finset.sum_eq_single n]
    · rw [ite_eq_left ⟨rfl, hc⟩]
    · intro k _ hk
      rw [ite_eq_right (fun hh => hk hh.1)]
    · intro hn
      exact absurd (Finset.mem_range.mpr
        (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right K (n + 1)))) hn
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right (fun hh => hc hh.2)

/-! ## §3  The ghosts `c` on the vectors of depth zero -/

variable (i i')

/-- `Λ` takes the modes of the ghosts `c` at a vector to the modes of the vertex operator. -/
def ScrInt (v : M) : Prop :=
  ∀ (a b : Fin N) (j : ℤ), D.lam hF i i' (mode (W.Y (D.c a b)) j v) =
    if a = i ∧ b = i' then vop (scrCharge i i') (ℓ + N)⁻¹ j (D.miura hF v) else 0

variable {i i'}

theorem scrInt_vacuum (hi : i'.val = i.val + 1) : D.ScrInt hF i i' W.vacuum := by
  intro a b j
  rcases le_or_gt 0 j with hj | hj
  · rw [(W.creation _).2 j hj, map_zero, D.miura_vacuum hF, vop_one_of_nonneg _ _ hj, ite_self]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) - 1 := ⟨(-j - 1).toNat, by omega⟩
    exact D.lam_c_neg hF hi a b n D.vacuum_mem_hatSpan

/-- **Adding a creation mode of a sum of diagonal hatted currents preserves the property**:
the commutators agree. -/
theorem scrInt_slotX (hi : i'.val = i.val + 1) {l : Slot N} (hl : (ofLex l).1.ht = 1) {w : M}
    (hw : w ∈ D.hatSpan) (hP : D.ScrInt hF i i' w) :
    D.ScrInt hF i i' (slotX W D.gen₂ l w) := by
  intro a b j
  have hX := D.slotX_cartan hl
  have hc := D.comm_Hd_c ((ofLex l).1.i.val + 1) a b (-((ofLex l).2 : ℤ) - 1) j w
  have e : mode (W.Y (D.c a b)) j (slotX W D.gen₂ l w) =
      mode (W.Y (D.Hd ((ofLex l).1.i.val + 1))) (-((ofLex l).2 : ℤ) - 1)
          (mode (W.Y (D.c a b)) j w) -
        (ind ((ofLex l).1.i.val + 1) b - ind ((ofLex l).1.i.val + 1) a) •
          mode (W.Y (D.c a b)) (-((ofLex l).2 : ℤ) - 1 + j) w := by
    rw [hX]
    exact eq_sub_of_add_eq hc.symm
  have hmem : mode (W.Y (D.c a b)) j w ∈ D.hatSpan :=
    D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF a b) hw j
  rw [e, map_sub, map_smul, D.lam_Hd hF hi _ _ hmem, hP a b j, hP a b _,
    D.miura_slotX hF hl hw]
  by_cases hcnd : a = i ∧ b = i'
  · obtain ⟨rfl, rfl⟩ := hcnd
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
    change _ = vop _ _ j (bpoly (thetaHd ((ofLex l).1.i.val + 1)) (ofLex l).2 * _)
    rw [bpoly_eq_linX, vop_linX_mul, sum_thetaHd_scrCharge,
      show j - ((ofLex l).2 : ℤ) - 1 = -((ofLex l).2 : ℤ) - 1 + j by ring]
  · rw [ite_eq_right hcnd, ite_eq_right hcnd, ite_eq_right hcnd, mul_zero, smul_zero, sub_zero]

theorem scrInt_pow (hi : i'.val = i.val + 1) {l : Slot N} (hl : (ofLex l).1.ht = 1) {w : M}
    (hw : w ∈ D.hatSpan) (hP : D.ScrInt hF i i' w) :
    ∀ k : ℕ, D.ScrInt hF i i' ((slotX W D.gen₂ l ^ k) w) ∧
      (slotX W D.gen₂ l ^ k) w ∈ D.hatSpan
  | 0 => ⟨hP, hw⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := scrInt_pow hi hl hw hP k
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨D.scrInt_slotX hF hi hl h2 h1,
      D.mode_mem_hatSpan hF (D.gen₂_mem_hatSpan hF _) h2 _⟩

/-- The monomials of depth zero have the property. -/
theorem scrInt_depth_zero (hi : i'.val = i.val + 1) :
    ∀ κ₂ : Slot N →₀ ℕ × Fin 2, hatDepth κ₂ 0 = 0 → D.ScrInt hF i i' (D.hatState κ₂ 0) := by
  intro κ₂
  induction κ₂ using Finsupp.induction_on_min with
  | zero =>
    intro _
    rw [D.hatState_zero]
    exact D.scrInt_vacuum hF hi
  | single_add a t f hf ht ih =>
    intro h0
    have hmemf : ∀ l ∈ f.support, l ∈ (Finsupp.single a t + f).support := fun l hl => by
      rw [Finsupp.mem_support_iff, single_add_apply_of_mem hf hl]
      exact Finsupp.mem_support_iff.mp hl
    have hf0 : hatDepth f 0 = 0 := by
      obtain ⟨-, hκ⟩ := hatDepth_eq_zero h0
      refine hatDepth_eq_zero_of fun l hl => ?_
      have h := hκ l (hmemf l hl)
      rwa [single_add_apply_of_mem hf hl] at h
    have ha : a ∈ (Finsupp.single a t + f).support := by
      rw [Finsupp.mem_support_iff, single_add_apply_self hf]
      exact ht
    obtain ⟨hht, hε⟩ := ht_of_depth_zero h0 ha
    rw [single_add_apply_self hf] at hε
    have e : D.hatState (Finsupp.single a t + f) 0 =
        (slotX W D.gen₂ a ^ t.1) (D.hatState f 0) := by
      rw [hatState, sprod_single_add _ hf ht, Module.End.mul_apply, hatState]
      change (slotX W D.gen₂ a ^ t.1 * slotC W D.gen₂ a ^ t.2.val) _ = _
      rw [hε, Fin.val_zero, pow_zero, mul_one]
    rw [e]
    exact (D.scrInt_pow hF hi hht (D.hatState_mem f 0) (ih hf0) t.1).1

include hF in
/-- The vectors of depth zero of the span of the hatted monomials are combinations of the
monomials of depth zero. -/
theorem mem_span_depth_zero {v : M} (hv : v ∈ D.hatSpan) (h0 : D.Dρ v = 0) :
    v ∈ Submodule.span ℂ
      {z | ∃ κ₂ : Slot N →₀ ℕ × Fin 2, hatDepth κ₂ 0 = 0 ∧ z = D.hatState κ₂ 0} := by
  have h : (∑ j ∈ ((D.hatBasis hF).repr ⟨v, hv⟩).support,
      (D.hatBasis hF).repr ⟨v, hv⟩ j • (D.hatBasis hF j : M)) = v := by
    have h' := congrArg Subtype.val ((D.hatBasis hF).linearCombination_repr ⟨v, hv⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h'
    simpa only [Submodule.coe_smul] using h'
  rw [← h]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [D.hatBasis_apply]
  by_cases hd : hatDepth j.1 j.2 = 0
  · obtain ⟨hω, -⟩ := hatDepth_eq_zero hd
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, ?_⟩)
    · rw [← hω]
      exact hd
    · rw [hω]
  · have h1 := D.repr_Dρ hF ⟨v, hv⟩ j
    have e : (⟨D.Dρ v, D.Dρ_mem_hatSpan hv⟩ : D.hatSpan) = 0 := Subtype.ext h0
    rw [e, map_zero, Finsupp.zero_apply] at h1
    have hc : (D.hatBasis hF).repr ⟨v, hv⟩ j = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hd)
    rw [hc, zero_smul]
    exact Submodule.zero_mem _

/-- **The vectors of depth zero have the property.** -/
theorem scrInt_of_depth_zero (hi : i'.val = i.val + 1) {v : M} (hv : v ∈ D.hatSpan)
    (h0 : D.Dρ v = 0) : D.ScrInt hF i i' v := by
  intro a b j
  have key : ∀ u ∈ Submodule.span ℂ
      {z | ∃ κ₂ : Slot N →₀ ℕ × Fin 2, hatDepth κ₂ 0 = 0 ∧ z = D.hatState κ₂ 0},
      D.lam hF i i' (mode (W.Y (D.c a b)) j u) =
        if a = i ∧ b = i' then vop (scrCharge i i') (ℓ + N)⁻¹ j (D.miura hF u) else 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨κ₂, hκ, rfl⟩ := hz
      exact D.scrInt_depth_zero hF hi κ₂ hκ a b j
    | zero => simp only [map_zero, ite_self]
    | add y z _ _ hy hz =>
      rw [map_add, map_add, hy, hz, map_add, map_add]
      split_ifs <;> simp
    | smul c y _ hy =>
      rw [map_smul, map_smul, hy, map_smul, map_smul]
      split_ifs <;> simp
  exact key v (D.mem_span_depth_zero hF hv h0)

include hF in
/-- The differential of the zero character kills the vectors of depth zero. -/
theorem Q_zero_of_depth_zero {v : M} (hv : v ∈ D.hatSpan) (h0 : D.Dρ v = 0) :
    D.Q 0 v = 0 := by
  have key : ∀ u ∈ Submodule.span ℂ
      {z | ∃ κ₂ : Slot N →₀ ℕ × Fin 2, hatDepth κ₂ 0 = 0 ∧ z = D.hatState κ₂ 0},
      D.Q 0 u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨κ₂, hκ, rfl⟩ := hz
      exact D.Q_zero_hatState hκ
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  exact key v (D.mem_span_depth_zero hF hv h0)

/-! ## §4  The differential of the zero character in depth one -/

/-- The differential of the zero character on the hatted current of a negative simple root. -/
theorem Q_zero_Jhat_sub {t t' : Fin N} (ht : t'.val = t.val + 1) :
    D.Q 0 (D.Jhat t' t) =
      mode (W.Y (D.Jhat t t - D.Jhat t' t')) (-1) (D.c t t') + (ℓ + N) • D.H.T (D.c t t') := by
  have hlt : t < t' := by
    rw [Fin.lt_def]
    omega
  have h1 : (∑ a, if t < a then mode (W.Y (D.Jhat a t)) (-1) (D.c a t') else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      by_cases h : t < a
      · rw [ite_eq_left h, D.c_of_not_lt (by rw [Fin.lt_def] at h ⊢; omega), map_zero]
      · rw [ite_eq_right h]
  have h2 : (∑ a, if a < t' then D.C t a (D.Jhat t' a) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      by_cases h : a < t'
      · rw [ite_eq_left h, D.C_of_not_lt (by rw [Fin.lt_def] at h ⊢; omega),
          LinearMap.zero_apply]
      · rw [ite_eq_right h]
  rw [D.Q_Jhat_lt 0 hlt, h1, h2]
  simp only [chi_zero, zero_smul, Finset.sum_const_zero, add_zero, sub_zero]

/-- **`Λ` kills the differential of the zero character of a creation mode of the hatted current
of a negative simple root applied to a vector of depth zero.** -/
theorem lam_Q_zero_Jhat (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) {t t' : Fin N}
    (ht : t'.val = t.val + 1) (n : ℕ) {s₀ : M} (hs : s₀ ∈ D.hatSpan) (h0 : D.Dρ s₀ = 0) :
    D.lam hF i i' (D.Q 0 (mode (W.Y (D.Jhat t' t)) (-(n : ℤ) - 1) s₀)) = 0 := by
  have hP := D.scrInt_of_depth_zero hF hi hs h0
  have hΔe : D.Jhat t t - D.Jhat t' t' ∈ W.parity 0 :=
    Submodule.sub_mem _ (D.Jhat_even t t) (D.Jhat_even t' t')
  have hΔmem : D.Jhat t t - D.Jhat t' t' ∈ D.hatSpan :=
    Submodule.sub_mem _ (D.Jhat_mem_hatSpan hF le_rfl) (D.Jhat_mem_hatSpan hF le_rfl)
  obtain ⟨B, hB⟩ := vop_nprod (κ := ℓ + N) (β := (ℓ + N)⁻¹) (mul_inv_cancel₀ hκ)
    (scrCharge i i') (D.miura hF s₀)
  obtain ⟨K₁, hK₁⟩ := W.regularity (D.c t t') s₀
  obtain ⟨L₁, hL₁⟩ := W.regularity (D.Jhat t t - D.Jhat t' t') s₀
  set K : ℕ := max (K₁.toNat + (n + 1)) (B + (n + 1)) with hKdef
  set L : ℕ := max L₁.toNat B with hLdef
  have hK : ∀ r : ℕ, K ≤ r → mode (W.Y (D.c t t')) (-(n : ℤ) - 1 + r) s₀ = 0 := by
    intro r hr
    have := le_trans (le_max_left _ _) hr
    exact hK₁ _ (by omega)
  have hL : ∀ r : ℕ, L ≤ r → mode (W.Y (D.Jhat t t - D.Jhat t' t')) r s₀ = 0 := by
    intro r hr
    have := le_trans (le_max_left _ _) hr
    exact hL₁ _ (by omega)
  have hnp := NPCalc.nprod_apply D.H hΔe (D.c_odd t t') (-(n : ℤ) - 1) s₀ K L hK hL
  rw [koszul_zero_left, one_smul] at hnp
  -- the three kinds of terms
  have hA : ∀ r : ℕ, D.lam hF i i' (mode (W.Y (D.Jhat t t - D.Jhat t' t')) (-1 - r)
        (mode (W.Y (D.c t t')) (-(n : ℤ) - 1 + r) s₀)) =
      -(linX (scrCharge t t') r *
        if t = i ∧ t' = i' then
          vop (scrCharge i i') (ℓ + N)⁻¹ (-(n : ℤ) - 1 + r) (D.miura hF s₀) else 0) := by
    intro r
    have hmem : mode (W.Y (D.c t t')) (-(n : ℤ) - 1 + r) s₀ ∈ D.hatSpan :=
      D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF t t') hs _
    rw [show (-1 - (r : ℤ)) = -(r : ℤ) - 1 by ring, map_sub, mode_sub, LinearMap.sub_apply,
      map_sub, D.lam_Jhat_diag hF hi t r hmem, D.lam_Jhat_diag hF hi t' r hmem, ← sub_mul,
      bpoly_theta_sub, hP t t' _, neg_mul]
  have hC : ∀ r : ℕ, D.lam hF i i' (mode (W.Y (D.c t t')) (-(n : ℤ) - 1 - 1 - r)
        (mode (W.Y (D.Jhat t t - D.Jhat t' t')) r s₀)) =
      -(if t = i ∧ t' = i' then
        vop (scrCharge i i') (ℓ + N)⁻¹ (-(n : ℤ) - 1 - 1 - r)
          (oscQ (ℓ + N) (scrCharge t t') r (D.miura hF s₀)) else 0) := by
    intro r
    have hmem : mode (W.Y (D.Jhat t t - D.Jhat t' t')) r s₀ ∈ D.hatSpan :=
      D.mode_mem_hatSpan hF hΔmem hs _
    have hdepth : D.Dρ (mode (W.Y (D.Jhat t t - D.Jhat t' t')) r s₀) = 0 := by
      rw [map_sub, mode_sub, LinearMap.sub_apply, map_sub,
        (D.shift_Jhat (le_refl t) (r : ℤ)).apply_eigen (μ := 0) (by rw [h0, zero_smul]),
        (D.shift_Jhat (le_refl t') (r : ℤ)).apply_eigen (μ := 0) (by rw [h0, zero_smul])]
      simp
    have hmiura : D.miura hF (mode (W.Y (D.Jhat t t - D.Jhat t' t')) r s₀) =
        -oscQ (ℓ + N) (scrCharge t t') r (D.miura hF s₀) := by
      rw [map_sub, mode_sub, LinearMap.sub_apply, map_sub, D.miura_Jhat_diag hF t r hs,
        D.miura_Jhat_diag hF t' r hs, oscθ_theta_sub]
    rw [D.scrInt_of_depth_zero hF hi hmem hdepth t t' _, hmiura]
    split_ifs
    · rw [map_neg]
    · rw [neg_zero]
  have hT : D.lam hF i i' (mode (W.Y (D.H.T (D.c t t'))) (-(n : ℤ) - 1) s₀) =
      ((n : ℂ) + 1) • if t = i ∧ t' = i' then
        vop (scrCharge i i') (ℓ + N)⁻¹ (-(n : ℤ) - 1 - 1) (D.miura hF s₀) else 0 := by
    rw [mode_Y_T, map_zsmul, hP t t' _, ← Int.cast_smul_eq_zsmul ℂ]
    congr 1
    push_cast
    ring
  rw [D.Q_mode_even 0 (D.Jhat_even t' t), D.Q_zero_of_depth_zero hF hs h0, map_zero, add_zero,
    D.Q_zero_Jhat_sub ht, map_add, mode_add, LinearMap.add_apply, map_smul, mode_smul,
    LinearMap.smul_apply, hnp, map_add, map_add, map_sum, map_sum, map_smul, hT,
    Finset.sum_congr rfl fun r _ => hA r, Finset.sum_congr rfl fun r _ => hC r]
  by_cases hcnd : t = i ∧ t' = i'
  · obtain ⟨rfl, rfl⟩ := hcnd
    simp only [and_self, ↓reduceIte, Finset.sum_neg_distrib]
    have hBn := hB (-(n : ℤ) - 1) K L
      (by have := le_max_right (K₁.toNat + (n + 1)) (B + (n + 1)); omega)
      (le_max_right _ _)
    simp only [oscQ_neg] at hBn
    rw [← neg_add, hBn]
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    module
  · simp only [ite_eq_right hcnd, mul_zero, neg_zero, Finset.sum_const_zero, smul_zero, add_zero]

/-- The same for a sum of hatted currents along the first diagonal below the main one. -/
theorem lam_Q_zero_hd_one (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) (m' n : ℕ) {s₀ : M}
    (hs : s₀ ∈ D.hatSpan) (h0 : D.Dρ s₀ = 0) :
    D.lam hF i i' (D.Q 0 (mode (W.Y (hd D.Jhat 1 m')) (-(n : ℤ) - 1) s₀)) = 0 := by
  simp only [hd, map_sum, mode_finset_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  by_cases h : r.val = s.val + 1 ∧ s.val < m'
  · rw [ite_eq_left h]
    exact D.lam_Q_zero_Jhat hF hi hκ h.1 n hs h0
  · rw [ite_eq_right h, map_zero, mode_zero, LinearMap.zero_apply, map_zero, map_zero]

/-- The states of the words are eigenvectors of the principal grading. -/
theorem Dρ_st (w : List (Sp N × ℕ)) :
    D.Dρ (st W D.gen₂ w) = (rk depthSp w : ℂ) • st W D.gen₂ w := by
  induction w with
  | nil => rw [st_nil, D.Dρ_vacuum, rk_nil, Nat.cast_zero, zero_smul]
  | cons x w ih =>
    rw [st_cons, (D.shift_op x).apply_eigen ih, rk_cons]
    push_cast
    rw [add_comm]

/-- **`Λ` kills the differential of the zero character of the states of the words of depth
one.** -/
theorem lam_Q_zero_st (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) :
    ∀ w : List (Sp N × ℕ), rk depthSp w = 1 →
      D.lam hF i i' (D.Q 0 (st W D.gen₂ w)) = 0 := by
  intro w
  induction w with
  | nil =>
    intro h
    rw [rk_nil] at h
    omega
  | cons x w ih =>
    intro h
    rw [rk_cons] at h
    obtain ⟨s, n⟩ := x
    have hst := D.st_mem_hatSpan hF w
    rw [st_cons]
    cases s with
    | e γ =>
      rw [D.op_eq_zero_of_toB1 (x := (Sp.e γ, n)) (by simp [toB1]), LinearMap.zero_apply,
        map_zero, map_zero]
    | b γ =>
      rw [D.op_eq_zero_of_toB1 (x := (Sp.b γ, n)) (by simp [toB1]), LinearMap.zero_apply,
        map_zero, map_zero]
    | x γ =>
      have h' : γ.ht - 1 + rk depthSp w = 1 := h
      have hpos := γ.ht_pos
      rcases Nat.eq_zero_or_pos (γ.ht - 1) with hz | hz
      · have hht : γ.ht = 1 := by omega
        have hw1 : rk depthSp w = 1 := by omega
        change D.lam hF i i' (D.Q 0 (mode (W.Y (D.gen₂ (Sp.x γ))) (-(n : ℤ) - 1)
          (st W D.gen₂ w))) = 0
        rw [D.gen₂_x_of_ht hht, D.Q_zero_comm_hd,
          D.lam_Hd hF hi _ n (D.Q_zero_mem_hatSpan hF hst), ih hw1, mul_zero]
      · have hht : γ.ht - 1 = 1 := by omega
        have hw0 : rk depthSp w = 0 := by omega
        have hD0 : D.Dρ (st W D.gen₂ w) = 0 := by
          rw [D.Dρ_st, hw0, Nat.cast_zero, zero_smul]
        change D.lam hF i i' (D.Q 0 (mode (W.Y (hd D.Jhat (γ.ht - 1) (γ.i.val + 1)))
          (-(n : ℤ) - 1) (st W D.gen₂ w))) = 0
        rw [hht]
        exact D.lam_Q_zero_hd_one hF hi hκ _ n hst hD0
    | c γ =>
      have h' : γ.ht + rk depthSp w = 1 := h
      have hpos := γ.ht_pos
      have hht : γ.ht = 1 := by omega
      have hw0 : rk depthSp w = 0 := by omega
      have hD0 : D.Dρ (st W D.gen₂ w) = 0 := by
        rw [D.Dρ_st, hw0, Nat.cast_zero, zero_smul]
      have hsum : (∑ j, D.C γ.i j (D.c j γ.j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          by_cases hj : γ.i < j
          · have hjv : γ.i.val < j.val := hj
            have hjj : γ.j.val = γ.i.val + 1 := by
              have := γ.lt
              rw [LRoot.ht] at hht
              have h3 : γ.i.val < γ.j.val := this
              omega
            rw [D.c_of_not_lt (by rw [Fin.lt_def]; omega), map_zero]
          · rw [D.C_of_not_lt hj, LinearMap.zero_apply]
      change D.lam hF i i' (D.Q 0 (mode (W.Y (D.c γ.i γ.j)) (-(n : ℤ) - 1)
        (st W D.gen₂ w))) = 0
      rw [D.Q_mode_odd 0 (D.c_odd _ _), D.Q_zero_of_depth_zero hF hst hD0, map_zero, sub_zero,
        D.Q_c, hsum, neg_zero, map_zero, mode_zero, LinearMap.zero_apply, map_zero]
    | p d =>
      have h' : d.val + 1 + rk depthSp w = 1 := h
      have hd0 : d.val = 0 := by omega
      have hw0 : rk depthSp w = 0 := by omega
      have hD0 : D.Dρ (st W D.gen₂ w) = 0 := by
        rw [D.Dρ_st, hw0, Nat.cast_zero, zero_smul]
      change D.lam hF i i' (D.Q 0 (mode (W.Y (hd D.Jhat (d.val + 1) N))
        (-(n : ℤ) - 1) (st W D.gen₂ w))) = 0
      rw [hd0]
      exact D.lam_Q_zero_hd_one hF hi hκ _ n hst hD0

/-! ## §5  The theorem -/

theorem lam_Q_one_st (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) (w : List (Sp N × ℕ)) :
    D.lam hF i i' (D.Q 1 (st W D.gen₂ w)) =
      vop (scrCharge i i') (ℓ + N)⁻¹ 0 (D.miura hF (st W D.gen₂ w)) := by
  have hst := D.st_mem_hatSpan hF w
  have hDρ := D.Dρ_st w
  have hQ0 : D.Dρ (D.Q 0 (st W D.gen₂ w)) = (rk depthSp w : ℂ) • D.Q 0 (st W D.gen₂ w) := by
    have h := D.shift_Q_zero.apply_eigen hDρ
    rwa [add_zero] at h
  have hQc : D.Dρ (D.Qc (st W D.gen₂ w)) =
      ((rk depthSp w : ℂ) + 1) • D.Qc (st W D.gen₂ w) := D.shift_Qc.apply_eigen hDρ
  rw [D.Q_one_eq, LinearMap.add_apply, map_add]
  rcases Nat.lt_trichotomy (rk depthSp w) 1 with h | h | h
  · have hw0 : rk depthSp w = 0 := by omega
    have hD0 : D.Dρ (st W D.gen₂ w) = 0 := by rw [hDρ, hw0, Nat.cast_zero, zero_smul]
    have hP := D.scrInt_of_depth_zero hF hi hst hD0
    rw [D.Q_zero_of_depth_zero hF hst hD0, map_zero, zero_add, Qc, mode_Y_sum, map_sum]
    have hterm : ∀ r : Fin N, D.lam hF i i' (mode (W.Y (∑ s, chi (1 : ℂ) r s • D.c r s)) 0
        (st W D.gen₂ w)) = if r = i then
          vop (scrCharge i i') (ℓ + N)⁻¹ 0 (D.miura hF (st W D.gen₂ w)) else 0 := by
      intro r
      rw [mode_Y_sum, map_sum]
      simp only [map_smul, mode_smul, LinearMap.smul_apply, hP r _ 0]
      by_cases hr : r = i
      · subst hr
        rw [ite_eq_left rfl, Finset.sum_eq_single i']
        · rw [ite_eq_left ⟨rfl, rfl⟩, chi, ite_eq_left hi, one_smul]
        · intro s _ hs
          rw [ite_eq_right (fun hh => hs hh.2), smul_zero]
        · intro h'
          exact absurd (Finset.mem_univ i') h'
      · rw [ite_eq_right hr]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [ite_eq_right (fun hh => hr hh.1), smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [D.lam_Q_zero_st hF hi hκ w h, zero_add,
      D.lam_eq_zero_of_eigen hF hi (D.Qc_mem_hatSpan hF hst) (δ := (rk depthSp w : ℂ) + 1)
        (by rw [h]; norm_num) hQc,
      D.miura_eq_zero_of_eigen hF hst (δ := (rk depthSp w : ℂ)) (by rw [h]; norm_num) hDρ,
      map_zero]
  · have hne : ((rk depthSp w : ℕ) : ℂ) ≠ 1 := by
      intro h'
      have : rk depthSp w = 1 := by exact_mod_cast h'
      omega
    have hne' : ((rk depthSp w : ℕ) : ℂ) + 1 ≠ 1 := by
      intro h'
      have h2 : ((rk depthSp w : ℕ) : ℂ) = 0 := by linear_combination h'
      have : rk depthSp w = 0 := by exact_mod_cast h2
      omega
    have hne0 : ((rk depthSp w : ℕ) : ℂ) ≠ 0 := by
      intro h'
      have : rk depthSp w = 0 := by exact_mod_cast h'
      omega
    rw [D.lam_eq_zero_of_eigen hF hi (D.Q_zero_mem_hatSpan hF hst) hne hQ0,
      D.lam_eq_zero_of_eigen hF hi (D.Qc_mem_hatSpan hF hst) hne' hQc,
      D.miura_eq_zero_of_eigen hF hst hne0 hDρ, map_zero, add_zero]

/-- **`Λ ∘ Q = V₍₀₎ ∘ miura`** on the span of the hatted monomials. -/
theorem lam_Q_one (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) {v : M} (hv : v ∈ D.hatSpan) :
    D.lam hF i i' (D.Q 1 v) = vop (scrCharge i i') (ℓ + N)⁻¹ 0 (D.miura hF v) := by
  have key : ∀ u ∈ Submodule.span ℂ (Set.range (st W D.gen₂)),
      D.lam hF i i' (D.Q 1 u) = vop (scrCharge i i') (ℓ + N)⁻¹ 0 (D.miura hF u) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      exact D.lam_Q_one_st hF hi hκ w
    | zero => simp only [map_zero]
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul c y _ hy => simp only [map_smul, hy]
  exact key v (D.hatSpan_le_span_st hv)

/-- **The screening operators kill the Miura images of the closed vectors** of the span of the
hatted monomials. -/
theorem vop_miura_eq_zero (hi : i'.val = i.val + 1) (hκ : ℓ + N ≠ 0) {s : M}
    (hs : s ∈ D.hatSpan) (hQ : D.Q 1 s = 0) :
    vop (scrCharge i i') (ℓ + N)⁻¹ 0 (D.miura hF s) = 0 := by
  rw [← D.lam_Q_one hF hi hκ hs, hQ, map_zero]

end Data

end

end VOA.DSSln
