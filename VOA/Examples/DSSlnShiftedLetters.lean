/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnTwisted

/-!
# The hatted currents as generators, and the part of the differential of a shifted character

In the complex of `𝔰𝔩_N` consider the hatted currents `Ĵ_rs`, `s ≤ r`, `(r, s) ≠ (N − 1, N − 1)`,
and the ghosts `c^{ij}`, `i < j` (`Data.gen₃`).  `Examples.DSSlnWords` uses the sums of the currents
along the diagonals instead; the single currents are eigenvectors for all the gradings by weights,
which matters when the character is shifted.  They get the rank

  `N (2 (r − s) + 1) + s`  for `Ĵ_rs`,  `N (2 (j − i) − 1) + i`  for `c^{ij}`

(`rank₃`): the depth of the diagonal comes first, then the column.  The singular products lower the
rank (`Data.strict₃`), so the calculus of `Examples.RankedWords` applies (`Data.gens₃`).

Let `P = ∑_r c^{r,r+1}₍f_r₎` be the part of the differential of the principal character that is
shifted by the modes `f_r` (`Data.Pt`).  Then

  `[P, Ĵ_rs₍ₙ₎] = c^{s,r+1}₍f_r + n₎ − c^{s−1,r}₍f_{s−1} + n₎`

(`Data.Pt_Jhat_mode`).  Here `c^{s,r+1}` has the rank of `Ĵ_rs`, while `c^{s−1,r}` lies on the same
diagonal in an earlier column, so it has lower rank.  Hence, up to lower rank, `P` takes the
creation mode `Ĵ_rs₍₋ₙ₋₁₎` to `c^{s,r+1}₍f_r−n−1₎`; the latter lowers the rank if `n < f_r`, since
then it is not a creation mode (`RankedWords.nonneg_mode_mem_Shlt`).

## Main declarations

* `RankedWords.nonneg_mode_mem_Shlt` — the modes of nonnegative index lower the rank.
* `DSSln.LRoot.row`, `DSSln.col`, `DSSln.rank₃`, `DSSln.Data.gen₃`, `gens₃`, `strict₃`.
* **`DSSln.Data.Pt_Jhat_mode`**, `Pt_x_sub_mem`, `Pt_p_mem`.
-/

namespace VOA.RankedWords

open Sl2SemiInfinite
open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M}
variable {𝔖 : Type*} {g : 𝔖 → M} {r : 𝔖 → ℕ}

/-- **The modes of nonnegative index of the generators lower the rank**, if the singular products
do. -/
theorem nonneg_mode_mem_Shlt (D : Gens W g r)
    (hstrict : ∀ (s t : 𝔖) (j : ℕ), mode (W.Y (g s)) j (g t) ∈ Flt W g r (r s + r t)) (s : 𝔖)
    (n : ℕ) : mode (W.Y (g s)) (n : ℤ) ∈ Shlt W g r (r s) := by
  have key : ∀ (w : List (𝔖 × ℕ)) (n : ℕ),
      mode (W.Y (g s)) (n : ℤ) (st W g w) ∈ Flt W g r (rk r w + r s) := by
    intro w
    induction w with
    | nil =>
      intro n
      rw [st_nil, (W.creation _).2 _ (Int.natCast_nonneg n)]
      exact Submodule.zero_mem _
    | cons x w ih =>
      intro n
      obtain ⟨N₀, hN₀⟩ := W.regularity (g s) (g x.1)
      rw [st_cons, op, NPCalc.comm_apply D.H (D.g_par s) (D.g_par x.1) N₀.toNat
        (fun j hj => hN₀ j (by omega)), rk_cons]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
      · have h := Sh.apply_Flt (op_mem_Sh (W := W) (g := g) (r := r) x) (ih n)
        rwa [show rk r w + r s + r x.1 = r x.1 + rk r w + r s by ring] at h
      · have h := mode_mem_Shlt D (hstrict s x.1 j) (n + (-(x.2 : ℤ) - 1) - j) (rk r w) _
          (st_mem_F le_rfl)
        rwa [show rk r w + (r s + r x.1) = r x.1 + rk r w + r s by ring] at h
  intro ρ x hx
  refine Submodule.span_induction (p := fun x _ => mode (W.Y (g s)) (n : ℤ) x ∈ Flt W g r (ρ + r s))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    exact Flt_mono (Nat.add_le_add_right hw _) (key w n)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

end VOA.RankedWords

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)

noncomputable section

variable {N : ℕ}

/-! ## §1  The generators and their ranks -/

/-- The row of the current that is paired with the ghost `c^{ij}`: `j − 1`. -/
def LRoot.row (γ : LRoot N) : Fin N := ⟨γ.j.val - 1, by have := γ.j.isLt; omega⟩

theorem LRoot.row_succ (γ : LRoot N) : γ.j.val = γ.row.val + 1 := by
  have h : γ.i.val < γ.j.val := γ.lt
  simp only [row]
  omega

theorem LRoot.i_le_row (γ : LRoot N) : γ.i ≤ γ.row := by
  have h : γ.i.val < γ.j.val := γ.lt
  have := γ.row_succ
  exact Fin.le_def.mpr (by omega)

/-- The column of a generator. -/
def col : Sp N → ℕ
  | Sp.e _ => 0
  | Sp.b _ => 0
  | Sp.x γ => γ.i.val
  | Sp.c γ => γ.i.val
  | Sp.p d => N - 2 - d.val

theorem col_lt (s : Sp N) : col s < N := by
  cases s with
  | e γ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) γ.i.isLt
  | b γ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) γ.i.isLt
  | x γ => exact γ.i.isLt
  | c γ => exact γ.i.isLt
  | p d =>
    have := d.isLt
    simp only [col]
    omega

/-- The rank of a generator: first the depth of the diagonal, then the column. -/
def rank₃ (s : Sp N) : ℕ := N * rank₂ s + col s

theorem rank₃_lt {u : Sp N} {σ : ℕ} (h : rank₂ u < σ) : rank₃ u < N * σ := by
  have h1 := col_lt u
  have h2 : N * (rank₂ u + 1) ≤ N * σ := Nat.mul_le_mul_left N h
  rw [rank₃]
  nlinarith

theorem rank₃_x (γ : LRoot N) : rank₃ (Sp.x γ) = rank₃ (Sp.c γ) := by
  have h := γ.ht_pos
  simp only [rank₃, rank₂, col]
  congr 2
  omega

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- **The hatted currents and the ghosts `c` as generators**: `Ĵ_{j−1,i}` and `c^{ij}` for a root
`(i, j)`, and the currents `Ĵ_{N−1,N−2−d}` of the last row. -/
def gen₃ : Sp N → M
  | Sp.e _ => 0
  | Sp.b _ => 0
  | Sp.x γ => D.Jhat γ.row γ.i
  | Sp.c γ => D.c γ.i γ.j
  | Sp.p d => D.Jhat ⟨N - 1, by have := d.isLt; omega⟩ ⟨N - 2 - d.val, by have := d.isLt; omega⟩

theorem gen₃_par (u : Sp N) : D.gen₃ u ∈ W.parity (spPar u) := by
  cases u with
  | e γ => exact Submodule.zero_mem _
  | b γ => exact Submodule.zero_mem _
  | x γ => exact D.Jhat_even _ _
  | c γ => exact D.c_odd _ _
  | p d => exact D.Jhat_even _ _

/-- The linear span of the vacuum and of the generators on the first diagonals. -/
def Lin₃ (σ : ℕ) : Submodule ℂ M :=
  Submodule.span ℂ (insert W.vacuum (D.gen₃ '' {u | rank₂ u ≤ σ}))

theorem gen₃_mem_Lin₃ {u : Sp N} {σ : ℕ} (h : rank₂ u ≤ σ) : D.gen₃ u ∈ D.Lin₃ σ :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨u, h, rfl⟩)

section Trace

variable (htr : ∑ t, D.J t t = 0)

include htr

/-- Every hatted current of a lower triangular matrix is a combination of the generators. -/
theorem Jhat_mem_Lin₃ {r s : Fin N} (hrs : s ≤ r) {σ : ℕ} (h : 2 * (r.val - s.val) + 1 ≤ σ) :
    D.Jhat r s ∈ D.Lin₃ σ := by
  have hrs' : s.val ≤ r.val := hrs
  have hr := r.isLt
  have hx : ∀ r s : Fin N, s ≤ r → r.val + 1 < N → 2 * (r.val - s.val) + 1 ≤ σ →
      D.Jhat r s ∈ D.Lin₃ σ := fun r s hrs h1 h => by
    have hrs' : s.val ≤ r.val := hrs
    let γ : LRoot N := LRoot.mk' s ⟨r.val + 1, h1⟩ (Fin.lt_def.mpr (by simp only; omega))
    have e : D.gen₃ (Sp.x γ) = D.Jhat r s := by
      change D.Jhat γ.row γ.i = _
      congr 1
    rw [← e]
    refine D.gen₃_mem_Lin₃ ?_
    simp only [rank₂, LRoot.ht, γ, LRoot.mk'_i, LRoot.mk'_j]
    omega
  by_cases h1 : r.val + 1 < N
  · exact hx r s hrs h1 h
  · by_cases h2 : s.val + 1 < N
    · have e : D.gen₃ (Sp.p ⟨N - 2 - s.val, by omega⟩) = D.Jhat r s := by
        change D.Jhat _ _ = _
        congr 1 <;> exact Fin.ext (by simp only; omega)
      rw [← e]
      refine D.gen₃_mem_Lin₃ ?_
      simp only [rank₂]
      omega
    · have e : r = s := Fin.ext (by have := s.isLt; omega)
      subst e
      have h3 := D.sum_Jhat_diag htr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h3
      rw [eq_neg_of_add_eq_zero_left h3]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun t ht => ?_)
      have ht' : t ≠ r := Finset.ne_of_mem_erase ht
      have := t.isLt
      have h4 : t.val ≠ r.val := fun h => ht' (Fin.ext h)
      exact hx t t le_rfl (by omega) (by omega)

theorem Lin₂_le_Lin₃ (σ : ℕ) : D.Lin₂ σ ≤ D.Lin₃ σ := by
  have hhd : ∀ p m, 2 * p + 1 ≤ σ → hd D.Jhat p m ∈ D.Lin₃ σ := fun p m h =>
    hd_mem _ _ _ _ fun r s hrs =>
      D.Jhat_mem_Lin₃ htr (Fin.le_def.mpr (by omega)) (by omega)
  refine Submodule.span_le.mpr ?_
  rintro z (rfl | ⟨u, hu, rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · have hu' : rank₂ u ≤ σ := hu
    cases u with
    | e γ => exact Submodule.zero_mem _
    | b γ => exact Submodule.zero_mem _
    | x γ => exact hhd _ _ hu'
    | c γ => exact D.gen₃_mem_Lin₃ (u := Sp.c γ) hu'
    | p d => exact hhd _ _ hu'

/-- The generators are combinations of the sums along the diagonals. -/
theorem gen₃_mem_span (s : Sp N) :
    D.gen₃ s ∈ Submodule.span ℂ (D.gen₂ '' {u | rank₂ u = rank₂ s}) := by
  cases s with
  | e γ => exact Submodule.zero_mem _
  | b γ => exact Submodule.zero_mem _
  | x γ =>
    have h := D.Jhat_mem_span htr γ.i_le_row
    have h1 : γ.i.val < γ.j.val := γ.lt
    have h2 := γ.row_succ
    have e : 2 * (γ.row.val - γ.i.val) + 1 = rank₂ (Sp.x γ) := by
      simp only [rank₂, LRoot.ht]
      omega
    rwa [e] at h
  | c γ => exact Submodule.subset_span ⟨Sp.c γ, rfl, rfl⟩
  | p d =>
    have hd := d.isLt
    have h := D.Jhat_mem_span htr (r := ⟨N - 1, by omega⟩) (s := ⟨N - 2 - d.val, by omega⟩)
      (Fin.le_def.mpr (by simp only; omega))
    have e : 2 * ((⟨N - 1, by omega⟩ : Fin N).val - (⟨N - 2 - d.val, by omega⟩ : Fin N).val) + 1 =
        rank₂ (Sp.p d) := by
      simp only [rank₂]
      omega
    rwa [e] at h

/-- The singular products of the generators. -/
theorem gen₃_mode_gen₃ (s t : Sp N) (j : ℕ) :
    mode (W.Y (D.gen₃ s)) j (D.gen₃ t) = 0 ∨
      ∃ σ, σ < rank₂ s + rank₂ t ∧ mode (W.Y (D.gen₃ s)) j (D.gen₃ t) ∈ D.Lin₃ σ := by
  by_cases h0 : rank₂ s + rank₂ t = 0
  · left
    have hs : D.gen₃ s = 0 := by
      cases s with
      | e γ => rfl
      | b γ => rfl
      | x γ => simp only [rank₂] at h0; omega
      | c γ => have := rank₂_c_pos γ; omega
      | p d => simp only [rank₂] at h0; omega
    rw [hs, map_zero, mode_zero, LinearMap.zero_apply]
  · right
    refine ⟨rank₂ s + rank₂ t - 1, by omega, D.Lin₂_le_Lin₃ htr _ ?_⟩
    have key : ∀ u u' : Sp N, rank₂ u = rank₂ s → rank₂ u' = rank₂ t →
        mode (W.Y (D.gen₂ u)) j (D.gen₂ u') ∈ D.Lin₂ (rank₂ s + rank₂ t - 1) :=
          fun u u' hu hu' => by
      rcases D.gen₂_mode_gen₂ htr u u' j with h | ⟨σ, hσ, h⟩
      · rw [h]
        exact Submodule.zero_mem _
      · exact D.Lin₂_mono (by omega) h
    refine Submodule.span_induction (p := fun a _ => mode (W.Y a) j (D.gen₃ t) ∈
      D.Lin₂ (rank₂ s + rank₂ t - 1)) ?_ ?_ ?_ ?_ (D.gen₃_mem_span htr s)
    · rintro _ ⟨u, hu, rfl⟩
      refine Submodule.span_induction (p := fun a _ => mode (W.Y (D.gen₂ u)) j a ∈
        D.Lin₂ (rank₂ s + rank₂ t - 1)) ?_ ?_ ?_ ?_ (D.gen₃_mem_span htr t)
      · rintro _ ⟨u', hu', rfl⟩
        exact key u u' hu hu'
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [map_smul]
        exact Submodule.smul_mem _ _ hx
    · rw [map_zero, mode_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add, mode_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul, mode_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ hx

/-- **The hatted currents and the ghosts `c`, with their ranks.** -/
def gens₃ : Gens W D.gen₃ rank₃ where
  H := D.H
  par := spPar
  g_par := D.gen₃_par
  ope s t j := by
    rcases D.gen₃_mode_gen₃ htr s t j with h | ⟨σ, hσ, h⟩
    · rw [h]
      exact Submodule.zero_mem _
    · refine Submodule.span_mono (Set.insert_subset_insert (Set.image_mono fun u hu => ?_)) h
      have h1 : rank₃ u < N * (rank₂ s + rank₂ t) := rank₃_lt (lt_of_le_of_lt hu hσ)
      have h2 : N * (rank₂ s + rank₂ t) ≤ rank₃ s + rank₃ t := by
        rw [rank₃, rank₃, Nat.mul_add]
        omega
      exact le_of_lt (lt_of_lt_of_le h1 h2)

/-- **The singular products of the hatted currents and the ghosts lower the rank.** -/
theorem strict₃ (s t : Sp N) (j : ℕ) :
    mode (W.Y (D.gen₃ s)) j (D.gen₃ t) ∈ Flt W D.gen₃ rank₃ (rank₃ s + rank₃ t) := by
  rcases D.gen₃_mode_gen₃ htr s t j with h | ⟨σ, hσ, h⟩
  · rw [h]
    exact Submodule.zero_mem _
  · have h2 : N * (rank₂ s + rank₂ t) ≤ rank₃ s + rank₃ t := by
      rw [rank₃, rank₃, Nat.mul_add]
      omega
    refine (Submodule.span_le (p := Flt W D.gen₃ rank₃ (rank₃ s + rank₃ t))).mpr ?_ h
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) (col_lt s)
      have h3 : 0 < N * (rank₂ s + rank₂ t) := Nat.mul_pos hN (by omega)
      exact st_mem_Flt (w := []) (lt_of_lt_of_le h3 h2)
    · exact F_le_Flt (lt_of_lt_of_le (rank₃_lt (lt_of_le_of_lt hu hσ)) h2) (gen_mem_F u)

end Trace

/-! ## §2  The part of the differential of the shifted character -/

variable (χ : ℂ) (f : Fin N → ℕ)

/-- **The commutator of the part of the differential of the shifted character with the modes of a
hatted current.** -/
theorem Pt_Jhat_mode (r s : Fin N) (n : ℤ) (x : M) :
    D.Pt χ f (mode (W.Y (D.Jhat r s)) n x) = mode (W.Y (D.Jhat r s)) n (D.Pt χ f x) +
      (∑ k, chi χ r k • mode (W.Y (D.c s k)) (f r + n) x -
        ∑ i, chi χ i s • mode (W.Y (D.c i r)) (f i + n) x) := by
  have key : ∀ a b : Fin N, chi χ a b • mode (W.Y (D.c a b)) (f a) (mode (W.Y (D.Jhat r s)) n x) =
      chi χ a b • mode (W.Y (D.Jhat r s)) n (mode (W.Y (D.c a b)) (f a) x) +
        ((if r = a then chi χ a b • mode (W.Y (D.c s b)) (f a + n) x else 0) -
          if s = b then chi χ a b • mode (W.Y (D.c a r)) (f a + n) x else 0) := fun a b => by
    by_cases hab : a < b
    · rw [D.comm_Jhat_c, ite_eq_left hab, add_comm n (f a : ℤ)]
      split_ifs <;> simp only [map_sub, map_zero, mode_sub, mode_zero, LinearMap.sub_apply,
        LinearMap.zero_apply] <;> module
    · have h : chi χ a b = 0 := by
        rw [chi, ite_eq_right (fun h => hab (Fin.lt_def.mpr (by omega)))]
      simp only [h, zero_smul, ite_self, sub_self, add_zero]
  simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply, key, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, map_sum, map_smul]
  congr 2
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq Finset.univ r fun a => chi χ a b • mode (W.Y (D.c s b)) (f a + n) x,
      ite_eq_left (Finset.mem_univ r)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq Finset.univ s fun b => chi χ a b • mode (W.Y (D.c a r)) (f a + n) x,
      ite_eq_left (Finset.mem_univ s)]

section Lead

variable (htr : ∑ t, D.J t t = 0)

include htr

/-- The ghosts on the diagonal of `c^{s,r+1}` in earlier columns have lower rank. -/
theorem sum_chi_c_mem (r s : Fin N) (hrs : s ≤ r) (n : ℤ) :
    ∑ i, chi 1 i s • mode (W.Y (D.c i r)) (f i + n) ∈
      Shlt W D.gen₃ rank₃ (N * (2 * (r.val - s.val) + 1) + s.val) := by
  have hrs' : s.val ≤ r.val := hrs
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : s.val = i.val + 1
  · have hir : i < r := Fin.lt_def.mpr (by omega)
    refine Submodule.smul_mem _ _ (Sh_le_Shlt (σ := rank₃ (Sp.c (LRoot.mk' i r hir))) ?_
      (gen_mode_mem (D.gens₃ htr) (Sp.c (LRoot.mk' i r hir)) _))
    simp only [rank₃, rank₂, col, LRoot.ht, LRoot.mk'_i, LRoot.mk'_j]
    rw [show 2 * (r.val - i.val) - 1 = 2 * (r.val - s.val) + 1 by omega]
    omega
  · rw [chi, ite_eq_right hi, zero_smul]
    exact Submodule.zero_mem _

/-- **The part of the differential on the current of a root**: up to lower rank, the commutator with
the mode `−n − 1` of `Ĵ_{j−1,i}` is the mode `f_{j−1} − n − 1` of the ghost `c^{ij}`. -/
theorem Pt_x_sub_mem (γ : LRoot N) (n : ℕ) :
    D.Pt 1 f * op W D.gen₃ (Sp.x γ, n) - op W D.gen₃ (Sp.x γ, n) * D.Pt 1 f -
      mode (W.Y (D.c γ.i γ.j)) (f γ.row + (-(n : ℤ) - 1)) ∈
        Shlt W D.gen₃ rank₃ (rank₃ (Sp.c γ)) := by
  have h := D.sum_chi_c_mem f htr γ.row γ.i γ.i_le_row (-(n : ℤ) - 1)
  have h1 : γ.i.val < γ.j.val := γ.lt
  have h2 := γ.row_succ
  have e1 : N * (2 * (γ.row.val - γ.i.val) + 1) + γ.i.val = rank₃ (Sp.c γ) := by
    simp only [rank₃, rank₂, col, LRoot.ht]
    congr 2
    omega
  rw [e1] at h
  have e2 : D.Pt 1 f * op W D.gen₃ (Sp.x γ, n) - op W D.gen₃ (Sp.x γ, n) * D.Pt 1 f -
      mode (W.Y (D.c γ.i γ.j)) (f γ.row + (-(n : ℤ) - 1)) =
        -∑ i, chi 1 i γ.i • mode (W.Y (D.c i γ.row)) (f i + (-(n : ℤ) - 1)) := by
    refine LinearMap.ext fun x => ?_
    have e3 : ∑ k, chi 1 γ.row k • mode (W.Y (D.c γ.i k)) (f γ.row + (-(n : ℤ) - 1)) x =
        mode (W.Y (D.c γ.i γ.j)) (f γ.row + (-(n : ℤ) - 1)) x := by
      rw [Finset.sum_eq_single γ.j]
      · rw [chi, ite_eq_left h2, one_smul]
      · intro k _ hk
        rw [chi, ite_eq_right (fun h => hk (Fin.ext (by omega))), zero_smul]
      · exact fun h => absurd (Finset.mem_univ _) h
    have h3 := D.Pt_Jhat_mode 1 f γ.row γ.i (-(n : ℤ) - 1) x
    rw [e3] at h3
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
    change D.Pt 1 f (mode (W.Y (D.Jhat γ.row γ.i)) (-(n : ℤ) - 1) x) -
      mode (W.Y (D.Jhat γ.row γ.i)) (-(n : ℤ) - 1) (D.Pt 1 f x) - _ = _
    rw [h3]
    abel
  rw [e2]
  exact Submodule.neg_mem _ h

/-- **The part of the differential on the currents of the last row** lowers the rank. -/
theorem Pt_p_mem (d : Fin (N - 1)) (n : ℕ) :
    D.Pt 1 f * op W D.gen₃ (Sp.p d, n) - op W D.gen₃ (Sp.p d, n) * D.Pt 1 f ∈
      Shlt W D.gen₃ rank₃ (rank₃ (Sp.p d)) := by
  have hd := d.isLt
  let r : Fin N := ⟨N - 1, by omega⟩
  let s : Fin N := ⟨N - 2 - d.val, by omega⟩
  have h := D.sum_chi_c_mem f htr r s (Fin.le_def.mpr (by simp only [r, s]; omega)) (-(n : ℤ) - 1)
  have e1 : N * (2 * (r.val - s.val) + 1) + s.val = rank₃ (Sp.p d) := by
    simp only [rank₃, rank₂, col, r, s]
    congr 2
    omega
  rw [e1] at h
  have e2 : D.Pt 1 f * op W D.gen₃ (Sp.p d, n) - op W D.gen₃ (Sp.p d, n) * D.Pt 1 f =
        -∑ i, chi 1 i s • mode (W.Y (D.c i r)) (f i + (-(n : ℤ) - 1)) := by
    refine LinearMap.ext fun x => ?_
    have e3 : ∑ k, chi 1 r k • mode (W.Y (D.c s k)) (f r + (-(n : ℤ) - 1)) x = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [chi, ite_eq_right (fun h => by have := k.isLt; simp only [r] at h; omega), zero_smul]
    have h3 := D.Pt_Jhat_mode 1 f r s (-(n : ℤ) - 1) x
    rw [e3] at h3
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
    change D.Pt 1 f (mode (W.Y (D.Jhat r s)) (-(n : ℤ) - 1) x) -
      mode (W.Y (D.Jhat r s)) (-(n : ℤ) - 1) (D.Pt 1 f x) = _
    rw [h3]
    abel
  rw [e2]
  exact Submodule.neg_mem _ h

end Lead

end Data

end

end VOA.DSSln
