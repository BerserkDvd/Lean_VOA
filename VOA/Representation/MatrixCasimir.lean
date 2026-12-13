/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Representation.MatrixAction

/-!
# The zero eigenvalue of the matrix Casimir

At a weight of maximal squared length in the kernel, each root operator
that would increase that length vanishes. Order every opposite pair
accordingly. The scalar left over is a sum of squares and absolute
differences. This also rules out generalized eigenvectors at zero.
-/

namespace VOA.TypeAWeyl
open Module Finset
noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
local notation "I" => Fin n
local notation "Wt" => Fin n → ℤ

namespace Action
variable {A : Action n M} {G : Submodule ℂ M} {w : Fin n → ℤ} {v : M}

private theorem ordered_pair (hv : v ∈ A.space G w)
    (h : ∀ i j, i ≠ j → w j ≤ w i → A.E i j v = 0) (i j : I) (ne : i ≠ j) :
    A.E i j (A.E j i v) + A.E j i (A.E i j v) = (↑|w i - w j| : ℂ) • v := by
  have e := A.comm i j j i v
  rw [ite_eq_left rfl, ite_eq_left rfl, hv.2, hv.2, ← sub_smul, ← Int.cast_sub] at e
  rcases le_total (w j) (w i) with hle | hle
  · rw [h i j ne hle, map_zero, zero_add] at e
    rw [e, h i j ne hle, map_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [h j i ne.symm hle, map_zero] at e
    rw [h j i ne.symm hle, map_zero, zero_add, abs_of_nonpos (sub_nonpos.mpr hle),
      Int.cast_neg, neg_smul]
    exact eq_neg_of_add_eq_zero_left e.symm

theorem cas_at_max (hv : v ∈ A.space G w)
    (h : ∀ i j, i ≠ j → w j ≤ w i → A.E i j v = 0) :
    A.cas v = (↑((∑ i, ∑ j ∈ Ioi i, |w i - w j|) + normSq w) : ℂ) • v := by
  rw [cas_apply, sum_pairs, Int.cast_add, add_smul, normSq, Int.cast_sum, Int.cast_sum,
    Finset.sum_smul, Finset.sum_smul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum, Finset.sum_smul]
    exact sum_congr rfl fun j hj => ordered_pair hv h i j (mem_Ioi.mp hj).ne
  · refine sum_congr rfl fun i _ => ?_
    rw [hv.2, map_smul, hv.2, smul_smul, Int.cast_pow, sq]

variable [FiniteDimensional ℂ G]

theorem Stable.cas_kernel (h : A.Stable G) (hv : v ∈ A.space G w) (hw : w ≠ 0)
    (hz : A.cas v = 0) : v = 0 := by
  classical
  by_contra ne
  let s := {u | u ≠ 0 ∧ ∃ x ∈ A.space G u, x ≠ 0 ∧ A.cas x = 0}
  have hs : s.Finite := h.finite_weights.subset (by
    rintro u ⟨_,x,hx,hn,_⟩
    exact ⟨x,hx,hn⟩)
  obtain ⟨u, hu, hm⟩ := exists_max_image hs.toFinset normSq
    ⟨w, hs.mem_toFinset.mpr ⟨hw,v,hv,ne,hz⟩⟩
  obtain ⟨hu,x,hx,hn,he⟩ := hs.mem_toFinset.mp hu
  have ann (i j : I) (hij : i ≠ j) (hl : u j ≤ u i) : A.E i j x = 0 := by
    by_contra hne
    have hp : normSq u < normSq (u + root i j) := by rw [normSq_step u i j hij]; omega
    have hu' : u + root i j ≠ 0 := by
      intro e
      rw [e, show normSq (0 : Wt) = 0 by simp [normSq]] at hp
      exact hp.not_ge (normSq_pos hu).le
    exact hp.not_ge (hm _ (hs.mem_toFinset.mpr ⟨hu', _, h.move i j hx, hne,
      by rw [cas_comm, he, map_zero]⟩))
  rw [cas_at_max hx ann] at he
  have ha : 0 ≤ ∑ i, ∑ j ∈ Ioi i, |u i - u j| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have e := (smul_eq_zero.mp he).resolve_right hn
  exact (add_pos_of_nonneg_of_pos ha (normSq_pos hu)).ne' (by exact_mod_cast e)

theorem Stable.killed_of_fixed (h : A.Stable G) (hv : v ∈ A.space G 0)
    (hz : A.cas v ∈ A.fixed G) : v ∈ A.fixed G := by
  refine A.mem_fixed.mpr ⟨hv.1, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j; simp [hv.2]
  have e : (0 : Wt) + root i j ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [root, hij] at hi
  apply h.cas_kernel (h.move i j hv) e
  rw [cas_comm, (A.mem_fixed.mp hz).2]

omit [FiniteDimensional ℂ G] in
theorem fixed_cas (hv : v ∈ A.fixed G) : A.cas v = 0 := by
  simp [cas_apply, (A.mem_fixed.mp hv).2]

theorem Stable.inf_ker (h : A.Stable G) (w : Wt) :
    A.space G w ⊓ LinearMap.ker A.cas = if w = 0 then A.fixed G else ⊥ := by
  split
  · subst w
    ext x
    constructor
    · exact fun hx => h.killed_of_fixed hx.1 (by
        rw [LinearMap.mem_ker.mp hx.2]; exact Submodule.zero_mem _)
    · intro hx
      obtain ⟨hg,ha⟩ := A.mem_fixed.mp hx
      exact ⟨⟨hg, by simp [ha]⟩, LinearMap.mem_ker.mpr (fixed_cas hx)⟩
  · rename_i hw
    exact eq_bot_iff.mpr fun _ hx => h.cas_kernel hx.1 hw (LinearMap.mem_ker.mp hx.2)

def imageSpace (A : Action n M) (G : Submodule ℂ M) (w : Wt) :=
  (A.space G w).map A.cas

instance image_finite (A : Action n M) (w : Wt) :
    FiniteDimensional ℂ (A.imageSpace G w) := by unfold imageSpace; infer_instance

omit [FiniteDimensional ℂ G] in
theorem Stable.image_le (h : A.Stable G) (w : Wt) :
    A.imageSpace G w ≤ A.space G w := by
  rintro _ ⟨v,hv,rfl⟩
  exact h.cas_mem hv

omit [FiniteDimensional ℂ G] in
theorem Stable.image_move (h : A.Stable G) (i j : I) (hv : v ∈ A.imageSpace G w) :
    A.E i j v ∈ A.imageSpace G (w + root i j) := by
  obtain ⟨x,hx,rfl⟩ := hv
  exact ⟨_, h.move i j hx, A.cas_comm i j x⟩

theorem Stable.image_kernel (h : A.Stable G) (hv : v ∈ A.imageSpace G w)
    (he : A.cas v = 0) : v = 0 := by
  by_cases hw : w = 0
  · subst w
    have e : v ∈ A.space G 0 ⊓ LinearMap.ker A.cas := ⟨h.image_le _ hv, he⟩
    rw [h.inf_ker, ite_eq_left rfl] at e
    obtain ⟨x,hx,rfl⟩ := hv
    exact fixed_cas (h.killed_of_fixed hx e)
  exact h.cas_kernel (h.image_le w hv) hw he

theorem Stable.rank (h : A.Stable G) (w : Wt) :
    finrank ℂ (A.space G w) =
      finrank ℂ (A.imageSpace G w) + if w = 0 then finrank ℂ (A.fixed G) else 0 := by
  let S := A.space G w
  let f := A.cas.comp S.subtype
  have r : LinearMap.range f = A.imageSpace G w := by
    unfold f
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have k : (LinearMap.ker f).map S.subtype = A.space G w ⊓ LinearMap.ker A.cas := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have e := f.finrank_range_add_finrank_ker
  rw [r, ← S.finrank_map_subtype_eq, k, h.inf_ker] at e
  split
  · rename_i hw
    rw [ite_eq_left hw] at e
    exact e.symm
  · rename_i hw
    rw [ite_eq_right hw, finrank_bot] at e
    exact e.symm

end Action
end
end VOA.TypeAWeyl
