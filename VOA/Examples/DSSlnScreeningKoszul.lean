/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiuraDiag

/-!
# The Miura map on the first Koszul basis, and the modes of a ghost `b`

Let the complex of `𝔰𝔩_N` be freely generated.  The monomials of the first Koszul basis are the
products of creation modes of `Q b_γ` and of `b_γ` applied to the monomials in the hatted
generators (`Examples.DSSlnKoszul`).  The linear map `miuraK` is the Miura map on the monomials
without letters `Q b`, `b`, and zero on the others; it agrees with `DSSln.Data.miura` on the span
`hatSpan` of the hatted monomials, and it kills the creation modes of the ghosts `b` applied to
`hatSpan`.

For a simple root `(i, i+1)`, every mode of the ghost `b_{i,i+1}` takes `hatSpan` into the sum
`bSpan` of `hatSpan` and of the creation modes of this ghost applied to `hatSpan`
(`b_mode_mem_bSpan`): the ghost commutes with the hatted currents below the diagonal, its
commutator with a diagonal hatted current is a multiple of the ghost, and its anticommutator
with a ghost `c` is a scalar.  On `bSpan` the map `miuraK` intertwines the creation modes of
the sums of diagonal hatted currents with the bosons, kills the creation modes of the ghosts
`c` and all modes of the hatted currents below the diagonal, and kills the image of the
principal grading.  These are the properties used in `Examples.DSSlnScreening`.

## Main declarations

* `DSSln.Data.koszulBasis`, `miuraK`, `miuraK_eq_miura`, `miuraK_slotB`.
* `DSSln.Data.comm_hd_b`, `comm_Hd_c` — the ghosts and the sums along the diagonals.
* `DSSln.Data.bSpan`, `b_mode_mem_bSpan` — **the modes of the ghost on the hatted monomials.**
* `DSSln.Data.miuraK_Hd`, `miuraK_c`, `miuraK_lower`, `miuraK_Dρ` — the Miura map on `bSpan`.
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc Sl2SemiInfinite HeisenbergN MvPolynomial

noncomputable section

variable {N : ℕ}

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-! ## §1  The Miura map on the first Koszul basis -/

/-- The first Koszul basis. -/
def koszulBasis (hF : D.Free) : Module.Basis (Idx N) ℂ M :=
  Module.Basis.mk (koszul₁_li hF) fun x _ => koszul₁_span hF x

theorem koszulBasis_apply (hF : D.Free) (e : Idx N) :
    D.koszulBasis hF e = D.koszulState₁ e.1 e.2.1 e.2.2 :=
  Module.Basis.mk_apply _ _ e

/-- The Miura map on the monomials of the first Koszul basis: the monomials with a letter
`Q b` or `b` go to zero. -/
def miuraK (hF : D.Free) : M →ₗ[ℂ] FockN N :=
  (D.koszulBasis hF).constr ℂ fun e : Idx N => if e.1 = 0 then muState e.2.1 e.2.2 else 0

theorem miuraK_koszulState (hF : D.Free) (κ₁ κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.miuraK hF (D.koszulState₁ κ₁ κ₂ ω) = if κ₁ = 0 then muState κ₂ ω else 0 := by
  have h := (D.koszulBasis hF).constr_basis ℂ
    (fun e : Idx N => if e.1 = 0 then muState e.2.1 e.2.2 else 0) (κ₁, κ₂, ω)
  rw [D.koszulBasis_apply] at h
  exact h

theorem koszulState₁_zero (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.koszulState₁ 0 κ₂ ω = D.hatState κ₂ ω := by
  rw [koszulState₁, sprod_zero, Module.End.one_apply]

/-- **On the span of the hatted monomials the two Miura maps agree.** -/
theorem miuraK_eq_miura (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) :
    D.miuraK hF v = D.miura hF v := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨κ₂, ω⟩, rfl⟩ := hz
    change D.miuraK hF (D.hatState κ₂ ω) = D.miura hF (D.hatState κ₂ ω)
    rw [← D.koszulState₁_zero, D.miuraK_koszulState, ite_eq_left rfl, D.koszulState₁_zero,
      D.miura_hatState]
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, hy]

theorem koszulState₁_single_b (l : Slot N) (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.koszulState₁ (Finsupp.single l ((0, 1) : ℕ × Fin 2)) κ₂ ω =
      slotB W D.gen₁ l (D.hatState κ₂ ω) := by
  have h := sprod_single_add (pairOp D.slotU (slotB W D.gen₁)) (a := l)
    (t := ((0, 1) : ℕ × Fin 2)) (f := 0) (fun c hc => by simp at hc) (by decide)
  rw [add_zero, sprod_zero, mul_one] at h
  rw [koszulState₁, h]
  change (D.slotU l ^ 0 * slotB W D.gen₁ l ^ 1) _ = _
  rw [pow_zero, one_mul, pow_one]

/-- **The Miura map kills the creation modes of the ghosts `b` applied to the hatted
monomials.** -/
theorem miuraK_slotB (hF : D.Free) (l : Slot N) {v : M} (hv : v ∈ D.hatSpan) :
    D.miuraK hF (slotB W D.gen₁ l v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨κ₂, ω⟩, rfl⟩ := hz
    change D.miuraK hF (slotB W D.gen₁ l (D.hatState κ₂ ω)) = 0
    rw [← D.koszulState₁_single_b, D.miuraK_koszulState, ite_eq_right]
    intro h
    have := congrArg (fun f : Slot N →₀ ℕ × Fin 2 => (f l).2) h
    simp at this
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, map_smul, hy, smul_zero]

/-! ## §2  The ghosts and the sums along the diagonals -/

/-- **The commutator of a sum of hatted currents along a diagonal with a mode of the ghost
`b_{i,i'}` of a simple root**: zero below the diagonal, a multiple of the ghost on the
diagonal. -/
theorem comm_hd_b {i i' : Fin N} (hi : i'.val = i.val + 1) (p m' : ℕ) (m n : ℤ) (x : M) :
    mode (W.Y (hd D.Jhat p m')) m (mode (W.Y (D.b i i')) n x) =
      mode (W.Y (D.b i i')) n (mode (W.Y (hd D.Jhat p m')) m x) +
        (if p = 0 then ind m' i - ind m' i' else 0) • mode (W.Y (D.b i i')) (m + n) x := by
  have hlt : i < i' := by
    rw [Fin.lt_def]
    omega
  have key : ∀ r s : Fin N, r.val = s.val + p →
      mode (W.Y (D.Jhat r s)) m (mode (W.Y (D.b i i')) n x) =
        mode (W.Y (D.b i i')) n (mode (W.Y (D.Jhat r s)) m x) +
          (if p = 0 then (if s = i then (1 : ℂ) else 0) - (if s = i' then 1 else 0) else 0) •
            mode (W.Y (D.b i i')) (m + n) x := by
    intro r s hrs
    rw [D.comm_Jhat_b r s i i' m n x, ite_eq_left hlt]
    congr 1
    by_cases hp : p = 0
    · have hrs' : r = s := Fin.ext (by omega)
      subst hrs'
      rw [ite_eq_left hp]
      by_cases h1 : r = i
      · subst h1
        have h2 : r ≠ i' := fun h => by rw [h] at hi; omega
        rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_left rfl, ite_eq_right h2, sub_zero,
          sub_zero, one_smul]
      · by_cases h2 : r = i'
        · subst h2
          rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl, zero_sub,
            zero_sub, map_neg, mode_neg, LinearMap.neg_apply, neg_smul, one_smul]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, sub_self,
            map_zero, mode_zero, LinearMap.zero_apply, sub_self, zero_smul]
    · rw [ite_eq_right hp, zero_smul]
      have e1 : (if s = i then D.b r i' else 0) = 0 := by
        by_cases h1 : s = i
        · subst h1
          rw [ite_eq_left rfl]
          exact D.b_of_not_lt (by rw [Fin.lt_def]; omega)
        · rw [ite_eq_right h1]
      have e2 : (if r = i' then D.b i s else 0) = 0 := by
        by_cases h2 : r = i'
        · subst h2
          rw [ite_eq_left rfl]
          exact D.b_of_not_lt (by rw [Fin.lt_def]; omega)
        · rw [ite_eq_right h2]
      rw [e1, e2, sub_self, map_zero, mode_zero, LinearMap.zero_apply]
  simp only [hd, map_sum, mode_finset_sum, LinearMap.sum_apply]
  have hterm : ∀ r s : Fin N,
      mode (W.Y (if r.val = s.val + p ∧ s.val < m' then D.Jhat r s else 0)) m
          (mode (W.Y (D.b i i')) n x) =
        mode (W.Y (D.b i i')) n
            (mode (W.Y (if r.val = s.val + p ∧ s.val < m' then D.Jhat r s else 0)) m x) +
          (if r.val = s.val + p ∧ s.val < m' then
            (if p = 0 then (if s = i then (1 : ℂ) else 0) - (if s = i' then 1 else 0) else 0)
            else 0) • mode (W.Y (D.b i i')) (m + n) x := by
    intro r s
    by_cases h : r.val = s.val + p ∧ s.val < m'
    · rw [ite_eq_left h, ite_eq_left h, key r s h.1]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, mode_zero, LinearMap.zero_apply,
        LinearMap.zero_apply, map_zero, zero_smul, add_zero]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte, add_zero]
    have hsum : ∀ t : Fin N, (∑ r : Fin N, ∑ s : Fin N,
        if r.val = s.val ∧ s.val < m' then (if s = t then (1 : ℂ) else 0) else 0) = ind m' t := by
      intro t
      rw [Finset.sum_comm, Finset.sum_eq_single t, Finset.sum_eq_single t]
      · rw [ind]
        by_cases ht : t.val < m'
        · rw [ite_eq_left ⟨rfl, ht⟩, ite_eq_left rfl, ite_eq_left ht]
        · rw [ite_eq_right (fun hh => ht hh.2), ite_eq_right ht]
      · intro r _ hr
        rw [ite_eq_right (fun hh => hr (Fin.ext hh.1))]
      · intro h
        exact absurd (Finset.mem_univ t) h
      · intro s _ hs
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases h : r.val = s.val ∧ s.val < m'
        · rw [ite_eq_left h, ite_eq_right hs]
        · rw [ite_eq_right h]
      · intro h
        exact absurd (Finset.mem_univ t) h
    rw [← hsum i, ← hsum i', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : r.val = s.val ∧ s.val < m'
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, sub_zero]
  · simp only [ite_eq_right hp, ite_self, Finset.sum_const_zero]

/-- **The commutator of a sum of diagonal hatted currents with a mode of a ghost `c`**. -/
theorem comm_Hd_c (m' : ℕ) (a b : Fin N) (m n : ℤ) (x : M) :
    mode (W.Y (D.Hd m')) m (mode (W.Y (D.c a b)) n x) =
      mode (W.Y (D.c a b)) n (mode (W.Y (D.Hd m')) m x) +
        (ind m' b - ind m' a) • mode (W.Y (D.c a b)) (m + n) x := by
  by_cases hab : a < b
  · have key : ∀ t : Fin N, mode (W.Y (D.Jhat t t)) m (mode (W.Y (D.c a b)) n x) =
        mode (W.Y (D.c a b)) n (mode (W.Y (D.Jhat t t)) m x) +
          ((if t = b then (1 : ℂ) else 0) - (if t = a then 1 else 0)) •
            mode (W.Y (D.c a b)) (m + n) x := by
      intro t
      rw [D.comm_Jhat_c t t a b m n x, ite_eq_left hab]
      congr 1
      by_cases h1 : t = b
      · subst h1
        have h2 : t ≠ a := ne_of_gt hab
        rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_left rfl, ite_eq_right h2, sub_zero,
          sub_zero, one_smul]
      · by_cases h2 : t = a
        · subst h2
          rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl, zero_sub,
            zero_sub, map_neg, mode_neg, LinearMap.neg_apply, neg_smul, one_smul]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, sub_self,
            map_zero, mode_zero, LinearMap.zero_apply, sub_self, zero_smul]
    rw [D.mode_Hd m' m]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, key, smul_add, map_sum, map_smul,
      Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
    congr 2
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · rw [D.c_of_not_lt hab]
    simp only [map_zero, mode_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-! ## §3  The modes of the ghost on the hatted monomials -/

/-- The hatted monomials are states of words in the hatted generators. -/
theorem hatSpan_le_span_st : D.hatSpan ≤ Submodule.span ℂ (Set.range (st W D.gen₂)) := by
  intro v hv
  obtain ⟨ρ, hρ⟩ := Data.hatSpan_eq_iSup hv
  refine Submodule.span_mono ?_ hρ
  rintro _ ⟨w, -, rfl⟩
  exact ⟨w, rfl⟩

theorem st_mem_hatSpan (hF : D.Free) (w : List (Sp N × ℕ)) : st W D.gen₂ w ∈ D.hatSpan :=
  Data.F₂_le_hatSpan hF _ (st_mem_F le_rfl)

theorem hd_mem_hatSpan (hF : D.Free) (p m' : ℕ) : hd D.Jhat p m' ∈ D.hatSpan := by
  rw [hd]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  by_cases h : r.val = s.val + p ∧ s.val < m'
  · rw [ite_eq_left h]
    exact D.Jhat_mem_hatSpan hF (by rw [Fin.le_def]; omega)
  · rw [ite_eq_right h]
    exact Submodule.zero_mem _

/-- The creation modes of the ghost `b_{i,i'}` applied to the hatted monomials. -/
def bCre (i i' : Fin N) : Submodule ℂ M :=
  Submodule.span ℂ {y | ∃ (k : ℕ) (h : M), h ∈ D.hatSpan ∧
    y = mode (W.Y (D.b i i')) (-(k : ℤ) - 1) h}

/-- The sum of the span of the hatted monomials and of the creation modes of the ghost
`b_{i,i'}` applied to it. -/
def bSpan (i i' : Fin N) : Submodule ℂ M := D.hatSpan ⊔ D.bCre i i'

variable {D}

theorem mem_bCre {i i' : Fin N} (k : ℕ) {h : M} (hh : h ∈ D.hatSpan) :
    mode (W.Y (D.b i i')) (-(k : ℤ) - 1) h ∈ D.bCre i i' :=
  Submodule.subset_span ⟨k, h, hh, rfl⟩

theorem hatSpan_le_bSpan (i i' : Fin N) : D.hatSpan ≤ D.bSpan i i' := le_sup_left

theorem bCre_le_bSpan (i i' : Fin N) : D.bCre i i' ≤ D.bSpan i i' := le_sup_right

/-- An operator preserves the span of the creation modes of the ghost applied to the hatted
monomials if it takes each such vector `b₍₋ₖ₋₁₎ h` into that span. -/
theorem bCre_stable {i i' : Fin N} {A : End ℂ M}
    (hA : ∀ (k : ℕ) (h : M), h ∈ D.hatSpan →
      A (mode (W.Y (D.b i i')) (-(k : ℤ) - 1) h) ∈ D.bCre i i') {y : M}
    (hy : y ∈ D.bCre i i') : A y ∈ D.bCre i i' := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, h, hh, rfl⟩ := hz
    exact hA k h hh
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The modes of a sum of hatted currents along a diagonal preserve the span of the creation
modes of the ghost; on the main diagonal, `p = 0`, the negative modes. -/
theorem hd_mode_bCre (hF : D.Free) {i i' : Fin N} (hi : i'.val = i.val + 1) (p m' : ℕ)
    {m : ℤ} (hm : p = 0 → m < 0) {y : M} (hy : y ∈ D.bCre i i') :
    mode (W.Y (hd D.Jhat p m')) m y ∈ D.bCre i i' := by
  refine bCre_stable (fun k h hh => ?_) hy
  rw [D.comm_hd_b hi p m' m (-(k : ℤ) - 1) h]
  refine Submodule.add_mem _
    (mem_bCre k (D.mode_mem_hatSpan hF (D.hd_mem_hatSpan hF p m') hh m)) ?_
  by_cases hp : p = 0
  · have hm' := hm hp
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [show -(j : ℤ) - 1 + (-(k : ℤ) - 1) = -((j + k + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
    exact Submodule.smul_mem _ _ (mem_bCre _ hh)
  · rw [ite_eq_right hp, zero_smul]
    exact Submodule.zero_mem _

/-- The creation modes of a ghost `c` preserve the span of the creation modes of the ghost
`b_{i,i'}`. -/
theorem c_mode_bCre (hF : D.Free) {i i' : Fin N} (a b : Fin N) (n : ℕ) {y : M}
    (hy : y ∈ D.bCre i i') : mode (W.Y (D.c a b)) (-(n : ℤ) - 1) y ∈ D.bCre i i' := by
  refine bCre_stable (fun k h hh => ?_) hy
  rw [D.anti_c_b a b i i' (-(n : ℤ) - 1) (-(k : ℤ) - 1) h, ite_eq_right (fun hc => by omega),
    add_zero]
  exact Submodule.neg_mem _
    (mem_bCre k (D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF a b) hh _))

/-- The creation modes of the hatted generators preserve `bSpan`. -/
theorem op_mem_bSpan (hF : D.Free) {i i' : Fin N} (hi : i'.val = i.val + 1) (x : Sp N × ℕ)
    {z : M} (hz : z ∈ D.bSpan i i') : op W D.gen₂ x z ∈ D.bSpan i i' := by
  obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  refine Submodule.add_mem _
    (hatSpan_le_bSpan i i' (D.mode_mem_hatSpan hF (D.gen₂_mem_hatSpan hF x.1) hv _))
    (bCre_le_bSpan i i' ?_)
  obtain ⟨s, n⟩ := x
  cases s with
  | e γ =>
    rw [D.op_eq_zero_of_toB1 (x := (Sp.e γ, n)) (by simp [toB1]), LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | b γ =>
    rw [D.op_eq_zero_of_toB1 (x := (Sp.b γ, n)) (by simp [toB1]), LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | x γ => exact hd_mode_bCre hF hi _ _ (fun _ => by omega) hy
  | c γ => exact c_mode_bCre hF γ.i γ.j n hy
  | p d => exact hd_mode_bCre hF hi _ _ (fun _ => by omega) hy

/-- **Every mode of the ghost `b_{i,i'}` of a simple root takes the hatted monomials into
`bSpan`.** -/
theorem b_mode_mem_bSpan (hF : D.Free) {i i' : Fin N} (hi : i'.val = i.val + 1) {v : M}
    (hv : v ∈ D.hatSpan) (n : ℤ) : mode (W.Y (D.b i i')) n v ∈ D.bSpan i i' := by
  have hw : ∀ (w : List (Sp N × ℕ)) (n : ℤ),
      mode (W.Y (D.b i i')) n (st W D.gen₂ w) ∈ D.bSpan i i' := by
    intro w
    induction w with
    | nil =>
      intro n
      rw [st_nil]
      rcases le_or_gt 0 n with hn | hn
      · rw [(W.creation _).2 n hn]
        exact Submodule.zero_mem _
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
        exact bCre_le_bSpan i i' (mem_bCre k D.vacuum_mem_hatSpan)
    | cons x w ih =>
      intro n
      rw [st_cons]
      obtain ⟨s, m⟩ := x
      have hst := D.st_mem_hatSpan hF w
      cases s with
      | e γ =>
        rw [D.op_eq_zero_of_toB1 (x := (Sp.e γ, m)) (by simp [toB1]), LinearMap.zero_apply,
          map_zero]
        exact Submodule.zero_mem _
      | b γ =>
        rw [D.op_eq_zero_of_toB1 (x := (Sp.b γ, m)) (by simp [toB1]), LinearMap.zero_apply,
          map_zero]
        exact Submodule.zero_mem _
      | x γ =>
        have h := D.comm_hd_b hi (γ.ht - 1) (γ.i.val + 1) (-(m : ℤ) - 1) n (st W D.gen₂ w)
        have e : mode (W.Y (D.b i i')) n (op W D.gen₂ (Sp.x γ, m) (st W D.gen₂ w)) =
            op W D.gen₂ (Sp.x γ, m) (mode (W.Y (D.b i i')) n (st W D.gen₂ w)) -
              (if γ.ht - 1 = 0 then ind (γ.i.val + 1) i - ind (γ.i.val + 1) i' else 0) •
                mode (W.Y (D.b i i')) (-(m : ℤ) - 1 + n) (st W D.gen₂ w) :=
          eq_sub_of_add_eq h.symm
        rw [e]
        exact Submodule.sub_mem _ (op_mem_bSpan hF hi _ (ih n))
          (Submodule.smul_mem _ _ (ih _))
      | c γ =>
        have h := D.anti_b_c i i' γ.i γ.j n (-(m : ℤ) - 1) (st W D.gen₂ w)
        change mode (W.Y (D.b i i')) n (mode (W.Y (D.c γ.i γ.j)) (-(m : ℤ) - 1) _) ∈ _
        rw [h]
        refine Submodule.add_mem _ (Submodule.neg_mem _ (op_mem_bSpan hF hi (Sp.c γ, m) (ih n))) ?_
        split_ifs
        · exact hatSpan_le_bSpan i i' hst
        · exact Submodule.zero_mem _
      | p d =>
        have h := D.comm_hd_b hi (d.val + 1) N (-(m : ℤ) - 1) n (st W D.gen₂ w)
        rw [ite_eq_right (by omega), zero_smul, add_zero] at h
        change mode (W.Y (D.b i i')) n (mode (W.Y (hd D.Jhat (d.val + 1) N)) (-(m : ℤ) - 1) _) ∈ _
        rw [← h]
        exact op_mem_bSpan hF hi (Sp.p d, m) (ih n)
  have key : ∀ u ∈ Submodule.span ℂ (Set.range (st W D.gen₂)),
      mode (W.Y (D.b i i')) n u ∈ D.bSpan i i' := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, rfl⟩ := hz
      exact hw w n
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  exact key v (D.hatSpan_le_span_st hv)

/-! ## §4  The Miura map on `bSpan` -/

/-- The Miura map kills the creation modes of the ghost applied to the hatted monomials. -/
theorem miuraK_bCre (hF : D.Free) {i i' : Fin N} (hlt : i < i') {y : M}
    (hy : y ∈ D.bCre i i') : D.miuraK hF y = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, h, hh, rfl⟩ := hz
    exact D.miuraK_slotB hF (toLex (LRoot.mk' i i' hlt, k)) hh
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- **On `bSpan` the Miura map intertwines the creation modes of the sums of diagonal hatted
currents** with the multiplication by the creation polynomials of their images. -/
theorem miuraK_Hd (hF : D.Free) {i i' : Fin N} (hi : i'.val = i.val + 1) (m' n : ℕ) {z : M}
    (hz : z ∈ D.bSpan i i') :
    D.miuraK hF (mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) z) =
      bpoly (thetaHd m') n * D.miuraK hF z := by
  have hlt : i < i' := by
    rw [Fin.lt_def]
    omega
  obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  have h1 : mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) v ∈ D.hatSpan :=
    D.mode_mem_hatSpan hF (D.Hd_mem_hatSpan hF m') hv _
  have h2 : mode (W.Y (D.Hd m')) (-(n : ℤ) - 1) y ∈ D.bCre i i' :=
    hd_mode_bCre hF hi 0 m' (fun _ => by omega) hy
  rw [map_add, map_add, map_add, D.miuraK_eq_miura hF h1, D.miuraK_bCre hF hlt h2,
    D.miuraK_eq_miura hF hv, D.miuraK_bCre hF hlt hy, add_zero, add_zero,
    D.miura_Hd_neg hF m' n hv, oscθ_creation]

/-- **On `bSpan` the Miura map kills the creation modes of the ghosts `c`.** -/
theorem miuraK_c (hF : D.Free) {i i' : Fin N} (hlt : i < i') (a b : Fin N) (n : ℕ) {z : M}
    (hz : z ∈ D.bSpan i i') : D.miuraK hF (mode (W.Y (D.c a b)) (-(n : ℤ) - 1) z) = 0 := by
  obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, map_add, D.miuraK_bCre hF hlt (c_mode_bCre hF a b n hy), add_zero]
  by_cases hab : a < b
  · have hab' : a.val < b.val := hab
    have hmem : mode (W.Y (D.c a b)) (-(n : ℤ) - 1) v ∈ D.hatSpan :=
      D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF a b) hv _
    rw [D.miuraK_eq_miura hF hmem]
    exact D.miura_shift_eq_zero hF (d := b.val - a.val) (by omega)
      ((D.shift_c a b _).congr (Nat.cast_sub (le_of_lt hab')).symm)
      (fun u hu => D.mode_mem_hatSpan hF (D.c_mem_hatSpan hF a b) hu _) hv
  · rw [D.c_of_not_lt hab, map_zero, mode_zero, LinearMap.zero_apply, map_zero]

/-- **On `bSpan` the Miura map kills the modes of the sums of hatted currents below the
diagonal.** -/
theorem miuraK_lower (hF : D.Free) {i i' : Fin N} (hi : i'.val = i.val + 1) {p : ℕ}
    (hp : 1 ≤ p) (m' : ℕ) (n : ℤ) {z : M} (hz : z ∈ D.bSpan i i') :
    D.miuraK hF (mode (W.Y (hd D.Jhat p m')) n z) = 0 := by
  have hlt : i < i' := by
    rw [Fin.lt_def]
    omega
  obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  have hmem : mode (W.Y (hd D.Jhat p m')) n v ∈ D.hatSpan :=
    D.mode_mem_hatSpan hF (D.hd_mem_hatSpan hF p m') hv _
  rw [map_add, map_add,
    D.miuraK_bCre hF hlt (hd_mode_bCre hF hi p m' (fun h => by omega) hy), add_zero,
    D.miuraK_eq_miura hF hmem]
  exact D.miura_shift_eq_zero hF hp (D.shift_hd p m' n)
    (fun u hu => D.mode_mem_hatSpan hF (D.hd_mem_hatSpan hF p m') hu _) hv

/-- The Miura map kills the image of the principal grading on the hatted monomials. -/
theorem miura_Dρ (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) : D.miura hF (D.Dρ v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨κ₂, ω⟩, rfl⟩ := hz
    change D.miura hF (D.Dρ (D.hatState κ₂ ω)) = 0
    rw [D.Dρ_hatState, map_smul, D.miura_hatState, muState]
    by_cases hd : hatDepth κ₂ ω = 0
    · rw [hd, Nat.cast_zero, zero_smul]
    · rw [ite_eq_right hd, smul_zero]
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, map_smul, hy, smul_zero]

theorem Dρ_bCre {i i' : Fin N} {y : M} (hy : y ∈ D.bCre i i') : D.Dρ y ∈ D.bCre i i' := by
  refine bCre_stable (A := D.Dρ) (fun k h hh => ?_) hy
  rw [D.shift_b i i' _ h]
  exact Submodule.add_mem _ (mem_bCre k (D.Dρ_mem_hatSpan hh))
    (Submodule.smul_mem _ _ (mem_bCre k hh))

/-- **On `bSpan` the Miura map kills the image of the principal grading.** -/
theorem miuraK_Dρ (hF : D.Free) {i i' : Fin N} (hlt : i < i') {z : M}
    (hz : z ∈ D.bSpan i i') : D.miuraK hF (D.Dρ z) = 0 := by
  obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add, map_add, D.miuraK_eq_miura hF (D.Dρ_mem_hatSpan hv), D.miura_Dρ hF hv,
    D.miuraK_bCre hF hlt (Dρ_bCre hy), add_zero]

end Data

end

end VOA.DSSln
