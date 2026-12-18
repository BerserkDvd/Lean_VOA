/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnAffine
import VOA.Examples.DSSlnLeading

/-!
# A basis of `𝔰𝔩_N` adapted to the Drinfeld–Sokolov complex

The basis `DSSln.adBasis` of `𝔰𝔩_N` consists of the traceless parts of

* the matrix units `E_ij`, `i < j` (the root vectors);
* for every root `(i, j)`, the sum of the first `i + 1` entries of the diagonal of depth
  `j − i − 1`, the element of the lower triangular matrices dual to the root;
* for `d = 0, …, N − 2`, the sum of all the entries of the diagonal of depth `d + 1`.

These are the elements whose currents are the generators of `Examples.DSSlnWords`.  They span
because every lower triangular entry is a difference of two consecutive sums along its
diagonal, and the sum of the main diagonal is the identity, whose traceless part vanishes.
They are linearly independent because the differences of consecutive entries of a diagonal,
and the entries above the diagonal, are functionals dual to them that vanish on the identity.

## Main declarations

* `DSSln.AdIdx`, `adSp`, `slGen`, `adVec` — the indices and the elements.
* `DSSln.adVec_span`, `adVec_linearIndependent` — they span and are linearly independent.
* `DSSln.adBasis`, `adBasis_apply` — **the adapted basis.**
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.MatrixCurrent
open LieAlgebra.SpecialLinear

noncomputable section

variable {N : ℕ}

/-- The indices of the adapted basis: the roots, the roots again, the depths. -/
abbrev AdIdx (N : ℕ) := LRoot N ⊕ₗ (LRoot N ⊕ₗ Fin (N - 1))

/-- The letter of an index of the adapted basis. -/
def adSp (k : AdIdx N) : Sp N :=
  Sum.elim Sp.e (fun k' : LRoot N ⊕ₗ Fin (N - 1) => Sum.elim Sp.x Sp.p (ofLex k')) (ofLex k)

theorem linearIndependent_of_dual {ι M : Type*} [AddCommGroup M] [Module ℂ M] (v : ι → M)
    (φ : ι → M →ₗ[ℂ] ℂ) (h1 : ∀ i, φ i (v i) = 1) (h0 : ∀ i j, i ≠ j → φ i (v j) = 0) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (φ i) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [map_smul, h1, smul_eq_mul, mul_one] at h
    exact h
  · intro j _ hji
    rw [map_smul, h0 i j (Ne.symm hji), smul_zero]
  · intro hni
    exact absurd hi hni

/-! ## §1  The entries of the sums along a diagonal -/

/-- The entry of a matrix as a functional, zero outside the range. -/
def entL (a b : ℕ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
  if h : a < N ∧ b < N then Matrix.entryLinearMap ℂ ℂ ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem entL_apply_of (a b : ℕ) (h : a < N ∧ b < N) (M : Matrix (Fin N) (Fin N) ℂ) :
    entL a b M = M ⟨a, h.1⟩ ⟨b, h.2⟩ := by
  rw [entL, dite_eq_left h]
  rfl

theorem entL_apply_of_not (a b : ℕ) (h : ¬ (a < N ∧ b < N)) (M : Matrix (Fin N) (Fin N) ℂ) :
    entL a b M = 0 := by
  rw [entL, dite_eq_right h]
  rfl

theorem entL_unit (a b : ℕ) (i j : Fin N) :
    entL a b (unit (i, j)) = if a = i.val ∧ b = j.val then 1 else 0 := by
  by_cases h : a < N ∧ b < N
  · rw [entL_apply_of a b h, unit, Matrix.single_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
  · have hz : ¬ (a = i.val ∧ b = j.val) := fun hc =>
      h ⟨lt_of_eq_of_lt hc.1 i.isLt, lt_of_eq_of_lt hc.2 j.isLt⟩
    rw [entL_apply_of_not a b h, ite_eq_right hz]

theorem entL_one (a b : ℕ) :
    entL a b (1 : Matrix (Fin N) (Fin N) ℂ) = if a = b ∧ a < N then 1 else 0 := by
  by_cases h : a < N ∧ b < N
  · rw [entL_apply_of a b h, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h1
      exact ⟨congrArg Fin.val h1, h.1⟩
    · rintro ⟨h1, -⟩
      exact Fin.ext h1
  · have hz : ¬ (a = b ∧ a < N) := fun hc => h ⟨hc.2, hc.1 ▸ hc.2⟩
    rw [entL_apply_of_not a b h, ite_eq_right hz]

theorem entL_hd (a b p m : ℕ) :
    entL a b (hd (fun r s : Fin N => unit (r, s)) p m) =
      if a = b + p ∧ b < m ∧ a < N then 1 else 0 := by
  have h1 : ∀ r s : Fin N,
      entL a b (if r.val = s.val + p ∧ s.val < m then unit (r, s) else 0) =
        if a = r.val ∧ b = s.val then (if a = b + p ∧ b < m then (1 : ℂ) else 0) else 0 := by
    intro r s
    rw [apply_ite (entL a b), map_zero, entL_unit]
    by_cases hc : a = r.val ∧ b = s.val
    · rw [ite_eq_left hc, ite_eq_left hc]
      refine if_congr ?_ rfl rfl
      rw [hc.1, hc.2]
    · rw [ite_eq_right hc, ite_eq_right hc]
      split_ifs <;> rfl
  rw [hd, map_sum]
  simp_rw [map_sum, h1]
  by_cases h : a < N ∧ b < N
  · have h2 : ∀ r s : Fin N,
        (if a = r.val ∧ b = s.val then (if a = b + p ∧ b < m then (1 : ℂ) else 0) else 0) =
          if (⟨a, h.1⟩ : Fin N) = r ∧ (⟨b, h.2⟩ : Fin N) = s then
            (if a = b + p ∧ b < m then (1 : ℂ) else 0) else 0 := by
      intro r s
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨e1, e2⟩
        exact ⟨Fin.ext e1, Fin.ext e2⟩
      · rintro ⟨e1, e2⟩
        exact ⟨congrArg Fin.val e1, congrArg Fin.val e2⟩
    simp_rw [h2]
    rw [sum_pair (⟨a, h.1⟩ : Fin N) ⟨b, h.2⟩
      (fun _ _ => if a = b + p ∧ b < m then (1 : ℂ) else 0)]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨e1, e2⟩
      exact ⟨e1, e2, h.1⟩
    · rintro ⟨e1, e2, -⟩
      exact ⟨e1, e2⟩
  · have hz : ¬ (a = b + p ∧ b < m ∧ a < N) := by
      rintro ⟨e1, -, e3⟩
      exact h ⟨e3, by omega⟩
    rw [ite_eq_right hz]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    have hz' : ¬ (a = r.val ∧ b = s.val) := fun hc =>
      h ⟨lt_of_eq_of_lt hc.1 r.isLt, lt_of_eq_of_lt hc.2 s.isLt⟩
    rw [ite_eq_right hz']

/-! ## §2  The dual functionals -/

/-- The functional dual to the sum of the first `m` entries of the diagonal of depth `p`: the
difference of the entries in the columns `m − 1` and `m`. -/
def phiL (p m : ℕ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
  entL (m - 1 + p) (m - 1) - entL (m + p) m

theorem phiL_hd (p m p' m' : ℕ) (hm : 1 ≤ m) (hmp : m + p ≤ N) (hm' : m' + p' ≤ N) :
    phiL (N := N) p m (hd (fun r s : Fin N => unit (r, s)) p' m') =
      if p = p' ∧ m = m' then 1 else 0 := by
  rw [phiL, LinearMap.sub_apply, entL_hd, entL_hd]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem phiL_unit (p m : ℕ) {i j : Fin N} (hij : i < j) :
    phiL p m (unit (i, j)) = 0 := by
  have h : i.val < j.val := hij
  rw [phiL, LinearMap.sub_apply, entL_unit, entL_unit]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem phiL_one (p m : ℕ) (hm : 1 ≤ m) (hmp : m + p ≤ N) (h : p ≠ 0 ∨ m < N) :
    phiL p m (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  rw [phiL, LinearMap.sub_apply, entL_one, entL_one]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The functional dual to a root vector: its entry. -/
def phiE (γ : LRoot N) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ := entL γ.i.val γ.j.val

theorem phiE_hd (γ : LRoot N) (p m : ℕ) :
    phiE γ (hd (fun r s : Fin N => unit (r, s)) p m) = 0 := by
  have h : γ.i.val < γ.j.val := γ.lt
  rw [phiE, entL_hd, ite_eq_right (by omega)]

theorem phiE_unit (γ γ' : LRoot N) :
    phiE γ (unit (γ'.i, γ'.j)) = if γ = γ' then 1 else 0 := by
  rw [phiE, entL_unit]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact Subtype.ext (ofLex.injective (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem phiE_one (γ : LRoot N) : phiE γ (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  have h : γ.i.val < γ.j.val := γ.lt
  rw [phiE, entL_one, ite_eq_right (by omega)]

/-! ## §3  The elements and their matrices -/

/-- The depth and the number of columns of the sum of an index of the lower part. -/
def lowPM (k : LRoot N ⊕ₗ Fin (N - 1)) : ℕ × ℕ :=
  Sum.elim (fun γ : LRoot N => (γ.ht - 1, γ.i.val + 1))
    (fun d : Fin (N - 1) => (d.val + 1, N - d.val - 1)) (ofLex k)

theorem lowPM_bounds (k : LRoot N ⊕ₗ Fin (N - 1)) :
    1 ≤ (lowPM k).2 ∧ (lowPM k).2 + (lowPM k).1 ≤ N ∧ ((lowPM k).1 ≠ 0 ∨ (lowPM k).2 < N) := by
  obtain ⟨k, rfl⟩ : ∃ k0, k = toLex k0 := ⟨ofLex k, rfl⟩
  rcases k with γ | d
  · have h1 : γ.i.val < γ.j.val := γ.lt
    have h2 := γ.j.isLt
    change 1 ≤ γ.i.val + 1 ∧ γ.i.val + 1 + (γ.ht - 1) ≤ N ∧ (γ.ht - 1 ≠ 0 ∨ γ.i.val + 1 < N)
    rw [LRoot.ht]
    omega
  · have h1 := d.isLt
    change 1 ≤ N - d.val - 1 ∧ N - d.val - 1 + (d.val + 1) ≤ N ∧
      (d.val + 1 ≠ 0 ∨ N - d.val - 1 < N)
    omega

theorem lowPM_injective : Function.Injective (lowPM (N := N)) := by
  intro k k' h
  obtain ⟨k, rfl⟩ : ∃ k0, k = toLex k0 := ⟨ofLex k, rfl⟩
  obtain ⟨k', rfl⟩ : ∃ k0, k' = toLex k0 := ⟨ofLex k', rfl⟩
  rcases k with γ | d <;> rcases k' with γ' | d'
  · have h1 : γ.ht - 1 = γ'.ht - 1 := congrArg Prod.fst h
    have h2 : γ.i.val + 1 = γ'.i.val + 1 := congrArg Prod.snd h
    have h3 : γ.i.val < γ.j.val := γ.lt
    have h4 : γ'.i.val < γ'.j.val := γ'.lt
    rw [LRoot.ht, LRoot.ht] at h1
    have e1 : γ.i = γ'.i := Fin.ext (by omega)
    have e2 : γ.j = γ'.j := Fin.ext (by omega)
    have e : γ = γ' := Subtype.ext (ofLex.injective (Prod.ext e1 e2))
    rw [e]
  · exfalso
    have h1 : γ.ht - 1 = d'.val + 1 := congrArg Prod.fst h
    have h2 : γ.i.val + 1 = N - d'.val - 1 := congrArg Prod.snd h
    have h3 : γ.i.val < γ.j.val := γ.lt
    have h4 := γ.j.isLt
    have h5 := d'.isLt
    rw [LRoot.ht] at h1
    omega
  · exfalso
    have h1 : d.val + 1 = γ'.ht - 1 := congrArg Prod.fst h
    have h2 : N - d.val - 1 = γ'.i.val + 1 := congrArg Prod.snd h
    have h3 : γ'.i.val < γ'.j.val := γ'.lt
    have h4 := γ'.j.isLt
    have h5 := d.isLt
    rw [LRoot.ht] at h1
    omega
  · have h1 : d.val + 1 = d'.val + 1 := congrArg Prod.fst h
    have e : d = d' := Fin.ext (by omega)
    rw [e]

/-- The matrix of an index: a matrix unit above the diagonal, or a sum along a diagonal. -/
def adMat (k : AdIdx N) : Matrix (Fin N) (Fin N) ℂ :=
  Sum.elim (fun γ : LRoot N => unit (γ.i, γ.j))
    (fun k' => hd (fun r s : Fin N => unit (r, s)) (lowPM k').1 (lowPM k').2) (ofLex k)

/-- The functional dual to an index. -/
def adDual (k : AdIdx N) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
  Sum.elim (fun γ : LRoot N => phiE γ) (fun k' => phiL (lowPM k').1 (lowPM k').2) (ofLex k)

theorem adDual_one (k : AdIdx N) : adDual k (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k0, k = toLex k0 := ⟨ofLex k, rfl⟩
  rcases k with γ | k1
  · exact phiE_one γ
  · exact phiL_one _ _ (lowPM_bounds k1).1 (lowPM_bounds k1).2.1 (lowPM_bounds k1).2.2

theorem adDual_adMat_self (k : AdIdx N) : adDual k (adMat k) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k0, k = toLex k0 := ⟨ofLex k, rfl⟩
  rcases k with γ | k1
  · exact (phiE_unit γ γ).trans (ite_eq_left rfl)
  · exact (phiL_hd _ _ _ _ (lowPM_bounds k1).1 (lowPM_bounds k1).2.1
      (lowPM_bounds k1).2.1).trans (ite_eq_left ⟨rfl, rfl⟩)

theorem adDual_adMat_of_ne {k k' : AdIdx N} (hk : k ≠ k') : adDual k (adMat k') = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k0, k = toLex k0 := ⟨ofLex k, rfl⟩
  obtain ⟨k', rfl⟩ : ∃ k0, k' = toLex k0 := ⟨ofLex k', rfl⟩
  rcases k with γ | k1 <;> rcases k' with γ' | k1'
  · exact (phiE_unit γ γ').trans (ite_eq_right fun h => hk (by rw [h]))
  · exact phiE_hd γ _ _
  · exact phiL_unit _ _ γ'.lt
  · exact (phiL_hd _ _ _ _ (lowPM_bounds k1).1 (lowPM_bounds k1).2.1
      (lowPM_bounds k1').2.1).trans
      (ite_eq_right fun h => hk (by rw [lowPM_injective (Prod.ext h.1 h.2)]))

section Elements

variable [Nontrivial (Fin N)]

/-- The elements of `𝔰𝔩_N` of the five families of letters; zero for the ghosts. -/
def slGen : Sp N → sl (Fin N) ℂ
  | Sp.e γ => proj (unit (γ.i, γ.j))
  | Sp.x γ => hd (fun r s => proj (unit (r, s))) (γ.ht - 1) (γ.i.val + 1)
  | Sp.p d => hd (fun r s => proj (unit (r, s))) (d.val + 1) N
  | Sp.b _ => 0
  | Sp.c _ => 0

/-- The elements of the adapted basis. -/
def adVec (k : AdIdx N) : sl (Fin N) ℂ := slGen (adSp k)

theorem adVec_eq (k : AdIdx N) : adVec k = proj (adMat k) := by
  obtain ⟨k, rfl⟩ : ∃ k0, k = toLex k0 := ⟨ofLex k, rfl⟩
  rcases k with γ | k1
  · rfl
  · obtain ⟨k1, rfl⟩ : ∃ k0, k1 = toLex k0 := ⟨ofLex k1, rfl⟩
    rcases k1 with γ | d
    · exact (map_hd proj (fun r s : Fin N => unit (r, s)) _ _).symm
    · have h := d.isLt
      change hd (fun r s => proj (unit (r, s))) (d.val + 1) N =
        proj (hd (fun r s : Fin N => unit (r, s)) (d.val + 1) (N - d.val - 1))
      rw [map_hd proj, hd_eq_of_le _ (by omega : N ≤ N - d.val - 1 + (d.val + 1))]

/-- The matrix of an element of `𝔰𝔩_N`, as a linear map. -/
def valL : sl (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_proj (φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) (h1 : φ 1 = 0)
    (X : Matrix (Fin N) (Fin N) ℂ) : φ (proj X).val = φ X := by
  rw [proj_val, map_sub, map_smul, h1, smul_zero, sub_zero]

/-- **The elements are linearly independent.** -/
theorem adVec_linearIndependent : LinearIndependent ℂ (adVec (N := N)) := by
  refine linearIndependent_of_dual adVec
    (fun k => (adDual k).comp valL) ?_ ?_
  · intro k
    change adDual k (adVec k).val = 1
    rw [adVec_eq, dual_proj _ (adDual_one k), adDual_adMat_self]
  · intro k k' hk
    change adDual k (adVec k').val = 0
    rw [adVec_eq, dual_proj _ (adDual_one k), adDual_adMat_of_ne hk]

theorem sum_proj_unit_diag : ∑ t : Fin N, proj (unit (t, t)) = 0 := by
  rw [← map_sum, sum_unit_diag, proj_one]

theorem slGen_mem (u : Sp N) : slGen u ∈ Submodule.span ℂ (Set.range (adVec (N := N))) := by
  cases u with
  | e γ => exact Submodule.subset_span ⟨toLex (Sum.inl γ), rfl⟩
  | x γ => exact Submodule.subset_span ⟨toLex (Sum.inr (toLex (Sum.inl γ))), rfl⟩
  | p d => exact Submodule.subset_span ⟨toLex (Sum.inr (toLex (Sum.inr d))), rfl⟩
  | b γ => exact Submodule.zero_mem _
  | c γ => exact Submodule.zero_mem _

theorem proj_unit_mem (r s : Fin N) :
    proj (unit (r, s)) ∈ Submodule.span ℂ (Set.range (adVec (N := N))) := by
  by_cases hrs : r < s
  · exact slGen_mem (Sp.e (LRoot.mk' r s hrs))
  · have h := lower_mem_span (fun r s : Fin N => proj (unit (r, s))) slGen (fun _ => 0)
      (fun _ => 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      sum_proj_unit_diag (not_lt.mp hrs)
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨u, -, rfl⟩
    exact slGen_mem u

/-- **The elements span `𝔰𝔩_N`.** -/
theorem adVec_span : ⊤ ≤ Submodule.span ℂ (Set.range (adVec (N := N))) := by
  intro x _
  rw [← recover x]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (proj_unit_mem p.swap.1 p.swap.2)

/-- **The basis of `𝔰𝔩_N` adapted to the complex.** -/
def adBasis : Module.Basis (AdIdx N) ℂ (sl (Fin N) ℂ) :=
  Module.Basis.mk adVec_linearIndependent adVec_span

theorem adBasis_apply (k : AdIdx N) : adBasis k = adVec k :=
  Module.Basis.mk_apply _ _ k

end Elements

end

end VOA.DSSln
