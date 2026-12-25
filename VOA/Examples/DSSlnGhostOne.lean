/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnTwistedMiura

/-!
# The complex of the zero character in ghost number one

Consider the complex of the principal Drinfeld–Sokolov reduction of `𝔰𝔩_N` with the zero character,
on the span of the monomials in the hatted currents and the ghosts `c` (`Data.hatSpan`).  Its
differential `Q₀` preserves the depth, the grading `Data.Dρ`.  At an irrational level the following
is proved for a closed vector of ghost number one:

* if its depth is not one, it is exact (`Stress.exact_of_depth_ne`);
* if its depth is one and the operators `Λ` of the simple roots (`Examples.DSSlnScreening`) kill it,
  it is exact (`Stress.exact_of_lam`).

## The proof

On closed vectors the energy is the mode of the Sugawara vector of the diagonal hatted currents up
to exact vectors (`Stress.exists_om_sub_sugC`), and this mode is the quadratic form of the zero
modes up to products of a creation mode with a positive mode (`sugC_one_sub_mem`).  The quadratic
form has integral eigenvalues on the span, so at an irrational level the closed vectors are
generated from energy zero by the creation modes of the diagonal hatted currents, up to exact
vectors (`Stress.closed_le`).  In ghost number one and energy zero the closed vectors are the
combinations of the ghosts `c` of the simple roots (`Stress.exists_sum_simple`).  They have depth
one, and `Λ` reads the coefficients, which are polynomials in the creation modes (`lam_ghostSum`).

## Main declarations

* `DSSln.Data.Stress.exists_om_sub_sugC`, `DSSln.Data.sugC_one_sub_mem`,
  **`DSSln.Data.Stress.closed_le`**.
* `DSSln.Data.Stress.exists_sum_ghosts`, `Stress.exists_sum_simple`.
* `DSSln.Data.diagCre`, `DSSln.Data.diagOp` — the polynomials in the creation modes; `miura_diagOp`,
  `lam_diagOp`.
* `DSSln.Data.oneClosed`, **`Stress.exact_of_depth_ne`**, `DSSln.Data.ghostSum`, `lam_ghostSum`,
  **`Stress.exact_of_lam`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial Miura
open Module (End)

noncomputable section

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  {D : Data W N ℓ} {S : M}

/-! ## §1  Closed vectors are generated from energy zero -/

/-- On a closed vector of the span of the hatted monomials the energy is the mode of the Sugawara
vector of the diagonal hatted currents up to the differential of a vector of the span. -/
theorem Stress.exists_om_sub_sugC (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0) {v : M}
    (hv : v ∈ D.hatSpan) (hQ : D.Q 0 v = 0) : ∃ t ∈ D.hatSpan,
      mode (W.Y (D.om S)) 1 v - mode (W.Y D.sugC) 1 v = D.Q 0 t := by
  obtain ⟨c, y, h⟩ := hS.om_eq hF hκ
  have h1 : mode (W.Y (D.Q 0 y)) 1 v = D.Q 0 (mode (W.Y y) 1 v) := by
    obtain ⟨a₀, h₀, a₁, h₁, rfl⟩ := W.toParityGrading.exists_parity_decomp y
    have e₀ := D.Q_mode_even 0 h₀ v 1
    have e₁ := D.Q_mode_odd 0 h₁ v 1
    rw [hQ, map_zero, add_zero] at e₀
    rw [hQ, map_zero, sub_zero] at e₁
    rw [map_add, map_add, mode_add, LinearMap.add_apply, ← e₀, ← e₁, map_add, mode_add,
      LinearMap.add_apply, map_add]
  have h2 : mode (W.Y (D.om S)) 1 v - mode (W.Y D.sugC) 1 v = D.Q 0 (mode (W.Y y) 1 v) := by
    rw [h, map_add, map_add, mode_add, mode_add, LinearMap.add_apply,
      LinearMap.add_apply, h1, map_smul,
      mode_smul, LinearMap.smul_apply, vacuum_mode, ite_eq_right (by norm_num), smul_zero]
    abel
  obtain ⟨t, ht, h3⟩ := D.exact_hat_t 0 (fun _ => 0) hF (y := mode (W.Y y) 1 v)
    (Submodule.sub_mem _ (hS.om_mem_hatSpan hv) (D.mode_mem_hatSpan hF (sugC_mem_hatSpan hF) hv 1))
    (by rw [h2, Qt_zero_char])
  exact ⟨t, ht, h3.trans (by rw [Qt_zero_char])⟩

/-- **The mode of index one of the Sugawara vector** is the quadratic form of the zero modes up to
the products of a creation mode with a positive mode of the diagonal hatted currents. -/
theorem sugC_one_sub_mem (hκ : ℓ + N ≠ 0) {R : Submodule ℂ M} {v : M} (hv : ∀ (t : Fin N) (m : ℕ),
    mode (W.Y (D.Jhat t t)) (-(m : ℤ) - 1) (mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) v) ∈ R) :
    (2 * (ℓ + N)) • mode (W.Y D.sugC) 1 v - D.quadA v ∈ R := by
  have h1 : ∀ t, mode (W.Y (mode (W.Y (D.Jhat t t)) (-1) (D.Jhat t t))) 1 v -
      mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.Jhat t t)) 0 v) ∈ R := by
    intro t
    obtain ⟨K, hK⟩ := W.regularity (D.Jhat t t) v
    have hterm : ∀ j : ℕ, mode (W.Y (D.Jhat t t)) (-1 - j)
        (mode (W.Y (D.Jhat t t)) (1 + j) v) ∈ R := fun j => by
      have h := hv t j
      rwa [show -(j : ℤ) - 1 = -1 - j by ring, show ((j + 1 : ℕ) : ℤ) = 1 + j by push_cast; ring]
        at h
    rw [NPCalc.nprod_apply D.H (D.Jhat_even t t) (D.Jhat_even t t) 1 v K.toNat (K.toNat + 1)
      (fun j hj => hK _ (by omega)) (fun j hj => hK _ (by omega)), koszul_zero_left, one_smul,
      Finset.sum_range_succ', Nat.cast_zero, sub_zero, sub_self, ← add_assoc, add_sub_cancel_right]
    refine R.add_mem (R.sum_mem fun j _ => hterm j) (R.sum_mem fun j _ => ?_)
    have h := hterm j
    rwa [show (-1 : ℤ) - j = 0 - ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h2 : ∀ t, mode (W.Y (D.H.T (D.Jhat t t))) 1 v = -mode (W.Y (D.Jhat t t)) 0 v := fun t => by
    rw [mode_Y_T D.H, sub_self, neg_smul, one_smul]
  have h3 : (2 * (ℓ + N)) • mode (W.Y D.sugC) 1 v - D.quadA v =
      ∑ t, (mode (W.Y (mode (W.Y (D.Jhat t t)) (-1) (D.Jhat t t))) 1 v -
        mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.Jhat t t)) 0 v)) := by
    have h4 : D.quadA v = ∑ t, mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.Jhat t t)) 0 v) +
        ∑ t, bg N t • mode (W.Y (D.Jhat t t)) 0 v := by
      rw [quadA, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl
    rw [h4, sugC, map_smul, mode_smul, LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hκ), one_smul, map_sub, mode_sub,
      LinearMap.sub_apply, mode_Y_sum, mode_Y_sum, Finset.sum_sub_distrib]
    simp only [map_smul, mode_smul, LinearMap.smul_apply, h2, smul_neg, Finset.sum_neg_distrib]
    abel
  rw [h3]
  exact R.sum_mem fun t _ => h1 t

/-- **Closed vectors for the zero character are generated from energy zero**, at an irrational
level.  Let `Z` be a space of closed vectors of the span of the hatted monomials that is stable
under the energy and the nonnegative modes of the diagonal hatted currents, and let `R` be a space
that is stable under their creation modes and contains the differentials of the vectors of the span.
If `R` contains the vectors of energy zero of `Z`, it contains `Z`. -/
theorem Stress.closed_le (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0) (hirr : ∀ q : ℚ, ℓ ≠ q)
    {Z R : Submodule ℂ M} (hZ : Z ≤ D.hatSpan) (hZQ : ∀ z ∈ Z, D.Q 0 z = 0)
    (hZE : ∀ z ∈ Z, mode (W.Y (D.om S)) 1 z ∈ Z)
    (hZJ : ∀ (t : Fin N) (m : ℕ), ∀ z ∈ Z, mode (W.Y (D.Jhat t t)) m z ∈ Z)
    (hRJ : ∀ (t : Fin N) (m : ℕ), ∀ r ∈ R, mode (W.Y (D.Jhat t t)) (-(m : ℤ) - 1) r ∈ R)
    (hRQ : ∀ y ∈ D.hatSpan, D.Q 0 y ∈ R)
    (h0 : ∀ z ∈ Z, mode (W.Y (D.om S)) 1 z = 0 → z ∈ R) : Z ≤ R := by
  -- the vectors of a given energy
  have key : ∀ (h : ℕ), ∀ z ∈ Z, mode (W.Y (D.om S)) 1 z = (h : ℂ) • z → z ∈ R := by
    intro h
    induction h using Nat.strong_induction_on with
    | _ h ih =>
      intro z hz hw
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · exact h0 z hz (by rw [hw, Nat.cast_zero, zero_smul])
      -- the quadratic form is `2(ℓ + N)h` up to `R`
      have hq : ∀ z ∈ Z, mode (W.Y (D.om S)) 1 z = (h : ℂ) • z →
          (2 * (ℓ + N) * h) • z - D.quadA z ∈ R := fun z hz hw => by
        have h1 := sugC_one_sub_mem hκ (R := R) (v := z) fun t m => hRJ t m _ (by
          have hw' : mode (W.Y (D.om S)) 1 (mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) z) =
              ((h : ℂ) - (m + 1)) • mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) z := by
            rw [((hS.conf_Jhat t t).shift hS.om_even _).apply_eigen hw]
            congr 1
            push_cast
            ring
          by_cases hm : m + 1 ≤ h
          · refine ih (h - (m + 1)) (by omega) _ (hZJ t (m + 1) z hz) ?_
            rw [hw', Nat.cast_sub hm]
            push_cast
            rfl
          · rw [hS.eq_zero_of_weight hF (hZ (hZJ t (m + 1) z hz)) (fun j hj => hm ?_) hw']
            · exact R.zero_mem
            have h1 : (h : ℂ) = ((j + (m + 1) : ℕ) : ℂ) := by
              push_cast
              linear_combination hj
            have h2 : h = j + (m + 1) := by exact_mod_cast h1
            omega)
        obtain ⟨t, ht, h2⟩ := hS.exists_om_sub_sugC hF hκ (hZ hz) (hZQ z hz)
        have h3 := R.add_mem (R.smul_mem (2 * (ℓ + N)) (hRQ t ht)) h1
        rw [← h2, hw, smul_sub, smul_smul, sub_add_sub_cancel] at h3
        exact h3
      -- the components for the quadratic form
      have hzq : z ∈ ⨆ a : ℤ, End.eigenspace D.quadA (a : ℂ) :=
        (iSup_le fun lam => le_iSup_of_le (∑ t, lam t * lam t + ∑ t, bgZ N t * lam t) fun x hx =>
          End.mem_eigenspace_iff.mpr (quadA_wtSpace hx.2) :
            (⨆ lam : Fin N → ℤ, D.hatSpan ⊓ D.wtSpace lam) ≤ _) (hatSpan_le_wtSpace hF (hZ hz))
      obtain ⟨s, g, hg, hsum⟩ := GradedCount.exists_sum hzq
      have hstab : ∀ x ∈ Z ⊓ End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ),
          D.quadA x ∈ Z ⊓ End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ) := fun x hx => by
        have h1 : ∀ t : Fin N, ∀ x ∈ Z ⊓ End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ),
            mode (W.Y (D.Jhat t t)) 0 x ∈
              Z ⊓ End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ) := fun t x hx =>
          ⟨hZJ t 0 x hx.1, End.mem_eigenspace_iff.mpr (by
            rw [((hS.conf_Jhat t t).shift hS.om_even 0).apply_eigen
              (End.mem_eigenspace_iff.mp hx.2)]
            congr 1
            push_cast
            ring)⟩
        rw [quadA, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
        exact Submodule.add_mem _ (Submodule.sum_mem _ fun t _ => h1 t _ (h1 t x hx))
          (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h1 t x hx))
      have hmem := GradedCount.mem_of_sum_mem (E := D.quadA) (c := fun a : ℤ => (a : ℂ))
        Int.cast_injective hstab s g (fun a _ => End.mem_eigenspace_iff.mp (hg a))
        (hsum.symm ▸ ⟨hz, End.mem_eigenspace_iff.mpr hw⟩)
      rw [← hsum]
      refine R.sum_mem fun a ha => ?_
      have h1 := hq (g a) (hmem a ha).1 (End.mem_eigenspace_iff.mp (hmem a ha).2)
      rw [End.mem_eigenspace_iff.mp (hg a), ← sub_smul] at h1
      have h2 : 2 * (ℓ + N) * h - (a : ℂ) ≠ 0 := fun h3 => by
        have hh : (h : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        refine hirr (a / (2 * h) - N) ?_
        push_cast
        field_simp
        linear_combination h3
      have h3 := R.smul_mem (2 * (ℓ + N) * h - (a : ℂ))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h3
  intro z hz
  obtain ⟨B, g, hg, hE, -, rfl⟩ := exists_sum_range hZE hz (hS.hatSpan_le_weight (hZ hz))
  exact R.sum_mem fun d _ => key d _ (hg d) (hE d)

/-! ## §2  Ghost number one and energy zero -/

/-- **The vectors of ghost number one and energy zero** of the span of the hatted monomials are the
combinations of the ghosts `c`. -/
theorem Stress.exists_sum_ghosts (hS : D.Stress S) (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan)
    (hg : D.Gh v = v) (hw : mode (W.Y (D.om S)) 1 v = 0) :
    ∃ a : Fin N → Fin N → ℂ, v = ∑ r, ∑ s, a r s • D.c r s := by
  suffices h : v ∈ Submodule.span ℂ (Set.range fun p : Fin N × Fin N => D.c p.1 p.2) by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    exact ⟨fun r s => a (r, s), by rw [← ha, Fintype.sum_prod_type]⟩
  have hone : ∀ j ∈ ((D.hatBasis hF).repr ⟨v, hv⟩).support,
      D.hatState j.1 j.2 ∈ Submodule.span ℂ (Set.range fun p : Fin N × Fin N => D.c p.1 p.2) := by
    rintro ⟨κ₂, ω⟩ hj
    have h1 := value_eq_zero hF (A := D.Gh - 1) (a := fun j => (hatValue ghSp j.1 j.2 : ℂ) - 1)
      (fun j => by
        rw [LinearMap.sub_apply, D.eigen_hatState D.shift_Gh_op D.Gh_vacuum, Module.End.one_apply,
          sub_smul, one_smul]) hv (by rw [LinearMap.sub_apply, hg, Module.End.one_apply, sub_self])
      _ hj
    have h2 := value_eq_zero hF hS.om_hatState hv hw _ hj
    have h1' : hatValue ghSp κ₂ ω = 1 := by exact_mod_cast sub_eq_zero.mp h1
    have h2' : hatValue wtSp κ₂ ω = 0 := by exact_mod_cast h2
    rw [hatValue, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff] at h2'
    have hω : ω = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro ν hν
      have h4 := h2'.2 ν hν
      simp only [wtSp] at h4
      rcases Nat.mul_eq_zero.mp h4 with h5 | h5
      · exact Finsupp.mem_support_iff.mp hν h5
      · omega
    subst hω
    -- the letters: no currents, and ghosts of level zero
    have h3 : ∀ l ∈ κ₂.support, (κ₂ l).1 = 0 ∧ (κ₂ l).2 = 1 ∧ (ofLex l).2 = 0 := by
      intro l hl
      have h4 := h2'.1 l hl
      simp only [wtSp] at h4
      obtain ⟨h5, h6⟩ := Nat.add_eq_zero_iff.mp h4
      have h7 : (κ₂ l).1 = 0 := (Nat.mul_eq_zero.mp h5).resolve_right (by omega)
      have h8 : (κ₂ l).2 ≠ 0 := fun h8 => Finsupp.mem_support_iff.mp hl (Prod.ext h7 h8)
      have h9 : (κ₂ l).2 = 1 := by
        apply Fin.ext
        have := (κ₂ l).2.isLt
        have h10 : (κ₂ l).2.val ≠ 0 := fun h => h8 (Fin.ext h)
        change (κ₂ l).2.val = 1
        omega
      rw [h9] at h6
      refine ⟨h7, h9, ?_⟩
      simpa using h6
    have hcard : κ₂.support.card = 1 := by
      rw [hatValue, Finsupp.support_zero, Finset.sum_empty, add_zero] at h1'
      rw [← h1', Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨h4, h5, -⟩ := h3 l hl
      simp only [ghSp, mul_zero, mul_one, zero_add, h5]
      rfl
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcard
    have hl' : l ∈ κ₂.support := hl ▸ Finset.mem_singleton_self l
    obtain ⟨h4, h5, h6⟩ := h3 l hl'
    have h7 : κ₂ = Finsupp.single l (0, 1) := by
      refine (Finsupp.support_eq_singleton.mp hl).2.trans ?_
      rw [show κ₂ l = (0, 1) from Prod.ext h4 h5]
    refine Submodule.subset_span ⟨((ofLex l).1.i, (ofLex l).1.j), ?_⟩
    have h8 := sprod_single_add (pairOp (slotX W D.gen₂) (slotC W D.gen₂)) (a := l)
      (t := ((0, 1) : ℕ × Fin 2)) (f := 0) (fun c hc => by simp at hc) (by simp)
    rw [add_zero, sprod_zero, mul_one] at h8
    rw [hatState, h7, h8, sprod_zero, Module.End.one_apply, pairOp, pow_zero, one_mul]
    change D.c _ _ = (slotC W D.gen₂ l ^ 1) W.vacuum
    rw [pow_one, slotC, op, h6, Nat.cast_zero, neg_zero, zero_sub]
    exact ((W.creation _).1).symm
  rw [← hatSpan_expansion hF hv]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hone j hj)

/-- **The closed vectors of ghost number one and energy zero** for the zero character are the
combinations of the ghosts `c` of the simple roots: the others, `∑ a_rs c^rs`, have the differential
`−∑ a_rs c^rt c^ts`. -/
theorem Stress.exists_sum_simple (hS : D.Stress S) (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan)
    (hg : D.Gh v = v) (hw : mode (W.Y (D.om S)) 1 v = 0) (hQ : D.Q 0 v = 0) :
    ∃ a : Fin N → Fin N → ℂ, (∀ r s, s.val ≠ r.val + 1 → a r s = 0) ∧
      v = ∑ r, ∑ s, a r s • D.c r s := by
  obtain ⟨a, ha⟩ := hS.exists_sum_ghosts hF hv hg hw
  -- the coefficients of the other roots vanish
  have h0 : ∀ r t s : Fin N, r < t → t < s → a r s = 0 := by
    intro r t s hrt hts
    have h1 : D.Q 0 v = -∑ p, ∑ q, a p q • ∑ j, D.C p j (D.c j q) := by
      rw [ha, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [map_smul, D.Q_c, smul_neg]
    have h2 : ∀ p q j : Fin N, mode (W.Y (D.b t s)) 0 (mode (W.Y (D.b r t)) 0
        (D.C p j (D.c j q))) = if p = r ∧ j = t ∧ q = s then W.vacuum else 0 := by
      intro p q j
      have hb : ∀ x y z w : Fin N, mode (W.Y (D.b x y)) 0 (D.c z w) =
          if x = z ∧ y = w ∧ x < y then W.vacuum else 0 := fun x y z w => by
        have h := D.b_c x y z w 0
        rw [Nat.cast_zero] at h
        rw [h]
        simp only [true_and]
      have e1 : mode (W.Y (D.b t s)) 0 (if r = j ∧ t = q ∧ r < t then W.vacuum else 0) = 0 := by
        split_ifs
        · exact (W.creation _).2 0 le_rfl
        · exact map_zero _
      have e2 : (if (0 : ℤ) + -1 + 1 = 0 ∧ t = p ∧ s = j ∧ t < s then
          (if r = j ∧ t = q ∧ r < t then W.vacuum else 0) else 0) = 0 := by
        split_ifs with h h'
        · exact absurd (h.2.2.1.trans h'.1.symm) (hrt.trans hts).ne'
        · rfl
        · rfl
      rw [C, D.anti_b_c r t p j 0 (-1), hb, map_add, map_neg, D.anti_b_c t s p j 0 (-1), e1,
        map_zero, neg_zero, zero_add, e2, neg_zero, zero_add]
      by_cases h : p = r ∧ j = t
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left ⟨by norm_num, rfl, rfl, hrt⟩, hb]
        by_cases hq : q = s
        · rw [ite_eq_left ⟨rfl, hq.symm, hts⟩, ite_eq_left ⟨rfl, rfl, hq⟩]
        · rw [ite_eq_right fun h => hq h.2.1.symm, ite_eq_right fun h => hq h.2.2]
      · rw [ite_eq_right fun h' => h ⟨h'.2.1.symm, h'.2.2.1.symm⟩, map_zero,
          ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]
    have h3 : a r s • W.vacuum = 0 := by
      have h4 := congrArg (fun x => mode (W.Y (D.b t s)) 0 (mode (W.Y (D.b r t)) 0 x)) h1
      simp only [hQ, map_zero, map_neg, map_sum, map_smul, h2] at h4
      rw [Finset.sum_eq_single r (fun p _ hp => Finset.sum_eq_zero fun q _ => by
          rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hp h.1, smul_zero])
          (fun h => absurd (Finset.mem_univ r) h),
        Finset.sum_eq_single s (fun q _ hq => by
          rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hq h.2.2, smul_zero])
          (fun h => absurd (Finset.mem_univ s) h),
        Finset.sum_eq_single t (fun j _ hj => ite_eq_right fun h => hj h.2.1)
          (fun h => absurd (Finset.mem_univ t) h), ite_eq_left ⟨rfl, rfl, rfl⟩] at h4
      exact neg_eq_zero.mp h4.symm
    refine (smul_eq_zero.mp h3).resolve_right fun h4 => one_ne_zero (α := FockN N) ?_
    rw [← D.miura_vacuum hF, h4, map_zero]
  refine ⟨fun r s => if s.val = r.val + 1 then a r s else 0, fun r s h => ite_eq_right h, ?_⟩
  rw [ha]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  change _ = (if s.val = r.val + 1 then a r s else 0) • _
  by_cases h : s.val = r.val + 1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, zero_smul]
    by_cases hrs : r < s
    · rw [h0 r ⟨r.val + 1, by omega⟩ s (by rw [Fin.lt_def]; simp) (by
        rw [Fin.lt_def] at hrs ⊢
        simp only
        omega), zero_smul]
    · rw [D.c_of_not_lt hrs, smul_zero]

/-! ## §3  Polynomials in the creation modes of the diagonal hatted currents -/

variable (D) in
/-- The creation modes of the diagonal hatted currents, numbered like the bosons. -/
def diagCre (p : ℕ × Fin N) : End ℂ M :=
  mode (W.Y (D.Jhat (Fin.rev p.2) (Fin.rev p.2))) (-(p.1 : ℤ) - 1)

theorem diagCre_comm (p p' : ℕ × Fin N) : Commute (D.diagCre p) (D.diagCre p') := by
  refine LinearMap.ext fun x => ?_
  have h := D.comm_diag (Fin.rev p.2) (Fin.rev p'.2) (-(p.1 : ℤ) - 1) (-(p'.1 : ℤ) - 1) x
  rw [ite_eq_right (by omega), zero_smul, add_zero] at h
  exact h

variable (D) in
/-- The algebra generated by the creation modes of the diagonal hatted currents. -/
abbrev diagAlg : Subalgebra ℂ (End ℂ M) := Algebra.adjoin ℂ (Set.range D.diagCre)

instance diagAlg_isMulCommutative : IsMulCommutative D.diagAlg :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ _
    exact diagCre_comm p p')

variable (D) in
open scoped IsMulCommutative in
/-- **The action of the polynomials in the bosons** by the creation modes of the diagonal hatted
currents. -/
def diagOp : FockN N →ₐ[ℂ] End ℂ M :=
  D.diagAlg.val.comp (aeval fun p => (⟨D.diagCre p, Algebra.subset_adjoin ⟨p, rfl⟩⟩ : D.diagAlg))

open scoped IsMulCommutative in
theorem diagOp_X (p : ℕ × Fin N) : D.diagOp (X p) = D.diagCre p := by
  rw [diagOp, AlgHom.comp_apply, aeval_X]
  rfl

theorem diagOp_C (c : ℂ) : D.diagOp (MvPolynomial.C c) = c • (1 : End ℂ M) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

theorem diagOp_X_mul (p : ℕ × Fin N) (P : FockN N) (z : M) :
    D.diagOp (X p * P) z = D.diagCre p (D.diagOp P z) := by
  rw [map_mul, diagOp_X, Module.End.mul_apply]

/-- A property of the vectors `P(Ĵ)z` that is compatible with sums and with the creation modes. -/
theorem diagOp_induction {z : M} {C : FockN N → M → Prop}
    (hz : ∀ c : ℂ, C (MvPolynomial.C c) (c • z))
    (hadd : ∀ P Q x y, C P x → C Q y → C (P + Q) (x + y))
    (hC : ∀ p P x, C P x → C (X p * P) (D.diagCre p x)) (P : FockN N) : C P (D.diagOp P z) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [diagOp_C, LinearMap.smul_apply, Module.End.one_apply]; exact hz c
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply]; exact hadd P Q _ _ hP hQ
  | mul_X P p hP => rw [mul_comm, diagOp_X_mul]; exact hC p P _ hP

/-- An operator that commutes with the creation modes commutes with the polynomials in them. -/
theorem commute_diagOp {A : End ℂ M} (hA : ∀ p x, A (D.diagCre p x) = D.diagCre p (A x))
    (P : FockN N) (z : M) : A (D.diagOp P z) = D.diagOp P (A z) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [diagOp_C, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply,
      Module.End.one_apply, map_smul]
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hP, hQ]
  | mul_X P p hP => rw [mul_comm, diagOp_X_mul, hA, hP, diagOp_X_mul]

theorem diagCre_mem_hatSpan (hF : D.Free) (p : ℕ × Fin N) {v : M} (hv : v ∈ D.hatSpan) :
    D.diagCre p v ∈ D.hatSpan :=
  D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hv _

theorem diagOp_mem_hatSpan (hF : D.Free) (P : FockN N) {v : M} (hv : v ∈ D.hatSpan) :
    D.diagOp P v ∈ D.hatSpan :=
  diagOp_induction (C := fun _ x => x ∈ D.hatSpan) (fun c => Submodule.smul_mem _ c hv)
    (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
    (fun p _ _ hx => diagCre_mem_hatSpan hF p hx) P

/-- The creation modes do not see the sum of the bosons, because the diagonal hatted currents add up
to zero. -/
theorem diagOp_retractN (hF : D.Free) (P : FockN N) : D.diagOp (retractN N P) = D.diagOp P := by
  have h0 : ∀ j : ℕ, ∑ b : Fin N, D.diagCre (j, b) = 0 := fun j => by
    have h1 : ∑ b : Fin N, D.diagCre (j, b) = ∑ t, mode (W.Y (D.Jhat t t)) (-(j : ℤ) - 1) :=
      Equiv.sum_comp Fin.revPerm fun t => mode (W.Y (D.Jhat t t)) (-(j : ℤ) - 1)
    rw [h1, ← mode_finset_sum, ← map_sum, D.sum_Jhat_diag hF.trace, map_zero, mode_zero]
  induction P using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P p hP =>
    obtain ⟨j, a⟩ := p
    rw [map_mul, map_mul, map_mul, hP, retractN_X, map_sub, map_smul, map_sum]
    simp only [diagOp_X]
    rw [h0, smul_zero, sub_zero]

theorem bpoly_theta_rev (j : ℕ) (a : Fin N) :
    bpoly (theta (Fin.rev a)) j = retractN N (X (j, a)) := by
  rw [retractN_X, bpoly, Finset.smul_sum]
  simp only [theta, Fin.rev_rev, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Miura image of a vector `P(Ĵ)v`. -/
theorem miura_diagOp (hF : D.Free) (P : FockN N) {v : M} (hv : v ∈ D.hatSpan) :
    D.miura hF (D.diagOp P v) = retractN N P * D.miura hF v := by
  have h := diagOp_induction (D := D) (z := v)
    (C := fun P x => x ∈ D.hatSpan ∧ D.miura hF x = retractN N P * D.miura hF v)
    (fun c => ⟨Submodule.smul_mem _ c hv, by
      rw [map_smul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]⟩)
    (fun P Q x y hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, by
      rw [map_add, map_add, hx.2, hy.2, add_mul]⟩)
    (fun p P x hx => ⟨diagCre_mem_hatSpan hF p hx.1, by
      rw [diagCre, D.miura_Jhat_diag hF _ _ hx.1, oscθ_creation, hx.2, map_mul, mul_assoc,
        bpoly_theta_rev]⟩) P
  exact h.2

/-- The operator `Λ` on a vector `P(Ĵ)v`. -/
theorem lam_diagOp (hF : D.Free) {i i' : Fin N} (hi : i'.val = i.val + 1) (P : FockN N) {v : M}
    (hv : v ∈ D.hatSpan) :
    D.lam hF i i' (D.diagOp P v) = retractN N P * D.lam hF i i' v := by
  have h := diagOp_induction (D := D) (z := v)
    (C := fun P x => x ∈ D.hatSpan ∧ D.lam hF i i' x = retractN N P * D.lam hF i i' v)
    (fun c => ⟨Submodule.smul_mem _ c hv, by
      rw [map_smul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]⟩)
    (fun P Q x y hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, by
      rw [map_add, map_add, hx.2, hy.2, add_mul]⟩)
    (fun p P x hx => ⟨diagCre_mem_hatSpan hF p hx.1, by
      rw [diagCre, D.lam_Jhat_diag hF hi _ _ hx.1, hx.2, map_mul, mul_assoc, bpoly_theta_rev]⟩) P
  exact h.2

/-! ## §4  Exact vectors of ghost number one -/

variable (D) in
/-- The vectors of the span of the hatted monomials of ghost number one and depth `d` that are
closed for the zero character. -/
def oneClosed (d : ℕ) : Submodule ℂ M where
  carrier := {v | v ∈ D.hatSpan ∧ D.Gh v = v ∧ D.Dρ v = (d : ℂ) • v ∧ D.Q 0 v = 0}
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _, by rw [map_zero, smul_zero], map_zero _⟩
  add_mem' hu hv := ⟨Submodule.add_mem _ hu.1 hv.1, by rw [map_add, hu.2.1, hv.2.1],
    by rw [map_add, hu.2.2.1, hv.2.2.1, smul_add], by rw [map_add, hu.2.2.2, hv.2.2.2, add_zero]⟩
  smul_mem' c v hv := ⟨Submodule.smul_mem _ c hv.1, by rw [map_smul, hv.2.1],
    by rw [map_smul, hv.2.2.1, smul_comm], by rw [map_smul, hv.2.2.2, smul_zero]⟩

/-- These vectors are stable under the energy and the modes of the diagonal hatted currents, and
generated from energy zero. -/
theorem Stress.oneClosed_le (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) (d : ℕ) {R : Submodule ℂ M}
    (hRJ : ∀ (t : Fin N) (m : ℕ), ∀ r ∈ R, mode (W.Y (D.Jhat t t)) (-(m : ℤ) - 1) r ∈ R)
    (hRQ : ∀ y ∈ D.hatSpan, D.Q 0 y ∈ R)
    (h0 : ∀ a : Fin N → Fin N → ℂ, (∀ r s, s.val ≠ r.val + 1 → a r s = 0) →
      ∑ r, ∑ s, a r s • D.c r s ∈ D.oneClosed d → ∑ r, ∑ s, a r s • D.c r s ∈ R) :
    D.oneClosed d ≤ R := by
  refine hS.closed_le hF hκ hirr (fun z hz => hz.1) (fun z hz => hz.2.2.2) (fun z hz => ?_)
    (fun t m z hz => ?_) hRJ hRQ fun z hz hw => ?_
  · refine ⟨hS.om_mem_hatSpan hz.1, ?_, ?_, ?_⟩
    · have h := (D.shift_Gh hS.om_even (by rw [hS.Gh_om, zero_smul]) 1).apply_eigen
        (μ := 1) (δ := 0) (x := z) (by rw [hz.2.1, one_smul])
      rwa [add_zero, one_smul] at h
    · rw [hS.om_Dρ, hz.2.2.1, map_smul]
    · rw [hS.Q_om_mode, hz.2.2.2, map_zero]
  · refine ⟨D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hz.1 _, ?_, ?_, ?_⟩
    · have h := (D.shift_Gh_Jhat t t m).apply_eigen (μ := 1) (x := z) (by rw [hz.2.1, one_smul])
      rwa [add_zero, one_smul] at h
    · rw [Dρ_comm_diag, hz.2.2.1, map_smul]
    · rw [D.Q_zero_comm_diag, hz.2.2.2, map_zero]
  · obtain ⟨a, ha, rfl⟩ := hS.exists_sum_simple hF hz.1 hz.2.1 hw hz.2.2.2
    exact h0 a ha hz

/-- **In depth `d ≠ 1` the closed vectors of ghost number one are exact** for the zero character, at
an irrational level. -/
theorem Stress.exact_of_depth_ne (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) {d : ℕ} (hd : d ≠ 1) {v : M} (hv : v ∈ D.oneClosed d) :
    ∃ y ∈ D.hatSpan, D.Q 0 y = v := by
  refine hS.oneClosed_le hF hκ hirr d (R := D.hatSpan.map (D.Q 0)) (fun t m r hr => ?_)
    (fun y hy => ⟨y, hy, rfl⟩) (fun a ha hz => ?_) hv
  · obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨_, D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hy _, D.Q_zero_comm_diag _ _ _⟩
  · -- these vectors have depth one
    have h1 : D.Dρ (∑ r, ∑ s, a r s • D.c r s) = ∑ r, ∑ s, a r s • D.c r s := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : s.val = r.val + 1
      · rw [map_smul, D.Dρ_c, h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_smul]
      · rw [ha r s h, zero_smul, map_zero]
    have h2 := hz.2.2.1
    rw [h1] at h2
    have h3 : ((d : ℂ) - 1) • ∑ r, ∑ s, a r s • D.c r s = 0 := by
      rw [sub_smul, ← h2, one_smul, sub_self]
    rw [(smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hd))]
    exact Submodule.zero_mem _

variable (N) in
/-- The simple roots. -/
abbrev SimpleRoot : Type := {p : Fin N × Fin N // p.2.val = p.1.val + 1}

variable (D) in
/-- The combinations of the ghosts `c` of the simple roots, with coefficients in the polynomials in
the creation modes of the diagonal hatted currents. -/
def ghostSum : (SimpleRoot N → FockN N) →ₗ[ℂ] M where
  toFun P := ∑ p, D.diagOp (P p) (D.c p.1.1 p.1.2)
  map_add' P Q := by simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, RingHom.id_apply]

theorem ghostSum_apply (P : SimpleRoot N → FockN N) :
    D.ghostSum P = ∑ p, D.diagOp (P p) (D.c p.1.1 p.1.2) := rfl

/-- The operator `Λ` of a simple root reads the coefficient of its ghost. -/
theorem lam_ghostSum (hF : D.Free) (q : SimpleRoot N) (P : SimpleRoot N → FockN N) :
    D.lam hF q.1.1 q.1.2 (D.ghostSum P) = retractN N (P q) := by
  have h1 : ∀ p : SimpleRoot N, D.lam hF q.1.1 q.1.2 (D.c p.1.1 p.1.2) = if p = q then 1 else 0 :=
      fun p => by
    have h := D.lam_c_neg hF q.2 p.1.1 p.1.2 0 D.vacuum_mem_hatSpan
    rw [show -((0 : ℕ) : ℤ) - 1 = -1 by norm_num, (W.creation _).1, D.miura_vacuum hF, vop_one,
      show -(-1 : ℤ) - 1 = 0 by norm_num, gamZ_zero] at h
    rw [h]
    refine ite_congr (propext ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), ?_⟩) (fun _ => rfl)
      fun _ => rfl
    rintro rfl
    exact ⟨rfl, rfl⟩
  rw [ghostSum_apply, map_sum, Finset.sum_eq_single q]
  · rw [lam_diagOp hF q.2 _ (D.c_mem_hatSpan hF _ _), h1, ite_eq_left rfl, mul_one]
  · intro p _ hp
    rw [lam_diagOp hF q.2 _ (D.c_mem_hatSpan hF _ _), h1, ite_eq_right hp, mul_zero]
  · exact fun h => absurd (Finset.mem_univ q) h

/-- **In depth one the vectors of ghost number one that all the operators `Λ` kill are exact** for
the zero character, at an irrational level. -/
theorem Stress.exact_of_lam (hS : D.Stress S) (hF : D.Free) (hκ : ℓ + N ≠ 0)
    (hirr : ∀ q : ℚ, ℓ ≠ q) {v : M} (hv : v ∈ D.oneClosed 1)
    (hlam : ∀ i i' : Fin N, i'.val = i.val + 1 → D.lam hF i i' v = 0) :
    ∃ y ∈ D.hatSpan, D.Q 0 y = v := by
  have h1 : v ∈ D.hatSpan.map (D.Q 0) ⊔ LinearMap.range D.ghostSum := by
    refine hS.oneClosed_le hF hκ hirr 1 (fun t m r hr => ?_)
      (fun y hy => Submodule.mem_sup_left (Submodule.mem_map_of_mem hy)) (fun a ha hz => ?_) hv
    · obtain ⟨x, ⟨y, hy, rfl⟩, z, ⟨P, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hr
      have h2 : mode (W.Y (D.Jhat t t)) (-(m : ℤ) - 1) (D.Q 0 y) ∈ D.hatSpan.map (D.Q 0) :=
        ⟨_, D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hy _, D.Q_zero_comm_diag _ _ _⟩
      rw [map_add]
      refine Submodule.add_mem _ (Submodule.mem_sup_left h2)
        (Submodule.mem_sup_right ⟨fun p => X (m, Fin.rev t) * P p, ?_⟩)
      rw [ghostSum_apply, ghostSum_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [diagOp_X_mul, diagCre, Fin.rev_rev]
    · refine Submodule.mem_sup_right ⟨fun p => MvPolynomial.C (a p.1.1 p.1.2), ?_⟩
      rw [ghostSum_apply, ← Fintype.sum_prod_type' fun r s => a r s • D.c r s]
      simp only [diagOp_C, LinearMap.smul_apply, Module.End.one_apply]
      have h2 := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (fun p : Fin N × Fin N => a p.1 p.2 • D.c p.1 p.2) (p := fun p => p.2.val = p.1.val + 1)
      rw [Finset.subtype_univ] at h2
      rw [h2]
      exact Finset.sum_filter_of_ne fun p _ hp => by
        by_contra h
        exact hp (by rw [ha _ _ h, zero_smul])
  obtain ⟨x, ⟨y, hy, rfl⟩, z, ⟨P, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h1
  have h2 : ∀ q : SimpleRoot N, retractN N (P q) = 0 := fun q => by
    have h := hlam q.1.1 q.1.2 q.2
    rwa [map_add, D.lam_Q_zero hF q.2 hκ hy, zero_add, lam_ghostSum] at h
  refine ⟨y, hy, ?_⟩
  rw [ghostSum_apply, Finset.sum_eq_zero fun q _ => by
    rw [← diagOp_retractN hF, h2 q, map_zero, LinearMap.zero_apply], add_zero]

end Data

end

end VOA.DSSln
