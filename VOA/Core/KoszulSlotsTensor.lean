/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Core.KoszulSlots
import VOA.Core.TriangularBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Koszul pairs in a tensor product

Let a space `M₁` have a basis of vectors `∏_λ u_λ^{k_λ} b_λ^{ε_λ} · s_j`, products over ordered
slots as in `Core.KoszulSlots`, and let `M₂` be a second space with operators `B_λ`.  On
`M₁ ⊗ M₂` consider the operators

  `u'_λ = u_λ ⊗ 1 + 1 ⊗ B_λ`,   `b'_λ = b_λ ⊗ 1`.

Then the vectors `∏_λ u'_λ^{k_λ} b'_λ^{ε_λ} · (s_j ⊗ y)`, for `y` in a basis of `M₂`, are a
basis of `M₁ ⊗ M₂` (`ten_linearIndependent`, `ten_span_eq_top`): each differs from
`(∏_λ u_λ^{k_λ} b_λ^{ε_λ} · s_j) ⊗ y` by a combination of vectors of the same kind with fewer
letters `u` (`sprod_ten_sub_mem`), because `u_λ ⊗ 1` and `1 ⊗ B_μ` commute.

This is the form in which the first elimination of a Drinfeld–Sokolov complex passes to the
complex of a tensor product with a second factor, where the image of a ghost `b` under the
differential acquires the current of the second factor.

## Main declarations

* `KoszulSlots.uTen`, `bTen` — the operators.
* `KoszulSlots.deg`, `lowSpan`, `sprod_ten_sub_mem` — the triangularity.
* `KoszulSlots.ten_linearIndependent`, `ten_span_eq_top` — **the basis of the tensor product.**
-/

namespace VOA.KoszulSlots

open Module (End)
open scoped TensorProduct

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
variable {Λ : Type*} [LinearOrder Λ]

/-- The operator `u_λ ⊗ 1 + 1 ⊗ B_λ`. -/
def uTen (u : Λ → End ℂ M₁) (B : Λ → End ℂ M₂) (l : Λ) : End ℂ (M₁ ⊗[ℂ] M₂) :=
  (u l).rTensor M₂ + (B l).lTensor M₁

/-- The operator `b_λ ⊗ 1`. -/
def bTen (M₂ : Type*) [AddCommGroup M₂] [Module ℂ M₂] (b : Λ → End ℂ M₁) (l : Λ) :
    End ℂ (M₁ ⊗[ℂ] M₂) :=
  (b l).rTensor M₂

variable (u b : Λ → End ℂ M₁) (B : Λ → End ℂ M₂)

omit [LinearOrder Λ] in
theorem uTen_tmul (l : Λ) (w : M₁) (z : M₂) :
    uTen u B l (w ⊗ₜ[ℂ] z) = u l w ⊗ₜ[ℂ] z + w ⊗ₜ[ℂ] B l z := by
  rw [uTen, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

omit [LinearOrder Λ] in
theorem bTen_pow_tmul (l : Λ) (e : ℕ) (w : M₁) (z : M₂) :
    (bTen M₂ b l ^ e) (w ⊗ₜ[ℂ] z) = (b l ^ e) w ⊗ₜ[ℂ] z := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, Module.End.mul_apply, bTen, LinearMap.rTensor_tmul, ← bTen, ih, pow_succ,
      Module.End.mul_apply]

/-! ## §1  One slot -/

omit [LinearOrder Λ] in
/-- The powers of `u ⊗ 1 + 1 ⊗ B` on a pure tensor, up to lower powers of `u`. -/
theorem uTen_pow_sub_mem (l : Λ) (k : ℕ) (w : M₁) (z : M₂) :
    (uTen u B l ^ k) (w ⊗ₜ[ℂ] z) - (u l ^ k) w ⊗ₜ[ℂ] z ∈
      Submodule.span ℂ {v : M₁ ⊗[ℂ] M₂ | ∃ i < k, ∃ z', v = (u l ^ i) w ⊗ₜ[ℂ] z'} := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hmap : ∀ r ∈ Submodule.span ℂ
          {v : M₁ ⊗[ℂ] M₂ | ∃ i < k, ∃ z', v = (u l ^ i) w ⊗ₜ[ℂ] z'},
        uTen u B l r ∈ Submodule.span ℂ
          {v : M₁ ⊗[ℂ] M₂ | ∃ i < k + 1, ∃ z', v = (u l ^ i) w ⊗ₜ[ℂ] z'} := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, hi, z', rfl⟩ := hv
        rw [uTen_tmul]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨i + 1, by omega, z', ?_⟩)
          (Submodule.subset_span ⟨i, by omega, B l z', rfl⟩)
        rw [pow_succ', Module.End.mul_apply]
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add p q _ _ hp hq =>
        rw [map_add]
        exact Submodule.add_mem _ hp hq
      | smul c p _ hp =>
        rw [map_smul]
        exact Submodule.smul_mem _ _ hp
    have e : (uTen u B l ^ (k + 1)) (w ⊗ₜ[ℂ] z) - (u l ^ (k + 1)) w ⊗ₜ[ℂ] z =
        uTen u B l ((uTen u B l ^ k) (w ⊗ₜ[ℂ] z) - (u l ^ k) w ⊗ₜ[ℂ] z) +
          (u l ^ k) w ⊗ₜ[ℂ] B l z := by
      rw [pow_succ', Module.End.mul_apply, map_sub, uTen_tmul, pow_succ' (u l),
        Module.End.mul_apply]
      abel
    rw [e]
    exact Submodule.add_mem _ (hmap _ (ih z)) (Submodule.subset_span ⟨k, by omega, B l z, rfl⟩)

omit [LinearOrder Λ] in
/-- The operator of one slot on a pure tensor, up to fewer letters `u`. -/
theorem pairOp_ten_sub_mem (l : Λ) (t : ℕ × Fin 2) (w : M₁) (z : M₂) :
    pairOp (uTen u B) (bTen M₂ b) l t (w ⊗ₜ[ℂ] z) - pairOp u b l t w ⊗ₜ[ℂ] z ∈
      Submodule.span ℂ {v : M₁ ⊗[ℂ] M₂ |
        ∃ i < t.1, ∃ z', v = pairOp u b l (i, t.2) w ⊗ₜ[ℂ] z'} := by
  have h := uTen_pow_sub_mem u B l t.1 ((b l ^ t.2.val) w) z
  rw [pairOp, Module.End.mul_apply, bTen_pow_tmul, pairOp, Module.End.mul_apply]
  exact h

/-! ## §2  The products over the slots -/

/-- The number of letters `u`. -/
def deg (κ : Λ →₀ ℕ × Fin 2) : ℕ := κ.sum fun _ t => t.1

omit [LinearOrder Λ] in
theorem deg_single_add (a : Λ) (t : ℕ × Fin 2) (f : Λ →₀ ℕ × Fin 2) :
    deg (Finsupp.single a t + f) = t.1 + deg f := by
  have h : (Finsupp.single a t + f).sum (fun _ t => t.1) =
      (Finsupp.single a t).sum (fun _ t => t.1) + f.sum (fun _ t => t.1) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  rw [deg, h, Finsupp.sum_single_index rfl]
  rfl

/-- The span of the vectors `(∏ u^k b^ε · x) ⊗ z` with fewer letters `u`, in the same slots. -/
def lowSpan (M₂ : Type*) [AddCommGroup M₂] [Module ℂ M₂] (κ : Λ →₀ ℕ × Fin 2) (x : M₁) :
    Submodule ℂ (M₁ ⊗[ℂ] M₂) :=
  Submodule.span ℂ {v | ∃ κ' : Λ →₀ ℕ × Fin 2, deg κ' < deg κ ∧ κ'.support ⊆ κ.support ∧
    ∃ z : M₂, v = sprod (pairOp u b) κ' x ⊗ₜ[ℂ] z}

theorem tmul_mem_lowSpan_single_add {a : Λ} {t t' : ℕ × Fin 2} {f g : Λ →₀ ℕ × Fin 2}
    (hf : ∀ c ∈ f.support, a < c) (ht : t ≠ 0) (hg : g.support ⊆ f.support)
    (hlt : t'.1 + deg g < t.1 + deg f) (x : M₁) (z : M₂) :
    pairOp u b a t' (sprod (pairOp u b) g x) ⊗ₜ[ℂ] z ∈
      lowSpan u b M₂ (Finsupp.single a t + f) x := by
  classical
  have hg' : ∀ c ∈ g.support, a < c := fun c hc => hf c (hg hc)
  have e : pairOp u b a t' (sprod (pairOp u b) g x) =
      sprod (pairOp u b) (Finsupp.single a t' + g) x := by
    rw [sprod_single_add' (pairOp_zero u b) t' hg', Module.End.mul_apply]
  rw [e]
  refine Submodule.subset_span ⟨Finsupp.single a t' + g, ?_, ?_, z, rfl⟩
  · rw [deg_single_add, deg_single_add]
    exact hlt
  · have ha : a ∉ f.support := fun h => lt_irrefl a (hf a h)
    rw [Finsupp.support_single_add ha ht]
    intro c hc
    rw [Finset.mem_cons]
    rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
    · exact Or.inr (hg h)

/-- **Triangularity**: the product of the twisted operators on a pure tensor is the product of
the original operators on the first factor, up to vectors with fewer letters `u`. -/
theorem sprod_ten_sub_mem (κ : Λ →₀ ℕ × Fin 2) (x : M₁) (y : M₂) :
    sprod (pairOp (uTen u B) (bTen M₂ b)) κ (x ⊗ₜ[ℂ] y) - sprod (pairOp u b) κ x ⊗ₜ[ℂ] y ∈
      lowSpan u b M₂ κ x := by
  induction κ using Finsupp.induction_on_min generalizing y with
  | zero =>
    rw [sprod_zero, sprod_zero, Module.End.one_apply, Module.End.one_apply, sub_self]
    exact Submodule.zero_mem _
  | single_add a t f hf ht ih =>
    rw [sprod_single_add _ hf ht, sprod_single_add _ hf ht, Module.End.mul_apply,
      Module.End.mul_apply]
    have hone : ∀ (g : Λ →₀ ℕ × Fin 2), g.support ⊆ f.support → deg g ≤ deg f → ∀ z : M₂,
        pairOp (uTen u B) (bTen M₂ b) a t (sprod (pairOp u b) g x ⊗ₜ[ℂ] z) -
          pairOp u b a t (sprod (pairOp u b) g x) ⊗ₜ[ℂ] z ∈
            lowSpan u b M₂ (Finsupp.single a t + f) x := by
      intro g hsupp hdeg z
      refine Submodule.span_le.mpr ?_ (pairOp_ten_sub_mem u b B a t (sprod (pairOp u b) g x) z)
      rintro _ ⟨i, hi, z', rfl⟩
      exact tmul_mem_lowSpan_single_add u b hf ht hsupp (by simp only; omega) x z'
    have hmap : ∀ r ∈ lowSpan u b M₂ f x,
        pairOp (uTen u B) (bTen M₂ b) a t r ∈ lowSpan u b M₂ (Finsupp.single a t + f) x := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨g, hdeg, hsupp, z, rfl⟩ := hv
        have h2 : pairOp u b a t (sprod (pairOp u b) g x) ⊗ₜ[ℂ] z ∈
            lowSpan u b M₂ (Finsupp.single a t + f) x :=
          tmul_mem_lowSpan_single_add u b hf ht hsupp (by omega) x z
        have h3 := Submodule.add_mem _ (hone g hsupp hdeg.le z) h2
        rwa [sub_add_cancel] at h3
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add p q _ _ hp hq =>
        rw [map_add]
        exact Submodule.add_mem _ hp hq
      | smul c p _ hp =>
        rw [map_smul]
        exact Submodule.smul_mem _ _ hp
    have e : pairOp (uTen u B) (bTen M₂ b) a t
          (sprod (pairOp (uTen u B) (bTen M₂ b)) f (x ⊗ₜ[ℂ] y)) -
          pairOp u b a t (sprod (pairOp u b) f x) ⊗ₜ[ℂ] y =
        pairOp (uTen u B) (bTen M₂ b) a t
          (sprod (pairOp (uTen u B) (bTen M₂ b)) f (x ⊗ₜ[ℂ] y) -
            sprod (pairOp u b) f x ⊗ₜ[ℂ] y) +
        (pairOp (uTen u B) (bTen M₂ b) a t (sprod (pairOp u b) f x ⊗ₜ[ℂ] y) -
          pairOp u b a t (sprod (pairOp u b) f x) ⊗ₜ[ℂ] y) := by
      rw [map_sub]
      abel
    rw [e]
    exact Submodule.add_mem _ (hmap _ (ih y)) (hone f subset_rfl le_rfl y)

/-! ## §3  The basis of the tensor product -/

variable {J β : Type*}

/-- The family of the tensor product differs from the tensor product of the families by terms
with fewer letters `u`. -/
theorem vec_ten_sub_mem (s : J → M₁) (y : β → M₂)
    (hy : Submodule.span ℂ (Set.range y) = ⊤) (p : ((Λ →₀ ℕ × Fin 2) × J) × β) :
    vec (pairOp (uTen u B) (bTen M₂ b)) (fun q : J × β => s q.1 ⊗ₜ[ℂ] y q.2)
        (p.1.1, (p.1.2, p.2)) - vec (pairOp u b) s p.1 ⊗ₜ[ℂ] y p.2 ∈
      Submodule.span ℂ ((fun q : ((Λ →₀ ℕ × Fin 2) × J) × β =>
        vec (pairOp u b) s q.1 ⊗ₜ[ℂ] y q.2) '' {q | deg q.1.1 < deg p.1.1}) := by
  obtain ⟨⟨κ, j⟩, i⟩ := p
  refine Submodule.span_le.mpr ?_ (sprod_ten_sub_mem u b B κ (s j) (y i))
  rintro _ ⟨κ', hdeg, -, z, rfl⟩
  have hz : z ∈ Submodule.span ℂ (Set.range y) := by
    rw [hy]
    exact Submodule.mem_top
  have key : ∀ z ∈ Submodule.span ℂ (Set.range y), sprod (pairOp u b) κ' (s j) ⊗ₜ[ℂ] z ∈
      Submodule.span ℂ ((fun q : ((Λ →₀ ℕ × Fin 2) × J) × β =>
        vec (pairOp u b) s q.1 ⊗ₜ[ℂ] y q.2) '' {q | deg q.1.1 < deg κ}) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i', rfl⟩ := hw
      exact Submodule.subset_span ⟨((κ', j), i'), hdeg, rfl⟩
    | zero =>
      rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    | add p q _ _ hp hq =>
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hp hq
    | smul c p _ hp =>
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ hp
  exact key z hz

/-- **The twisted monomials on the tensor products of the vectors without slots with a basis of
the second factor are linearly independent**, when the monomials are a basis of the first
factor. -/
theorem ten_linearIndependent (s : J → M₁)
    (bA : Module.Basis ((Λ →₀ ℕ × Fin 2) × J) ℂ M₁) (hbA : ∀ p, bA p = vec (pairOp u b) s p)
    (bL : Module.Basis β ℂ M₂) :
    LinearIndependent ℂ
      (vec (pairOp (uTen u B) (bTen M₂ b)) (fun q : J × β => s q.1 ⊗ₜ[ℂ] bL q.2)) := by
  have he : ∀ q : ((Λ →₀ ℕ × Fin 2) × J) × β,
      (bA.tensorProduct bL) q = vec (pairOp u b) s q.1 ⊗ₜ[ℂ] bL q.2 := fun q => by
    rw [Module.Basis.tensorProduct_apply, hbA]
  have hli := TriangularBasis.linearIndependent (bA.tensorProduct bL).linearIndependent
    (v := fun q : ((Λ →₀ ℕ × Fin 2) × J) × β =>
      vec (pairOp (uTen u B) (bTen M₂ b)) (fun q : J × β => s q.1 ⊗ₜ[ℂ] bL q.2)
        (q.1.1, (q.1.2, q.2)))
    (ρ := fun q => deg q.1.1) (fun q => by
      have h := vec_ten_sub_mem u b B s bL bL.span_eq q
      simp only [← he] at h
      exact h)
  exact hli.comp (fun q : (Λ →₀ ℕ × Fin 2) × (J × β) => ((q.1, q.2.1), q.2.2))
    (fun q q' h => by
      obtain ⟨κ, j, i⟩ := q
      obtain ⟨κ', j', i'⟩ := q'
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl)

/-- **The twisted monomials span the tensor product.** -/
theorem ten_span_eq_top (s : J → M₁)
    (bA : Module.Basis ((Λ →₀ ℕ × Fin 2) × J) ℂ M₁) (hbA : ∀ p, bA p = vec (pairOp u b) s p)
    (bL : Module.Basis β ℂ M₂) :
    Submodule.span ℂ (Set.range
      (vec (pairOp (uTen u B) (bTen M₂ b)) (fun q : J × β => s q.1 ⊗ₜ[ℂ] bL q.2))) = ⊤ := by
  have he : ∀ q : ((Λ →₀ ℕ × Fin 2) × J) × β,
      (bA.tensorProduct bL) q = vec (pairOp u b) s q.1 ⊗ₜ[ℂ] bL q.2 := fun q => by
    rw [Module.Basis.tensorProduct_apply, hbA]
  have hsp := TriangularBasis.span_range_eq
    (e := bA.tensorProduct bL)
    (v := fun q : ((Λ →₀ ℕ × Fin 2) × J) × β =>
      vec (pairOp (uTen u B) (bTen M₂ b)) (fun q : J × β => s q.1 ⊗ₜ[ℂ] bL q.2)
        (q.1.1, (q.1.2, q.2)))
    (ρ := fun q => deg q.1.1) (fun q => by
      have h := vec_ten_sub_mem u b B s bL bL.span_eq q
      simp only [← he] at h
      exact h)
  rw [(bA.tensorProduct bL).span_eq] at hsp
  rw [eq_top_iff, ← hsp]
  refine Submodule.span_mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨(q.1.1, (q.1.2, q.2)), rfl⟩

end VOA.KoszulSlots
