/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.KoszulSlots
import VOA.Core.TriangularBasis

/-!
# Koszul pairs in ordered slots, up to terms of lower rank

`Core.KoszulSlots` treats an operator `Q` of square zero and a family of vectors

  `G_{λ₁}(t₁) G_{λ₂}(t₂) ⋯ G_{λₘ}(tₘ) s_j`,   `λ₁ < λ₂ < ⋯ < λₘ`,

where `Q` pairs the states `t` of the slots exactly, and preserves the span of the `s_j`.  Here the
last assumption is weakened: the family has ranks, natural numbers, the vectors of rank less than
`r` span a subspace `V_r`, and `Q s_j` is only of lower rank than `s_j`,

  `G_{λ₁}(t₁) ⋯ G_{λₘ}(tₘ) (Q s_j) ∈ V_r`,  `r` the rank of `G_{λ₁}(t₁) ⋯ G_{λₘ}(tₘ) s_j`

(`KoszulSlots.FilteredHyp`).  Let `A` be an operator that is diagonal in the family, where the
eigenvalue of a vector is the number of its targets, and that `Q` raises by one.  Then

* a closed vector of an eigenvalue `g ≠ 0` of `A` is exact (`exact_of_ne_zero`);
* for every `j` there is a closed vector `s_j − y_j` with `y_j` of lower rank (`exists_closed`);
* the closed vectors with the eigenvalue `0` have the basis `s_j − y_j` (`mem_span_closed`,
  `closed_li`).

## The proof

The homotopy `K` of `Core.KoszulSlots` is still defined, since it uses only the family.  It does not
raise the rank, and `QK + KQ` is the identity on the vectors with at least one slot and zero on the
`s_j`, up to vectors of lower rank (`exists_filtered_homotopy`).  The statements follow by induction
on the rank.

## Main declarations

* `KoszulSlots.FilteredHyp`, `FilteredHyp.exists_filtered_homotopy`, `FilteredHyp.Gradings`.
* **`KoszulSlots.FilteredHyp.exact_of_ne_zero`**, `FilteredHyp.exists_closed`,
  `FilteredHyp.mem_span_closed`, `FilteredHyp.closed_li`.
-/

namespace VOA.KoszulSlots

open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
variable {Λ : Type*} [LinearOrder Λ] {T : Type*} [AddZeroClass T]
variable (R : Rule T) (Q : End ℂ M) (G : Λ → T → End ℂ M) {J : Type*} (s : J → M)

/-! ## §1  The hypotheses and the homotopy -/

/-- **Koszul pairs up to terms of lower rank.**  The vectors of the family of rank less than `r`
span `V r`; the differential pairs the states of the slots exactly, and its values on the vectors
without slots have lower rank. -/
structure FilteredHyp (ρ : (Λ →₀ T) × J → ℕ) (V : ℕ → Submodule ℂ M) : Prop where
  QQ : Q * Q = 0
  G0 : ∀ l, G l 0 = 1
  QG : ∀ l t y, t ≠ 0 → Q (G l t y) =
    (if R.isSrc t then R.c t • G l (R.q t) y else 0) + R.par t • G l t (Q y)
  li : LinearIndependent ℂ (vec G s)
  V_eq : ∀ r, V r = Submodule.span ℂ (vec G s '' {p | ρ p < r})
  ρ_q : ∀ (a : Λ) (t : T) (f : Λ →₀ T) (j : J), (∀ c ∈ f.support, a < c) → R.isSrc t →
    ρ (Finsupp.single a (R.q t) + f, j) = ρ (Finsupp.single a t + f, j)
  QS : ∀ f j, sprod G f (Q (s j)) ∈ V (ρ (f, j))

variable {R Q G s} {ρ : (Λ →₀ T) × J → ℕ} {V : ℕ → Submodule ℂ M}

namespace FilteredHyp

variable (H : FilteredHyp R Q G s ρ V)

include H

theorem vec_mem {p : (Λ →₀ T) × J} {r : ℕ} (h : ρ p < r) : vec G s p ∈ V r := by
  rw [H.V_eq]
  exact Submodule.subset_span ⟨p, h, rfl⟩

theorem mono {r r' : ℕ} (h : r ≤ r') : V r ≤ V r' := by
  rw [H.V_eq, H.V_eq]
  exact Submodule.span_mono (Set.image_mono fun p hp => lt_of_lt_of_le hp h)

theorem V_zero : V 0 = ⊥ := by
  rw [H.V_eq]
  simp

/-- Induction on the vectors of rank less than `r`. -/
theorem induction {r : ℕ} {C : M → Prop} (hv : ∀ p, ρ p < r → C (vec G s p)) (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y)) (hsmul : ∀ (c : ℂ) x, C x → C (c • x)) {z : M}
    (hz : z ∈ V r) : C z := by
  rw [H.V_eq] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, hp, rfl⟩ := hz
    exact hv p hp
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

/-- The homotopy on a vector whose first slot is given. -/
theorem K_G {K : End ℂ M} (hK : ∀ p, K (vec G s p) = Kvec R G s p) {a : Λ} {t : T}
    (ht : t ≠ 0) {y : M} (hy : y ∈ above G s a) :
    K (G a t y) = if R.isSrc t then 0 else (R.c (R.h t))⁻¹ • G a (R.h t) y := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, j, hf, rfl⟩ := hz
    have h := hK (Finsupp.single a t + f, j)
    rwa [vec, sprod_single_add G hf ht, Module.End.mul_apply, Kvec_single_add H.G0 hf ht] at h
  | zero =>
    simp only [map_zero, smul_zero, ite_self]
  | add y z _ _ hy hz =>
    rw [map_add, map_add, hy, hz]
    split_ifs
    · rw [add_zero]
    · rw [map_add, smul_add]
  | smul c y _ hy =>
    rw [map_smul, map_smul, hy]
    split_ifs
    · rw [smul_zero]
    · rw [map_smul, smul_comm]

/-- The image under the homotopy of a vector of the family has at most its rank. -/
theorem Kvec_mem {p : (Λ →₀ T) × J} {r : ℕ} (h : ρ p < r) : Kvec R G s p ∈ V r := by
  obtain ⟨f, j⟩ := p
  induction f using Finsupp.induction_on_min with
  | zero =>
    rw [Kvec_zero]
    exact Submodule.zero_mem _
  | single_add a t f hf ht _ =>
    rw [Kvec_single_add H.G0 hf ht]
    split_ifs with hs
    · exact Submodule.zero_mem _
    · have hsrc : R.isSrc (R.h t) := R.h_src t ht hs
      refine Submodule.smul_mem _ _ ?_
      rw [← Module.End.mul_apply, ← sprod_single_add' H.G0 (R.h t) hf]
      refine H.vec_mem (p := (Finsupp.single a (R.h t) + f, j)) ?_
      rw [← H.ρ_q a (R.h t) f j hf hsrc, R.q_h t ht hs]
      exact h

theorem K_mem {K : End ℂ M} (hK : ∀ p, K (vec G s p) = Kvec R G s p) {r : ℕ} {z : M}
    (hz : z ∈ V r) : K z ∈ V r := by
  refine H.induction (C := fun z => K z ∈ V r) (fun p hp => ?_) ?_ ?_ ?_ hz
  · rw [hK]
    exact H.Kvec_mem hp
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- The differential of a vector with slots above `a` is a vector with slots above `a`, up to a
multiple of the product of the slots on the image of the vector without slots. -/
theorem Q_sprod (j : J) (f : Λ →₀ T) : ∀ a : Λ, (∀ c ∈ f.support, a < c) →
    ∃ ε : ℂ, Q (sprod G f (s j)) - ε • sprod G f (Q (s j)) ∈ above G s a := by
  induction f using Finsupp.induction_on_min with
  | zero =>
    intro a _
    refine ⟨1, ?_⟩
    rw [sprod_zero, Module.End.one_apply, Module.End.one_apply, one_smul, sub_self]
    exact Submodule.zero_mem _
  | single_add b t f hf ht ih =>
    intro a ha
    have hb : b ∈ (Finsupp.single b t + f).support := by
      rw [Finsupp.mem_support_iff, single_add_apply_self hf]
      exact ht
    have hab : a < b := ha b hb
    have hy : sprod G f (s j) ∈ above G s b := Submodule.subset_span ⟨f, j, hf, rfl⟩
    obtain ⟨ε, hε⟩ := ih b hf
    refine ⟨R.par t * ε, ?_⟩
    rw [sprod_single_add G hf ht, Module.End.mul_apply, Module.End.mul_apply, H.QG b t _ ht,
      add_sub_assoc, mul_smul, ← smul_sub, ← map_smul (G b t), ← map_sub]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (G_mem_above H.G0 hab t hε))
    split_ifs
    · exact Submodule.smul_mem _ _ (G_mem_above H.G0 hab _ hy)
    · exact Submodule.zero_mem _

/-- **The anticommutator of the differential and the homotopy is the identity on the vectors with
at least one slot, and zero on those without slots, up to vectors of lower rank.** -/
theorem QK_add_KQ_vec {K : End ℂ M} (hK : ∀ p, K (vec G s p) = Kvec R G s p) (f : Λ →₀ T) (j : J)
    (hf0 : f ≠ 0) :
    Q (K (vec G s (f, j))) + K (Q (vec G s (f, j))) - vec G s (f, j) ∈ V (ρ (f, j)) := by
  induction f using Finsupp.induction_on_min with
  | zero => exact absurd rfl hf0
  | single_add a t f hf ht _ =>
    have hy : sprod G f (s j) ∈ above G s a := Submodule.subset_span ⟨f, j, hf, rfl⟩
    obtain ⟨ε, hu⟩ := H.Q_sprod j f a hf
    have hlow : ∀ t', ρ (Finsupp.single a t' + f, j) = ρ (Finsupp.single a t + f, j) →
        G a t' (sprod G f (Q (s j))) ∈ V (ρ (Finsupp.single a t + f, j)) := fun t' h => by
      rw [← h, ← Module.End.mul_apply, ← sprod_single_add' H.G0 t' hf]
      exact H.QS _ j
    rw [vec, sprod_single_add G hf ht, Module.End.mul_apply]
    set y := sprod G f (s j) with hydef
    set e := sprod G f (Q (s j)) with hedef
    obtain ⟨u, hu', hQy⟩ : ∃ u ∈ above G s a, Q y = u + ε • e := ⟨_, hu, by abel⟩
    rw [H.QG a t y ht, H.K_G hK ht hy, hQy]
    by_cases hs : R.isSrc t
    · have hq : ¬ R.isSrc (R.q t) := R.q_not_src t hs
      rw [ite_eq_left hs, ite_eq_left hs, map_zero, zero_add, map_add, map_smul, map_smul,
        H.K_G hK (R.q_ne t hs) hy, ite_eq_right hq, map_add, map_add, H.K_G hK ht hu',
        ite_eq_left hs, R.h_q t hs, smul_smul, mul_inv_cancel₀ (R.c_ne t hs), one_smul, zero_add,
        add_sub_cancel_left, map_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (H.K_mem hK (hlow t rfl)))
    · have hsrc : R.isSrc (R.h t) := R.h_src t ht hs
      have hne : R.h t ≠ 0 := R.src_ne _ hsrc
      have hρ : ρ (Finsupp.single a (R.h t) + f, j) = ρ (Finsupp.single a t + f, j) := by
        rw [← H.ρ_q a (R.h t) f j hf hsrc, R.q_h t ht hs]
      have e1 := H.K_mem hK (hlow t rfl)
      have e2 := hlow (R.h t) hρ
      rw [ite_eq_right hs, ite_eq_right hs, zero_add, map_smul, map_smul, H.QG a _ y hne, hQy,
        map_add, map_add, map_add, H.K_G hK ht hu', ite_eq_left hsrc, ite_eq_right hs,
        R.q_h t ht hs, R.par_h ht hs, map_smul, map_smul, map_smul]
      have key : (R.c (R.h t))⁻¹ • (R.c (R.h t) • (G a t) y +
            -R.par t • ((G a (R.h t)) u + ε • (G a (R.h t)) e)) +
          R.par t • ((R.c (R.h t))⁻¹ • (G a (R.h t)) u + ε • K ((G a t) e)) - (G a t) y =
          -((R.c (R.h t))⁻¹ * R.par t * ε) • (G a (R.h t)) e +
            (R.par t * ε) • K ((G a t) e) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ (R.c_ne _ hsrc), one_smul]
        module
      rw [key]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ e2) (Submodule.smul_mem _ _ e1)

/-- **The homotopy up to lower rank**: an operator `K` that does not raise the rank, vanishes on the
vectors without slots, and satisfies `QK + KQ = 1` on the vectors with at least one slot, up to
vectors of lower rank. -/
theorem exists_filtered_homotopy : ∃ K : End ℂ M, (∀ p, K (vec G s p) = Kvec R G s p) ∧
    (∀ r, ∀ z ∈ V r, K z ∈ V r) ∧ (∀ f j, f ≠ 0 →
      Q (K (vec G s (f, j))) + K (Q (vec G s (f, j))) - vec G s (f, j) ∈ V (ρ (f, j))) ∧
    ∀ j, Q (K (s j)) + K (Q (s j)) ∈ V (ρ (0, j)) := by
  obtain ⟨K, hK'⟩ := LinearMap.exists_extend
    ((Module.Basis.span H.li).constr ℂ fun p => Kvec R G s p)
  have hK : ∀ p, K (vec G s p) = Kvec R G s p := fun p => by
    have h1 := congrArg (fun F => F (Module.Basis.span H.li p)) hK'
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis] at h1
    rw [← h1, Module.Basis.span_apply]
    rfl
  refine ⟨K, hK, fun r z hz => H.K_mem hK hz, fun f j hf => H.QK_add_KQ_vec hK f j hf,
    fun j => ?_⟩
  have h1 := hK (0, j)
  rw [vec, sprod_zero, Module.End.one_apply, Kvec_zero] at h1
  have h2 := H.QS 0 j
  rw [sprod_zero, Module.End.one_apply] at h2
  rw [h1, map_zero, zero_add]
  exact H.K_mem hK h2

/-! ## §2  Gradings -/

/-- A vector of rank less than `r` that is an eigenvector of an operator that is diagonal in the
family vanishes, if its eigenvalue does not occur in the family. -/
theorem eq_zero_of_eigenvalue {B : End ℂ M} {β : (Λ →₀ T) × J → ℂ}
    (hB : ∀ p, B (vec G s p) = β p • vec G s p) {c : ℂ} (hc : ∀ p, β p ≠ c) {r : ℕ} {z : M}
    (hz : z ∈ V r) (h : B z = c • z) : z = 0 := by
  have hz' : z ∈ Submodule.span ℂ (Set.range (vec G s)) := by
    rw [H.V_eq] at hz
    exact Submodule.span_mono (Set.image_subset_range _ _) hz
  obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hz'
  have h1 : ∑ p ∈ a.support, (a p * (β p - c)) • vec G s p = 0 := by
    rw [Finsupp.sum, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, hB]
    module
  have h3 : a = 0 := Finsupp.ext fun p => by
    by_cases hp : p ∈ a.support
    · exact (mul_eq_zero.mp (linearIndependent_iff'.mp H.li a.support _ h1 p hp)).resolve_right
        (sub_ne_zero.mpr (hc p))
    · exact Finsupp.notMem_support_iff.mp hp
  rw [h3, Finsupp.sum_zero_index]

omit H in
variable (R Q G s) in
/-- **Gradings of the family**: operators `B i` that are diagonal in the family, that the
differential raises by the constant `σ i`, compatibly with the pairs of the states of the slots. -/
structure Gradings {ι : Type*} (B : ι → End ℂ M) (β : ι → (Λ →₀ T) × J → ℂ) (σ : ι → ℂ) :
    Prop where
  B_vec : ∀ i p, B i (vec G s p) = β i p • vec G s p
  B_Q : ∀ i x, B i (Q x) = Q (B i x) + σ i • Q x
  β_q : ∀ (i : ι) (a : Λ) (t : T) (f : Λ →₀ T) (j : J), (∀ c ∈ f.support, a < c) → R.isSrc t →
    β i (Finsupp.single a (R.q t) + f, j) = β i (Finsupp.single a t + f, j) + σ i

section Gradings

variable {ι : Type*} {B : ι → End ℂ M} {β : ι → (Λ →₀ T) × J → ℂ} {σ : ι → ℂ}
  (hB : Gradings R Q G s B β σ)

include hB

omit H in
/-- A subfamily of gradings. -/
theorem Gradings.comp {ι' : Type*} (e : ι' → ι) :
    Gradings R Q G s (fun i => B (e i)) (fun i => β (e i)) fun i => σ (e i) where
  B_vec i := hB.B_vec (e i)
  B_Q i := hB.B_Q (e i)
  β_q i := hB.β_q (e i)

omit H in
theorem B_s (i : ι) (j : J) : B i (s j) = β i (0, j) • s j := by
  have h := hB.B_vec i (0, j)
  rwa [vec, sprod_zero, Module.End.one_apply] at h

theorem B_mem (i : ι) {r : ℕ} {z : M} (hz : z ∈ V r) : B i z ∈ V r := by
  refine H.induction (C := fun z => B i z ∈ V r) (fun p hp => ?_) ?_ ?_ ?_ hz
  · rw [hB.B_vec]
    exact Submodule.smul_mem _ _ (H.vec_mem hp)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- The homotopy lowers the gradings by the constants by which the differential raises them. -/
theorem B_K {K : End ℂ M} (hK : ∀ p, K (vec G s p) = Kvec R G s p) (i : ι) {r : ℕ} {z : M}
    (hz : z ∈ V r) : B i (K z) = K (B i z) - σ i • K z := by
  refine H.induction (C := fun z => B i (K z) = K (B i z) - σ i • K z) (fun p _ => ?_) ?_ ?_ ?_ hz
  · obtain ⟨f, j⟩ := p
    rw [hB.B_vec, map_smul, hK, ← sub_smul]
    induction f using Finsupp.induction_on_min with
    | zero => rw [Kvec_zero, map_zero, smul_zero]
    | single_add a t f hf ht _ =>
      rw [Kvec_single_add H.G0 hf ht]
      split_ifs with hs
      · rw [map_zero, smul_zero]
      · have hsrc : R.isSrc (R.h t) := R.h_src t ht hs
        have h1 := hB.B_vec i (Finsupp.single a (R.h t) + f, j)
        have h2 := hB.β_q i a (R.h t) f j hf hsrc
        rw [R.q_h t ht hs] at h2
        rw [vec, sprod_single_add' H.G0 (R.h t) hf, Module.End.mul_apply] at h1
        rw [map_smul, h1, h2, add_sub_cancel_right, smul_comm]
  · simp only [map_zero, smul_zero, sub_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
    abel
  · intro c x hx
    rw [map_smul, map_smul, map_smul, map_smul, hx, smul_sub, smul_comm c]

/-- **Exactness**: a closed vector whose eigenvalue for one of the gradings is not zero is exact,
if this grading vanishes on the vectors without slots.  The preimage has at most the same rank, and
it is homogeneous. -/
theorem exact_of_ne_zero {i₀ : ι} (h0 : ∀ j, β i₀ (0, j) = 0) {c : ι → ℂ} (hc : c i₀ ≠ 0) :
    ∀ (r : ℕ) (z : M), z ∈ V r → (∀ i, B i z = c i • z) → Q z = 0 →
      ∃ y ∈ V r, Q y = z ∧ ∀ i, B i y = (c i - σ i) • y := by
  obtain ⟨K, hK, hKV, hΘ, hΘ0⟩ := H.exists_filtered_homotopy
  intro r
  induction r with
  | zero =>
    intro z hz _ _
    rw [H.V_zero, Submodule.mem_bot] at hz
    exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hz], fun i => by rw [map_zero, smul_zero]⟩
  | succ r ih =>
    intro z hz hBz hQz
    have key : ∃ w : M, B i₀ w = 0 ∧ Q (K z) + K (Q z) - z + w ∈ V r := by
      refine H.induction (C := fun z => ∃ w : M, B i₀ w = 0 ∧ Q (K z) + K (Q z) - z + w ∈ V r)
        (fun p hp => ?_) ?_ ?_ ?_ hz
      · obtain ⟨f, j⟩ := p
        by_cases hf : f = 0
        · subst hf
          refine ⟨s j, by rw [B_s hB, h0, zero_smul], ?_⟩
          rw [vec, sprod_zero, Module.End.one_apply, sub_add_cancel]
          exact H.mono (Nat.lt_succ_iff.mp hp) (hΘ0 j)
        · refine ⟨0, map_zero _, ?_⟩
          rw [add_zero]
          exact H.mono (Nat.lt_succ_iff.mp hp) (hΘ f j hf)
      · exact ⟨0, map_zero _, by simp⟩
      · rintro x y ⟨w, hw, hx⟩ ⟨w', hw', hy⟩
        refine ⟨w + w', by rw [map_add, hw, hw', add_zero], ?_⟩
        have e : Q (K (x + y)) + K (Q (x + y)) - (x + y) + (w + w') =
            (Q (K x) + K (Q x) - x + w) + (Q (K y) + K (Q y) - y + w') := by
          simp only [map_add]
          abel
        rw [e]
        exact Submodule.add_mem _ hx hy
      · rintro a x ⟨w, hw, hx⟩
        refine ⟨a • w, by rw [map_smul, hw, smul_zero], ?_⟩
        have e : Q (K (a • x)) + K (Q (a • x)) - a • x + a • w =
            a • (Q (K x) + K (Q x) - x + w) := by
          simp only [map_smul, smul_add, smul_sub]
        rw [e]
        exact Submodule.smul_mem _ _ hx
    obtain ⟨w, hw, he⟩ := key
    rw [hQz, map_zero, add_zero] at he
    have hKz : ∀ i, B i (K z) = (c i - σ i) • K z := fun i => by
      rw [H.B_K hB hK i hz, hBz, map_smul, sub_smul]
    have hz' : ∀ i, B i (z - Q (K z)) = c i • (z - Q (K z)) := fun i => by
      rw [map_sub, hB.B_Q, hBz, hKz, map_smul, smul_sub]
      module
    have hmem : z - Q (K z) ∈ V r := by
      have e1 : z - Q (K z) = w - (Q (K z) - z + w) := by abel
      have e2 := hz' i₀
      rw [e1, map_sub, hw, zero_sub, ← e1] at e2
      have e3 : z - Q (K z) = (c i₀)⁻¹ • -(B i₀) (Q (K z) - z + w) := by
        rw [e2, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [e3]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (H.B_mem hB i₀ he))
    obtain ⟨y, hy, hQy, hBy⟩ := ih _ hmem hz' (by
      rw [map_sub, hQz, ← Module.End.mul_apply Q Q, H.QQ, LinearMap.zero_apply, sub_zero])
    refine ⟨K z + y, Submodule.add_mem _ (hKV _ _ hz) (H.mono r.le_succ hy), ?_, fun i => ?_⟩
    · rw [map_add, hQy, add_sub_cancel]
    · rw [map_add, hKz, hBy, smul_add]

/-- **Closed vectors with a given leading part**: for every vector `s j` without slots there is a
homogeneous vector `y` of lower rank such that `s j − y` is closed. -/
theorem exists_closed {i₀ : ι} (h0 : ∀ j, β i₀ (0, j) = 0) (hσ : σ i₀ ≠ 0) (j : J) :
    ∃ y ∈ V (ρ (0, j)), Q (s j - y) = 0 ∧ ∀ i, B i y = β i (0, j) • y := by
  have hs : Q (s j) ∈ V (ρ (0, j)) := by
    have h := H.QS 0 j
    rwa [sprod_zero, Module.End.one_apply] at h
  obtain ⟨y, hy, hQy, hBy⟩ := H.exact_of_ne_zero hB h0 (c := fun i => β i (0, j) + σ i)
    (by rw [h0, zero_add]; exact hσ) _ (Q (s j)) hs (fun i => by
      rw [hB.B_Q, B_s hB, map_smul, add_smul])
    (by rw [← Module.End.mul_apply, H.QQ, LinearMap.zero_apply])
  exact ⟨y, hy, by rw [map_sub, hQy, sub_self], fun i => by rw [hBy, add_sub_cancel_right]⟩

/-- **The closed vectors of eigenvalue zero** are the combinations of closed vectors with the
leading parts `s j`. -/
theorem mem_span_closed {i₀ : ι} (hσ : ∀ p, β i₀ p ≠ -σ i₀) {u : J → M}
    (hu : ∀ j, u j - s j ∈ V (ρ (0, j))) (hQu : ∀ j, Q (u j) = 0) (hBu : ∀ j, B i₀ (u j) = 0) :
    ∀ (r : ℕ) (z : M), z ∈ V r → B i₀ z = 0 → Q z = 0 → z ∈ Submodule.span ℂ (Set.range u) := by
  obtain ⟨K, hK, hKV, hΘ, hΘ0⟩ := H.exists_filtered_homotopy
  intro r
  induction r with
  | zero =>
    intro z hz _ _
    rw [H.V_zero, Submodule.mem_bot] at hz
    rw [hz]
    exact Submodule.zero_mem _
  | succ r ih =>
    intro z hz hBz hQz
    have hKz : K z = 0 := H.eq_zero_of_eigenvalue (hB.B_vec i₀) (c := -σ i₀) hσ (hKV _ _ hz) (by
      rw [H.B_K hB hK i₀ hz, hBz, map_zero, zero_sub, neg_smul])
    have key : ∃ w ∈ Submodule.span ℂ (Set.range u), Q (K z) + K (Q z) - z + w ∈ V r := by
      refine H.induction (C := fun z => ∃ w ∈ Submodule.span ℂ (Set.range u),
        Q (K z) + K (Q z) - z + w ∈ V r) (fun p hp => ?_) ?_ ?_ ?_ hz
      · obtain ⟨f, j⟩ := p
        have hr : ρ (f, j) ≤ r := Nat.lt_succ_iff.mp hp
        by_cases hf : f = 0
        · subst hf
          refine ⟨u j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
          rw [vec, sprod_zero, Module.End.one_apply, sub_add]
          have e : Q (K (s j)) + K (Q (s j)) - (s j - u j) =
              (Q (K (s j)) + K (Q (s j))) + (u j - s j) := by abel
          rw [e]
          exact Submodule.add_mem _ (H.mono hr (hΘ0 j)) (H.mono hr (hu j))
        · refine ⟨0, Submodule.zero_mem _, ?_⟩
          rw [add_zero]
          exact H.mono hr (hΘ f j hf)
      · exact ⟨0, Submodule.zero_mem _, by simp⟩
      · rintro x y ⟨w, hw, hx⟩ ⟨w', hw', hy⟩
        refine ⟨w + w', Submodule.add_mem _ hw hw', ?_⟩
        have e : Q (K (x + y)) + K (Q (x + y)) - (x + y) + (w + w') =
            (Q (K x) + K (Q x) - x + w) + (Q (K y) + K (Q y) - y + w') := by
          simp only [map_add]
          abel
        rw [e]
        exact Submodule.add_mem _ hx hy
      · rintro a x ⟨w, hw, hx⟩
        refine ⟨a • w, Submodule.smul_mem _ _ hw, ?_⟩
        have e : Q (K (a • x)) + K (Q (a • x)) - a • x + a • w =
            a • (Q (K x) + K (Q x) - x + w) := by
          simp only [map_smul, smul_add, smul_sub]
        rw [e]
        exact Submodule.smul_mem _ _ hx
    obtain ⟨w, hw, he⟩ := key
    rw [hKz, map_zero, hQz, map_zero, add_zero, zero_sub] at he
    have hQw : Q w = 0 ∧ B i₀ w = 0 := by
      clear he
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact ⟨hQu j, hBu j⟩
      | zero => exact ⟨map_zero _, map_zero _⟩
      | add x y _ _ hx hy =>
        exact ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
      | smul c x _ hx =>
        exact ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smul, hx.2, smul_zero]⟩
    have h := ih (-z + w) he (by rw [map_add, map_neg, hBz, neg_zero, hQw.2, add_zero])
      (by rw [map_add, map_neg, hQz, neg_zero, hQw.1, add_zero])
    have e : z = w - (-z + w) := by abel
    rw [e]
    exact Submodule.sub_mem _ hw h

end Gradings

/-- Vectors with the leading parts `s j` are linearly independent. -/
theorem closed_li {u : J → M} (hu : ∀ j, u j - s j ∈ V (ρ (0, j))) : LinearIndependent ℂ u := by
  classical
  have h := TriangularBasis.linearIndependent (e := vec G s) (ρ := ρ)
    (v := fun p => if p.1 = 0 then u p.2 else vec G s p) H.li fun p => by
      obtain ⟨f, j⟩ := p
      rw [← H.V_eq]
      by_cases hf : f = 0
      · subst hf
        rw [ite_eq_left rfl, vec, sprod_zero, Module.End.one_apply]
        exact hu j
      · rw [ite_eq_right hf, sub_self]
        exact Submodule.zero_mem _
  have h2 := h.comp (fun j : J => ((0 : Λ →₀ T), j)) fun j j' e => (Prod.mk.inj e).2
  have e : (fun p : (Λ →₀ T) × J => if p.1 = 0 then u p.2 else vec G s p) ∘
      (fun j : J => ((0 : Λ →₀ T), j)) = u := funext fun j => ite_eq_left rfl
  rwa [e] at h2

end FilteredHyp

end VOA.KoszulSlots
