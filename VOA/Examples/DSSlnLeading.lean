/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnWords
import VOA.Examples.DSSlnGenerators
import VOA.Examples.RankedSlots

/-!
# Leading terms in the Drinfeld–Sokolov complex of `𝔰𝔩_N`

Two families of monomials of the complex are compared with the monomials in the generators,
through the leading terms of `Examples.RankedWords` for the two assignments of ranks of
`Examples.DSSlnWords`.

**First ranks.**  The ghost currents `Γ_rs` have rank at most `N − 1`, and lower than `J_rs`
when `r < s` (`Gam_mem_F₁`, `Gam_mem_F₁_upper`).  So the creation modes of `Q b_γ = Ĵ_γ + χ_γ`
have the leading terms of those of `J_γ` (`lead_U`), and the creation modes of the hatted
generators have the leading terms of those of the generators (`lead_Xh`, `lead_Ph`).  Hence
the monomial `koszulState₁`,

  `∏ ((Q b)_λᵏ b_λ^ε) · ∏ (x̂_μᵏ c_μ^ε) · ∏ p̂_νᵏ · 𝟙`,

is the monomial in the generators with the same exponents, up to lower rank
(`koszulState₁_sub_mem`).

**Second ranks.**  The differential preserves the rank of the hatted words (`Q_mem_F₂`), and

* `Q x̂_γ = c^γ` up to lower rank (`Q_xhat_sub_c`): in the formula of Arakawa and Molev for
  `Q Ĵ_rs` the terms with the character are `c^{s,r+1} − c^{s−1,r}`, which add up to `c^γ`
  along the diagonal, and all the other terms have lower rank;
* the coefficient `Dseq 0 r` of the column determinant is the hatted current of a power of
  the principal nilpotent element, `∑_t Ĵ_{t+δ,t}` with `δ = N − 1 − r`, up to lower rank
  (`Dseq_lead`, `Wgen_sub_mem`).

Hence the monomial `koszulState₂`,

  `∏ (x̂_μᵏ or [Q, x̂_μᵏ⁺¹]/(k+1)) · ∏ W_νᵏ · 𝟙`,

with `W_ν` the creation modes of the coefficients of the column determinant, is the monomial
`hatState` in the hatted generators with the same exponents, up to lower rank
(`koszulState₂_sub_mem`).

## Main declarations

* `DSSln.Data.slotU`, `lead_U`, `lead_Xh`, `lead_Ph`, `hatState`, `koszulState₁`,
  `koszulState₁_sub_mem` — the first ranks.
* `DSSln.Data.Q_gen₂_mem`, `Q_mem_F₂`, `Q_Jhat_sub_mem`, `hd_Kchi`, `Q_xhat_sub_c` — the
  differential and the second ranks.
* `DSSln.Data.Dseq_lead`, `Dseq_even`, `Wgen`, `Wgen_sub_mem`, `slotW`, `lead_W`, `wState`,
  `koszulState₂`, `koszulState₂_sub_mem` — the column determinant and the second ranks.
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc

variable {N : ℕ}

theorem hd_add {A : Type*} [AddCommGroup A] (X Y : Fin N → Fin N → A) (p m : ℕ) :
    hd (fun r s => X r s + Y r s) p m = hd X p m + hd Y p m := by
  rw [hd, hd, hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · rw [add_zero]

theorem hd_sub_fun {A : Type*} [AddCommGroup A] (X Y : Fin N → Fin N → A) (p m : ℕ) :
    hd (fun r s => X r s - Y r s) p m = hd X p m - hd Y p m := by
  rw [hd, hd, hd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · rw [sub_zero]

theorem map_hd {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (X : Fin N → Fin N → A) (p m : ℕ) :
    f (hd X p m) = hd (fun r s => f (X r s)) p m := by
  rw [hd, hd, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · rw [map_zero]

/-- A sum along a diagonal lies in a submodule that contains its lower triangular entries. -/
theorem hd_mem {A : Type*} [AddCommGroup A] [Module ℂ A] (S : Submodule ℂ A)
    (X : Fin N → Fin N → A) (p m : ℕ) (h : ∀ r s : Fin N, r.val = s.val + p → X r s ∈ S) :
    hd X p m ∈ S := by
  rw [hd]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  split_ifs with h1
  · exact h r s h1.1
  · exact Submodule.zero_mem _

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-! ## §1  The first ranks -/

theorem b_mem_F₁ (a b : Fin N) : D.b a b ∈ F W D.gen₁ rank₁ (N - (b.val - a.val)) := by
  by_cases h : a < b
  · exact gen_mem_F (W := W) (g := D.gen₁) (r := rank₁) (Sp.b (LRoot.mk' a b h))
  · rw [D.b_of_not_lt h]
    exact Submodule.zero_mem _

theorem c_mem_F₁ (a b : Fin N) : D.c a b ∈ F W D.gen₁ rank₁ 0 := by
  by_cases h : a < b
  · exact gen_mem_F (W := W) (g := D.gen₁) (r := rank₁) (Sp.c (LRoot.mk' a b h))
  · rw [D.c_of_not_lt h]
    exact Submodule.zero_mem _

section First

variable (htr : ∑ t, D.J t t = 0)

include htr in
theorem Bc_mem_F₁ (a b d e : Fin N) :
    D.B a b (D.c d e) ∈ F W D.gen₁ rank₁ (N - (b.val - a.val)) := by
  have h := mode_mem_F (D.gens₁ htr) (D.b_mem_F₁ a b) (D.c_mem_F₁ d e) (-1)
  rwa [Nat.add_zero] at h

include htr in
/-- The ghost currents have rank at most `N − 1`. -/
theorem Gam_mem_F₁ (r s : Fin N) : D.Gam r s ∈ F W D.gen₁ rank₁ (N - 1) := by
  rw [Gam]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)
  · by_cases h : r < k
    · have h' : r.val < k.val := h
      exact F_mono (by omega) (D.Bc_mem_F₁ htr r k s k)
    · rw [D.B_apply_of_not_lt h]
      exact Submodule.zero_mem _
  · by_cases h : i < s
    · have h' : i.val < s.val := h
      exact F_mono (by omega) (D.Bc_mem_F₁ htr i s i r)
    · rw [D.B_apply_of_not_lt h]
      exact Submodule.zero_mem _

include htr in
/-- The ghost current of a root vector has lower rank than its current. -/
theorem Gam_mem_F₁_upper {r s : Fin N} (h : r < s) :
    D.Gam r s ∈ F W D.gen₁ rank₁ (N - (s.val - r.val) - 1) := by
  have hrs : r.val < s.val := h
  rw [Gam]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)
  · by_cases hk : s < k
    · have hk' : s.val < k.val := hk
      have := k.isLt
      exact F_mono (by omega) (D.Bc_mem_F₁ htr r k s k)
    · rw [D.c_of_not_lt hk, map_zero]
      exact Submodule.zero_mem _
  · by_cases hi : i < r
    · have hi' : i.val < r.val := hi
      have := s.isLt
      exact F_mono (by omega) (D.Bc_mem_F₁ htr i s i r)
    · rw [D.c_of_not_lt hi, map_zero]
      exact Submodule.zero_mem _

/-- The creation mode of `Q b_γ` of a slot. -/
noncomputable def slotU (l : Slot N) : End ℂ M :=
  mode (W.Y (D.Q 1 (D.b (ofLex l).1.i (ofLex l).1.j))) (-((ofLex l).2 : ℤ) - 1)

include htr in
theorem lead_U_aux (γ : LRoot N) (n : ℕ) :
    Lead W D.gen₁ rank₁ (mode (W.Y (D.Q 1 (D.b γ.i γ.j))) (-(n : ℤ) - 1))
      (op W D.gen₁ (Sp.e γ, n)) (rank₁ (Sp.e γ)) := by
  refine ⟨op_mem_Sh (Sp.e γ, n), ?_⟩
  have hG : D.Gam γ.i γ.j + chi 1 γ.i γ.j • W.vacuum ∈ F W D.gen₁ rank₁ (N - γ.ht - 1) :=
    Submodule.add_mem _ (D.Gam_mem_F₁_upper htr γ.lt)
      (Submodule.smul_mem _ _ (vacuum_mem_F _))
  have e : mode (W.Y (D.Q 1 (D.b γ.i γ.j))) (-(n : ℤ) - 1) - op W D.gen₁ (Sp.e γ, n) =
      mode (W.Y (D.Gam γ.i γ.j + chi 1 γ.i γ.j • W.vacuum)) (-(n : ℤ) - 1) := by
    have e1 : op W D.gen₁ (Sp.e γ, n) = mode (W.Y (D.J γ.i γ.j)) (-(n : ℤ) - 1) := rfl
    rw [e1, D.Q_b', ite_eq_left γ.lt, Jhat, ← mode_sub, ← map_sub]
    congr 2
    abel
  rw [e]
  have hlt : N - γ.ht - 1 < rank₁ (Sp.e γ) := by
    have := γ.ht_lt
    simp only [rank₁]
    omega
  exact Sh_le_Shlt hlt (mode_mem_Sh (D.gens₁ htr) hG _)

include htr in
/-- **The creation modes of `Q b_γ` have the leading terms of those of `J_γ`.** -/
theorem lead_U (l : Slot N) :
    Lead W D.gen₁ rank₁ (D.slotU l) (slotE W D.gen₁ l) (rkE rank₁ l) :=
  D.lead_U_aux htr (ofLex l).1 (ofLex l).2

theorem hd_Jhat (p m : ℕ) : hd D.Jhat p m = hd D.J p m + hd D.Gam p m :=
  hd_add D.J D.Gam p m

include htr in
theorem hd_Gam_mem_F₁ (p m : ℕ) : hd D.Gam p m ∈ F W D.gen₁ rank₁ (N - 1) :=
  hd_mem _ _ _ _ fun r s _ => D.Gam_mem_F₁ htr r s

include htr in
theorem lead_hd_aux (p m : ℕ) (n : ℕ) {τ : ℕ} (hτ : N - 1 < τ) :
    mode (W.Y (hd D.Jhat p m)) (-(n : ℤ) - 1) - mode (W.Y (hd D.J p m)) (-(n : ℤ) - 1) ∈
      Shlt W D.gen₁ rank₁ τ := by
  rw [← mode_sub, ← map_sub, D.hd_Jhat, add_sub_cancel_left]
  exact Sh_le_Shlt hτ (mode_mem_Sh (D.gens₁ htr) (D.hd_Gam_mem_F₁ htr p m) _)

include htr in
/-- The creation modes of the hatted currents `x̂_γ` have the leading terms of those of the
currents `x_γ`. -/
theorem lead_Xh (l : Slot N) :
    Lead W D.gen₁ rank₁ (slotX W D.gen₂ l) (slotX W D.gen₁ l) (rkX rank₁ l) := by
  refine ⟨op_mem_Sh (Sp.x (ofLex l).1, (ofLex l).2), ?_⟩
  have hlt : N - 1 < rank₁ (Sp.x (ofLex l).1) := by
    have := (ofLex l).1.ht_lt
    simp only [rank₁]
    omega
  exact D.lead_hd_aux htr _ _ _ hlt

include htr in
/-- The creation modes of the hatted currents `p̂_d` have the leading terms of those of the
currents `p_d`. -/
theorem lead_Ph (ν : Slot3 N) :
    Lead W D.gen₁ rank₁ (slotP W D.gen₂ ν) (slotP W D.gen₁ ν) (rkP rank₁ ν) := by
  refine ⟨op_mem_Sh (Sp.p (ofLex ν).1, (ofLex ν).2), ?_⟩
  have hlt : N - 1 < rank₁ (Sp.p (ofLex ν).1) := by
    have := (ofLex ν).1.isLt
    simp only [rank₁]
    omega
  exact D.lead_hd_aux htr _ _ _ hlt

/-- The monomial of the states of the slots of the second and third blocks, in the hatted
generators. -/
noncomputable def hatState (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) : M :=
  sprod (pairOp (slotX W D.gen₂) (slotC W D.gen₂)) κ₂
    (sprod (powOp (slotP W D.gen₂)) ω W.vacuum)

/-- The monomial of the first Koszul basis: the creation modes of `Q b_γ` and `b_γ` applied to
a monomial in the hatted generators. -/
noncomputable def koszulState₁ (κ₁ κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) : M :=
  sprod (pairOp D.slotU (slotB W D.gen₁)) κ₁ (D.hatState κ₂ ω)

theorem lead_B₁ (l : Slot N) :
    Lead W D.gen₁ rank₁ (slotB W D.gen₁ l) (slotB W D.gen₁ l) (rkB rank₁ l) :=
  Lead.refl (op_mem_Sh (Sp.b (ofLex l).1, (ofLex l).2))

theorem lead_C₁ (l : Slot N) :
    Lead W D.gen₁ rank₁ (slotC W D.gen₂ l) (slotC W D.gen₁ l) (rkC rank₁ l) :=
  Lead.refl (op_mem_Sh (Sp.c (ofLex l).1, (ofLex l).2))

include htr in
theorem lead_pair₁ (l : Slot N) (t : ℕ × Fin 2) :
    Lead W D.gen₁ rank₁ (pairOp D.slotU (slotB W D.gen₁) l t)
      (pairOp (slotE W D.gen₁) (slotB W D.gen₁) l t)
      (t.1 * rkE rank₁ l + t.2.val * rkB rank₁ l) :=
  Lead.pairOp (D.lead_U htr) D.lead_B₁ l t

include htr in
theorem lead_pair₂ (l : Slot N) (t : ℕ × Fin 2) :
    Lead W D.gen₁ rank₁ (pairOp (slotX W D.gen₂) (slotC W D.gen₂) l t)
      (pairOp (slotX W D.gen₁) (slotC W D.gen₁) l t)
      (t.1 * rkX rank₁ l + t.2.val * rkC rank₁ l) :=
  Lead.pairOp (D.lead_Xh htr) D.lead_C₁ l t

include htr in
theorem lead_pow₃ (ν : Slot3 N) (k : ℕ) :
    Lead W D.gen₁ rank₁ (powOp (slotP W D.gen₂) ν k) (powOp (slotP W D.gen₁) ν k)
      (k * rkP rank₁ ν) :=
  Lead.powOp (D.lead_Ph htr) ν k

include htr in
/-- **A monomial of the first Koszul basis is the monomial in the generators with the same
exponents, up to lower rank.** -/
theorem koszulState₁_sub_mem (κ₁ κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.koszulState₁ κ₁ κ₂ ω - blockState W D.gen₁ κ₁ κ₂ ω ∈
      Flt W D.gen₁ rank₁ (blockRank rank₁ κ₁ κ₂ ω) := by
  have L₁ := Lead.sprod (W := W) (g := D.gen₁) (r := rank₁) (D.lead_pair₁ htr) κ₁
  have L₂ := Lead.sprod (W := W) (g := D.gen₁) (r := rank₁) (D.lead_pair₂ htr) κ₂
  have L₃ := Lead.sprod (W := W) (g := D.gen₁) (r := rank₁) (D.lead_pow₃ htr) ω
  have h := (L₁.mul (L₂.mul L₃)).apply_sub_mem
    (vacuum_mem_F (W := W) (g := D.gen₁) (r := rank₁) 0)
  rw [Nat.zero_add, ← Nat.add_assoc, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, Module.End.mul_apply] at h
  exact h

end First

/-! ## §2  The differential and the second ranks -/

theorem c_mem_F₂ (a b : Fin N) : D.c a b ∈ F W D.gen₂ rank₂ (2 * (b.val - a.val) - 1) :=
  D.Lin₂_le_F _ (D.c_mem_Lin₂ a b fun _ => le_rfl)

theorem spPar_cases (s : Sp N) : spPar s = 0 ∨ spPar s = 1 := by
  cases s <;> simp [spPar]

/-- The terms with the character in the differential of a hatted current. -/
noncomputable def Kchi (r s : Fin N) : M :=
  ∑ k, chi 1 r k • D.c s k - ∑ i, chi 1 i s • D.c i r

theorem sum_chi_fst (r s b : Fin N) (hb : b.val = r.val + 1) :
    ∑ k, chi 1 r k • D.c s k = D.c s b := by
  rw [Finset.sum_eq_single b]
  · rw [chi, ite_eq_left hb, one_smul]
  · intro k _ hk
    rw [chi, ite_eq_right (fun h => hk (Fin.ext (by omega))), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem sum_chi_snd (r s a : Fin N) (ha : s.val = a.val + 1) :
    ∑ i, chi 1 i s • D.c i r = D.c a r := by
  rw [Finset.sum_eq_single a]
  · rw [chi, ite_eq_left ha, one_smul]
  · intro k _ hk
    rw [chi, ite_eq_right (fun h => hk (Fin.ext (by omega))), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem sum_chi_snd_zero (r s : Fin N) (hs : s.val = 0) : ∑ i, chi 1 i s • D.c i r = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [chi, ite_eq_right (by omega), zero_smul]

/-- **The terms with the character add up to one ghost along a diagonal.** -/
theorem hd_Kchi (p : ℕ) : ∀ (n : ℕ) (a b : Fin N), a.val = n → b.val = n + 1 + p →
    hd D.Kchi p (n + 1) = D.c a b := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb
    have hp : p < N := by
      have := b.isLt
      omega
    have hle : a ≤ (⟨p, hp⟩ : Fin N) := by
      rw [Fin.le_def]
      simp only
      omega
    have h := hd_sub D.Kchi hle
    have e1 : (⟨p, hp⟩ : Fin N).val - a.val = p := by
      simp only
      omega
    rw [e1, ha, hd_zero, sub_zero] at h
    rw [← h, Kchi, D.sum_chi_fst ⟨p, hp⟩ a b (by simp only; omega),
      D.sum_chi_snd_zero ⟨p, hp⟩ a ha, sub_zero]
  | succ n ih =>
    intro a b ha hb
    have hb' := b.isLt
    have hr : n + 1 + p < N := by omega
    have hn : n < N := by omega
    have hle : a ≤ (⟨n + 1 + p, hr⟩ : Fin N) := by
      rw [Fin.le_def]
      simp only
      omega
    have h := hd_sub D.Kchi hle
    have e1 : (⟨n + 1 + p, hr⟩ : Fin N).val - a.val = p := by
      simp only
      omega
    rw [e1, ha] at h
    have h2 := ih ⟨n, hn⟩ ⟨n + 1 + p, hr⟩ rfl rfl
    rw [h2] at h
    rw [eq_add_of_sub_eq h.symm, Kchi,
      D.sum_chi_fst ⟨n + 1 + p, hr⟩ a b (by simp only; omega),
      D.sum_chi_snd ⟨n + 1 + p, hr⟩ a ⟨n, hn⟩ (by simp only; omega), sub_add_cancel]

section Second

variable (htr : ∑ t, D.J t t = 0)

include htr in
theorem Jhat_mem_F₂ {r s : Fin N} (hrs : s ≤ r) :
    D.Jhat r s ∈ F W D.gen₂ rank₂ (2 * (r.val - s.val) + 1) :=
  D.Lin₂_le_F _ (D.Jhat_mem_Lin₂ htr hrs le_rfl)

include htr in
theorem hd_Jhat_mem_F₂ (p m : ℕ) : hd D.Jhat p m ∈ F W D.gen₂ rank₂ (2 * p + 1) :=
  hd_mem _ _ _ _ fun r s h => by
    have hrs : s ≤ r := by
      rw [Fin.le_def]
      omega
    have e : 2 * p + 1 = 2 * (r.val - s.val) + 1 := by omega
    rw [e]
    exact D.Jhat_mem_F₂ htr hrs

include htr in
/-- **The differential of a hatted current is its part with the character, up to lower
rank.** -/
theorem Q_Jhat_sub_mem {r s : Fin N} (hrs : s ≤ r) :
    D.Q 1 (D.Jhat r s) - D.Kchi r s ∈ F W D.gen₂ rank₂ (2 * (r.val - s.val)) := by
  have hrs' : s.val ≤ r.val := hrs
  have e : D.Q 1 (D.Jhat r s) - D.Kchi r s =
      (∑ a, if s ≤ a then mode (W.Y (D.Jhat a s)) (-1) (D.c a r) else 0) -
        (∑ a, if a ≤ r then D.C s a (D.Jhat r a) else 0) +
        (ℓ + N - 1) • D.H.T (D.c s r) := by
    rw [D.Q_Jhat 1 hrs, Kchi]
    abel
  rw [e]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ => ?_)
    (Submodule.sum_mem _ fun a _ => ?_)) (Submodule.smul_mem _ _ ?_)
  · split_ifs with h1
    · have h1' : s.val ≤ a.val := h1
      by_cases h2 : a < r
      · have h2' : a.val < r.val := h2
        exact F_mono (by omega)
          (mode_mem_F (D.gens₂ htr) (D.Jhat_mem_F₂ htr h1) (D.c_mem_F₂ a r) (-1))
      · rw [D.c_of_not_lt h2, map_zero]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · split_ifs with h1
    · have h1' : a.val ≤ r.val := h1
      by_cases h2 : s < a
      · have h2' : s.val < a.val := h2
        exact F_mono (by omega)
          (mode_mem_F (D.gens₂ htr) (D.c_mem_F₂ s a) (D.Jhat_mem_F₂ htr h1) (-1))
      · rw [D.C_of_not_lt h2, LinearMap.zero_apply]
        exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · by_cases h2 : s < r
    · have h2' : s.val < r.val := h2
      exact F_mono (by omega) (T_mem_F (D.gens₂ htr) (D.c_mem_F₂ s r))
    · rw [D.c_of_not_lt h2, map_zero]
      exact Submodule.zero_mem _

theorem Kchi_mem {r s : Fin N} (hrs : s ≤ r) :
    D.Kchi r s ∈ F W D.gen₂ rank₂ (2 * (r.val - s.val) + 1) := by
  have hrs' : s.val ≤ r.val := hrs
  rw [Kchi]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)
  · by_cases hk : k.val = r.val + 1
    · exact Submodule.smul_mem _ _ (F_mono (by omega) (D.c_mem_F₂ s k))
    · rw [chi, ite_eq_right hk, zero_smul]
      exact Submodule.zero_mem _
  · by_cases hi : s.val = i.val + 1
    · exact Submodule.smul_mem _ _ (F_mono (by omega) (D.c_mem_F₂ i r))
    · rw [chi, ite_eq_right hi, zero_smul]
      exact Submodule.zero_mem _

include htr in
theorem Q_Jhat_mem {r s : Fin N} (hrs : s ≤ r) :
    D.Q 1 (D.Jhat r s) ∈ F W D.gen₂ rank₂ (2 * (r.val - s.val) + 1) := by
  have h := Submodule.add_mem _ (F_mono (Nat.le_succ _) (D.Q_Jhat_sub_mem htr hrs))
    (D.Kchi_mem hrs)
  rwa [sub_add_cancel] at h

include htr in
/-- The differential of a hatted generator has at most its rank. -/
theorem Q_gen₂_mem (s : Sp N) : D.Q 1 (D.gen₂ s) ∈ F W D.gen₂ rank₂ (rank₂ s) := by
  have hhd : ∀ p m : ℕ, D.Q 1 (hd D.Jhat p m) ∈ F W D.gen₂ rank₂ (2 * p + 1) := by
    intro p m
    rw [map_hd]
    refine hd_mem _ _ _ _ fun r s h => ?_
    have hrs : s ≤ r := by
      rw [Fin.le_def]
      omega
    have e : 2 * p + 1 = 2 * (r.val - s.val) + 1 := by omega
    rw [e]
    exact D.Q_Jhat_mem htr hrs
  cases s with
  | e γ =>
    rw [gen₂, map_zero]
    exact Submodule.zero_mem _
  | b γ =>
    rw [gen₂, map_zero]
    exact Submodule.zero_mem _
  | x γ => exact hhd _ _
  | c γ =>
    have hγ : γ.i.val < γ.j.val := γ.lt
    change D.Q 1 (D.c γ.i γ.j) ∈ F W D.gen₂ rank₂ (2 * γ.ht - 1)
    rw [D.Q_c]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_)
    by_cases h1 : γ.i < j
    · have h1' : γ.i.val < j.val := h1
      by_cases h2 : j < γ.j
      · have h2' : j.val < γ.j.val := h2
        refine F_mono ?_ (mode_mem_F (D.gens₂ htr) (D.c_mem_F₂ γ.i j) (D.c_mem_F₂ j γ.j) (-1))
        rw [LRoot.ht]
        omega
      · rw [D.c_of_not_lt h2, map_zero]
        exact Submodule.zero_mem _
    · rw [D.C_of_not_lt h1, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  | p d => exact hhd _ _

include htr in
theorem Q_st_mem : ∀ w : List (Sp N × ℕ),
    D.Q 1 (st W D.gen₂ w) ∈ F W D.gen₂ rank₂ (rk rank₂ w)
  | [] => by
    rw [st_nil, D.Q_vacuum]
    exact Submodule.zero_mem _
  | x :: w => by
    have ih := Q_st_mem w
    have h1 : mode (W.Y (D.Q 1 (D.gen₂ x.1))) (-(x.2 : ℤ) - 1) (st W D.gen₂ w) ∈
        F W D.gen₂ rank₂ (rank₂ x.1 + rk rank₂ w) :=
      mode_mem_F (D.gens₂ htr) (D.Q_gen₂_mem htr x.1) (st_mem_F le_rfl) _
    have h2 : mode (W.Y (D.gen₂ x.1)) (-(x.2 : ℤ) - 1) (D.Q 1 (st W D.gen₂ w)) ∈
        F W D.gen₂ rank₂ (rank₂ x.1 + rk rank₂ w) :=
      mode_mem_F (D.gens₂ htr) (gen_mem_F x.1) ih _
    have hp := D.gen₂_par x.1
    rw [st_cons, op, rk_cons]
    rcases spPar_cases x.1 with h | h
    · rw [h] at hp
      rw [D.Q_mode_even 1 hp]
      exact Submodule.add_mem _ h1 h2
    · rw [h] at hp
      rw [D.Q_mode_odd 1 hp]
      exact Submodule.sub_mem _ h1 h2

include htr in
/-- **The differential preserves the rank of the hatted words.** -/
theorem Q_mem_F₂ {ρ : ℕ} {v : M} (hv : v ∈ F W D.gen₂ rank₂ ρ) :
    D.Q 1 v ∈ F W D.gen₂ rank₂ ρ := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    exact F_mono hw (D.Q_st_mem htr w)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

include htr in
/-- **The differential of the hatted current dual to a root is the ghost `c` of the root, up
to lower rank.** -/
theorem Q_xhat_sub_c (γ : LRoot N) :
    D.Q 1 (D.gen₂ (Sp.x γ)) - D.c γ.i γ.j ∈ Flt W D.gen₂ rank₂ (rank₂ (Sp.c γ)) := by
  have hγ : γ.i.val < γ.j.val := γ.lt
  have hht := γ.ht_pos
  have e1 : D.Q 1 (D.gen₂ (Sp.x γ)) =
      hd (fun r s => D.Q 1 (D.Jhat r s) - D.Kchi r s) (γ.ht - 1) (γ.i.val + 1) +
        hd D.Kchi (γ.ht - 1) (γ.i.val + 1) := by
    change D.Q 1 (hd D.Jhat _ _) = _
    rw [map_hd, ← hd_add]
    congr 1
    funext r s
    rw [sub_add_cancel]
  have e2 : hd D.Kchi (γ.ht - 1) (γ.i.val + 1) = D.c γ.i γ.j :=
    D.hd_Kchi (γ.ht - 1) γ.i.val γ.i γ.j rfl (by
      rw [LRoot.ht]
      omega)
  rw [e1, e2, add_sub_cancel_right]
  refine F_le_Flt (τ := rank₂ (Sp.c γ)) (ρ := 2 * (γ.ht - 1)) ?_
    (hd_mem _ _ _ _ fun r s h => ?_)
  · simp only [rank₂]
    omega
  · have hrs : s ≤ r := by
      rw [Fin.le_def]
      omega
    have e : 2 * (γ.ht - 1) = 2 * (r.val - s.val) := by omega
    rw [e]
    exact D.Q_Jhat_sub_mem htr hrs

end Second

/-! ## §3  The column determinant -/

/-- The hatted currents on the diagonal of depth `δ`, in the columns from `i` on. -/
noncomputable def diagTail (δ i : ℕ) : M := hd D.Jhat δ N - hd D.Jhat δ i

theorem diagTail_of_le {δ i : ℕ} (h : N ≤ i + δ) : D.diagTail δ i = 0 := by
  rw [diagTail, hd_eq_of_le D.Jhat h, sub_self]

theorem diagTail_succ {δ i : ℕ} (h : i + δ < N) (hi : i < N) :
    D.diagTail δ i = D.Jhat ⟨i + δ, h⟩ ⟨i, hi⟩ + D.diagTail δ (i + 1) := by
  have hle : (⟨i, hi⟩ : Fin N) ≤ ⟨i + δ, h⟩ := by
    rw [Fin.le_def]
    simp only
    omega
  have e := hd_sub D.Jhat hle
  have e1 : (⟨i + δ, h⟩ : Fin N).val - (⟨i, hi⟩ : Fin N).val = δ := by
    simp only
    omega
  rw [e1] at e
  change D.Jhat _ _ = hd D.Jhat δ (i + 1) - hd D.Jhat δ i at e
  rw [diagTail, diagTail, e]
  abel

/-- A vector with a leading term of rank `2 δ + 1`. -/
theorem mem_of_sub_mem {x t : M} {δ : ℕ} (h : x - t ∈ F W D.gen₂ rank₂ (2 * δ))
    (ht : t ∈ F W D.gen₂ rank₂ (2 * δ + 1)) : x ∈ F W D.gen₂ rank₂ (2 * δ + 1) := by
  have h1 := Submodule.add_mem _ (F_mono (Nat.le_succ _) h) ht
  rwa [sub_add_cancel] at h1

/-- The coefficients of the column determinants are even. -/
theorem Dseq_even : ∀ (n i : ℕ), N - i = n → ∀ r, D.Dseq i r ∈ W.parity 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn r
    by_cases h : i < N
    · have IH1 := ih (N - (i + 1)) (by omega) (i + 1) rfl
      rw [D.Dseq_of_lt h, sigMul]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (D.H.T_mem_parity (IH1 r))) ?_) ?_)
        (Submodule.sum_mem _ fun j _ => ?_)
      · split_ifs
        · exact Submodule.zero_mem _
        · exact IH1 (r - 1)
      · have h1 := W.parity_mode _ (D.Jhat_even ⟨i, h⟩ ⟨i, h⟩) _ (IH1 r) (-1)
        rwa [add_zero] at h1
      · split_ifs with hj
        · have h1 := W.parity_mode _ (D.Jhat_even j ⟨i, h⟩) _
            (ih (N - (j.val + 1)) (by omega) (j.val + 1) rfl r) (-1)
          rwa [add_zero] at h1
        · exact Submodule.zero_mem _
    · rw [D.Dseq_of_not_lt h]
      split_ifs
      · exact W.vacuum_parity
      · exact Submodule.zero_mem _

section Third

variable (htr : ∑ t, D.J t t = 0)

include htr in
theorem diagTail_mem (δ i : ℕ) : D.diagTail δ i ∈ F W D.gen₂ rank₂ (2 * δ + 1) :=
  Submodule.sub_mem _ (D.hd_Jhat_mem_F₂ htr δ N) (D.hd_Jhat_mem_F₂ htr δ i)

include htr in
/-- **The leading terms of the coefficients of the column determinants**: the coefficient of
`σʳ` of the determinant of the rows and columns from `i` on vanishes for `r > N − i`, is the
vacuum for `r = N − i`, and for `r = N − i − 1 − δ` is the sum of the hatted currents on the
diagonal of depth `δ`, up to lower rank. -/
theorem Dseq_lead : ∀ (n i : ℕ), N - i = n → i ≤ N → ∀ r,
    (N < i + r → D.Dseq i r = 0) ∧ (i + r = N → D.Dseq i r = W.vacuum) ∧
      (∀ δ, i + r + δ + 1 = N →
        D.Dseq i r - D.diagTail δ i ∈ F W D.gen₂ rank₂ (2 * δ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn hiN r
    by_cases h : i < N
    · have IH1 := ih (N - (i + 1)) (by omega) (i + 1) rfl (by omega)
      have IHj : ∀ j : Fin N, i < j.val → ∀ r',
          (N < j.val + 1 + r' → D.Dseq (j.val + 1) r' = 0) ∧
          (j.val + 1 + r' = N → D.Dseq (j.val + 1) r' = W.vacuum) ∧
          (∀ δ, j.val + 1 + r' + δ + 1 = N →
            D.Dseq (j.val + 1) r' - D.diagTail δ (j.val + 1) ∈ F W D.gen₂ rank₂ (2 * δ)) :=
        fun j hj => ih (N - (j.val + 1)) (by omega) (j.val + 1) rfl (by
          have := j.isLt
          omega)
      have hD := D.Dseq_of_lt h r
      rw [sigMul] at hD
      refine ⟨fun h1 => ?_, fun h2 => ?_, fun δ h3 => ?_⟩
      · -- the coefficient vanishes
        have e1 : D.Dseq (i + 1) r = 0 := (IH1 r).1 (by omega)
        have hr : r ≠ 0 := by omega
        have e2 : D.Dseq (i + 1) (r - 1) = 0 := (IH1 (r - 1)).1 (by omega)
        have e3 : (∑ j : Fin N, if i < j.val then
            mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (D.Dseq (j.val + 1) r) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs with hj
            · rw [(IHj j hj r).1 (by omega), map_zero]
            · rfl
        rw [hD, e1, ite_eq_right hr, e2, e3, map_zero, smul_zero, map_zero, add_zero, add_zero,
          add_zero]
      · -- the coefficient is the vacuum
        have e1 : D.Dseq (i + 1) r = 0 := (IH1 r).1 (by omega)
        have hr : r ≠ 0 := by omega
        have e2 : D.Dseq (i + 1) (r - 1) = W.vacuum := (IH1 (r - 1)).2.1 (by omega)
        have e3 : (∑ j : Fin N, if i < j.val then
            mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (D.Dseq (j.val + 1) r) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs with hj
            · rw [(IHj j hj r).1 (by omega), map_zero]
            · rfl
        rw [hD, e1, ite_eq_right hr, e2, e3, map_zero, smul_zero, map_zero, zero_add, add_zero,
          add_zero]
      · -- the leading term
        have hiδ : i + δ < N := by omega
        have hD1 : ∀ δ', i + 1 + r + δ' + 1 = N →
            D.Dseq (i + 1) r ∈ F W D.gen₂ rank₂ (2 * δ' + 1) := fun δ' h4 =>
          D.mem_of_sub_mem ((IH1 r).2.2 δ' h4) (D.diagTail_mem htr δ' (i + 1))
        have hDj : ∀ j : Fin N, i < j.val → ∀ δ', j.val + 1 + r + δ' + 1 = N →
            D.Dseq (j.val + 1) r ∈ F W D.gen₂ rank₂ (2 * δ' + 1) := fun j hj δ' h4 =>
          D.mem_of_sub_mem ((IHj j hj r).2.2 δ' h4) (D.diagTail_mem htr δ' (j.val + 1))
        have hA : (ℓ + N - 1) • D.H.T (D.Dseq (i + 1) r) ∈ F W D.gen₂ rank₂ (2 * δ) := by
          rcases Nat.eq_zero_or_pos δ with h0 | h0
          · rw [(IH1 r).2.1 (by omega), D.H.vacuum_zero, smul_zero]
            exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (F_mono (by omega)
              (T_mem_F (D.gens₂ htr) (hD1 (δ - 1) (by omega))))
        have hB : (if r = 0 then 0 else D.Dseq (i + 1) (r - 1)) - D.diagTail δ (i + 1) ∈
            F W D.gen₂ rank₂ (2 * δ) := by
          by_cases hr : r = 0
          · rw [ite_eq_left hr, D.diagTail_of_le (by omega), sub_zero]
            exact Submodule.zero_mem _
          · rw [ite_eq_right hr]
            exact (IH1 (r - 1)).2.2 δ (by omega)
        have hC : mode (W.Y (D.Jhat ⟨i, h⟩ ⟨i, h⟩)) (-1) (D.Dseq (i + 1) r) +
            (∑ j : Fin N, if i < j.val then
              mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (D.Dseq (j.val + 1) r) else 0) -
            D.Jhat ⟨i + δ, hiδ⟩ ⟨i, h⟩ ∈ F W D.gen₂ rank₂ (2 * δ) := by
          have eJ : D.Jhat ⟨i + δ, hiδ⟩ ⟨i, h⟩ =
              ∑ j : Fin N, if j.val = i + δ then D.Jhat j ⟨i, h⟩ else 0 := by
            rw [Finset.sum_eq_single (⟨i + δ, hiδ⟩ : Fin N)]
            · rw [ite_eq_left rfl]
            · intro j _ hj
              rw [ite_eq_right (fun h' => hj (Fin.ext h'))]
            · intro h'
              exact absurd (Finset.mem_univ _) h'
          rcases Nat.eq_zero_or_pos δ with h0 | h0
          · -- depth zero: the diagonal entry
            have e3 : (∑ j : Fin N, if i < j.val then
                mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (D.Dseq (j.val + 1) r) else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by
                split_ifs with hj
                · rw [(IHj j hj r).1 (by omega), map_zero]
                · rfl
            have e4 : (⟨i + δ, hiδ⟩ : Fin N) = ⟨i, h⟩ := Fin.ext (by
              simp only
              omega)
            rw [e3, (IH1 r).2.1 (by omega), (W.creation _).1, e4, add_zero, sub_self]
            exact Submodule.zero_mem _
          · have hCc : mode (W.Y (D.Jhat ⟨i, h⟩ ⟨i, h⟩)) (-1) (D.Dseq (i + 1) r) ∈
                F W D.gen₂ rank₂ (2 * δ) := by
              refine F_mono ?_ (mode_mem_F (D.gens₂ htr) (D.Jhat_mem_F₂ htr (le_refl _))
                (hD1 (δ - 1) (by omega)) (-1))
              simp only
              omega
            have hS : (∑ j : Fin N, if i < j.val then
                mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (D.Dseq (j.val + 1) r) else 0) -
                D.Jhat ⟨i + δ, hiδ⟩ ⟨i, h⟩ ∈ F W D.gen₂ rank₂ (2 * δ) := by
              rw [eJ, ← Finset.sum_sub_distrib]
              refine Submodule.sum_mem _ fun j _ => ?_
              by_cases hj : i < j.val
              · rw [ite_eq_left hj]
                rcases lt_trichotomy j.val (i + δ) with h5 | h5 | h5
                · rw [ite_eq_right (ne_of_lt h5), sub_zero]
                  have hle : (⟨i, h⟩ : Fin N) ≤ j := by
                    rw [Fin.le_def]
                    exact le_of_lt hj
                  refine F_mono ?_ (mode_mem_F (D.gens₂ htr) (D.Jhat_mem_F₂ htr hle)
                    (hDj j hj (δ - (j.val - i) - 1) (by omega)) (-1))
                  simp only
                  omega
                · rw [ite_eq_left h5, (IHj j hj r).2.1 (by omega), (W.creation _).1, sub_self]
                  exact Submodule.zero_mem _
                · rw [ite_eq_right (ne_of_gt h5), sub_zero, (IHj j hj r).1 (by omega), map_zero]
                  exact Submodule.zero_mem _
              · rw [ite_eq_right hj, ite_eq_right (by omega), sub_zero]
                exact Submodule.zero_mem _
            have h6 := Submodule.add_mem _ hCc hS
            rwa [← add_sub_assoc] at h6
        have e : D.Dseq i r - D.diagTail δ i =
            (ℓ + N - 1) • D.H.T (D.Dseq (i + 1) r) +
              ((if r = 0 then 0 else D.Dseq (i + 1) (r - 1)) - D.diagTail δ (i + 1)) +
              (mode (W.Y (D.Jhat ⟨i, h⟩ ⟨i, h⟩)) (-1) (D.Dseq (i + 1) r) +
                (∑ j : Fin N, if i < j.val then
                  mode (W.Y (D.Jhat j ⟨i, h⟩)) (-1) (D.Dseq (j.val + 1) r) else 0) -
                D.Jhat ⟨i + δ, hiδ⟩ ⟨i, h⟩) := by
          rw [hD, D.diagTail_succ hiδ h]
          abel
        rw [e]
        exact Submodule.add_mem _ (Submodule.add_mem _ hA hB) hC
    · have hD := D.Dseq_of_not_lt h r
      refine ⟨fun h1 => ?_, fun h2 => ?_, fun δ h3 => ?_⟩
      · rw [hD, ite_eq_right (by omega)]
      · rw [hD, ite_eq_left (by omega)]
      · omega

/-- **The closed generators**: the coefficient `Dseq 0 (N − 2 − d)` of the column determinant,
whose leading term is the hatted current of the diagonal of depth `d + 1`. -/
noncomputable def Wgen (d : Fin (N - 1)) : M := D.Dseq 0 (N - 2 - d.val)

theorem Q_Wgen (d : Fin (N - 1)) : D.Q 1 (D.Wgen d) = 0 := D.Q_Dseq_zero _

theorem Wgen_even (d : Fin (N - 1)) : D.Wgen d ∈ W.parity 0 := D.Dseq_even _ 0 rfl _

include htr in
/-- **A closed generator is a hatted generator up to lower rank.** -/
theorem Wgen_sub_mem (d : Fin (N - 1)) :
    D.Wgen d - D.gen₂ (Sp.p d) ∈ F W D.gen₂ rank₂ (2 * (d.val + 1)) := by
  have hd' := d.isLt
  have h := (D.Dseq_lead htr N 0 rfl (Nat.zero_le N) (N - 2 - d.val)).2.2 (d.val + 1) (by omega)
  rw [diagTail, hd_zero, sub_zero] at h
  exact h

include htr in
theorem lead_W_aux (d : Fin (N - 1)) (n : ℕ) :
    Lead W D.gen₂ rank₂ (mode (W.Y (D.Wgen d)) (-(n : ℤ) - 1)) (op W D.gen₂ (Sp.p d, n))
      (rank₂ (Sp.p d)) := by
  refine ⟨op_mem_Sh (Sp.p d, n), ?_⟩
  have e : mode (W.Y (D.Wgen d)) (-(n : ℤ) - 1) - op W D.gen₂ (Sp.p d, n) =
      mode (W.Y (D.Wgen d - D.gen₂ (Sp.p d))) (-(n : ℤ) - 1) := by
    rw [map_sub, mode_sub]
    rfl
  rw [e]
  have hlt : 2 * (d.val + 1) < rank₂ (Sp.p d) := by
    simp only [rank₂]
    omega
  exact Sh_le_Shlt hlt (mode_mem_Sh (D.gens₂ htr) (D.Wgen_sub_mem htr d) _)

/-- The creation mode of a closed generator of a slot. -/
noncomputable def slotW (ν : Slot3 N) : End ℂ M :=
  mode (W.Y (D.Wgen (ofLex ν).1)) (-((ofLex ν).2 : ℤ) - 1)

include htr in
/-- The creation modes of the closed generators have the leading terms of those of the hatted
generators `p̂_d`. -/
theorem lead_W (ν : Slot3 N) :
    Lead W D.gen₂ rank₂ (D.slotW ν) (slotP W D.gen₂ ν) (rkP rank₂ ν) :=
  D.lead_W_aux htr (ofLex ν).1 (ofLex ν).2

include htr in
theorem lead_QX_aux (γ : LRoot N) (n : ℕ) :
    (D.Q 1 * op W D.gen₂ (Sp.x γ, n) - op W D.gen₂ (Sp.x γ, n) * D.Q 1) -
      op W D.gen₂ (Sp.c γ, n) ∈ Shlt W D.gen₂ rank₂ (rank₂ (Sp.c γ)) := by
  have e : (D.Q 1 * op W D.gen₂ (Sp.x γ, n) - op W D.gen₂ (Sp.x γ, n) * D.Q 1) -
      op W D.gen₂ (Sp.c γ, n) =
      mode (W.Y (D.Q 1 (D.gen₂ (Sp.x γ)) - D.c γ.i γ.j)) (-(n : ℤ) - 1) := by
    refine LinearMap.ext fun y => ?_
    have hp : D.gen₂ (Sp.x γ) ∈ W.parity 0 := D.gen₂_par (Sp.x γ)
    have e1 : ∀ z, op W D.gen₂ (Sp.x γ, n) z =
        mode (W.Y (D.gen₂ (Sp.x γ))) (-(n : ℤ) - 1) z := fun _ => rfl
    have e2 : ∀ z, op W D.gen₂ (Sp.c γ, n) z = mode (W.Y (D.c γ.i γ.j)) (-(n : ℤ) - 1) z :=
      fun _ => rfl
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      e1, e1, e2, D.Q_mode_even 1 hp, map_sub, mode_sub, LinearMap.sub_apply]
    abel
  rw [e]
  exact mode_mem_Shlt (D.gens₂ htr) (D.Q_xhat_sub_c htr γ) _

include htr in
theorem comm_C_X_aux (γ : LRoot N) (n : ℕ) :
    op W D.gen₂ (Sp.c γ, n) * op W D.gen₂ (Sp.x γ, n) -
      op W D.gen₂ (Sp.x γ, n) * op W D.gen₂ (Sp.c γ, n) ∈
      Shlt W D.gen₂ rank₂ (rank₂ (Sp.c γ) + rank₂ (Sp.x γ)) := by
  intro ρ z hz
  have h := swap_mem (D.gens₂ htr) (D.strict₂ htr) (Sp.c γ, n) (Sp.x γ, n) hz
  have hk : koszul ((D.gens₂ htr).par (Sp.c γ, n).1) ((D.gens₂ htr).par (Sp.x γ, n).1) = 1 :=
    koszul_zero_right _
  rw [hk, one_smul] at h
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  exact h

theorem slotX_mem_Sh (l : Slot N) : slotX W D.gen₂ l ∈ Sh W D.gen₂ rank₂ (rkX rank₂ l) :=
  op_mem_Sh (Sp.x (ofLex l).1, (ofLex l).2)

theorem slotC_mem_Sh (l : Slot N) : slotC W D.gen₂ l ∈ Sh W D.gen₂ rank₂ (rkC rank₂ l) :=
  op_mem_Sh (Sp.c (ofLex l).1, (ofLex l).2)

include htr in
theorem lead_QX (l : Slot N) :
    (D.Q 1 * slotX W D.gen₂ l - slotX W D.gen₂ l * D.Q 1) - slotC W D.gen₂ l ∈
      Shlt W D.gen₂ rank₂ (rkC rank₂ l) :=
  D.lead_QX_aux htr (ofLex l).1 (ofLex l).2

include htr in
theorem comm_C_X (l : Slot N) :
    slotC W D.gen₂ l * slotX W D.gen₂ l - slotX W D.gen₂ l * slotC W D.gen₂ l ∈
      Shlt W D.gen₂ rank₂ (rkC rank₂ l + rkX rank₂ l) :=
  D.comm_C_X_aux htr (ofLex l).1 (ofLex l).2

include htr in
/-- The operators `x̂ᵏ` and `[Q, x̂ᵏ⁺¹] / (k + 1)` of a slot have the leading terms `x̂ᵏ` and
`x̂ᵏ c`. -/
theorem lead_deriv (l : Slot N) (t : ℕ × Fin 2) :
    Lead W D.gen₂ rank₂ (derivOp (D.Q 1) (slotX W D.gen₂) l t)
      (pairOp (slotX W D.gen₂) (slotC W D.gen₂) l t)
      (t.1 * rkX rank₂ l + t.2.val * rkC rank₂ l) :=
  Lead.derivOp D.slotX_mem_Sh D.slotC_mem_Sh (D.lead_QX htr) (D.comm_C_X htr) l t

include htr in
theorem lead_powW (ν : Slot3 N) (k : ℕ) :
    Lead W D.gen₂ rank₂ (powOp D.slotW ν k) (powOp (slotP W D.gen₂) ν k) (k * rkP rank₂ ν) :=
  Lead.powOp (D.lead_W htr) ν k

/-- The monomial in the creation modes of the closed generators. -/
noncomputable def wState (ω : Slot3 N →₀ ℕ) : M := sprod (powOp D.slotW) ω W.vacuum

/-- The monomial of the second Koszul basis. -/
noncomputable def koszulState₂ (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) : M :=
  sprod (derivOp (D.Q 1) (slotX W D.gen₂)) κ₂ (D.wState ω)

/-- The rank of a monomial in the hatted generators. -/
def hatRank (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) : ℕ :=
  pairRank (rkX rank₂) (rkC rank₂) κ₂ + powRank (rkP rank₂) ω

include htr in
/-- **A monomial of the second Koszul basis is the monomial in the hatted generators with the
same exponents, up to lower rank.** -/
theorem koszulState₂_sub_mem (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.koszulState₂ κ₂ ω - D.hatState κ₂ ω ∈ Flt W D.gen₂ rank₂ (hatRank κ₂ ω) := by
  have L₂ := Lead.sprod (W := W) (g := D.gen₂) (r := rank₂) (D.lead_deriv htr) κ₂
  have L₃ := Lead.sprod (W := W) (g := D.gen₂) (r := rank₂) (D.lead_powW htr) ω
  have h := (L₂.mul L₃).apply_sub_mem (vacuum_mem_F (W := W) (g := D.gen₂) (r := rank₂) 0)
  rw [Nat.zero_add, Module.End.mul_apply, Module.End.mul_apply] at h
  exact h

end Third

end Data

end VOA.DSSln
