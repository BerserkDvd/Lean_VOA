/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnMiura
import VOA.Core.SlotBlocks

/-!
# The Miura map intertwines the diagonal hatted currents with the bosons

On the span of the hatted monomials, the Miura map `DSSln.Data.miura` takes the modes of the
sums of diagonal hatted currents `Hd m = ∑_{t < m} Ĵ_tt` to the modes of the bosons with the
coefficients `thetaHd m` (`miura_Hd`), and the modes of `Ĵ_tt` to those of the boson
`N − 1 − t`, centred (`miura_Jhat_diag`).

* The creation modes of the sums `Hd (i + 1)`, `i < N − 1`, are the letters of the hatted
  monomials of depth zero, and they commute: inserting one in a monomial of depth zero gives the
  monomial with one more letter (`hatState_insert`, from `KoszulSlots.sprod_powOp_insert`), whose
  image is the product of the image of the monomial and the creation polynomial of the letter
  (`miura_slotX`).
* The other modes commute with the letters up to a multiple of the identity, which is the same
  for the bosons (`Hd_comm`, `oscθ_comm`, `sum_thetaHd_mul`); so they are intertwined on the
  monomials of depth zero, by induction on the letters, and on the others both sides vanish.

## Main declarations

* `KoszulSlots.sprod_powOp_insert` — inserting a letter in a product of commuting powers.
* `DSSln.Data.Hd`, `Hd_comm`, `sum_theta_mul`, `sum_thetaHd_mul` — the sums of diagonal hatted
  currents and their images.
* `DSSln.Data.hatState_insert`, `miura_slotX`, `miura_Hd`, `miura_Jhat_diag` — **the
  intertwining.**
-/

namespace VOA.KoszulSlots

open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Λ : Type*} [LinearOrder Λ]

/-- **Inserting a letter in a product of powers of commuting operators.** -/
theorem sprod_powOp_insert (A : Λ → End ℂ M) (P : Λ → Prop)
    (hcomm : ∀ l l', P l → P l' → A l * A l' = A l' * A l) :
    ∀ κ : Λ →₀ ℕ, (∀ l ∈ κ.support, P l) → ∀ a, P a →
      A a * sprod (powOp A) κ = sprod (powOp A) (κ + Finsupp.single a 1) := by
  intro κ
  induction κ using Finsupp.induction_on_min with
  | zero =>
    intro _ a _
    have h := sprod_single_add (powOp A) (a := a) (t := 1) (f := 0)
      (fun c hc => absurd hc (by rw [Finsupp.support_zero]; exact Finset.notMem_empty c))
      one_ne_zero
    rw [add_zero, sprod_zero, mul_one] at h
    rw [zero_add, sprod_zero, mul_one, h]
    exact (pow_one _).symm
  | single_add b k f hf hk ih =>
    intro hP a ha
    have hb : b ∈ (Finsupp.single b k + f).support := by
      rw [Finsupp.mem_support_iff, single_add_apply_self hf]
      exact hk
    have hPb : P b := hP b hb
    have hPf : ∀ l ∈ f.support, P l := fun l hl => hP l (by
      rw [Finsupp.mem_support_iff, single_add_apply_of_mem hf hl]
      exact Finsupp.mem_support_iff.mp hl)
    rw [sprod_single_add (powOp A) hf hk]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [add_comm, sprod_single_add (powOp A) (support_single_add_lt hf hab) one_ne_zero,
        sprod_single_add (powOp A) hf hk, show powOp A a 1 = A a from pow_one _]
    · have e : Finsupp.single a k + f + Finsupp.single a 1 = Finsupp.single a (k + 1) + f := by
        rw [add_right_comm, ← Finsupp.single_add]
      rw [e, sprod_single_add (powOp A) hf (Nat.succ_ne_zero k),
        show powOp A a (k + 1) = A a * powOp A a k from pow_succ' _ _, mul_assoc]
    · have hf' : ∀ c ∈ (f + Finsupp.single a 1).support, b < c := by
        intro c hc
        rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
        · exact hf c h
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
          exact hab
      rw [add_assoc, sprod_single_add (powOp A) hf' hk, ← ih hPf a ha,
        show powOp A b k = A b ^ k from rfl, ← mul_assoc, ← mul_assoc,
        ((Commute.pow_right (hcomm a b ha hPb) k)).eq]

end VOA.KoszulSlots

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc Sl2SemiInfinite HeisenbergN MvPolynomial

noncomputable section

variable {N : ℕ}

/-! ## §1  The images of the diagonal currents -/

theorem hd_zero_eq {A : Type*} [AddCommGroup A] (X : Fin N → Fin N → A) (m : ℕ) :
    hd X 0 m = ∑ t, if t.val < m then X t t else 0 := by
  rw [hd]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · refine if_congr ?_ rfl rfl
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  · intro s _ hs
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    exact hs (Fin.ext (by omega))
  · intro hr
    exact absurd (Finset.mem_univ r) hr

theorem sum_ind_mul (x y : Fin N) :
    ∑ a : Fin N, (if a = x then (1 : ℂ) else 0) * (if a = y then 1 else 0) =
      if x = y then 1 else 0 := by
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left rfl, one_mul]
  · intro b _ hb
    rw [ite_eq_right hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem sum_ind (x : Fin N) : ∑ a : Fin N, (if a = x then (1 : ℂ) else 0) = 1 := by
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]

theorem sum_theta_mul (t s : Fin N) : ∑ a, theta t a * theta s a = kd N t t s s := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos t).ne'
  have e : ∀ a : Fin N, theta t a * theta s a =
      (if a = Fin.rev t then (1 : ℂ) else 0) * (if a = Fin.rev s then 1 else 0) -
        (1 / N) * (if a = Fin.rev s then 1 else 0) - (1 / N) * (if a = Fin.rev t then 1 else 0) +
        (1 / N) * (1 / N) := by
    intro a
    unfold theta
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_ind_mul, sum_ind, sum_ind,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, kd]
  have e2 : (if Fin.rev t = Fin.rev s then (1 : ℂ) else 0) = if t = s then 1 else 0 :=
    if_congr Fin.rev_inj rfl rfl
  rw [e2]
  by_cases hts : t = s
  · rw [ite_eq_left hts, ite_eq_left ⟨hts, hts.symm⟩, ite_eq_left ⟨rfl, rfl⟩]
    field_simp
    ring
  · rw [ite_eq_right hts, ite_eq_right fun hh => hts hh.1, ite_eq_left ⟨rfl, rfl⟩]
    field_simp
    ring

theorem sum_thetaHd_mul (m m' : ℕ) :
    ∑ a : Fin N, thetaHd m a * thetaHd m' a =
      ∑ t : Fin N, ∑ s : Fin N, if t.val < m ∧ s.val < m' then kd N t t s s else 0 := by
  have e : ∀ a : Fin N, thetaHd m a * thetaHd m' a =
      ∑ t : Fin N, ∑ s : Fin N, if t.val < m ∧ s.val < m' then theta t a * theta s a else 0 := by
    intro a
    rw [thetaHd, thetaHd, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : t.val < m <;> by_cases h2 : s.val < m' <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : t.val < m ∧ s.val < m'
  · rw [ite_eq_left h, ← sum_theta_mul]
    exact Finset.sum_congr rfl fun a _ => ite_eq_left h
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right h

theorem thetaHd_zero (a : Fin N) : thetaHd 0 a = 0 := by
  simp [thetaHd]

theorem thetaHd_of_le {m : ℕ} (hm : N ≤ m) (a : Fin N) : thetaHd m a = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  have e : ∀ t : Fin N, (if t.val < m then theta t a else 0) = theta t a := fun t =>
    ite_eq_left (by omega)
  rw [thetaHd, Finset.sum_congr rfl fun t _ => e t]
  simp only [theta, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have e2 : ∑ t : Fin N, (if a = Fin.rev t then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single (Fin.rev a)]
    · rw [Fin.rev_rev, ite_eq_left rfl]
    · intro t _ ht
      rw [ite_eq_right]
      intro h
      exact ht (by rw [h, Fin.rev_rev])
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e2]
  field_simp
  ring

theorem theta_eq_sub (t : Fin N) (a : Fin N) :
    theta t a = thetaHd (t.val + 1) a - thetaHd t.val a := by
  rw [thetaHd, thetaHd, ← Finset.sum_sub_distrib, Finset.sum_eq_single t]
  · rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), sub_zero]
  · intro s _ hs
    by_cases h : s.val < t.val
    · rw [ite_eq_left (by omega), ite_eq_left h, sub_self]
    · rw [ite_eq_right (fun hh => hs (Fin.ext (by omega))), ite_eq_right h, sub_self]
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem oscθ_sub (κ : ℂ) (θ θ' : Fin N → ℂ) (m : ℤ) :
    oscθ κ (fun a => θ a - θ' a) m = oscθ κ θ m - oscθ κ θ' m := by
  simp only [oscθ, sub_smul, Finset.sum_sub_distrib]

theorem oscθ_zero (κ : ℂ) (m : ℤ) : oscθ κ (fun _ : Fin N => (0 : ℂ)) m = 0 := by
  simp only [oscθ, zero_smul, Finset.sum_const_zero]

/-- The commutator of two weighted sums of operators whose commutators are scalars. -/
theorem comm_wsum {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*} [Fintype ι]
    (A B : ι → End ℂ M) (w v : ι → ℂ) (c : ι → ι → ℂ)
    (h : ∀ t s x, A t (B s x) = B s (A t x) + c t s • x) (x : M) :
    (∑ t, w t • A t) ((∑ s, v s • B s) x) =
      (∑ s, v s • B s) ((∑ t, w t • A t) x) + (∑ t, ∑ s, w t * v s * c t s) • x := by
  have e1 : ∀ y : M, (∑ t, w t • A t) y = ∑ t, w t • A t y := fun y => by
    rw [LinearMap.sum_apply]
    rfl
  have e2 : ∀ y : M, (∑ s, v s • B s) y = ∑ s, v s • B s y := fun y => by
    rw [LinearMap.sum_apply]
    rfl
  rw [e2, e1, e1, e2]
  simp only [map_sum, map_smul, h, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [smul_comm]
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, smul_smul]

/-- The creation polynomial of the image of the letter of a slot of a root of height one. -/
def xpoly (l : Slot N) : FockN N := bpoly (thetaHd ((ofLex l).1.i.val + 1)) (ofLex l).2

theorem muState_eq (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    muState κ₂ ω = if hatDepth κ₂ ω = 0 then κ₂.prod (fun l t => xpoly l ^ t.1) else 0 := rfl

/-- The indicator of the first `m` indices. -/
def ind (m : ℕ) (t : Fin N) : ℂ := if t.val < m then 1 else 0

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- The sum `∑_{t < m} Ĵ_tt` of diagonal hatted currents. -/
abbrev Hd (m : ℕ) : M := hd D.Jhat 0 m

theorem Hd_eq_sum (m : ℕ) : D.Hd m = ∑ t, ind m t • D.Jhat t t := by
  rw [Hd, hd_zero_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t.val < m
  · rw [ite_eq_left h, ind, ite_eq_left h, one_smul]
  · rw [ite_eq_right h, ind, ite_eq_right h, zero_smul]

theorem mode_Hd (m : ℕ) (p : ℤ) :
    mode (W.Y (D.Hd m)) p = ∑ t, ind m t • mode (W.Y (D.Jhat t t)) p := by
  rw [Hd_eq_sum, map_sum, mode_finset_sum]
  simp only [map_smul, mode_smul]

/-- **The commutator of the modes of two sums of diagonal hatted currents** is a multiple of the
identity. -/
theorem Hd_comm (m m' : ℕ) (p q : ℤ) (x : M) :
    mode (W.Y (D.Hd m)) p (mode (W.Y (D.Hd m')) q x) =
      mode (W.Y (D.Hd m')) q (mode (W.Y (D.Hd m)) p x) +
        (if p + q = 0 then (p : ℂ) * ((ℓ + N) *
          ∑ t : Fin N, ∑ s : Fin N, if t.val < m ∧ s.val < m' then kd N t t s s else 0)
          else 0) • x := by
  have h1 : ∀ (t s : Fin N) (y : M), mode (W.Y (D.Jhat t t)) p (mode (W.Y (D.Jhat s s)) q y) =
      mode (W.Y (D.Jhat s s)) q (mode (W.Y (D.Jhat t t)) p y) +
        (if p + q = 0 then (p : ℂ) * ((ℓ + N) * kd N t t s s) else 0) • y := by
    intro t s y
    rw [D.comm_Jhat_Jhat le_rfl le_rfl p q y]
    have e : ((if t = s then D.Jhat t s else 0) - (if s = t then D.Jhat s t else 0)) = 0 := by
      by_cases h : t = s
      · subst h
        rw [sub_self]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sub_self]
    rw [e, map_zero, mode_zero, LinearMap.zero_apply, add_zero]
  rw [D.mode_Hd m p, D.mode_Hd m' q, comm_wsum _ _ _ _ _ h1 x]
  congr 2
  by_cases hpq : p + q = 0
  · simp only [ite_eq_left hpq]
    rw [Finset.mul_sum (a := (ℓ + N : ℂ)), Finset.mul_sum (a := (p : ℂ))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum (a := (ℓ + N : ℂ)), Finset.mul_sum (a := (p : ℂ))]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : t.val < m ∧ s.val < m'
    · rw [ite_eq_left h, ind, ind, ite_eq_left h.1, ite_eq_left h.2]
      ring
    · rw [ite_eq_right h, mul_zero, mul_zero, ind, ind]
      by_cases h' : t.val < m
      · rw [ite_eq_left h', ite_eq_right fun hh => h ⟨h', hh⟩, mul_zero, zero_mul]
      · rw [ite_eq_right h', zero_mul, zero_mul]
  · simp only [ite_eq_right hpq, mul_zero, Finset.sum_const_zero]

/-! ## §2  Inserting a letter in a monomial of depth zero -/

theorem gen₂_x_of_ht {γ : LRoot N} (h : γ.ht = 1) : D.gen₂ (Sp.x γ) = D.Hd (γ.i.val + 1) := by
  change hd D.Jhat (γ.ht - 1) (γ.i.val + 1) = _
  rw [h]

theorem slotX_cartan {l : Slot N} (h : (ofLex l).1.ht = 1) :
    slotX W D.gen₂ l =
      mode (W.Y (D.Hd ((ofLex l).1.i.val + 1))) (-((ofLex l).2 : ℤ) - 1) := by
  change mode (W.Y (D.gen₂ (Sp.x (ofLex l).1))) _ = _
  rw [D.gen₂_x_of_ht h]

/-- The creation modes of the sums of diagonal hatted currents commute. -/
theorem slotX_comm {l l' : Slot N} (h : (ofLex l).1.ht = 1) (h' : (ofLex l').1.ht = 1) :
    slotX W D.gen₂ l * slotX W D.gen₂ l' = slotX W D.gen₂ l' * slotX W D.gen₂ l := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, D.slotX_cartan h, D.slotX_cartan h',
    D.Hd_comm, ite_eq_right (by omega), zero_smul, add_zero]

theorem hatDepth_eq_zero_of {κ₂ : Slot N →₀ ℕ × Fin 2}
    (h : ∀ l ∈ κ₂.support, (κ₂ l).2 = 0 ∧ (κ₂ l).1 * ((ofLex l).1.ht - 1) = 0) :
    hatDepth κ₂ 0 = 0 := by
  rw [hatDepth, powRank_zero, add_zero, pairRank]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨h1, h2⟩ := h l hl
  simp only [rkX, rkC, depthSp, h1, Fin.val_zero, zero_mul, add_zero]
  exact h2

theorem ht_of_depth_zero {κ₂ : Slot N →₀ ℕ × Fin 2} (h0 : hatDepth κ₂ 0 = 0) {l : Slot N}
    (hl : l ∈ κ₂.support) : (ofLex l).1.ht = 1 ∧ (κ₂ l).2 = 0 := by
  obtain ⟨-, hκ⟩ := hatDepth_eq_zero h0
  obtain ⟨h1, h2⟩ := hκ l hl
  refine ⟨?_, h1⟩
  have hne : κ₂ l ≠ 0 := Finsupp.mem_support_iff.mp hl
  have hk : (κ₂ l).1 ≠ 0 := fun hk => hne (Prod.ext hk h1)
  have hpos := (ofLex l).1.ht_pos
  rcases Nat.mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hk
  · omega

/-- A monomial without ghosts is a product of powers of creation modes. -/
theorem hatState_eq_powOp {κ₂ : Slot N →₀ ℕ × Fin 2} (hε : ∀ l ∈ κ₂.support, (κ₂ l).2 = 0) :
    D.hatState κ₂ 0 =
      sprod (powOp (slotX W D.gen₂)) (κ₂.mapRange Prod.fst rfl) W.vacuum := by
  rw [hatState, sprod_zero, Module.End.one_apply,
    ← sprod_mapRange Prod.fst rfl (fun _ _ => rfl) (powOp_zero (slotX W D.gen₂)) κ₂]
  congr 1
  refine sprod_congr κ₂ fun l hl => ?_
  change slotX W D.gen₂ l ^ (κ₂ l).1 * slotC W D.gen₂ l ^ (κ₂ l).2.val =
    slotX W D.gen₂ l ^ (κ₂ l).1
  rw [hε l hl, Fin.val_zero, pow_zero, mul_one]

theorem insert_snd {κ₂ : Slot N →₀ ℕ × Fin 2} (hε : ∀ l ∈ κ₂.support, (κ₂ l).2 = 0)
    (l l' : Slot N) : ((κ₂ + Finsupp.single l ((1, 0) : ℕ × Fin 2)) l').2 = 0 := by
  rw [Finsupp.add_apply, Prod.snd_add, Finsupp.single_apply]
  have h1 : (κ₂ l').2 = 0 := by
    by_cases hl' : l' ∈ κ₂.support
    · exact hε l' hl'
    · rw [Finsupp.notMem_support_iff.mp hl']
      rfl
  rw [h1, zero_add]
  split_ifs <;> rfl

theorem insert_depth {κ₂ : Slot N →₀ ℕ × Fin 2} (h0 : hatDepth κ₂ 0 = 0) {l : Slot N}
    (hl : (ofLex l).1.ht = 1) : hatDepth (κ₂ + Finsupp.single l ((1, 0) : ℕ × Fin 2)) 0 = 0 := by
  have hε : ∀ l' ∈ κ₂.support, (κ₂ l').2 = 0 := fun l' hl' => (ht_of_depth_zero h0 hl').2
  refine hatDepth_eq_zero_of fun l' hl' => ⟨insert_snd hε l l', ?_⟩
  by_cases h : l' = l
  · subst h
    rw [hl, Nat.sub_self, mul_zero]
  · rw [Finsupp.add_apply, Prod.fst_add, Finsupp.single_apply, ite_eq_right (Ne.symm h)]
    by_cases hm : l' ∈ κ₂.support
    · rw [(ht_of_depth_zero h0 hm).1, Nat.sub_self, mul_zero]
    · rw [Finsupp.notMem_support_iff.mp hm]
      simp

/-- **Inserting a creation mode of a sum of diagonal hatted currents in a monomial of depth
zero** gives the monomial with one more letter. -/
theorem hatState_insert {κ₂ : Slot N →₀ ℕ × Fin 2} (h0 : hatDepth κ₂ 0 = 0) {l : Slot N}
    (hl : (ofLex l).1.ht = 1) :
    slotX W D.gen₂ l (D.hatState κ₂ 0) =
      D.hatState (κ₂ + Finsupp.single l ((1, 0) : ℕ × Fin 2)) 0 := by
  have hε : ∀ l' ∈ κ₂.support, (κ₂ l').2 = 0 := fun l' hl' => (ht_of_depth_zero h0 hl').2
  have hε' : ∀ l' ∈ (κ₂ + Finsupp.single l ((1, 0) : ℕ × Fin 2)).support,
      ((κ₂ + Finsupp.single l ((1, 0) : ℕ × Fin 2)) l').2 = 0 := fun l' _ => insert_snd hε l l'
  have hP : ∀ l' ∈ (κ₂.mapRange Prod.fst rfl).support, (ofLex l').1.ht = 1 := fun l' hl' =>
    (ht_of_depth_zero h0 (Finsupp.support_mapRange hl')).1
  rw [D.hatState_eq_powOp hε, D.hatState_eq_powOp hε', ← Module.End.mul_apply,
    sprod_powOp_insert (slotX W D.gen₂) (fun l => (ofLex l).1.ht = 1)
      (fun a b ha hb => D.slotX_comm ha hb) _ hP l hl,
    Finsupp.mapRange_add (fun _ _ => rfl), Finsupp.mapRange_single]

theorem muState_insert {κ₂ : Slot N →₀ ℕ × Fin 2} (h0 : hatDepth κ₂ 0 = 0) {l : Slot N}
    (hl : (ofLex l).1.ht = 1) :
    muState (κ₂ + Finsupp.single l ((1, 0) : ℕ × Fin 2)) 0 = xpoly l * muState κ₂ 0 := by
  rw [muState_eq, muState_eq, ite_eq_left (insert_depth h0 hl), ite_eq_left h0]
  have hz : ∀ l' : Slot N, xpoly l' ^ (0 : ℕ × Fin 2).1 = 1 :=
    fun l' => by rw [Prod.fst_zero, pow_zero]
  have ha : ∀ (l' : Slot N) (b₁ b₂ : ℕ × Fin 2),
      xpoly l' ^ (b₁ + b₂).1 = xpoly l' ^ b₁.1 * xpoly l' ^ b₂.1 :=
    fun l' b₁ b₂ => by rw [Prod.fst_add, pow_add]
  rw [Finsupp.prod_add_index' (f := κ₂) (g := Finsupp.single l ((1, 0) : ℕ × Fin 2))
      (h := fun l (t : ℕ × Fin 2) => xpoly l ^ t.1) hz ha,
    Finsupp.prod_single_index (h := fun l (t : ℕ × Fin 2) => xpoly l ^ t.1) (hz l), mul_comm]
  congr 1
  exact pow_one _

/-! ## §3  The creation modes -/

/-- **The Miura map intertwines the creation modes of the sums of diagonal hatted currents** with
the multiplication by the creation polynomials of their images. -/
theorem miura_slotX (hF : D.Free) {l : Slot N} (hl : (ofLex l).1.ht = 1) {v : M}
    (hv : v ∈ D.hatSpan) :
    D.miura hF (slotX W D.gen₂ l v) = xpoly l * D.miura hF v := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨κ₂, ω⟩, rfl⟩ := hz
    by_cases hd : hatDepth κ₂ ω = 0
    · obtain ⟨rfl, -⟩ := hatDepth_eq_zero hd
      rw [D.hatState_insert hd hl, D.miura_hatState, D.miura_hatState, muState_insert hd hl]
    · have hmem : slotX W D.gen₂ l (D.hatState κ₂ ω) ∈ D.hatSpan :=
        D.mode_mem_hatSpan hF (D.gen₂_mem_hatSpan hF _) (D.hatState_mem κ₂ ω) _
      rw [D.miura_hatState, muState, ite_eq_right hd, mul_zero]
      refine D.miura_eq_zero_of_eigen hF hmem (δ := (hatDepth κ₂ ω : ℂ))
        (Nat.cast_ne_zero.mpr hd) ?_
      have h := (D.shift_op (Sp.x (ofLex l).1, (ofLex l).2)).apply_eigen (D.Dρ_hatState κ₂ ω)
      change D.Dρ (slotX W D.gen₂ l (D.hatState κ₂ ω)) = _
      refine h.trans ?_
      congr 1
      change (hatDepth κ₂ ω : ℂ) + (((ofLex l).1.ht - 1 : ℕ) : ℂ) = _
      rw [hl, Nat.sub_self, Nat.cast_zero, add_zero]
  | zero => rw [map_zero, map_zero, mul_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add, mul_add]
  | smul c y _ hy => rw [map_smul, map_smul, hy, map_smul, mul_smul_comm]

/-! ## §4  The other modes -/

theorem Hd_mem_hatSpan (hF : D.Free) (m : ℕ) : D.Hd m ∈ D.hatSpan := by
  rw [Hd_eq_sum]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (D.Jhat_mem_hatSpan hF le_rfl)

theorem hatState_zero : D.hatState 0 0 = W.vacuum := by
  rw [hatState, sprod_zero, sprod_zero]
  rfl

theorem vacuum_mem_hatSpan : W.vacuum ∈ D.hatSpan := by
  rw [← D.hatState_zero]
  exact D.hatState_mem 0 0

theorem miura_vacuum (hF : D.Free) : D.miura hF W.vacuum = 1 := by
  rw [← D.hatState_zero, D.miura_hatState, muState_eq, ite_eq_left (by simp [hatDepth]),
    Finsupp.prod_zero_index]

/-- The Miura map intertwines at a vector the nonnegative modes of the sums of diagonal hatted
currents. -/
def AnnInt (hF : D.Free) (v : M) : Prop :=
  ∀ (m : ℕ) (p : ℤ), 0 ≤ p →
    D.miura hF (mode (W.Y (D.Hd m)) p v) = oscθ (ℓ + N) (thetaHd m) p (D.miura hF v)

theorem annInt_vacuum (hF : D.Free) : D.AnnInt hF W.vacuum := by
  intro m p hp
  rw [(W.creation _).2 p hp, map_zero, D.miura_vacuum hF, oscθ_vacuum _ _ hp]

/-- **Adding a letter preserves the intertwining**: the commutators agree. -/
theorem annInt_slotX (hF : D.Free) {l : Slot N} (hl : (ofLex l).1.ht = 1) {w : M}
    (hw : w ∈ D.hatSpan) (hP : D.AnnInt hF w) : D.AnnInt hF (slotX W D.gen₂ l w) := by
  intro m p hp
  have hX := D.slotX_cartan hl
  have hmem : mode (W.Y (D.Hd m)) p w ∈ D.hatSpan :=
    D.mode_mem_hatSpan hF (D.Hd_mem_hatSpan hF m) hw p
  have e1 : ∀ P : FockN N, xpoly l * P =
      oscθ (ℓ + N) (thetaHd ((ofLex l).1.i.val + 1)) (-((ofLex l).2 : ℤ) - 1) P :=
    fun P => (oscθ_creation _ _ _ P).symm
  rw [hX, D.Hd_comm m _ p _ w, map_add, map_smul, ← hX, D.miura_slotX hF hl hmem, hP m p hp,
    D.miura_slotX hF hl hw, e1, e1,
    oscθ_comm (ℓ + N) (thetaHd m) (thetaHd ((ofLex l).1.i.val + 1)) p, sum_thetaHd_mul]
  congr 2
  split_ifs
  · ring
  · rfl

theorem annInt_pow (hF : D.Free) {l : Slot N} (hl : (ofLex l).1.ht = 1) {w : M}
    (hw : w ∈ D.hatSpan) (hP : D.AnnInt hF w) :
    ∀ k : ℕ, D.AnnInt hF ((slotX W D.gen₂ l ^ k) w) ∧ (slotX W D.gen₂ l ^ k) w ∈ D.hatSpan
  | 0 => ⟨hP, hw⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := annInt_pow hF hl hw hP k
    rw [pow_succ', Module.End.mul_apply]
    exact ⟨D.annInt_slotX hF hl h2 h1,
      D.mode_mem_hatSpan hF (D.gen₂_mem_hatSpan hF _) h2 _⟩

/-- The monomials of depth zero satisfy the intertwining. -/
theorem annInt_depth_zero (hF : D.Free) :
    ∀ κ₂ : Slot N →₀ ℕ × Fin 2, hatDepth κ₂ 0 = 0 → D.AnnInt hF (D.hatState κ₂ 0) := by
  intro κ₂
  induction κ₂ using Finsupp.induction_on_min with
  | zero =>
    intro _
    rw [D.hatState_zero]
    exact D.annInt_vacuum hF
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
    exact (D.annInt_pow hF hht (D.hatState_mem f 0) (ih hf0) t.1).1

/-- **The Miura map intertwines the nonnegative modes of the sums of diagonal hatted
currents.** -/
theorem miura_Hd_nonneg (hF : D.Free) (m : ℕ) {p : ℤ} (hp : 0 ≤ p) {v : M}
    (hv : v ∈ D.hatSpan) :
    D.miura hF (mode (W.Y (D.Hd m)) p v) = oscθ (ℓ + N) (thetaHd m) p (D.miura hF v) := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨κ₂, ω⟩, rfl⟩ := hz
    by_cases hd : hatDepth κ₂ ω = 0
    · obtain ⟨rfl, -⟩ := hatDepth_eq_zero hd
      exact D.annInt_depth_zero hF κ₂ hd m p hp
    · have hmem : mode (W.Y (D.Hd m)) p (D.hatState κ₂ ω) ∈ D.hatSpan :=
        D.mode_mem_hatSpan hF (D.Hd_mem_hatSpan hF m) (D.hatState_mem κ₂ ω) p
      change D.miura hF (mode (W.Y (D.Hd m)) p (D.hatState κ₂ ω)) =
        oscθ (ℓ + N) (thetaHd m) p (D.miura hF (D.hatState κ₂ ω))
      rw [D.miura_hatState, muState, ite_eq_right hd, map_zero]
      refine D.miura_eq_zero_of_eigen hF hmem (δ := (hatDepth κ₂ ω : ℂ))
        (Nat.cast_ne_zero.mpr hd) ?_
      have h := (D.shift_hd 0 m p).apply_eigen (D.Dρ_hatState κ₂ ω)
      rw [Nat.cast_zero, add_zero] at h
      exact h
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  | smul c y _ hy => rw [map_smul, map_smul, hy, map_smul, map_smul]

theorem Hd_zero_state : D.Hd 0 = 0 := hd_zero _ 0

theorem Hd_of_le (hF : D.Free) {m : ℕ} (hm : N ≤ m) : D.Hd m = 0 := by
  rw [Hd, hd_eq_of_le D.Jhat (by omega : N ≤ m + 0), hd_diag, D.sum_Jhat_diag hF.trace]

/-- **The Miura map intertwines the creation modes of the sums of diagonal hatted
currents.** -/
theorem miura_Hd_neg (hF : D.Free) (m n : ℕ) {v : M} (hv : v ∈ D.hatSpan) :
    D.miura hF (mode (W.Y (D.Hd m)) (-(n : ℤ) - 1) v) =
      oscθ (ℓ + N) (thetaHd m) (-(n : ℤ) - 1) (D.miura hF v) := by
  by_cases h0 : m = 0
  · subst h0
    have e : thetaHd (N := N) 0 = fun _ => 0 := funext thetaHd_zero
    rw [D.Hd_zero_state, map_zero, mode_zero, LinearMap.zero_apply, map_zero, e, oscθ_zero,
      LinearMap.zero_apply]
  by_cases hN : N ≤ m
  · have e : thetaHd (N := N) m = fun _ => 0 := funext (thetaHd_of_le hN)
    rw [D.Hd_of_le hF hN, map_zero, mode_zero, LinearMap.zero_apply, map_zero, e, oscθ_zero,
      LinearMap.zero_apply]
  · have hi : m - 1 < N := by omega
    have hj : m < N := by omega
    have hij : (⟨m - 1, hi⟩ : Fin N) < ⟨m, hj⟩ := by
      rw [Fin.lt_def]
      simp only
      omega
    set γ := LRoot.mk' ⟨m - 1, hi⟩ ⟨m, hj⟩ hij with hγ
    have hht : γ.ht = 1 := by
      rw [hγ, LRoot.ht]
      simp only [LRoot.mk'_i, LRoot.mk'_j]
      omega
    have him : γ.i.val + 1 = m := by
      rw [hγ, LRoot.mk'_i]
      simp only
      omega
    have hl : (ofLex (toLex (γ, n))).1.ht = 1 := hht
    have h := D.miura_slotX hF hl hv
    rw [D.slotX_cartan hl] at h
    change D.miura hF (mode (W.Y (D.Hd (γ.i.val + 1))) (-(n : ℤ) - 1) v) =
      bpoly (thetaHd (γ.i.val + 1)) n * D.miura hF v at h
    rw [him] at h
    rw [h, oscθ_creation]

/-- **The Miura map intertwines the modes of the sums of diagonal hatted currents** with those
of the bosons. -/
theorem miura_Hd (hF : D.Free) (m : ℕ) (p : ℤ) {v : M} (hv : v ∈ D.hatSpan) :
    D.miura hF (mode (W.Y (D.Hd m)) p v) = oscθ (ℓ + N) (thetaHd m) p (D.miura hF v) := by
  rcases le_or_gt 0 p with hp | hp
  · exact D.miura_Hd_nonneg hF m hp hv
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -(n : ℤ) - 1 := ⟨(-p - 1).toNat, by omega⟩
    exact D.miura_Hd_neg hF m n hv

/-- **The Miura map intertwines the modes of the diagonal hatted current `Ĵ_tt`** with those of
the boson `N − 1 − t`, centred. -/
theorem miura_Jhat_diag (hF : D.Free) (t : Fin N) (p : ℤ) {v : M} (hv : v ∈ D.hatSpan) :
    D.miura hF (mode (W.Y (D.Jhat t t)) p v) = oscθ (ℓ + N) (theta t) p (D.miura hF v) := by
  have e : D.Jhat t t = D.Hd (t.val + 1) - D.Hd t.val := by
    have h := hd_sub D.Jhat (le_refl t)
    rw [Nat.sub_self] at h
    exact h
  have e2 : theta t = fun a => thetaHd (t.val + 1) a - thetaHd t.val a := funext (theta_eq_sub t)
  rw [e, map_sub, mode_sub, LinearMap.sub_apply, map_sub, D.miura_Hd hF _ p hv,
    D.miura_Hd hF _ p hv, e2, oscθ_sub, LinearMap.sub_apply]

end Data

end

end VOA.DSSln
