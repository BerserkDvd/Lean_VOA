/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.CrossingIdentity
import VOA.SphereCorrelators.SphereCorrelator

/-!
# Crossing symmetry: exchanging the first two insertions

The recursion that defines the correlation functions singles out the first insertion.  This file
proves that the first two insertions can be exchanged,

  `⟨u(z₀) v(z₁) w₂(z₂) ⋯⟩ = ε(u, v) ⟨v(z₁) u(z₀) w₂(z₂) ⋯⟩`,

which is the step that carries the content of the symmetry under all permutations, proved in
`SphereCorrelators.Permutation`.

Two steps of the recursion express either side through the correlation functions of the remaining
insertions, as a sum of six terms.  Four of them match one by one, by the symmetry of `ω`
(`VacuumFunctional.map_smul_symm_nat`).  In the other two the modes of `u` and `v` act on the
remaining insertions.  If they act on different insertions they commute up to the sign; if they act
on the same insertion, or on each other, the identity is `crossing_local_identity`.

## Main declarations

* `sphereCorr_swap_01` — **the first two insertions can be exchanged.**  The other insertions are
  arbitrary.
-/

open scoped BigOperators

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} {n : ℕ}

/-! ## Two steps of the recursion -/

/-- The correlation functions of `n` states, as functions of the variables `z₂, …, z_{n+1}`. -/
private noncomputable def shiftTwo (ω : VacuumFunctional V) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat (n + 2)) :=
  ((shift0 (n + 1)).toLinearMap ∘ₗ (shift0 n).toLinearMap).compMultilinearMap (sphereCorr ω n)

private theorem shiftTwo_apply (ω : VacuumFunctional V) (w : Fin n → 𝒱) :
    shiftTwo ω n w = shift0 (n + 1) (shift0 n (sphereCorr ω n w)) := rfl

private theorem swap_succ_succ (k : Fin n) :
    Equiv.swap (0 : Fin (n + 2)) 1 k.succ.succ = k.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k.succ)
    fun h => Fin.succ_ne_zero k (Fin.succ_injective (n + 1) h)

/-- The exchange of `z₀` and `z₁` does not affect the functions of the other variables. -/
private theorem permAct_shiftTwo (ω : VacuumFunctional V) (w : Fin n → 𝒱) :
    permAct (Equiv.swap (0 : Fin (n + 2)) 1) (shiftTwo ω n w) = shiftTwo ω n w := by
  have hcomp : ((permAct (Equiv.swap (0 : Fin (n + 2)) 1)).comp (shift0 (n + 1))).comp (shift0 n) =
      (shift0 (n + 1)).comp (shift0 n) := by
    rw [permAct, shift0, shift0, renameRat_comp, renameRat_comp, renameRat_comp]
    refine congrArg renameRat (Function.Embedding.ext fun k => ?_)
    exact swap_succ_succ k
  exact congrArg (fun f => f (sphereCorr ω n w)) hcomp

/-- One step of the recursion for the second insertion. -/
private theorem shift0_sphereCorr_cons (ω : VacuumFunctional V) {q : ZMod 2} {b : 𝒱}
    (hb : b ∈ V.parity q) (w : Fin n → 𝒱) {N : ℕ}
    (hN : ∀ k, ∀ s : ℕ, N ≤ s → V.smul b (s : ℤ) (w k) = 0) :
    shift0 (n + 1) (sphereCorr ω (n + 1) (Fin.cons b w)) =
      ω b • shiftTwo ω n w + ∑ k, ∑ s ∈ Finset.range N,
        zPole (n + 2) 1 k.succ.succ s * shiftTwo ω n (modeAt V q b k s w) := by
  rw [sphereCorr_succ_range ω (v := Fin.cons b w) hb hN, map_add, map_smul, map_sum]
  simp only [map_sum, map_mul, shift0_zPole]
  rfl

/-- If the products of `b` with `w k` and with `a₍ₘ₎ (w k)` vanish from order `N` on, so do the
products of `b` with the entries of `modeAt V p a k m w`. -/
private theorem smul_modeAt_eq_zero {p q : ZMod 2} {a b : 𝒱} (hb : b ∈ V.parity q)
    {w : Fin n → 𝒱} {k : Fin n} {m s : ℤ} (hbw : ∀ l, V.smul b s (w l) = 0)
    (hbaw : V.smul b s (V.smul a m (w k)) = 0) (l : Fin n) :
    V.smul b s (modeAt V p a k m w l) = 0 := by
  rcases lt_trichotomy l k with h | rfl | h
  · have hk := koszulOp_smul V hb p s (w l)
    rw [hbw, map_zero] at hk
    rw [modeAt_lt V p a h]
    exact (smul_eq_zero.mp hk.symm).resolve_left (koszul_ne_zero p q)
  · rw [modeAt_self, hbaw]
  · rw [modeAt_gt V p a h, hbw]

/-- Two steps of the recursion, for the first two insertions.  Here `N` bounds the order of all
poles that occur. -/
private theorem sphereCorr_cons_cons (ω : VacuumFunctional V) {p q : ZMod 2} {a b : 𝒱}
    (ha : a ∈ V.parity p) (hb : b ∈ V.parity q) (w : Fin n → 𝒱) {N : ℕ}
    (hab : ∀ m : ℕ, N ≤ m → V.smul a (m : ℤ) b = 0)
    (haw : ∀ k, ∀ m : ℕ, N ≤ m → V.smul a (m : ℤ) (w k) = 0)
    (hbw : ∀ k, ∀ s : ℕ, N ≤ s → V.smul b (s : ℤ) (w k) = 0)
    (habw : ∀ k, ∀ m s : ℕ, N ≤ s → V.smul (V.smul a (m : ℤ) b) (s : ℤ) (w k) = 0)
    (hbaw : ∀ k, ∀ m s : ℕ, N ≤ s → V.smul b (s : ℤ) (V.smul a (m : ℤ) (w k)) = 0) :
    sphereCorr ω (n + 2) (Fin.cons a (Fin.cons b w)) =
      (ω a * ω b) • shiftTwo ω n w +
      ω a • ∑ k, ∑ s ∈ Finset.range N,
        zPole (n + 2) 1 k.succ.succ s * shiftTwo ω n (modeAt V q b k s w) +
      (∑ m ∈ Finset.range N, ω (V.smul a (m : ℤ) b) • zPole (n + 2) 0 1 m) * shiftTwo ω n w +
      ∑ k, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 1 m * zPole (n + 2) 1 k.succ.succ s *
          shiftTwo ω n (modeAt V (p + q) (V.smul a (m : ℤ) b) k s w) +
      (koszul p q * ω b) • ∑ k, ∑ m ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * shiftTwo ω n (modeAt V p a k m w) +
      koszul p q • ∑ k, ∑ l, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
          shiftTwo ω n (modeAt V q b l s (modeAt V p a k m w)) := by
  -- The poles of `a` at `z₁`.
  have h1 : ∑ m ∈ Finset.range N, zPole (n + 2) 0 1 m *
        shift0 (n + 1) (sphereCorr ω (n + 1) (modeAt V p a 0 m (Fin.cons b w))) =
      (∑ m ∈ Finset.range N, ω (V.smul a (m : ℤ) b) • zPole (n + 2) 0 1 m) * shiftTwo ω n w +
      ∑ k, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 1 m * zPole (n + 2) 1 k.succ.succ s *
          shiftTwo ω n (modeAt V (p + q) (V.smul a (m : ℤ) b) k s w) := by
    rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [modeAt_cons_zero, shift0_sphereCorr_cons ω (V.smul_mem_parity ha hb m) w
      fun k s => habw k m s, mul_add, mul_smul_comm, smul_mul_assoc, Finset.mul_sum]
    simp only [Finset.mul_sum, mul_assoc]
  -- The poles of `a` at the other points.
  have h2 : ∀ k : Fin n, ∑ m ∈ Finset.range N, zPole (n + 2) 0 k.succ.succ m *
        shift0 (n + 1) (sphereCorr ω (n + 1) (modeAt V p a k.succ m (Fin.cons b w))) =
      (koszul p q * ω b) • ∑ m ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * shiftTwo ω n (modeAt V p a k m w) +
      koszul p q • ∑ l, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
          shiftTwo ω n (modeAt V q b l s (modeAt V p a k m w)) := by
    intro k
    rw [Finset.sum_comm, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [modeAt_cons_succ, V.toParityGrading.koszulOp_homog p hb, (sphereCorr ω (n + 1)).cons_smul,
      map_smul, shift0_sphereCorr_cons ω hb _ fun l s hs =>
        smul_modeAt_eq_zero hb (fun l => hbw l s hs) (hbaw k m s hs) l,
      mul_smul_comm, mul_add, smul_add, mul_smul_comm, smul_smul, Finset.mul_sum]
    simp only [Finset.mul_sum, mul_assoc]
  rw [sphereCorr_succ_range ω (v := Fin.cons a (Fin.cons b w)) ha (N := N) (Fin.cases hab haw),
    Fin.sum_univ_succ]
  refine (congrArg₂ (· + ·) (congrArg (ω a • ·) (shift0_sphereCorr_cons ω hb w hbw))
    (congrArg₂ (· + ·) h1 (Finset.sum_congr rfl fun k _ => h2 k))).trans ?_
  rw [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  abel

/-! ## The exchange -/

/-- The terms in which the modes of both states act on the remaining insertions. -/
private theorem swap_modes (S : MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat (n + 2)))
    {p q : ZMod 2} {u v : 𝒱} (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (w : Fin n → 𝒱) {N : ℕ}
    (huv : ∀ k, IsPoleBound V u v (w k) N) (hvu : ∀ k, IsPoleBound V v u (w k) N) :
    ∑ k, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 1 m * zPole (n + 2) 1 k.succ.succ s *
          S (modeAt V (p + q) (V.smul u (m : ℤ) v) k s w) +
      koszul p q • ∑ k, ∑ l, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
          S (modeAt V q v l s (modeAt V p u k m w)) =
    koszul p q • ∑ k, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 1 0 m * zPole (n + 2) 0 k.succ.succ s *
          S (modeAt V (q + p) (V.smul v (m : ℤ) u) k s w) +
      ∑ k, ∑ l, ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
          S (modeAt V p u k m (modeAt V q v l s w)) := by
  -- Modes acting on different insertions commute up to the sign.
  have hoff : ∀ k l : Fin n, l ≠ k →
      koszul p q • ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
          S (modeAt V q v l s (modeAt V p u k m w)) =
      ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
        zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
          S (modeAt V p u k m (modeAt V q v l s w)) := fun k l hkl => by
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
    rw [map_modeAt_modeAt V S hu hv hkl.symm, mul_smul_comm, smul_smul, koszul_mul_self, one_smul]
  -- Modes acting on the same insertion are related by the crossing identity for three states.
  have hdiag : ∀ k : Fin n,
      ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
          zPole (n + 2) 0 1 m * zPole (n + 2) 1 k.succ.succ s *
            S (modeAt V (p + q) (V.smul u (m : ℤ) v) k s w) +
        koszul p q • ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
          zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 k.succ.succ s *
            S (modeAt V q v k s (modeAt V p u k m w)) =
      koszul p q • ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
          zPole (n + 2) 1 0 m * zPole (n + 2) 0 k.succ.succ s *
            S (modeAt V (q + p) (V.smul v (m : ℤ) u) k s w) +
        ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
          zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 k.succ.succ s *
            S (modeAt V p u k m (modeAt V q v k s w)) := fun k => by
    -- `F x` is the value of `S` with `x` in the place of `w k`, including the signs.
    let F := S.toLinearMap (V.toParityGrading.actAt (p + q) 0 k w) k
    have hF : ∀ f : 𝒱 → 𝒱, S (V.toParityGrading.actAt (p + q) f k w) = F (f (w k)) := fun f =>
      congrArg S (V.toParityGrading.actAt_eq_update (p + q) f 0 k w)
    have hone : ∀ (x : 𝒱) (s : ℕ), S (modeAt V (p + q) x k s w) = F (V.smul x (s : ℤ) (w k)) :=
      fun x s => hF _
    have htwo : ∀ m s : ℕ, S (modeAt V q v k s (modeAt V p u k m w)) =
        F (V.smul v (s : ℤ) (V.smul u (m : ℤ) (w k))) := fun m s => by
      rw [modeAt, modeAt, ParityGrading.actAt_actAt_self, hF]
    have htwo' : ∀ m s : ℕ, S (modeAt V p u k m (modeAt V q v k s w)) =
        F (V.smul u (m : ℤ) (V.smul v (s : ℤ) (w k))) := fun m s => by
      rw [modeAt, modeAt, ParityGrading.actAt_actAt_self, add_comm q p, hF]
    have hkey := crossing_local_identity V hu hv (huv k) (hvu k) F
      (a := zDiff (n + 2) 0 k.succ.succ) (b := zDiff (n + 2) 1 k.succ.succ)
      (zDiff_ne_zero (Fin.succ_ne_zero k.succ).symm)
      (zDiff_ne_zero fun h => Fin.succ_ne_zero k (Fin.succ_injective (n + 1) h.symm))
      (by rw [zDiff, zDiff, sub_sub_sub_cancel_right]; exact zDiff_ne_zero Fin.zero_ne_one)
    have hsub : ∀ i j : Fin (n + 2), zDiff (n + 2) i k.succ.succ - zDiff (n + 2) j k.succ.succ =
        zDiff (n + 2) i j := fun i j => sub_sub_sub_cancel_right _ _ _
    simp only [hsub, map_smul, mul_smul_comm, ← Finset.smul_sum] at hkey
    rw [add_comm q p]
    simp only [hone, htwo, htwo']
    exact hkey
  simp only [Finset.smul_sum (r := koszul p q) (s := (Finset.univ : Finset (Fin n))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← add_assoc, hdiag k, add_assoc,
    Finset.sum_congr rfl fun l hl => hoff k l (Finset.ne_of_mem_erase hl)]
  exact congrArg _ (Finset.add_sum_erase Finset.univ (fun l : Fin n =>
    ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N,
      zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
        S (modeAt V p u k m (modeAt V q v l s w))) (Finset.mem_univ k))

/-- **Crossing symmetry.**  The first two insertions can be exchanged, up to the Koszul sign; the
other insertions are arbitrary. -/
theorem sphereCorr_swap_01 (ω : VacuumFunctional V) {p q : ZMod 2} {u v : 𝒱}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (w : Fin n → 𝒱) :
    sphereCorr ω (n + 2) (Fin.cons u (Fin.cons v w)) =
      koszul p q • permAct (Equiv.swap (0 : Fin (n + 2)) 1)
        (sphereCorr ω (n + 2) (Fin.cons v (Fin.cons u w))) := by
  -- A common bound for the order of the poles; the vacuum is added to `w` because `w` can be empty.
  obtain ⟨N₁, h₁⟩ := exists_forall_isPoleBound V u v (Fin.cons V.vacuum w)
  obtain ⟨N₂, h₂⟩ := exists_forall_isPoleBound V v u (Fin.cons V.vacuum w)
  have huv := fun k => (h₁ k).mono (le_max_left N₁ N₂)
  have hvu := fun k => (h₂ k).mono (le_max_right N₁ N₂)
  have hω : ω u * ω v = koszul p q * (ω v * ω u) := by
    rcases zmod2_cases p with rfl | rfl
    · rw [koszul_zero_left, one_mul, mul_comm]
    · rw [ω.apply_odd hu, zero_mul, mul_zero, mul_zero]
  have hpole : ∑ m ∈ Finset.range (max N₁ N₂), ω (V.smul u (m : ℤ) v) • zPole (n + 2) 0 1 m =
      koszul p q •
        ∑ m ∈ Finset.range (max N₁ N₂), ω (V.smul v (m : ℤ) u) • zPole (n + 2) 1 0 m := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ω.map_smul_symm_nat hu hv, zPole_swap (n + 2) 0 1 m, smul_smul, smul_smul]
    congr 1
    ring
  have hmodes := swap_modes (shiftTwo ω n) hu hv w (fun k => huv k.succ) fun k => hvu k.succ
  have hcomm : ∑ k, ∑ l, ∑ m ∈ Finset.range (max N₁ N₂), ∑ s ∈ Finset.range (max N₁ N₂),
        zPole (n + 2) 1 k.succ.succ m * zPole (n + 2) 0 l.succ.succ s *
          shiftTwo ω n (modeAt V p u l s (modeAt V q v k m w)) =
      ∑ k, ∑ l, ∑ m ∈ Finset.range (max N₁ N₂), ∑ s ∈ Finset.range (max N₁ N₂),
        zPole (n + 2) 0 k.succ.succ m * zPole (n + 2) 1 l.succ.succ s *
          shiftTwo ω n (modeAt V p u k m (modeAt V q v l s w)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm (zPole (n + 2) 1 l.succ.succ s)]
  rw [sphereCorr_cons_cons ω hu hv w (huv 0).uv (fun k => (huv k.succ).uw)
      (fun k => (hvu k.succ).uw) (fun k => (huv k.succ).uv_w) (fun k => (huv k.succ).v_uw),
    sphereCorr_cons_cons ω hv hu w (hvu 0).uv (fun k => (hvu k.succ).uw)
      (fun k => (huv k.succ).uw) (fun k => (hvu k.succ).uv_w) (fun k => (hvu k.succ).v_uw)]
  simp only [map_add, map_smul, map_sum, map_mul, permAct_zPole, permAct_shiftTwo,
    Equiv.swap_apply_left, Equiv.swap_apply_right, swap_succ_succ, smul_add]
  have hsign : koszul p q * koszul q p = 1 := by rw [koszul_comm q p, koszul_mul_self]
  rw [hcomm, hω, hpole, smul_mul_assoc]
  simp only [smul_smul, ← mul_assoc, hsign, one_mul, one_smul]
  linear_combination (exp := 1) hmodes

end VOA.SphereCorrelators
