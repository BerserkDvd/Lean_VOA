/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Foundations.PartialFractions
import VOA.Core.SuperAutomorphism
import VOA.Core.SuperZeroModes

/-!
# The identity behind crossing symmetry

Three states `u`, `v`, `w` are inserted at points with differences `a = z_u - z_w` and
`b = z_v - z_w`.  The singular terms of the operator products can be collected in two orders: `u`
may act on `v` and the result on `w`, or `v` may act on `u` and the result on `w`; in both cases `u`
and `v` may also act on `w` one after the other.  The two results agree:

  `∑_{m, s ≥ 0} (a - b)^(-m-1) b^(-s-1) (u₍ₘ₎ v)₍ₛ₎ w + ε a^(-m-1) b^(-s-1) v₍ₛ₎ (u₍ₘ₎ w)`
  `= ∑_{m, s ≥ 0} ε (b - a)^(-m-1) a^(-s-1) (v₍ₘ₎ u)₍ₛ₎ w + a^(-m-1) b^(-s-1) u₍ₘ₎ (v₍ₛ₎ w)`,

with `ε = ε(u, v)` the Koszul sign.  The commutator formula expresses the difference of the second
terms, and skew-symmetry the first term on the right, through the states `(u₍ⱼ₎ v)₍ₜ₎ w`; the
coefficients then agree by the partial-fraction identity `partial_fraction_crossing`.

## Main declarations

* `IsPoleBound`, `exists_isPoleBound` — a common bound on the order of the poles that occur.
* `crossing_local_identity` — **the identity above**, after a linear map to a field extension `K`
  of `ℂ` that contains `a` and `b`, as an identity of finite sums.
-/

open scoped BigOperators

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-! ## Bounds on the order of the poles -/

/-- `N` bounds the order of the poles that occur when `u` acts on `v`, `u` acts on `w`, `u₍ₘ₎ v`
acts on `w`, or `v` acts on `u₍ₘ₎ w`. -/
structure IsPoleBound (V : SuperNearVOA 𝒱) (u v w : 𝒱) (N : ℕ) : Prop where
  uv : ∀ m : ℕ, N ≤ m → V.smul u (m : ℤ) v = 0
  uw : ∀ m : ℕ, N ≤ m → V.smul u (m : ℤ) w = 0
  uv_w : ∀ m s : ℕ, N ≤ s → V.smul (V.smul u (m : ℤ) v) (s : ℤ) w = 0
  v_uw : ∀ m s : ℕ, N ≤ s → V.smul v (s : ℤ) (V.smul u (m : ℤ) w) = 0

theorem IsPoleBound.mono {V : SuperNearVOA 𝒱} {u v w : 𝒱} {M N : ℕ} (h : IsPoleBound V u v w M)
    (hMN : M ≤ N) : IsPoleBound V u v w N where
  uv m hm := h.uv m (hMN.trans hm)
  uw m hm := h.uw m (hMN.trans hm)
  uv_w m s hs := h.uv_w m s (hMN.trans hs)
  v_uw m s hs := h.v_uw m s (hMN.trans hs)

theorem exists_isPoleBound (V : SuperNearVOA 𝒱) (u v w : 𝒱) : ∃ N, IsPoleBound V u v w N := by
  have reg : ∀ a b : 𝒱, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → V.smul a (k : ℤ) b = 0 := fun a b => by
    obtain ⟨N, hN⟩ := V.regularity a b
    exact ⟨N.toNat, fun k hk => hN k (by omega)⟩
  choose r hr using reg
  refine ⟨max (max (r u v) (r u w)) (max
    ((Finset.range (r u v)).sup fun m => r (V.smul u (m : ℤ) v) w)
    ((Finset.range (r u w)).sup fun m => r v (V.smul u (m : ℤ) w))),
    fun m hm => hr u v m (by omega), fun m hm => hr u w m (by omega), fun m s hs => ?_,
    fun m s hs => ?_⟩
  · rcases lt_or_ge m (r u v) with h | h
    · refine hr _ _ s (le_trans ?_ hs)
      exact (Finset.le_sup (f := fun m : ℕ => r (V.smul u (m : ℤ) v) w)
        (Finset.mem_range.mpr h)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hr u v m h, V.smul_zero_leftε]
  · rcases lt_or_ge m (r u w) with h | h
    · refine hr _ _ s (le_trans ?_ hs)
      exact (Finset.le_sup (f := fun m : ℕ => r v (V.smul u (m : ℤ) w))
        (Finset.mem_range.mpr h)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [hr u w m h, V.smul_zero_rightε]

/-- A common bound for a finite family of third states. -/
theorem exists_forall_isPoleBound (V : SuperNearVOA 𝒱) (u v : 𝒱) {n : ℕ} (w : Fin n → 𝒱) :
    ∃ N, ∀ k, IsPoleBound V u v (w k) N := by
  choose N hN using fun k => exists_isPoleBound V u v (w k)
  exact ⟨Finset.univ.sup N, fun k => (hN k).mono (Finset.le_sup (Finset.mem_univ k))⟩

/-! ## Rearrangement of finite sums -/

/-- A double sum over a square can be extended to a larger square if the added terms vanish. -/
private theorem sum_range_extend {α : Type*} [AddCommMonoid α] {f : ℕ → ℕ → α} {M N : ℕ}
    (hMN : M ≤ N) (hm : ∀ m s, M ≤ m → f m s = 0) (hs : ∀ m s, M ≤ s → f m s = 0) :
    ∑ m ∈ Finset.range M, ∑ s ∈ Finset.range M, f m s =
      ∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N, f m s := by
  rw [← Finset.sum_subset (Finset.range_mono hMN) fun m _ hm' =>
    Finset.sum_eq_zero fun s _ => hm m s (by simpa using hm')]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_subset (Finset.range_mono hMN) fun s _ hs' =>
    hs m s (by simpa using hs')

/-- The substitution `m = j + r`, `s = t - r`. -/
private theorem triple_sum_reindex_A {K : Type*} [AddCommMonoid K] (M : ℕ) (g : ℕ → ℕ → ℕ → K)
    (hzero : ∀ m s j : ℕ, j ≤ m → (M ≤ j ∨ M ≤ m + s - j) → g m s j = 0) :
    (∑ m ∈ Finset.range (2 * M), ∑ s ∈ Finset.range (2 * M), ∑ j ∈ Finset.range (m + 1), g m s j) =
      ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range M, ∑ r ∈ Finset.range (t + 1),
        g (j + r) (t - r) j := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.2.2, x.1 + x.2.1 - x.2.2, x.1 - x.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, s, j⟩ hx hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    have := mt (hzero m s j (by omega)) hne
    omega
  · rintro ⟨m, s, j⟩ hx _ ⟨m', s', j'⟩ hx' _ h
    simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.injEq, heq_eq_eq] at hx hx' h ⊢
    omega
  · rintro ⟨j, t, r⟩ hy hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨j + r, t - r, j⟩, ?_, hne, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      omega
  · rintro ⟨m, s, j⟩ hx _
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only
    rw [show j + (m - j) = m by omega, show m + s - j - (m - j) = s by omega]

/-- The substitution `m = j - r`, `s = t + r`. -/
private theorem triple_sum_reindex_B {K : Type*} [AddCommMonoid K] (M : ℕ) (g : ℕ → ℕ → ℕ → K)
    (hzero : ∀ m s r : ℕ, r ≤ s → (M ≤ m + r ∨ M ≤ s - r) → g m s r = 0) :
    (∑ m ∈ Finset.range (2 * M), ∑ s ∈ Finset.range (2 * M), ∑ r ∈ Finset.range (s + 1), g m s r) =
      ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range M, ∑ r ∈ Finset.range (j + 1),
        g (j - r) (t + r) r := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.1 + x.2.2, x.2.1 - x.2.2, x.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, s, r⟩ hx hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    have := mt (hzero m s r (by omega)) hne
    omega
  · rintro ⟨m, s, r⟩ hx _ ⟨m', s', r'⟩ hx' _ h
    simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.injEq, heq_eq_eq] at hx hx' h ⊢
    omega
  · rintro ⟨j, t, r⟩ hy hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨j - r, t + r, r⟩, ?_, hne, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
  · rintro ⟨m, s, r⟩ hx _
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only
    rw [show m + r - r = m by omega, show s - r + r = s by omega]

private theorem smul_Tpow_coeff_nat (q' r : ℕ) :
    ((-1 : ℂ) ^ r * (r.factorial : ℂ)⁻¹) *
      ((∏ i ∈ Finset.range r, (-((q' : ℤ) - (i : ℤ))) : ℤ) : ℂ) =
      (Nat.choose q' r : ℂ) := by
  by_cases hrq : r ≤ q'
  · have hprod : ((∏ i ∈ Finset.range r, (-((q' : ℤ) - (i : ℤ))) : ℤ) : ℂ) =
        (-1 : ℂ) ^ r * ((Nat.descFactorial q' r : ℕ) : ℂ) := by
      induction r with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Int.cast_mul, ih (Nat.le_of_succ_le hrq),
          Nat.descFactorial_succ]
        have hkq : k ≤ q' := Nat.le_of_succ_le hrq
        push_cast [Nat.cast_sub hkq]
        ring
    rw [hprod]
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
    have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hch : ((Nat.descFactorial q' r : ℕ) : ℂ) =
        (r.factorial : ℂ) * (Nat.choose q' r : ℂ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose q' r
    rw [hch]
    calc
      ((-1 : ℂ) ^ r * (r.factorial : ℂ)⁻¹) *
          ((-1 : ℂ) ^ r * ((r.factorial : ℂ) * (Nat.choose q' r : ℂ)))
        = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((r.factorial : ℂ)⁻¹ * (r.factorial : ℂ)) *
            (Nat.choose q' r : ℂ) := by ring
      _ = (Nat.choose q' r : ℂ) := by rw [hsq, inv_mul_cancel₀ hfac, one_mul, one_mul]
  · have hlt : q' < r := Nat.lt_of_not_ge hrq
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    have hprod0 : (∏ i ∈ Finset.range r, (-((q' : ℤ) - (i : ℤ))) : ℤ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
      simp
    rw [hprod0, Int.cast_zero, mul_zero]

/-! ## The identity -/

/-- **The crossing identity for three states.**  Collecting the singular terms of `u`, `v`, `w` in
the two possible orders gives the same result.  Here `a` and `b` stand for the differences
`z_u - z_w` and `z_v - z_w`, `F` is a linear map to a field that contains them, and `N` bounds the
order of the poles. -/
theorem crossing_local_identity {K : Type*} [Field K] [Algebra ℂ K]
    (V : SuperNearVOA 𝒱) {p q : ZMod 2} {u v : 𝒱} (hu : u ∈ V.parity p) (hv : v ∈ V.parity q)
    {w : 𝒱} {N : ℕ} (hN : IsPoleBound V u v w N) (hN' : IsPoleBound V v u w N)
    (F : 𝒱 →ₗ[ℂ] K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) :
    (∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N, (a - b)⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
        F (V.smul (V.smul u (m : ℤ) v) (s : ℤ) w)) +
    (∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
        F (koszul p q • V.smul v (s : ℤ) (V.smul u (m : ℤ) w))) =
    (∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N, (b - a)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
        F (koszul p q • V.smul (V.smul v (m : ℤ) u) (s : ℤ) w)) +
    (∑ m ∈ Finset.range N, ∑ s ∈ Finset.range N, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
        F (V.smul u (m : ℤ) (V.smul v (s : ℤ) w))) := by
  have huv := hN.uv
  have huvw := hN.uv_w
  set M := N
  set B := 2 * M
  have hMB : M ≤ B := by omega
  rw [sum_range_extend hMB (f := fun m s => a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
      F (koszul p q • V.smul v (s : ℤ) (V.smul u (m : ℤ) w)))
      (fun m s h => by rw [hN.uw m h, V.smul_zero_rightε, smul_zero, map_zero, mul_zero])
      (fun m s h => by rw [hN.v_uw m s h, smul_zero, map_zero, mul_zero]),
    sum_range_extend hMB (f := fun m s => (b - a)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
      F (koszul p q • V.smul (V.smul v (m : ℤ) u) (s : ℤ) w))
      (fun m s h => by rw [hN'.uv m h, V.smul_zero_leftε, smul_zero, map_zero, mul_zero])
      (fun m s h => by rw [hN'.uv_w m s h, smul_zero, map_zero, mul_zero]),
    sum_range_extend hMB (f := fun m s => a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
      F (V.smul u (m : ℤ) (V.smul v (s : ℤ) w)))
      (fun m s h => by rw [hN'.v_uw s m h, map_zero, mul_zero])
      (fun m s h => by rw [hN'.uw s h, V.smul_zero_rightε, map_zero, mul_zero])]
  suffices hdiff :
      (∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
          F (V.smul u (m : ℤ) (V.smul v (s : ℤ) w))) -
      (∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
          F (koszul p q • V.smul v (s : ℤ) (V.smul u (m : ℤ) w))) =
      (∑ m ∈ Finset.range M, ∑ s ∈ Finset.range M, (a - b)⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
          F (V.smul (V.smul u (m : ℤ) v) (s : ℤ) w)) -
      (∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, (b - a)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
          F (koszul p q • V.smul (V.smul v (m : ℤ) u) (s : ℤ) w)) by
    linear_combination -hdiff
  -- Step A: the difference of the second terms, by the commutator formula.
  have hStepA :
      (∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
          F (V.smul u (m : ℤ) (V.smul v (s : ℤ) w))) -
      (∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
          F (koszul p q • V.smul v (s : ℤ) (V.smul u (m : ℤ) w))) =
      ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range M,
        (∑ r ∈ Finset.range (t + 1),
          (Nat.choose (j + r) j : K) * a⁻¹ ^ (j + r + 1) * b⁻¹ ^ (t - r + 1)) *
        F (V.smul (V.smul u (j : ℤ) v) (t : ℤ) w) := by
    rw [← Finset.sum_sub_distrib]
    have hcomm_sum :
        (∑ m ∈ Finset.range B,
          ((∑ s ∈ Finset.range B, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
              F (V.smul u (m : ℤ) (V.smul v (s : ℤ) w))) -
           (∑ s ∈ Finset.range B, a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
              F (koszul p q • V.smul v (s : ℤ) (V.smul u (m : ℤ) w))))) =
        ∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : K) * a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
            F (V.smul (V.smul u (j : ℤ) v) ((m + s - j : ℕ) : ℤ) w) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← mul_sub, ← map_sub, V.smul_natCast_smul_homog hu hv m s w, add_sub_cancel_left, map_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [show (m : ℤ) + s - j = ((m + s - j : ℕ) : ℤ) by rw [Finset.mem_range] at hj; omega,
        map_smul, Algebra.smul_def]
      simp only [map_natCast]
      ring
    rw [hcomm_sum, triple_sum_reindex_A M (fun m s j =>
      (Nat.choose m j : K) * a⁻¹ ^ (m + 1) * b⁻¹ ^ (s + 1) *
        F (V.smul (V.smul u (j : ℤ) v) ((m + s - j : ℕ) : ℤ) w))]
    · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t _ => ?_))
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hidx : j + r + (t - r) - j = t := by omega
      rw [hidx]
    · intro m s j _ hfail
      rcases hfail with hj | ht
      · rw [huv j hj, V.smul_zero_leftε, map_zero, mul_zero]
      · rw [huvw j _ ht, map_zero, mul_zero]
  -- Step B: the first term on the right, by skew-symmetry.
  have hStepB :
      (∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, (b - a)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
          F (koszul p q • V.smul (V.smul v (m : ℤ) u) (s : ℤ) w)) =
      ∑ j ∈ Finset.range M, ∑ t ∈ Finset.range M,
        (∑ r ∈ Finset.range (j + 1),
          (Nat.choose (t + r) r : K) * (a - b)⁻¹ ^ (j - r + 1) * a⁻¹ ^ (t + r + 1)) *
        F (V.smul (V.smul u (j : ℤ) v) (t : ℤ) w) := by
    have hR1_expand :
        (∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, (b - a)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
            F (koszul p q • V.smul (V.smul v (m : ℤ) u) (s : ℤ) w)) =
        ∑ m ∈ Finset.range B, ∑ s ∈ Finset.range B, ∑ r ∈ Finset.range (s + 1),
          (Nat.choose s r : K) * (a - b)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
            F (V.smul (V.smul u ((m + r : ℕ) : ℤ) v) ((s - r : ℕ) : ℤ) w) := by
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun s _ => ?_))
      have hba : (b - a)⁻¹ ^ (m + 1) = (-1 : K) ^ (m + 1) * (a - b)⁻¹ ^ (m + 1) := by
        rw [show b - a = -(a - b) by ring, inv_neg, neg_eq_neg_one_mul, mul_pow]
      have hskew_fin : koszul p q • V.smul v (m : ℤ) u =
          ∑ r ∈ Finset.range (max M (s + 1)),
            ((-1 : ℂ) ^ (m + r + 1) * (r.factorial : ℂ)⁻¹) •
              ((V.L (-1) ^ r) (V.smul u ((m + r : ℕ) : ℤ) v)) := by
        rw [V.superSkew_mode_nat hv hu m, smul_smul, koszul_comm q p, koszul_mul_self, one_smul]
        refine finsum_eq_sum_of_support_subset _ fun r hr => ?_
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        exact hr (by dsimp only; rw [huv (m + r) (by omega), map_zero, smul_zero])
      have hsmul_sum : ∀ (S : Finset ℕ) (g : ℕ → 𝒱),
          V.smul (∑ r ∈ S, g r) (s : ℤ) w = ∑ r ∈ S, V.smul (g r) (s : ℤ) w := by
        intro S g
        induction S using Finset.cons_induction with
        | empty => simp [V.smul_zero_leftε]
        | cons k S hk ih => rw [Finset.sum_cons, V.smul_add_left, ih, Finset.sum_cons]
      have hvec : koszul p q • V.smul (V.smul v (m : ℤ) u) (s : ℤ) w =
          V.smul (koszul p q • V.smul v (m : ℤ) u) (s : ℤ) w := (V.smul_smul_left _ _ _ _).symm
      rw [hvec, hskew_fin, hsmul_sum, map_sum, hba, Finset.mul_sum]
      have hcut : ∀ r ∈ Finset.range (max M (s + 1)), r ∉ Finset.range (s + 1) →
          (-1 : K) ^ (m + 1) * (a - b)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
            F (V.smul (((-1 : ℂ) ^ (m + r + 1) * (r.factorial : ℂ)⁻¹) •
              ((V.L (-1) ^ r) (V.smul u ((m + r : ℕ) : ℤ) v))) (s : ℤ) w) = 0 := by
        intro r _ hr
        have hgt : s < r := Nat.lt_of_not_ge (Nat.lt_succ_iff.not.mp (Finset.mem_range.not.mp hr))
        rw [V.smul_smul_left, SuperNearVOA.smul_Tpowε]
        have hprod0 : (∏ i ∈ Finset.range r, (-((s : ℤ) - (i : ℤ))) : ℤ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hgt) (by simp)
        rw [hprod0, zero_smul, smul_zero, map_zero, mul_zero]
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right M (s + 1))) hcut]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [V.smul_smul_left, SuperNearVOA.smul_Tpowε,
        show (s : ℤ) - (r : ℤ) = ((s - r : ℕ) : ℤ) by omega,
        ← Int.cast_smul_eq_zsmul ℂ (∏ i ∈ Finset.range r, (-((s : ℤ) - (i : ℤ)))),
        smul_smul, map_smul, Algebra.smul_def]
      have hcoeff : (-1 : K) ^ (m + 1) *
          algebraMap ℂ K (((-1 : ℂ) ^ (m + r + 1) * (r.factorial : ℂ)⁻¹) *
            ((∏ i ∈ Finset.range r, (-((s : ℤ) - (i : ℤ))) : ℤ) : ℂ)) =
          (Nat.choose s r : K) := by
        have hsplit : (-1 : ℂ) ^ (m + r + 1) = (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ r := by
          rw [show m + r + 1 = (m + 1) + r by omega, pow_add]
        rw [hsplit]
        have hmul : ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ r * (r.factorial : ℂ)⁻¹) *
            ((∏ i ∈ Finset.range r, (-((s : ℤ) - (i : ℤ))) : ℤ) : ℂ) =
            (-1 : ℂ) ^ (m + 1) * (((-1 : ℂ) ^ r * (r.factorial : ℂ)⁻¹) *
              ((∏ i ∈ Finset.range r, (-((s : ℤ) - (i : ℤ))) : ℤ) : ℂ)) := by ring
        rw [hmul, smul_Tpow_coeff_nat s r, map_mul, map_pow, map_neg, map_one, map_natCast,
          ← mul_assoc, ← mul_pow]
        norm_num
      calc
        (-1 : K) ^ (m + 1) * (a - b)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
            (algebraMap ℂ K (((-1 : ℂ) ^ (m + r + 1) * (r.factorial : ℂ)⁻¹) *
              ((∏ i ∈ Finset.range r, (-((s : ℤ) - (i : ℤ))) : ℤ) : ℂ)) *
              F (V.smul (V.smul u ((m + r : ℕ) : ℤ) v) ((s - r : ℕ) : ℤ) w))
          = ((-1 : K) ^ (m + 1) *
              algebraMap ℂ K (((-1 : ℂ) ^ (m + r + 1) * (r.factorial : ℂ)⁻¹) *
                ((∏ i ∈ Finset.range r, (-((s : ℤ) - (i : ℤ))) : ℤ) : ℂ))) *
            (a - b)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
            F (V.smul (V.smul u ((m + r : ℕ) : ℤ) v) ((s - r : ℕ) : ℤ) w) := by ring
        _ = (Nat.choose s r : K) * (a - b)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
            F (V.smul (V.smul u ((m + r : ℕ) : ℤ) v) ((s - r : ℕ) : ℤ) w) := by rw [hcoeff]
    rw [hR1_expand, triple_sum_reindex_B M (fun m s r =>
      (Nat.choose s r : K) * (a - b)⁻¹ ^ (m + 1) * a⁻¹ ^ (s + 1) *
        F (V.smul (V.smul u ((m + r : ℕ) : ℤ) v) ((s - r : ℕ) : ℤ) w))]
    · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t _ => ?_))
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : j - r + r = j := by omega
      have h2 : t + r - r = t := by omega
      rw [h1, h2]
    · intro m s r _ hfail
      rcases hfail with hj | ht
      · rw [huv (m + r) hj, V.smul_zero_leftε, map_zero, mul_zero]
      · rw [huvw (m + r) _ ht, map_zero, mul_zero]
  -- Step C: the coefficients agree by partial fractions.
  rw [hStepA, hStepB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← sub_mul, partial_fraction_crossing ha hb hab j t]

end VOA.SphereCorrelators
