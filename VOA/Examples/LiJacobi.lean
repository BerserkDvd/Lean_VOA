/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LiOperators
import VOA.Modules.ModuleMaps

/-!
# Fields twisted by a current

Let `V` be a vertex superalgebra with a translation operator, `h` a current of `V` whose Li
operators `E_k` (`Examples.LiOperators`) act locally nilpotently, and let `Y : V → (End X)⟦z^±⟧` be
a linear map, for example the fields of a module.  For a state `u` of charge `q ∈ ℤ`, `h₍₀₎u = q u`,
the *twisted field* is

  `Y'(u, z) = z^q Y(Δ(z)u, z)`,  `Δ(z) = ∑_k E_k z^{−k}`,

with the modes `u'₍ₙ₎ = ∑_k (E_k u)₍ₙ₊q₋ₖ₎` (`LiOp.chargeY`, `chargeY_mode`).  If the zero mode of
`h` is diagonalizable with integral eigenvalues, these are defined for all states (`LiOp.flowY`).

**Theorem** (`LiOp.chargeY_jacobi`).  If the Jacobi identity of `Y` holds for all pairs of the
states `E_r u` and `E_p v`, on a vector `x`, then the Jacobi identity of the twisted fields holds
for `u` and `v` on `x`.

The Jacobi identity at `(ℓ, m, n)`, for states of charges `q` and `q'`, is the sum over `r, p` of
the Jacobi identities of `Y` for `E_r u`, `E_p v` at `(ℓ, m + q − r, n + q' − p)`: this is clear for
the left side, and for the right side it follows from Li's identity `LiOp.E_mode` and Vandermonde's
identity.

With the fields of a module this is the spectral flow of the module (`Examples.ShiftedModule`).

## Main declarations

* `LiOp.JacobiSum` — the Jacobi identity with finite sums.
* `LiOp.Nilpotent`, `LiOp.E_mem_even`.
* `LiOp.chargeY`, `chargeY_mode`, `chargeY_truncation`, **`chargeY_jacobi`**.
* `LiOp.mode_mem_charge` — the products add the charges.
* `LiOp.flowY`, `flowY_of_mem`, `flowY_truncation`, **`flowY_jacobi`**.

## References
* H. Li, *The physics superselection principle in vertex operator algebra theory*, J. Algebra 196
  (1997) 436–457; arXiv:q-alg/9504026, under another title.
-/

namespace VOA.LiOp

open Sl2SemiInfinite
open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  Sums -/

/-- A vector identity between two triangular sums and a cube. -/
theorem sum_triangle_triangle {A : Type*} [AddCommMonoid A] (K : ℕ) (f : ℕ → ℕ → ℕ → A)
    (hf : ∀ r p t, K < r + p + t → f r p t = 0) :
    ∑ k ∈ range (K + 1), ∑ p ∈ range (k + 1), ∑ r ∈ range (k - p + 1), f r p (k - p - r) =
      ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1), ∑ t ∈ range (K + 1), f r p t := by
  have h1 := sum_square_eq K (fun q p => ∑ r ∈ range (q + 1), f r p (q - r))
    (fun q p hqp => Finset.sum_eq_zero fun r hr => hf r p (q - r) (by
      have := Finset.mem_range.mp hr
      omega))
  rw [← h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := range (K + 1)) (t := range (K + 1))]
  exact (sum_square_eq K (fun t r => f r p t) (fun t r htr => hf r p t (by omega))).symm

/-- **Vandermonde's identity** with a finite sum. -/
theorem sum_cbz_mul (m a : ℤ) (t : ℕ) :
    ∑ s ∈ range (t + 1), cbz m ((t - s : ℕ) : ℤ) * cbz a s = cbz (m + a) t := by
  rw [add_comm m a, ← cbz_mul_vandermonde a m t, finsum_int_eq_sum_range _ (t + 1)
    (fun i hi => by rw [cbz_apply_neg _ hi, zero_mul])
    (fun i hi => by rw [cbz_apply_neg m (by push_cast at hi; omega), mul_zero])]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), mul_comm]

/-! ## §2  The Jacobi identity with finite sums -/

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem mode_linear_sum (Y : M →ₗ[ℂ] (End ℂ X)⟦z^±⟧) {ι : Type*} (S : Finset ι) (F : ι → M) (n : ℤ)
    (x : X) : mode (Y (∑ i ∈ S, F i)) n x = ∑ i ∈ S, mode (Y (F i)) n x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero, mode_zero, LinearMap.zero_apply]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, mode_add, LinearMap.add_apply, ih]

/-- **The Jacobi identity at `(ℓ, m, n)`** on a vector `x`, for the fields `A` of a state `u`, `B`
of a state `v` and `C k` of the states `u₍ₖ₎v`; the sums may be taken over all sufficiently long
ranges. -/
def JacobiSum (A B : (End ℂ X)⟦z^±⟧) (C : ℤ → (End ℂ X)⟦z^±⟧) (x : X) (ℓ m n : ℤ) : Prop :=
  ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
    ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode A (ℓ + m - i) (mode B (n + i) x) -
          negOnePow ℓ • mode B (ℓ + n - i) (mode A (m + i) x)) =
      ∑ i ∈ range J, cbz m i • mode (C (ℓ + i)) (m + n - i) x

namespace JacobiSum

variable {A A₁ A₂ B B₁ B₂ : (End ℂ X)⟦z^±⟧} {C₁ C₂ : ℤ → (End ℂ X)⟦z^±⟧} {x : X} {ℓ m n : ℤ}

theorem zero_left : JacobiSum 0 B (fun _ => 0) x ℓ m n :=
  ⟨0, fun I _ J _ => by simp only [mode_zero, LinearMap.zero_apply, map_zero, smul_zero, sub_zero,
    Finset.sum_const_zero]⟩

theorem zero_right : JacobiSum A 0 (fun _ => 0) x ℓ m n :=
  ⟨0, fun I _ J _ => by simp only [mode_zero, LinearMap.zero_apply, map_zero, smul_zero, sub_zero,
    Finset.sum_const_zero]⟩

theorem add_left (h₁ : JacobiSum A₁ B C₁ x ℓ m n) (h₂ : JacobiSum A₂ B C₂ x ℓ m n) :
    JacobiSum (A₁ + A₂) B (fun k => C₁ k + C₂ k) x ℓ m n := by
  obtain ⟨I₁, h₁⟩ := h₁
  obtain ⟨I₂, h₂⟩ := h₂
  refine ⟨max I₁ I₂, fun I hI J hJ => ?_⟩
  have e₁ := h₁ I (le_trans (le_max_left _ _) hI) J (le_trans (le_max_left _ _) hJ)
  have e₂ := h₂ I (le_trans (le_max_right _ _) hI) J (le_trans (le_max_right _ _) hJ)
  simp only [map_add, mode_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
  rw [← e₁, ← e₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by module

theorem add_right (h₁ : JacobiSum A B₁ C₁ x ℓ m n) (h₂ : JacobiSum A B₂ C₂ x ℓ m n) :
    JacobiSum A (B₁ + B₂) (fun k => C₁ k + C₂ k) x ℓ m n := by
  obtain ⟨I₁, h₁⟩ := h₁
  obtain ⟨I₂, h₂⟩ := h₂
  refine ⟨max I₁ I₂, fun I hI J hJ => ?_⟩
  have e₁ := h₁ I (le_trans (le_max_left _ _) hI) J (le_trans (le_max_left _ _) hJ)
  have e₂ := h₂ I (le_trans (le_max_right _ _) hI) J (le_trans (le_max_right _ _) hJ)
  simp only [map_add, mode_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
  rw [← e₁, ← e₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by module

end JacobiSum

/-! ## §3  The twisted fields of a charge -/

variable {W : SuperVertexAlgebra M} {h : M}

variable (W h) in
/-- Li's operators of `h` act locally nilpotently. -/
def Nilpotent : Prop := ∀ v : M, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → E W h k v = 0

/-- Li's operators of an even current preserve the parity. -/
theorem E_mem_even (hh : h ∈ W.parity 0) {p : ZMod 2} (k : ℕ) :
    ∀ {v : M}, v ∈ W.parity p → E W h k v ∈ W.parity p := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hv
  rcases k with _ | k
  · rwa [E_zero]
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← Submodule.smul_mem_iff _ hne, E_succ]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (ih (k - m) (by omega) ?_)
  have h1 := W.parity_mode h hh v hv ((m : ℤ) + 1)
  rwa [zero_add] at h1

variable (hn : Nilpotent W h) (Y : M →ₗ[ℂ] (End ℂ X)⟦z^±⟧)

include hn in
theorem chargeY_support (q : ℤ) (u : M) (e : ℤ) :
    (Function.support fun k : ℕ => Y (E W h k u) (e + k - q)).Finite := by
  obtain ⟨K, hK⟩ := hn u
  refine (Set.finite_lt_nat K).subset fun k hk => ?_
  by_contra hlt
  refine hk ?_
  change Y (E W h k u) (e + k - q) = 0
  rw [hK k (not_lt.mp hlt), map_zero]
  rfl

/-- **The twisted fields** `z^q Y(Δ(z)u, z)`, `Δ(z) = ∑_k E_k z^{−k}`, for an integer `q`. -/
def chargeY (q : ℤ) : M →ₗ[ℂ] (End ℂ X)⟦z^±⟧ where
  toFun u := fun e => ∑ᶠ k : ℕ, Y (E W h k u) (e + k - q)
  map_add' u v := by
    funext e
    change (∑ᶠ k : ℕ, Y (E W h k (u + v)) (e + k - q)) =
      (∑ᶠ k : ℕ, Y (E W h k u) (e + k - q)) + ∑ᶠ k : ℕ, Y (E W h k v) (e + k - q)
    rw [← finsum_add_distrib (chargeY_support hn Y q u e) (chargeY_support hn Y q v e)]
    refine finsum_congr fun k => ?_
    rw [map_add, map_add]
    rfl
  map_smul' c u := by
    funext e
    change (∑ᶠ k : ℕ, Y (E W h k (c • u)) (e + k - q)) = c • ∑ᶠ k : ℕ, Y (E W h k u) (e + k - q)
    rw [smul_finsum' _ (chargeY_support hn Y q u e)]
    refine finsum_congr fun k => ?_
    rw [map_smul, map_smul]
    rfl

/-- The modes of the twisted fields: `u'₍ₙ₎ = ∑_k (E_k u)₍ₙ₊q₋ₖ₎`. -/
theorem chargeY_mode (q : ℤ) (u : M) {K : ℕ} (hK : ∀ k : ℕ, K ≤ k → E W h k u = 0) (n : ℤ)
    (x : X) : mode (chargeY hn Y q u) n x =
      ∑ k ∈ range K, mode (Y (E W h k u)) (n + q - k) x := by
  rw [mode_apply]
  change (∑ᶠ k : ℕ, Y (E W h k u) (-n - 1 + k - q)) x = _
  rw [finsum_eq_sum_of_support_subset (s := range K) _ (fun k hk => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    refine hk ?_
    change Y (E W h k u) (-n - 1 + k - q) = 0
    rw [hK k (not_lt.mp hlt), map_zero]
    rfl), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mode_apply, show -(n + q - (k : ℤ)) - 1 = -n - 1 + k - q by ring]

/-- If the fields `Y` are truncated, the twisted fields are. -/
theorem chargeY_truncation {x : X} (hY : ∀ u, ∃ N : ℤ, ∀ n : ℤ, N ≤ n → mode (Y u) n x = 0) (q : ℤ)
    (u : M) : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → mode (chargeY hn Y q u) n x = 0 := by
  obtain ⟨K, hK⟩ := hn u
  choose N hN using fun k : ℕ => hY (E W h k u)
  refine ⟨((range K).sup fun k => (N k + k - q).toNat : ℕ), fun n hn' => ?_⟩
  rw [chargeY_mode hn Y q u hK]
  refine Finset.sum_eq_zero fun k hk => hN k _ ?_
  have h2 : (N k + k - q).toNat ≤ (range K).sup fun k => (N k + k - q).toNat :=
    Finset.le_sup (f := fun k => (N k + k - q).toNat) hk
  omega

/-- The twisted modes of a product, by Li's identity. -/
theorem chargeY_mode_product (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {q : ℤ}
    (q' : ℤ) {u : M} (hu : mode (W.Y h) 0 u = (q : ℂ) • u) (v : M) (x : X) (ℓ m n : ℤ) {K : ℕ}
    (hK : ∀ r p t : ℕ, K < r + p + t → mode (W.Y (E W h r u)) (ℓ + t) (E W h p v) = 0) (i : ℕ) :
    mode (chargeY hn Y (q + q') (mode (W.Y u) (ℓ + i) v)) (m + n - i) x =
      ∑ p ∈ range (K + 1), ∑ r ∈ range (K + 1), ∑ t ∈ range (K + 1), cbz (q - r) t •
        mode (Y (mode (W.Y (E W h r u)) (ℓ + (i + t : ℕ)) (E W h p v)))
          (m + q - r + (n + q' - p) - (i + t : ℕ)) x := by
  -- Li's identity, with the index `t = k - p - r`
  have h2 : ∀ k p r : ℕ, p ∈ range (k + 1) → r ∈ range (k - p + 1) →
      mode (W.Y (E W h r u)) (ℓ + i + (k - p : ℕ) - r) (E W h p v) =
        mode (W.Y (E W h r u)) (ℓ + (i + (k - p - r) : ℕ)) (E W h p v) := by
    intro k p r hp hr
    have hr' : r ≤ k - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show ℓ + (i + (k - p - r) : ℕ) = ℓ + i + (k - p : ℕ) - r by
      push_cast [Nat.cast_sub hr']
      ring]
  rw [chargeY_mode hn Y _ _ (K := K + 1) (fun k hk => by
    rw [E_mode_sum H hh hu]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun r hr => ?_
    have hp' := Finset.mem_range.mp hp
    have hr' := Finset.mem_range.mp hr
    rw [h2 k p r hp hr, hK r p _ (by omega), smul_zero])]
  rw [← sum_triangle_triangle K (fun r p t => cbz (q - r) t •
    mode (Y (mode (W.Y (E W h r u)) (ℓ + (i + t : ℕ)) (E W h p v)))
      (m + q - r + (n + q' - p) - (i + t : ℕ)) x)
    (fun r p t ht => by
      rw [hK r p (i + t) (by omega), map_zero, mode_zero, LinearMap.zero_apply, smul_zero])]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [E_mode_sum H hh hu, mode_linear_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mode_linear_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hp' : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hr' : r ≤ k - p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [h2 k p r hp hr, map_smul, mode_smul, LinearMap.smul_apply, ← Nat.cast_sub hr',
    show m + q - r + (n + q' - p) - (i + (k - p - r) : ℕ) = m + n - i + (q + q') - k by
      push_cast [Nat.cast_sub hr', Nat.cast_sub hp']
      ring]

/-- **The Jacobi identity of the twisted fields** for a state `u` of charge `q` and any state `v`,
from the Jacobi identities of the fields `Y` for the states `E_r u` and `E_p v`. -/
theorem chargeY_jacobi (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {q : ℤ} (q' : ℤ)
    {u v : M} (hu : mode (W.Y h) 0 u = (q : ℂ) • u) {x : X} (hJ : ∀ (r p : ℕ) (ℓ m n : ℤ),
      JacobiSum (Y (E W h r u)) (Y (E W h p v))
        (fun k => Y (mode (W.Y (E W h r u)) k (E W h p v))) x ℓ m n) (ℓ m n : ℤ) :
    JacobiSum (chargeY hn Y q u) (chargeY hn Y q' v)
      (fun k => chargeY hn Y (q + q') (mode (W.Y u) k v)) x ℓ m n := by
  obtain ⟨K, hKu, hKv, hK⟩ := exists_product_bound (hn u) (hn v) ℓ
  choose I₀ hI₀ using fun s : ℕ × ℕ => hJ s.2 s.1 ℓ (m + q - s.2) (n + q' - s.1)
  set S := range (K + 1) ×ˢ range (K + 1) with hS
  refine ⟨max (S.sup I₀) (K + 1), fun I hI J hJ => ?_⟩
  have hIK : K + 1 ≤ I := le_trans (le_max_right _ _) hI
  have hJK : K + 1 ≤ J := le_trans (le_max_right _ _) hJ
  -- the left side, as a sum over the pairs of Li's operators
  have hL : ∀ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
      (mode (chargeY hn Y q u) (ℓ + m - i) (mode (chargeY hn Y q' v) (n + i) x) -
        negOnePow ℓ •
          mode (chargeY hn Y q' v) (ℓ + n - i) (mode (chargeY hn Y q u) (m + i) x)) =
      ∑ s ∈ S, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode (Y (E W h s.2 u)) (ℓ + (m + q - s.2) - i)
            (mode (Y (E W h s.1 v)) (n + q' - s.1 + i) x) -
          negOnePow ℓ • mode (Y (E W h s.1 v)) (ℓ + (n + q' - s.1) - i)
            (mode (Y (E W h s.2 u)) (m + q - s.2 + i) x)) := by
    intro i _
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have h3 : mode (chargeY hn Y q u) (ℓ + m - i) (mode (chargeY hn Y q' v) (n + i) x) =
        ∑ s ∈ S, mode (Y (E W h s.2 u)) (ℓ + (m + q - s.2) - i)
          (mode (Y (E W h s.1 v)) (n + q' - s.1 + i) x) := by
      rw [hS, Finset.sum_product,
        chargeY_mode hn Y q' v (K := K + 1) (fun k hk => hKv k (by omega)), map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [chargeY_mode hn Y q u (K := K + 1) (fun k hk => hKu k (by omega))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show ℓ + m - (i : ℤ) + q - r = ℓ + (m + q - r) - i by ring,
        show n + (i : ℤ) + q' - p = n + q' - p + i by ring]
    have h4 : mode (chargeY hn Y q' v) (ℓ + n - i) (mode (chargeY hn Y q u) (m + i) x) =
        ∑ s ∈ S, mode (Y (E W h s.1 v)) (ℓ + (n + q' - s.1) - i)
          (mode (Y (E W h s.2 u)) (m + q - s.2 + i) x) := by
      rw [hS, Finset.sum_product,
        chargeY_mode hn Y q' v (K := K + 1) (fun k hk => hKv k (by omega))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [chargeY_mode hn Y q u (K := K + 1) (fun k hk => hKu k (by omega)), map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show ℓ + n - (i : ℤ) + q' - p = ℓ + (n + q' - p) - i by ring,
        show m + (i : ℤ) + q - r = m + q - r + i by ring]
    rw [h3, h4]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  -- the Jacobi identities of the given fields
  have hJac : ∀ s ∈ S, ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode (Y (E W h s.2 u)) (ℓ + (m + q - s.2) - i)
            (mode (Y (E W h s.1 v)) (n + q' - s.1 + i) x) -
          negOnePow ℓ • mode (Y (E W h s.1 v)) (ℓ + (n + q' - s.1) - i)
            (mode (Y (E W h s.2 u)) (m + q - s.2 + i) x)) =
      ∑ t ∈ range (K + 1), cbz (m + q - s.2) t •
        mode (Y (mode (W.Y (E W h s.2 u)) (ℓ + t) (E W h s.1 v)))
          (m + q - s.2 + (n + q' - s.1) - t) x := by
    intro s hs
    have h5 : I₀ s ≤ I := le_trans (Finset.le_sup hs) (le_trans (le_max_left _ _) hI)
    rw [hI₀ s I h5 I h5]
    symm
    refine Finset.sum_subset (Finset.range_mono hIK) fun t _ ht => ?_
    have ht' := Finset.mem_range.not.mp ht
    rw [hK s.2 s.1 t (by omega), map_zero, mode_zero, LinearMap.zero_apply, smul_zero]
  rw [Finset.sum_congr rfl hJac]
  -- the right side
  have hJ' : ∑ i ∈ range J, cbz m i •
      mode (chargeY hn Y (q + q') (mode (W.Y u) (ℓ + i) v)) (m + n - i) x =
      ∑ i ∈ range (K + 1), cbz m i •
        mode (chargeY hn Y (q + q') (mode (W.Y u) (ℓ + i) v)) (m + n - i) x := by
    symm
    refine Finset.sum_subset (Finset.range_mono hJK) fun i _ hi => ?_
    have hi' := Finset.mem_range.not.mp hi
    have h2 := hK 0 0 i (by omega)
    rw [E_zero] at h2
    change mode (W.Y u) (ℓ + i) v = 0 at h2
    rw [h2, map_zero, mode_zero, LinearMap.zero_apply, smul_zero]
  have hR : ∀ i ∈ range (K + 1), cbz m i •
      mode (chargeY hn Y (q + q') (mode (W.Y u) (ℓ + i) v)) (m + n - i) x =
      ∑ s ∈ S, ∑ t ∈ range (K + 1), (cbz m i * cbz (q - s.2) t) •
        mode (Y (mode (W.Y (E W h s.2 u)) (ℓ + (i + t : ℕ)) (E W h s.1 v)))
          (m + q - s.2 + (n + q' - s.1) - (i + t : ℕ)) x := by
    intro i _
    rw [chargeY_mode_product hn Y H hh q' hu v x ℓ m n hK i, hS, Finset.sum_product,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => smul_smul _ _ _
  rw [hJ', Finset.sum_congr rfl hR, Finset.sum_comm (s := range (K + 1)) (t := S)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_square_eq K (fun i t => (cbz m i * cbz (q - s.2) t) •
    mode (Y (mode (W.Y (E W h s.2 u)) (ℓ + (i + t : ℕ)) (E W h s.1 v)))
      (m + q - s.2 + (n + q' - s.1) - (i + t : ℕ)) x)
    (fun i t hit => by
      rw [hK s.2 s.1 (i + t) (by omega), map_zero, mode_zero, LinearMap.zero_apply, smul_zero])]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [add_sub_assoc m q, ← sum_cbz_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]

/-! ## §4  The twisted fields of all states -/

/-- The products add the charges. -/
theorem mode_mem_charge (H : TranslationCovariant W) (he : h ∈ W.parity 0) {q q' : ℤ} {u v : M}
    (hu : u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ))
    (hv : v ∈ End.eigenspace (mode (W.Y h) 0) (q' : ℂ)) (n : ℤ) :
    mode (W.Y u) n v ∈ End.eigenspace (mode (W.Y h) 0) ((q + q' : ℤ) : ℂ) := by
  rw [End.mem_eigenspace_iff] at hu hv ⊢
  have h1 := cur_comm H he 0 u n v
  rw [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul, Nat.cast_zero, add_zero,
    sub_zero] at h1
  rw [h1, hu, hv, map_smul, map_smul, mode_smul, LinearMap.smul_apply, ← add_smul, Int.cast_add,
    add_comm (q' : ℂ)]

variable (hq : ⨆ q : ℤ, End.eigenspace (mode (W.Y h) 0) (q : ℂ) = ⊤)

include hq in
theorem charge_isInternal :
    DirectSum.IsInternal fun q : ℤ => End.eigenspace (mode (W.Y h) 0) (q : ℂ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((End.eigenspaces_iSupIndep _).comp Int.cast_injective) hq

/-- **The twisted fields**: `Y'(u, z) = z^q Y(Δ(z)u, z)` on the states of charge `q`. -/
def flowY : M →ₗ[ℂ] (End ℂ X)⟦z^±⟧ :=
  (DirectSum.toModule ℂ ℤ _ fun q : ℤ => (chargeY hn Y q).comp
    (End.eigenspace (mode (W.Y h) 0) (q : ℂ)).subtype).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (charge_isInternal hq)).symm.toLinearMap

theorem flowY_of_mem {q : ℤ} {u : M} (hu : u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ)) :
    flowY hn Y hq u = chargeY hn Y q u := by
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap
      fun q : ℤ => End.eigenspace (mode (W.Y h) 0) (q : ℂ)) (charge_isInternal hq)).symm u =
        DirectSum.lof ℂ ℤ (fun q : ℤ => End.eigenspace (mode (W.Y h) 0) (q : ℂ)) q ⟨u, hu⟩ := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    exact (DirectSum.coeLinearMap_lof (fun q : ℤ => End.eigenspace (mode (W.Y h) 0) (q : ℂ)) q
      ⟨u, hu⟩).symm
  rw [flowY, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, DirectSum.toModule_lof]
  rfl

theorem flowY_truncation {x : X} (hY : ∀ u, ∃ N : ℤ, ∀ n : ℤ, N ≤ n → mode (Y u) n x = 0) (u : M) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → mode (flowY hn Y hq u) n x = 0 := by
  have hu : u ∈ ⨆ q : ℤ, End.eigenspace (mode (W.Y h) 0) (q : ℂ) := hq ▸ Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | mem q u hu =>
    rw [flowY_of_mem hn Y hq hu]
    exact chargeY_truncation hn Y hY q u
  | zero => exact ⟨0, fun n _ => by rw [map_zero, mode_zero, LinearMap.zero_apply]⟩
  | add u v _ _ hu hv =>
    obtain ⟨N₁, h₁⟩ := hu
    obtain ⟨N₂, h₂⟩ := hv
    exact ⟨max N₁ N₂, fun n hn => by
      rw [map_add, mode_add, LinearMap.add_apply, h₁ n (le_trans (le_max_left _ _) hn),
        h₂ n (le_trans (le_max_right _ _) hn), add_zero]⟩

/-- **The Jacobi identity of the twisted fields.**  Let `P` be a space of states that is stable
under Li's operators and is spanned by states with charges, and let the Jacobi identity of the
fields `Y` hold on the vector `x` for all states of `P`.  Then the Jacobi identity of the twisted
fields holds on `x` for all states of `P`. -/
theorem flowY_jacobi (H : TranslationCovariant W) {c : ℂ} (hh : IsCurrent W h c) {P : Submodule ℂ M}
    (hE : ∀ (k : ℕ), ∀ u ∈ P, E W h k u ∈ P)
    (hP : P ≤ ⨆ q : ℤ, P ⊓ End.eigenspace (mode (W.Y h) 0) (q : ℂ)) {x : X}
    (hJ : ∀ u ∈ P, ∀ v ∈ P, ∀ ℓ m n : ℤ,
      JacobiSum (Y u) (Y v) (fun k => Y (mode (W.Y u) k v)) x ℓ m n)
    {u v : M} (hu : u ∈ P) (hv : v ∈ P) (ℓ m n : ℤ) :
    JacobiSum (flowY hn Y hq u) (flowY hn Y hq v) (fun k => flowY hn Y hq (mode (W.Y u) k v))
      x ℓ m n := by
  replace hv := hP hv
  induction hv using Submodule.iSup_induction' with
  | mem q' v hv =>
    replace hu := hP hu
    induction hu using Submodule.iSup_induction' with
    | mem q u hu =>
      have h1 := chargeY_jacobi hn Y H hh q' (End.mem_eigenspace_iff.mp hu.2) (v := v) (x := x)
        (fun r p => hJ _ (hE r u hu.1) _ (hE p v hv.1)) ℓ m n
      simp only [flowY_of_mem hn Y hq hu.2, flowY_of_mem hn Y hq hv.2,
        flowY_of_mem hn Y hq (mode_mem_charge H hh.even hu.2 hv.2 _)]
      exact h1
    | zero =>
      simp only [map_zero, mode_zero, LinearMap.zero_apply]
      exact JacobiSum.zero_left
    | add u₁ u₂ _ _ h₁ h₂ =>
      simp only [map_add, mode_add, LinearMap.add_apply]
      exact h₁.add_left h₂
  | zero =>
    simp only [map_zero]
    exact JacobiSum.zero_right
  | add v₁ v₂ _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add_right h₂

end

end VOA.LiOp
