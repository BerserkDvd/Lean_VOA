/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.Sl2SemiInfiniteNormalOrder
import VOA.Examples.Sl2SemiInfiniteDifferential

/-!
# Finite forms of the commutator and normal ordering formulas

In a super vertex algebra with a translation operator, the commutator formula and the formula
for the modes of a normally ordered product are sums that are finite on every vector.  This
file states them in the form used for computations with explicit states:

* `NPCalc.comm_apply` — `u₍ₘ₎ v₍ₙ₎ x = ε v₍ₙ₎ u₍ₘ₎ x + ∑_{j<K} C(m, j) (u₍ⱼ₎v)₍ₘ₊ₙ₋ⱼ₎ x`, when
  `u₍ⱼ₎v = 0` for `j ≥ K`;
* `NPCalc.nprod_apply` — `(u₍₋₁₎v)₍ₙ₎ x = ∑_{j<K} u₍₋₁₋ⱼ₎ v₍ₙ₊ⱼ₎ x + ε ∑_{j<L} v₍ₙ₋₁₋ⱼ₎ u₍ⱼ₎ x`,
  when the modes `v₍ₙ₊ⱼ₎`, `j ≥ K`, and `u₍ⱼ₎`, `j ≥ L`, kill `x`;
* `NPCalc.zero_skew` — `u₍₀₎v = −ε (v₍₀₎u − T v₍₁₎u)` when `v₍ⱼ₎u = 0` for `j ≥ 2`;
* `NPCalc.T_eq`, `NPCalc.vacuum_mode`, `NPCalc.mode_Y_sum` — the translation of a state, the
  modes of the vacuum and of a finite sum;
* `NPCalc.Y_T`, `NPCalc.mode_Y_T`, `NPCalc.mode_T` — the field of a translated state is the
  derivative of the field, and a mode on a translated vector.
-/

namespace VOA.NPCalc

open Sl2SemiInfinite
open Module (End)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {V : SuperVertexAlgebra M}

/-- The modes of the vacuum. -/
theorem vacuum_mode (n : ℤ) (x : M) : mode (V.Y V.vacuum) n x = if n = -1 then x else 0 := by
  rw [V.vacuum_Y, mode_apply, FormalDist.one_apply]
  by_cases h : n = -1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    rfl

/-- The translation of a state is its mode `−2` on the vacuum. -/
theorem T_eq (H : TranslationCovariant V) (a : M) : H.T a = mode (V.Y a) (-2) V.vacuum := by
  have h := congrArg (fun f : End ℂ M => f V.vacuum) (H.covariant a 0)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, H.vacuum_zero, map_zero, sub_zero,
    LinearMap.smul_apply] at h
  have h0 : V.Y a 0 V.vacuum = a := by
    have := (V.creation a).1
    rwa [mode_apply] at this
  rw [h0] at h
  rw [h, mode_apply]
  norm_num

/-- A sum over the integers of a function that vanishes outside `−L ≤ m < K`, split into its
nonnegative and negative parts. -/
theorem finsum_int_split {A : Type*} [AddCommGroup A] (F : ℤ → A) (K L : ℕ)
    (hK : ∀ m : ℤ, (K : ℤ) ≤ m → F m = 0) (hL : ∀ m : ℤ, m < -(L : ℤ) → F m = 0) :
    ∑ᶠ m, F m = ∑ i ∈ Finset.range K, F (i : ℤ) + ∑ i ∈ Finset.range L, F (-(i : ℤ) - 1) := by
  have hs : Function.support F ⊆ ↑((Finset.range K).image (fun i : ℕ => (i : ℤ)) ∪
      (Finset.range L).image (fun i : ℕ => -(i : ℤ) - 1)) := by
    intro m hm
    simp only [Function.mem_support] at hm
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union,
      Set.mem_image, Set.mem_Iio]
    by_cases h0 : 0 ≤ m
    · left
      refine ⟨m.toNat, ?_, by omega⟩
      by_contra h
      exact hm (hK m (by omega))
    · right
      refine ⟨(-m - 1).toNat, ?_, by omega⟩
      by_contra h
      exact hm (hL m (by omega))
  have hdisj : Disjoint ((Finset.range K).image (fun i : ℕ => (i : ℤ)))
      ((Finset.range L).image (fun i : ℕ => -(i : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨i, _, rfl⟩ := h1
    obtain ⟨j, _, hj⟩ := h2
    omega
  rw [finsum_eq_sum_of_support_subset F hs, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => by simpa using h),
    Finset.sum_image (fun a _ b _ h => by
      have : -(a : ℤ) - 1 = -(b : ℤ) - 1 := h
      omega)]

/-- **The commutator formula on a vector**, with a bound on the singular products. -/
theorem comm_apply (H : TranslationCovariant V) {p q : ZMod 2} {u v : M}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (K : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → mode (V.Y u) j v = 0) (m n : ℤ) (x : M) :
    mode (V.Y u) m (mode (V.Y v) n x) = koszul p q • mode (V.Y v) n (mode (V.Y u) m x) +
      ∑ j ∈ Finset.range K, gBinom m j • mode (V.Y (mode (V.Y u) j v)) (m + n - j) x := by
  have h := congrArg (fun f : End ℂ M => f x) (H.mode_commutator_bound hu hv K hK m n)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.sum_apply] at h
  rw [← h]
  abel

/-- **The modes of a normally ordered product on a vector**, as finite sums. -/
theorem nprod_apply (H : TranslationCovariant V) {p q : ZMod 2} {u v : M}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q) (n : ℤ) (x : M) (K L : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → mode (V.Y v) (n + j) x = 0)
    (hL : ∀ j : ℕ, L ≤ j → mode (V.Y u) j x = 0) :
    mode (V.Y (mode (V.Y u) (-1) v)) n x =
      ∑ j ∈ Finset.range K, mode (V.Y u) (-1 - j) (mode (V.Y v) (n + j) x) +
        koszul p q • ∑ j ∈ Finset.range L, mode (V.Y v) (n - 1 - j) (mode (V.Y u) j x) := by
  rw [H.normal_product_mode hu hv n x, finsum_int_split _ K L, Finset.smul_sum]
  · congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [normalOrderedε_apply, ite_eq_left (Int.natCast_nonneg j), Module.End.mul_apply,
        mode_apply, mode_apply, show -(-1 - (j : ℤ)) - 1 = (j : ℤ) by ring,
        show -(n + (j : ℤ)) - 1 = -n - 1 - (j : ℤ) by ring]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [normalOrderedε_apply, ite_eq_right (by omega), LinearMap.smul_apply,
        Module.End.mul_apply, mode_apply, mode_apply,
        show -(n - 1 - (j : ℤ)) - 1 = -n - 1 - (-(j : ℤ) - 1) by ring,
        show -(j : ℤ) - 1 = -(j : ℤ) - 1 from rfl]
  · intro m hm
    rw [normalOrderedε_apply, ite_eq_left (by omega), Module.End.mul_apply]
    have h := hK m.toNat (by omega)
    rw [mode_apply] at h
    rw [show -n - 1 - m = -(n + (m.toNat : ℤ)) - 1 by omega, h, map_zero]
  · intro m hm
    rw [normalOrderedε_apply, ite_eq_right (by omega), LinearMap.smul_apply,
      Module.End.mul_apply]
    have h := hL (-m - 1).toNat (by omega)
    rw [mode_apply] at h
    rw [show m = -((-m - 1).toNat : ℤ) - 1 by omega, h, map_zero, smul_zero]

/-- **Skew symmetry for the zero product**, when the products of order at least two vanish. -/
theorem zero_skew (H : TranslationCovariant V) {p q : ZMod 2} {u v : M}
    (hu : u ∈ V.parity p) (hv : v ∈ V.parity q)
    (h2 : ∀ j : ℕ, 2 ≤ j → mode (V.Y v) j u = 0) :
    mode (V.Y u) 0 v = -(koszul p q • (mode (V.Y v) 0 u - H.T (mode (V.Y v) 1 u))) := by
  have h := comm_apply H hv hu 2 h2 (-1) 0 V.vacuum
  rw [(V.creation u).2 0 le_rfl, map_zero, (V.creation v).1, Finset.sum_range_succ,
    Finset.sum_range_one, gBinom_zero, one_smul] at h
  have e1 : gBinom (-1) 1 = -1 := by
    rw [gBinom]
    norm_num
  rw [e1] at h
  have h' : koszul q p • mode (V.Y u) 0 v =
      -(mode (V.Y v) 0 u - H.T (mode (V.Y v) 1 u)) := by
    have := h
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero, neg_smul, one_smul] at this
    rw [show (-1 : ℤ) + 0 = -1 by norm_num, (V.creation _).1,
      show (-1 : ℤ) - 1 = -2 by norm_num, ← T_eq H] at this
    rw [sub_eq_add_neg]
    exact eq_neg_of_add_eq_zero_left this.symm
  have hk : koszul q p = koszul p q := by rw [koszul, koszul, mul_comm]
  rw [hk] at h'
  have h3 := congrArg (fun y => koszul p q • y) h'
  simp only [smul_smul, koszul_mul_self, one_smul, smul_neg] at h3
  exact h3

/-- The modes of a finite sum of states. -/
theorem mode_Y_sum {ι : Type*} (S : Finset ι) (F : ι → M) (m : ℤ) (y : M) :
    mode (V.Y (∑ i ∈ S, F i)) m y = ∑ i ∈ S, mode (V.Y (F i)) m y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero, mode_zero, LinearMap.zero_apply]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, mode_add, LinearMap.add_apply, ih]

/-- **The field of a translated state** is the derivative of the field of the state. -/
theorem Y_T (H : TranslationCovariant V) (a : M) : V.Y (H.T a) = VOA.deriv (V.Y a) := by
  have hcov : ∀ (u : M) (s : ℤ), H.T (V.Y u s V.vacuum) = (s + 1) • V.Y u (s + 1) V.vacuum := by
    intro u s
    have h := DFunLike.congr_fun (TranslationCovariant.comm_Ycoeff H u s) V.vacuum
    rw [LinearMap.smul_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, H.vacuum_zero, map_zero, sub_zero] at h
    exact h
  have hom : ∀ {p : ZMod 2} {u : M}, u ∈ V.parity p → VOA.deriv (V.Y u) = V.Y (H.T u) := by
    intro p u hu
    refine V.goddard_uniquenessε _ (H.T u) (H.T_mem_parity hu)
      (fun q b hb => (V.locality u hu b hb).derivL) (fun m => ?_)
    refine TranslationCovariant.vacuum_recursion_eqε H (VOA.deriv (V.Y u)) (H.T u) ?_ ?_ ?_ m
    · intro s hs
      rw [deriv_apply, LinearMap.smul_apply]
      by_cases h1 : s + 1 = 0
      · rw [h1, zero_smul]
      · rw [V.Y_apply_vacuum_eq_zero u (by omega), smul_zero]
    · rw [deriv_apply, LinearMap.smul_apply, zero_add, one_smul, T_eq H, mode_apply]
      norm_num
    · intro s
      rw [deriv_apply, deriv_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, hcov]
  obtain ⟨a₀, h₀, a₁, h₁, rfl⟩ := V.toParityGrading.exists_parity_decomp a
  rw [map_add, map_add, map_add, ← hom h₀, ← hom h₁, map_add]

/-- The modes of a translated state. -/
theorem mode_Y_T (H : TranslationCovariant V) (a : M) (n : ℤ) (x : M) :
    mode (V.Y (H.T a)) n x = (-n) • mode (V.Y a) (n - 1) x := by
  rw [Y_T H, VOA.mode_deriv]
  rfl

/-- A mode on a translated vector. -/
theorem mode_T (H : TranslationCovariant V) (a : M) (n : ℤ) (x : M) :
    mode (V.Y a) n (H.T x) = H.T (mode (V.Y a) n x) + n • mode (V.Y a) (n - 1) x := by
  have h := DFunLike.congr_fun (TranslationCovariant.comm_Ycoeff H a (-n - 1)) x
  rw [LinearMap.smul_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, show -n - 1 + 1 = -n by ring] at h
  rw [mode_apply, mode_apply, show -(n - 1) - 1 = -n by ring]
  rw [neg_smul, sub_eq_iff_eq_add] at h
  rw [h]
  abel

end VOA.NPCalc
