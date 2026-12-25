/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.Sl2CosetConcreteSimple
import VOA.Modules.ModuleMaps

/-!
# The square-zero extension of a vertex algebra by a module

Let `V` be a vertex operator algebra and `M` a weak module, graded by the integers with
finite-dimensional pieces (`WeakModule.Graded`).  The space `V × M` is a vertex algebra with the
products

  `(u, x)₍ₙ₎(v, y) = (u₍ₙ₎v, u₍ₙ₎y + x₍ₙ₎v)`,
  `x₍ₙ₎v = ∑_{j ≥ 0} (−1)^{n+1+j} T^j/j! (v₍ₙ₊ⱼ₎x)`,

in which `M` is an ideal with zero products (`WeakModule.Graded.extension`); the second formula is
the skew symmetry, and `T = L₋₁` is the translation on `M`.  A module can thus be treated with the
tools for vertex algebras: a statement on `V × M` restricts to a statement on `M`.

The only step is the locality of the fields of `V` with those of `M`, which follows from the
commutator formula `[u₍ₘ₎, x₍ₙ₎] = ∑_i C(m, i) (u₍ᵢ₎x)₍ₘ₊ₙ₋ᵢ₎` (`WeakModule.mode_skew`).

## Main declarations

* `local_of_commutator` — a commutator formula implies locality.
* `WeakModule.trans`, `trD`, `trans_mode`, `mode_trD` — the translation and its divided powers.
* `WeakModule.skew`, **`mode_skew`** — the products `x₍ₙ₎v`, and the commutator formula.
* `WeakModule.Graded`, **`WeakModule.Graded.extension`**, `extension_mode`,
  `extensionTranslation`, `extension_natSupported`.
-/

namespace VOA

open Module (End)
open Finset (range)

universe u v

/-! ## §1  Commutators and locality -/

/-- **A commutator formula implies locality**: if `[a₍ₘ₎, b₍ₙ₎] = ∑_{i < I} C(m, i) c^i₍ₘ₊ₙ₋ᵢ₎`,
then `a` and `b` are mutually local. -/
theorem local_of_commutator {X : Type*} [AddCommGroup X] [Module ℂ X] {a b : FormalDist (End ℂ X)}
    (I : ℕ) (c : ℕ → ℤ → End ℂ X)
    (h : ∀ m n : ℤ, mode a m * mode b n - mode b n * mode a m =
      ∑ i ∈ range I, cbz m i • c i (m + n - i)) : Local a b := by
  let F : Fin I → FormalDist (End ℂ X) := fun j e => ((j : ℕ).factorial : ℂ)⁻¹ • c j (-e - 1)
  refine ⟨I, (local_iff_deltaSum _ I).mpr ⟨F, ?_⟩⟩
  funext e f
  have h1 := h (-e - 1) (-f - 1)
  rw [mode_apply, mode_apply, show -(-e - 1) - 1 = e by ring,
    show -(-f - 1) - 1 = f by ring] at h1
  let ev : FormalDist₂ (End ℂ X) →+ End ℂ X :=
    { toFun := fun g => g e f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h2 : (∑ j : Fin I, deltaDeriv (j : ℕ) (F j)) e f =
      ∑ j : Fin I, deltaDeriv (j : ℕ) (F j) e f :=
    map_sum ev (fun j : Fin I => deltaDeriv (j : ℕ) (F j)) Finset.univ
  rw [bracketDist_apply, h1, h2, ← Fin.sum_univ_eq_sum_range
    (fun i => cbz (-e - 1) i • c i (-e - 1 + (-f - 1) - i)) I]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ((∏ i ∈ range (j : ℕ), (-e - 1 - (i : ℤ)) : ℤ) : ℂ) * ((j : ℕ).factorial : ℂ)⁻¹ =
      cbz (-e - 1) j := by
    have h4 := gBinom_mul_factorial (-e - 1) j
    rw [cbz_apply_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast,
      eq_comm, eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm,
      h4]
    push_cast
    rfl
  rw [deltaDeriv_apply, ← Int.cast_smul_eq_zsmul ℂ]
  change _ = _ • (((j : ℕ).factorial : ℂ)⁻¹ • c j (-(e + f + 1 + ((j : ℕ) : ℤ)) - 1))
  rw [smul_smul, h3, show -(e + f + 1 + ((j : ℕ) : ℤ)) - 1 =
    -e - 1 + (-f - 1) - ((j : ℕ) : ℤ) by ring]

/-- The sum over a triangle of a function that vanishes for `i + l ≥ K` is the sum over the
square. -/
theorem sum_triangle_eq {X : Type*} [AddCommMonoid X] (K : ℕ) (f : ℕ → ℕ → X)
    (hf : ∀ i l, K ≤ i + l → f i l = 0) :
    ∑ j ∈ range K, ∑ i ∈ range (j + 1), f i (j - i) = ∑ i ∈ range K, ∑ l ∈ range K, f i l := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun l _ hl => hf i l ?_
  have := mt Finset.mem_range.mpr hl
  omega

/-- `(i + 1) C(m, i + 1) = m C(m − 1, i)`. -/
theorem cbz_succ_mul (m : ℤ) (i : ℕ) :
    ((i : ℂ) + 1) * cbz m ((i + 1 : ℕ) : ℤ) = m * cbz (m - 1) (i : ℤ) := by
  have hi : ((i.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 := gBinom_mul_factorial m (i + 1)
  have h2 := gBinom_mul_factorial (m - 1) i
  rw [prod_falling_succ, show (m : ℂ) - 1 = ((m - 1 : ℤ) : ℂ) by push_cast; ring, ← h2,
    Nat.factorial_succ] at h1
  rw [cbz_apply_nonneg _ (Int.natCast_nonneg _), cbz_apply_nonneg _ (Int.natCast_nonneg _),
    Int.toNat_natCast, Int.toNat_natCast]
  refine mul_left_cancel₀ hi ?_
  push_cast at h1 ⊢
  linear_combination h1

/-! ## §2  The translation on a module -/

namespace WeakModule

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}
  {M : Type v} [AddCommGroup M] [Module ℂ M] (A : WeakModule W M)

/-- The translation `T = L₋₁` on a module. -/
def trans : End ℂ M := mode (A.YM W.conformalVector) 0

/-- `[T, u₍ₙ₎] = −n u₍ₙ₋₁₎`. -/
theorem trans_mode (u : 𝒱) (n : ℤ) (x : M) :
    A.trans (mode (A.YM u) n x) =
      mode (A.YM u) n (A.trans x) - (n : ℂ) • mode (A.YM u) (n - 1) x := by
  have h1 := A.zero_mode_mode W.conformalVector u n x
  have h2 : mode (A.YM (mode (W.Y W.conformalVector) 0 u)) n x =
      -(n : ℂ) • mode (A.YM u) (n - 1) x := act_T_covariance A u n x
  rw [trans, h1, h2, neg_smul]
  abel

/-- The divided powers of the translation. -/
noncomputable def trD (j : ℕ) : End ℂ M := ((j.factorial : ℂ)⁻¹) • A.trans ^ j

@[simp] theorem trD_zero : A.trD 0 = 1 := by
  rw [trD, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]

theorem trans_trD (j : ℕ) (x : M) :
    A.trans (A.trD j x) = ((j : ℂ) + 1) • A.trD (j + 1) x := by
  have h1 : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [trD, trD, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, pow_succ',
    Module.End.mul_apply, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

/-- **The commutation of the modes with the divided powers of the translation**:
`u₍ₘ₎T^{(j)} = ∑_{i ≤ j} C(m, i) T^{(j−i)}u₍ₘ₋ᵢ₎`. -/
theorem mode_trD (u : 𝒱) (x : M) (j : ℕ) : ∀ m : ℤ,
    mode (A.YM u) m (A.trD j x) =
      ∑ i ∈ range (j + 1), cbz m i • A.trD (j - i) (mode (A.YM u) (m - i) x) := by
  induction j with
  | zero =>
    intro m
    rw [trD_zero, zero_add, Finset.sum_range_one, Nat.cast_zero, cbz_zero, one_smul, Nat.sub_zero,
      trD_zero, sub_zero]
    rfl
  | succ j ih =>
    intro m
    have hj : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    refine smul_right_injective M hj ?_
    change ((j : ℂ) + 1) • _ = ((j : ℂ) + 1) • _
    have h1 : mode (A.YM u) m (A.trans (A.trD j x)) =
        A.trans (mode (A.YM u) m (A.trD j x)) + (m : ℂ) • mode (A.YM u) (m - 1) (A.trD j x) := by
      rw [A.trans_mode]
      abel
    rw [← map_smul, ← trans_trD, h1, ih m, ih (m - 1), map_sum, Finset.smul_sum]
    -- the first sum, extended by a zero term
    have h2 : ∑ i ∈ range (j + 1), A.trans (cbz m i • A.trD (j - i) (mode (A.YM u) (m - i) x)) =
        ∑ i ∈ range (j + 1 + 1), (((j : ℂ) + 1 - i) * cbz m i) •
          A.trD (j + 1 - i) (mode (A.YM u) (m - i) x) := by
      rw [Finset.sum_range_succ _ (j + 1), show ((j : ℂ) + 1 - ((j + 1 : ℕ) : ℂ)) = 0 by
        push_cast; ring, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_smul, trans_trD, smul_smul, show j - i + 1 = j + 1 - i by omega, mul_comm,
        Nat.cast_sub hi']
      congr 2
      ring
    -- the second sum, with the index shifted by one
    have h3 : ∑ i ∈ range (j + 1), (m : ℂ) • cbz (m - 1) i •
          A.trD (j - i) (mode (A.YM u) (m - 1 - i) x) =
        ∑ i ∈ range (j + 1 + 1), ((i : ℂ) * cbz m i) •
          A.trD (j + 1 - i) (mode (A.YM u) (m - i) x) := by
      rw [Finset.sum_range_succ' _ (j + 1), Nat.cast_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← cbz_succ_mul, show j + 1 - (i + 1) = j - i by omega,
        show m - ((i + 1 : ℕ) : ℤ) = m - 1 - i by push_cast; ring]
      push_cast
      rfl
    rw [h2, h3, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    ring

/-! ## §3  The products of a vector of the module with a state -/

theorem skew_support (x : M) (n : ℤ) (c : 𝒱) : (Function.support fun j : ℕ =>
    negOnePow (n + 1 + j) • A.trD j (mode (A.YM c) (n + j) x)).Finite := by
  obtain ⟨N, hN⟩ := A.truncation c x
  refine (Finset.finite_toSet (range (N - n).toNat)).subset fun j hj => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hj (by
    change _ • A.trD j (mode (A.YM c) (n + j) x) = 0
    rw [hN (n + j) (by omega), map_zero, smul_zero])

/-- **The product `x₍ₙ₎c`** of a vector `x` of a module with a state `c`, by skew symmetry:
`x₍ₙ₎c = ∑_{j ≥ 0} (−1)^{n+1+j} T^{(j)} (c₍ₙ₊ⱼ₎x)`. -/
noncomputable def skew (x : M) (n : ℤ) : 𝒱 →ₗ[ℂ] M where
  toFun c := ∑ᶠ j : ℕ, negOnePow (n + 1 + j) • A.trD j (mode (A.YM c) (n + j) x)
  map_add' c d := by
    rw [← finsum_add_distrib (A.skew_support x n c) (A.skew_support x n d)]
    refine finsum_congr fun j => ?_
    rw [map_add, mode_add, LinearMap.add_apply, map_add, smul_add]
  map_smul' a c := by
    rw [RingHom.id_apply, smul_finsum' _ (A.skew_support x n c)]
    refine finsum_congr fun j => ?_
    rw [map_smul, mode_smul, LinearMap.smul_apply, map_smul, smul_comm]

/-- The product as a sum over any range beyond which the terms vanish. -/
theorem skew_eq_sum (x : M) (n : ℤ) (c : 𝒱) (K : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → mode (A.YM c) (n + j) x = 0) :
    A.skew x n c = ∑ j ∈ range K, negOnePow (n + 1 + j) • A.trD j (mode (A.YM c) (n + j) x) := by
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hj (by
    change _ • A.trD j (mode (A.YM c) (n + j) x) = 0
    rw [hK j (by omega), map_zero, smul_zero])

theorem skew_add (x y : M) (n : ℤ) (c : 𝒱) :
    A.skew (x + y) n c = A.skew x n c + A.skew y n c := by
  change ∑ᶠ j : ℕ, _ = (∑ᶠ j : ℕ, _) + ∑ᶠ j : ℕ, _
  rw [← finsum_add_distrib (A.skew_support x n c) (A.skew_support y n c)]
  refine finsum_congr fun j => ?_
  rw [map_add, map_add, smul_add]

theorem skew_smul (a : ℂ) (x : M) (n : ℤ) (c : 𝒱) : A.skew (a • x) n c = a • A.skew x n c := by
  change ∑ᶠ j : ℕ, _ = a • ∑ᶠ j : ℕ, _
  rw [smul_finsum' _ (A.skew_support x n c)]
  refine finsum_congr fun j => ?_
  rw [map_smul, map_smul, smul_comm]

theorem skew_zero (n : ℤ) (c : 𝒱) : A.skew 0 n c = 0 := by
  rw [A.skew_eq_sum 0 n c 0 fun j _ => map_zero _, Finset.sum_range_zero]

/-- A bound beyond which the modes of a state on a vector vanish, as a natural number. -/
theorem exists_nat_bound (c : 𝒱) (x : M) : ∃ P : ℕ, ∀ p : ℤ, (P : ℤ) ≤ p →
    mode (A.YM c) p x = 0 := by
  obtain ⟨N, hN⟩ := A.truncation c x
  exact ⟨N.toNat, fun p hp => hN p (by omega)⟩

/-- **The commutator formula**: `u₍ₘ₎(x₍ₙ₎c) − x₍ₙ₎(u₍ₘ₎c) = ∑_{i < I} C(m, i) (u₍ᵢ₎x)₍ₘ₊ₙ₋ᵢ₎c`, if
`u₍ᵢ₎x = 0` for `i ≥ I`. -/
theorem mode_skew (u : 𝒱) (x : M) {I : ℕ} (hI : ∀ i : ℕ, I ≤ i → mode (A.YM u) i x = 0) (m n : ℤ)
    (c : 𝒱) :
    mode (A.YM u) m (A.skew x n c) - A.skew x n (mode (W.Y u) m c) =
      ∑ i ∈ range I, cbz m i • A.skew (mode (A.YM u) i x) (m + n - i) c := by
  obtain ⟨P, hP⟩ := A.exists_nat_bound c x
  obtain ⟨P', hP'⟩ := A.exists_nat_bound (mode (W.Y u) m c) x
  choose R hR using fun i : ℕ => A.exists_nat_bound c (mode (A.YM u) i x)
  set K : ℕ := I + (P + P' + n.natAbs + (∑ i ∈ range I, R i) + (m + n).natAbs + I) with hK
  have hRle : ∀ i, i < I → R i ≤ ∑ i ∈ range I, R i := fun i hi =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  -- the first term
  have h1 : mode (A.YM u) m (A.skew x n c) =
      ∑ i ∈ range K, ∑ l ∈ range K, (negOnePow (n + 1 + (i + l : ℕ)) * cbz m i) •
        A.trD l (mode (A.YM u) (m - i) (mode (A.YM c) (n + (i + l : ℕ)) x)) := by
    rw [A.skew_eq_sum x n c K fun j hj => hP _ (by omega), map_sum,
      ← sum_triangle_eq K (fun i l => (negOnePow (n + 1 + (i + l : ℕ)) * cbz m i) •
        A.trD l (mode (A.YM u) (m - i) (mode (A.YM c) (n + (i + l : ℕ)) x)))
        (fun i l hil => by rw [hP _ (by omega), map_zero, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, A.mode_trD, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [smul_smul, Nat.add_sub_cancel' hi']
  -- the second term
  have h2 : A.skew x n (mode (W.Y u) m c) =
      ∑ i ∈ range K, ∑ l ∈ range K, (negOnePow (n + 1 + l) * ((-1 : ℂ) ^ i * cbz m i)) •
        A.trD l (mode (A.YM u) (m - i) (mode (A.YM c) (n + (i + l : ℕ)) x) -
          negOnePow m • mode (A.YM c) (m + (n + l) - i) (mode (A.YM u) i x)) := by
    rw [A.skew_eq_sum x n _ K fun j hj => hP' _ (by omega), Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [A.product_mode_of_bound u c x m (n + l) K (fun i hi => hP _ (by omega))
      (fun i hi => hI i (by omega)), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_smul, show n + (l : ℤ) + i = n + ((i + l : ℕ) : ℤ) by push_cast; ring]
  -- the right side
  have h3 : ∑ i ∈ range I, cbz m i • A.skew (mode (A.YM u) i x) (m + n - i) c =
      ∑ i ∈ range K, ∑ l ∈ range K, (cbz m i * negOnePow (m + n - i + 1 + l)) •
        A.trD l (mode (A.YM c) (m + (n + l) - i) (mode (A.YM u) i x)) := by
    have hIK : range I ⊆ range K := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hIK (fun i _ hi => by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hI i (not_lt.mp (mt Finset.mem_range.mpr hi)), map_zero, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hRi := hRle i hi'
    rw [A.skew_eq_sum _ _ c K fun j hj => hR i _ (by omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, show m + (n + (l : ℤ)) - i = m + n - i + l by ring]
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : negOnePow (n + 1 + ((i + l : ℕ) : ℤ)) = negOnePow (n + 1 + l) * (-1 : ℂ) ^ i := by
    rw [show n + 1 + ((i + l : ℕ) : ℤ) = n + 1 + l + (i : ℕ) by push_cast; ring, negOnePow_add,
      negOnePow_natCast]
  have e2 : negOnePow (m + n - i + 1 + l) = negOnePow (n + 1 + l) * negOnePow m * (-1 : ℂ) ^ i := by
    have h4 : negOnePow (-(i : ℤ)) = (-1 : ℂ) ^ i := by rw [VertexOperatorAlgebra.negOnePow_neg',
      negOnePow_natCast]
    rw [show m + n - (i : ℤ) + 1 + l = n + 1 + l + m + -(i : ℤ) by ring, negOnePow_add, h4,
      negOnePow_add]
  rw [e1, e2, map_sub, map_smul]
  module

/-- **The translation covariance of the products**: `T(x₍ₙ₎c) − x₍ₙ₎(L₋₁c) = −n x₍ₙ₋₁₎c`. -/
theorem trans_skew (x : M) (n : ℤ) (c : 𝒱) :
    A.trans (A.skew x n c) - A.skew x n (W.L (-1) c) = (-(n : ℂ)) • A.skew x (n - 1) c := by
  obtain ⟨P, hP⟩ := A.exists_nat_bound c x
  set K : ℕ := P + n.natAbs + 1 with hK
  rw [A.skew_eq_sum x n c K fun j hj => hP _ (by omega),
    A.skew_eq_sum x n (W.L (-1) c) (K + 1) fun j hj => by
      rw [A.mode_T, hP _ (by omega), smul_zero],
    A.skew_eq_sum x (n - 1) c (K + 1) fun j hj => hP _ (by omega), map_sum, Finset.smul_sum]
  have h1 : ∑ j ∈ range K, A.trans (negOnePow (n + 1 + j) • A.trD j (mode (A.YM c) (n + j) x)) =
      ∑ j ∈ range (K + 1), (negOnePow (n + j) * j) • A.trD j (mode (A.YM c) (n - 1 + j) x) := by
    rw [Finset.sum_range_succ' _ K, show (((0 : ℕ) : ℂ)) = 0 from Nat.cast_zero, mul_zero,
      zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, trans_trD, smul_smul, show n - 1 + ((j + 1 : ℕ) : ℤ) = n + j by push_cast; ring,
      show n + ((j + 1 : ℕ) : ℤ) = n + 1 + j by push_cast; ring]
    push_cast
    rfl
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : negOnePow (n + 1 + j) = -negOnePow (n + j) := by
    rw [show n + 1 + (j : ℤ) = n + j + 1 by ring, negOnePow_succ]
  rw [A.mode_T, map_smul, smul_smul, smul_smul, e1, show n - 1 + 1 + (j : ℤ) = n + j by ring,
    show n + (j : ℤ) - 1 = n - 1 + j by ring, ← sub_smul]
  congr 1
  push_cast
  ring

/-! ## §4  The extension -/

/-- The modes of the extension, on the product of the vertex algebra with the module. -/
noncomputable def extY : 𝒱 × M →ₗ[ℂ] (End ℂ (𝒱 × M))⟦z^±⟧ where
  toFun U := fun e => LinearMap.prod (W.Y U.1 e ∘ₗ LinearMap.fst ℂ 𝒱 M)
    (A.YM U.1 e ∘ₗ LinearMap.snd ℂ 𝒱 M + A.skew U.2 (-e - 1) ∘ₗ LinearMap.fst ℂ 𝒱 M)
  map_add' U U' := by
    funext e
    refine LinearMap.ext fun Z => Prod.ext ?_ ?_
    · change W.Y (U.1 + U'.1) e Z.1 = W.Y U.1 e Z.1 + W.Y U'.1 e Z.1
      rw [map_add]
      rfl
    · change A.YM (U.1 + U'.1) e Z.2 + A.skew (U.2 + U'.2) (-e - 1) Z.1 =
        A.YM U.1 e Z.2 + A.skew U.2 (-e - 1) Z.1 +
          (A.YM U'.1 e Z.2 + A.skew U'.2 (-e - 1) Z.1)
      rw [map_add, skew_add, show (A.YM U.1 + A.YM U'.1) e Z.2 = A.YM U.1 e Z.2 + A.YM U'.1 e Z.2
        from rfl]
      abel
  map_smul' a U := by
    funext e
    refine LinearMap.ext fun Z => Prod.ext ?_ ?_
    · change W.Y (a • U.1) e Z.1 = a • W.Y U.1 e Z.1
      rw [map_smul]
      rfl
    · change A.YM (a • U.1) e Z.2 + A.skew (a • U.2) (-e - 1) Z.1 =
        a • (A.YM U.1 e Z.2 + A.skew U.2 (-e - 1) Z.1)
      rw [map_smul, skew_smul, smul_add]
      rfl

/-- **The products of the extension**: `(u, x)₍ₙ₎(v, y) = (u₍ₙ₎v, u₍ₙ₎y + x₍ₙ₎v)`. -/
theorem mode_extY (U Z : 𝒱 × M) (n : ℤ) :
    mode (A.extY U) n Z =
      (mode (W.Y U.1) n Z.1, mode (A.YM U.1) n Z.2 + A.skew U.2 n Z.1) := by
  rw [mode_apply]
  refine Prod.ext rfl ?_
  change A.YM U.1 (-n - 1) Z.2 + A.skew U.2 (-(-n - 1) - 1) Z.1 = _
  rw [show -(-n - 1) - 1 = n by ring]
  rfl

theorem extY_split (U : 𝒱 × M) : A.extY U = A.extY (U.1, 0) + A.extY (0, U.2) := by
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem local_ext_left_left (u v : 𝒱) : Local (A.extY (u, 0)) (A.extY (v, 0)) := by
  obtain ⟨N, hN⟩ := W.regularity u v
  have hI : ∀ i : ℕ, N.toNat ≤ i → mode (W.Y u) i v = 0 := fun i hi => hN i (by omega)
  refine local_of_commutator N.toNat (fun i k => mode (A.extY (mode (W.Y u) i v, 0)) k)
    fun m n => LinearMap.ext fun Z => ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, mode_extY]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    exact (adjointWeakModule W).mode_comm u v hI m n Z.1
  · rw [Prod.snd_sum]
    simp only [skew_zero, add_zero, Prod.snd_sub, Prod.smul_snd]
    exact A.mode_comm u v hI m n Z.2

theorem local_ext_left_right (u : 𝒱) (x : M) : Local (A.extY (u, 0)) (A.extY (0, x)) := by
  obtain ⟨N, hN⟩ := A.truncation u x
  have hI : ∀ i : ℕ, N.toNat ≤ i → mode (A.YM u) i x = 0 := fun i hi => hN i (by omega)
  refine local_of_commutator N.toNat (fun i k => mode (A.extY (0, mode (A.YM u) i x)) k)
    fun m n => LinearMap.ext fun Z => ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, mode_extY]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp only [map_zero, mode_zero, LinearMap.zero_apply, Prod.fst_sub, Prod.smul_fst, smul_zero,
      Finset.sum_const_zero, sub_zero]
  · rw [Prod.snd_sum]
    simp only [map_zero, mode_zero, LinearMap.zero_apply, zero_add, skew_zero, add_zero,
      Prod.snd_sub, Prod.smul_snd]
    exact A.mode_skew u x hI m n Z.1

theorem local_ext_right_right (x y : M) : Local (A.extY (0, x)) (A.extY (0, y)) := by
  refine local_of_commutator 0 (fun _ _ => 0) fun m n => LinearMap.ext fun Z => ?_
  rw [Finset.sum_range_zero]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, mode_extY, map_zero, mode_zero,
    LinearMap.zero_apply, zero_add, sub_self]

/-- **The fields of the extension are mutually local.** -/
theorem local_ext (U Z : 𝒱 × M) : Local (A.extY U) (A.extY Z) := by
  rw [A.extY_split U, A.extY_split Z]
  refine Reconstruction.Local.add_left
    (Local.symm (Reconstruction.Local.add_left ?_ ?_))
    (Local.symm (Reconstruction.Local.add_left ?_ ?_))
  · exact A.local_ext_left_left Z.1 U.1
  · exact Local.symm (A.local_ext_left_right U.1 Z.2)
  · exact A.local_ext_left_right Z.1 U.2
  · exact A.local_ext_right_right Z.2 U.2

/-- **A grading of a weak module** by the integers, with finite-dimensional pieces, compatible with
the weights of the states. -/
structure Graded (A : WeakModule W M) where
  /-- The graded pieces. -/
  piece : ℤ → Submodule ℂ M
  isInternal : DirectSum.IsInternal piece
  finite : ∀ d, FiniteDimensional ℂ (piece d)
  mode_mem : ∀ {k l : ℤ} {u : 𝒱}, u ∈ W.grading k → ∀ {x : M}, x ∈ piece l → ∀ n : ℤ,
    mode (A.YM u) n x ∈ piece (k + l - n - 1)

/-- The products of two internal gradings. -/
theorem isInternal_prod {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {S : ℤ → Submodule ℂ X} {T : ℤ → Submodule ℂ Y} (hS : DirectSum.IsInternal S)
    (hT : DirectSum.IsInternal T) : DirectSum.IsInternal fun d => (S d).prod (T d) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro d
    rw [Submodule.disjoint_def]
    intro z hz hz'
    have h1 : (LinearMap.fst ℂ X Y) z ∈ ⨆ e, ⨆ _ : e ≠ d, S e := by
      have h2 := Submodule.mem_map_of_mem (f := LinearMap.fst ℂ X Y) hz'
      simp only [Submodule.map_iSup] at h2
      have h4 : ∀ e, ((S e).prod (T e)).map (LinearMap.fst ℂ X Y) ≤ S e := fun e => by
        rw [Submodule.map_le_iff_le_comap]
        exact fun y hy => hy.1
      exact IsConcreteLE.le_iff.mp (iSup₂_mono fun e _ => h4 e) h2
    have h3 : (LinearMap.snd ℂ X Y) z ∈ ⨆ e, ⨆ _ : e ≠ d, T e := by
      have h2 := Submodule.mem_map_of_mem (f := LinearMap.snd ℂ X Y) hz'
      simp only [Submodule.map_iSup] at h2
      have h4 : ∀ e, ((S e).prod (T e)).map (LinearMap.snd ℂ X Y) ≤ T e := fun e => by
        rw [Submodule.map_le_iff_le_comap]
        exact fun y hy => hy.2
      exact IsConcreteLE.le_iff.mp (iSup₂_mono fun e _ => h4 e) h2
    exact Prod.ext (Submodule.disjoint_def.mp (hS.submodule_iSupIndep d) _ hz.1 h1)
      (Submodule.disjoint_def.mp (hT.submodule_iSupIndep d) _ hz.2 h3)
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    have h1 : (⨆ d, S d) ≤ (⨆ d, (S d).prod (T d)).comap (LinearMap.inl ℂ X Y) :=
      iSup_le fun d v hv => Submodule.mem_iSup_of_mem d ⟨hv, Submodule.zero_mem _⟩
    have h2 : (⨆ d, T d) ≤ (⨆ d, (S d).prod (T d)).comap (LinearMap.inr ℂ X Y) :=
      iSup_le fun d v hv => Submodule.mem_iSup_of_mem d ⟨Submodule.zero_mem _, hv⟩
    have h3 := h1 (show x ∈ ⨆ d, S d by rw [hS.submodule_iSup_eq_top]; trivial)
    have h4 := h2 (show y ∈ ⨆ d, T d by rw [hT.submodule_iSup_eq_top]; trivial)
    have h5 := Submodule.add_mem _ (Submodule.mem_comap.mp h3) (Submodule.mem_comap.mp h4)
    simpa using h5

namespace Graded

variable {A} (G : A.Graded)

theorem trans_mem {l : ℤ} {x : M} (hx : x ∈ G.piece l) : A.trans x ∈ G.piece (l + 1) := by
  have h := G.mode_mem W.conformal_mem hx 0
  rwa [show (2 : ℤ) + l - 0 - 1 = l + 1 by ring] at h

theorem trD_mem (j : ℕ) {l : ℤ} {x : M} (hx : x ∈ G.piece l) : A.trD j x ∈ G.piece (l + j) := by
  refine Submodule.smul_mem _ _ ?_
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := G.trans_mem ih
    rwa [show l + (j : ℤ) + 1 = l + ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h

theorem skew_mem {k l : ℤ} {x : M} (hx : x ∈ G.piece l) {c : 𝒱} (hc : c ∈ W.grading k) (n : ℤ) :
    A.skew x n c ∈ G.piece (l + k - n - 1) := by
  obtain ⟨P, hP⟩ := A.exists_nat_bound c x
  rw [A.skew_eq_sum x n c (P + n.natAbs) fun j hj => hP _ (by omega)]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have h := G.trD_mem j (G.mode_mem hc hx (n + j))
  rwa [show k + l - (n + (j : ℤ)) - 1 + j = l + k - n - 1 by ring] at h

/-- **The square-zero extension** of a vertex operator algebra by a graded weak module. -/
noncomputable def extension : PreVertexAlgebra (𝒱 × M) where
  grading d := (W.grading d).prod (G.piece d)
  isInternal := isInternal_prod W.isInternal G.isInternal
  finrank d := by
    have := W.finrank d
    have := G.finite d
    exact Module.Finite.of_injective
      (LinearMap.prod
        ((LinearMap.fst ℂ 𝒱 M).restrict (p := (W.grading d).prod (G.piece d)) (q := W.grading d)
          fun z hz => hz.1)
        ((LinearMap.snd ℂ 𝒱 M).restrict (p := (W.grading d).prod (G.piece d)) (q := G.piece d)
          fun z hz => hz.2))
      fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => (p.1 : 𝒱)) h)
        (congrArg (fun p => (p.2 : M)) h))
  Y := A.extY
  vacuum := (W.vacuum, 0)
  vacuum_mem := ⟨W.vacuum_mem, Submodule.zero_mem _⟩
  grading_mode := by
    intro k l U hU Z hZ n
    rw [mode_extY]
    refine ⟨W.grading_mode _ hU.1 _ hZ.1 n, Submodule.add_mem _ (G.mode_mem hU.1 hZ.2 n) ?_⟩
    exact G.skew_mem hU.2 hZ.1 n
  vacuum_Y := by
    funext e
    refine LinearMap.ext fun Z => Prod.ext ?_ ?_
    · change W.Y W.vacuum e Z.1 = _
      rw [W.vacuum_Y, FormalDist.one_apply, FormalDist.one_apply]
      split_ifs <;> rfl
    · change A.YM W.vacuum e Z.2 + A.skew 0 (-e - 1) Z.1 = _
      rw [A.vacuum_YM, skew_zero, add_zero, FormalDist.one_apply, FormalDist.one_apply]
      split_ifs <;> rfl
  creation := by
    intro U
    have hv : ∀ (n : ℤ) (x : M), mode (A.YM W.vacuum) n x = if n = -1 then x else 0 := A.act_vacuum
    refine ⟨?_, fun n hn => ?_⟩
    · rw [mode_extY, (W.creation U.1).1, map_zero, zero_add]
      refine Prod.ext rfl ?_
      change A.skew U.2 (-1) W.vacuum = U.2
      rw [A.skew_eq_sum U.2 (-1) W.vacuum 1 fun j hj => by
          rw [hv, ite_eq_right (by omega)], Finset.sum_range_one, hv,
        ite_eq_left (by norm_num), trD_zero, Module.End.one_apply,
        show (-1 : ℤ) + 1 + ((0 : ℕ) : ℤ) = 0 by norm_num]
      simp [negOnePow]
    · rw [mode_extY, (W.creation U.1).2 n hn, map_zero, zero_add,
        A.skew_eq_sum U.2 n W.vacuum 0 fun j _ => by rw [hv, ite_eq_right (by omega)],
        Finset.sum_range_zero]
      rfl
  locality := A.local_ext
  regularity := by
    intro U Z
    obtain ⟨N₁, h₁⟩ := W.regularity U.1 Z.1
    obtain ⟨N₂, h₂⟩ := A.truncation U.1 Z.2
    obtain ⟨N₃, h₃⟩ := A.truncation Z.1 U.2
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    rw [mode_extY, h₁ n (by omega), h₂ n (by omega),
      A.skew_eq_sum U.2 n Z.1 0 fun j _ => h₃ _ (by omega), Finset.sum_range_zero, add_zero]
    rfl

@[simp] theorem extension_vacuum : G.extension.vacuum = (W.vacuum, 0) := rfl

/-- **The products of the extension.** -/
theorem extension_mode (U Z : 𝒱 × M) (n : ℤ) :
    mode (G.extension.Y U) n Z =
      (mode (W.Y U.1) n Z.1, mode (A.YM U.1) n Z.2 + A.skew U.2 n Z.1) := A.mode_extY U Z n

/-- The products of the states of the vertex algebra, on the extension. -/
theorem extension_mode_inl (u : 𝒱) (Z : 𝒱 × M) (n : ℤ) :
    mode (G.extension.Y (u, 0)) n Z = (mode (W.Y u) n Z.1, mode (A.YM u) n Z.2) := by
  rw [extension_mode, skew_zero, add_zero]

theorem mem_extension_grading {d : ℤ} {Z : 𝒱 × M} :
    Z ∈ G.extension.grading d ↔ Z.1 ∈ W.grading d ∧ Z.2 ∈ G.piece d := Iff.rfl

/-- The translation of the extension. -/
noncomputable def extensionTranslation :
    Sl2SemiInfinite.TranslationCovariant G.extension.toSuper where
  T := LinearMap.prodMap (W.L (-1)) A.trans
  vacuum_zero := by
    change (W.L (-1) W.vacuum, A.trans 0) = 0
    rw [W.L_neg_one_vacuum, map_zero]
    rfl
  covariant U := by
    intro m
    refine LinearMap.ext fun Z => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun ((Sl2CosetConcrete.voaTranslation W).covariant U.1 m) Z.1
    · change A.trans (A.YM U.1 m Z.2 + A.skew U.2 (-m - 1) Z.1) -
          (A.YM U.1 m (A.trans Z.2) + A.skew U.2 (-m - 1) (W.L (-1) Z.1)) =
        (m + 1 : ℤ) • (A.YM U.1 (m + 1) Z.2 + A.skew U.2 (-(m + 1) - 1) Z.1)
      have h1 := A.trans_mode U.1 (-m - 1) Z.2
      have h2 := A.trans_skew U.2 (-m - 1) Z.1
      rw [mode_apply, mode_apply, show -(-m - 1) - 1 = m by ring,
        show -(-m - 1 - 1) - 1 = m + 1 by ring] at h1
      rw [show -m - 1 - 1 = -(m + 1) - 1 by ring] at h2
      rw [map_add, h1, ← Int.cast_smul_eq_zsmul ℂ, smul_add]
      have h3 : A.trans (A.skew U.2 (-m - 1) Z.1) =
          (-((-m - 1 : ℤ) : ℂ)) • A.skew U.2 (-(m + 1) - 1) Z.1 +
            A.skew U.2 (-m - 1) (W.L (-1) Z.1) := by
        rw [← h2]
        abel
      rw [h3]
      push_cast
      module

/-- If the module has no pieces of negative degree, neither has the extension. -/
theorem extension_natSupported (h : ∀ d < 0, G.piece d = ⊥) :
    DSMor.NatSupported G.extension.toSuper.grading := by
  refine DSMor.natSupported_toSuper G.extension fun d hd => ?_
  change (W.grading d).prod (G.piece d) = ⊥
  rw [W.positivity d hd, h d hd, Submodule.prod_bot]

end Graded

end WeakModule

end VOA
