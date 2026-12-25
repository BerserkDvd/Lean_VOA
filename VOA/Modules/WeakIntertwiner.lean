/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Huang.Intertwining
import VOA.Modules.ModuleMaps

/-!
# Intertwining operators between weak modules

Let `W` be a vertex operator algebra and `P`, `A`, `B` weak modules.  A *weak intertwining operator*
of type `(B; P, A)` (`WeakIntertwiner`) gives for every `b ∈ P` a field `∑_n b₍ₙ₎z^{−n−1}` from `A`
to `B`, with integral exponents, that satisfies the Jacobi identity with the states of `W`.

For ordinary modules an intertwining operator in the sense of I. Frenkel, Huang and Lepowsky
(`IsIntertwiningOperator`) has complex exponents, and the translation acts by the derivative.  Its
part with the exponents in a class `s + ℤ` is a weak intertwining operator
(`WeakIntertwiner.ofIntertwiningOperator`): the Jacobi identity relates only exponents of one class,
and it does not change when all fields are multiplied by a power of `z`.  Conversely nothing is
assumed here on the translation.

The vectors `b₍ₙ₎x` span a submodule of `B` (`WeakIntertwiner.span`); the `x ∈ A` with `b₍ₙ₎x ∈ R`
for all `b` in a submodule of `P`, and the `b ∈ P` with `b₍ₙ₎x ∈ R` for all `x` in a submodule of
`A`, are submodules (`WeakIntertwiner.rightStab`, `WeakIntertwiner.leftStab`). For a single vector
`b` the `x ∈ A` with `b₍ₙ₎x ∈ R` for all `n` are a submodule as well (`WeakIntertwiner.vecStab`), by
locality.

## Main declarations

* **`WeakIntertwiner`**, `WeakIntertwiner.comm`, `WeakIntertwiner.iterate`.
* `WeakIntertwiner.ofModule` — the action on a module.
* `WeakIntertwiner.ofIntertwiningOperator` — from the intertwining operators between ordinary
  modules.
* `WeakIntertwiner.comap`, `WeakIntertwiner.restrict` — the restriction along a homomorphism and to
  a submodule.
* **`WeakIntertwiner.span`**, `WeakIntertwiner.rightStab`, `WeakIntertwiner.leftStab`.
* `WeakIntertwiner.locality`, **`WeakIntertwiner.vecStab`**.

## References
* I. Frenkel, Y.-Z. Huang and J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
  modules*, Mem. Amer. Math. Soc. 104 (1993), no. 494.
-/

namespace VOA

open Module (End)
open Finset (range)

noncomputable section

variable {𝒱 ℬ M N : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup ℬ] [Module ℂ ℬ]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {W : VertexOperatorAlgebra 𝒱}

/-- **A weak intertwining operator** of type `(B; P, A)`: the modes `b₍ₙ₎ : A → B` of the vectors
`b` of `P`, with the Jacobi identity for the states of the algebra. -/
structure WeakIntertwiner (P : WeakModule W ℬ) (A : WeakModule W M) (B : WeakModule W N) where
  /-- The modes. -/
  act : ℬ →ₗ[ℂ] ℤ → (M →ₗ[ℂ] N)
  truncation : ∀ (b : ℬ) (x : M), ∃ L : ℕ, ∀ n : ℤ, (L : ℤ) ≤ n → act b n x = 0
  jacobi : ∀ (u : 𝒱) (b : ℬ) (x : M) (ℓ m n : ℤ), ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
    ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode (B.YM u) (ℓ + m - i) (act b (n + i) x) -
          negOnePow ℓ • act b (ℓ + n - i) (mode (A.YM u) (m + i) x)) =
      ∑ i ∈ range J, cbz m i • act (mode (P.YM u) (ℓ + i) b) (m + n - i) x

namespace WeakIntertwiner

variable {P : WeakModule W ℬ} {A : WeakModule W M} {B : WeakModule W N} (Φ : WeakIntertwiner P A B)

/-- **The commutator formula.** -/
theorem comm (u : 𝒱) (b : ℬ) (m n : ℤ) (x : M) : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
    mode (B.YM u) m (Φ.act b n x) - Φ.act b n (mode (A.YM u) m x) =
      ∑ i ∈ range J, cbz m i • Φ.act (mode (P.YM u) i b) (m + n - i) x := by
  obtain ⟨I₀, h⟩ := Φ.jacobi u b x 0 m n
  refine ⟨I₀, fun J hJ => ?_⟩
  have h1 := h (I₀ + 1) (Nat.le_succ _) J hJ
  have hm : 0 ∈ range (I₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos I₀)
  rw [Finset.sum_eq_single 0 (fun i _ hi => by
      rw [cbz_zero_left, ite_eq_right (by exact_mod_cast hi), mul_zero, zero_smul])
      (fun hn => absurd hm hn)] at h1
  have h2 : negOnePow 0 = 1 := by simp [negOnePow]
  simpa only [Nat.cast_zero, cbz_zero, pow_zero, one_mul, one_smul, h2, add_zero, zero_add,
    sub_zero] using h1

/-- **The modes of a product.** -/
theorem iterate (u : 𝒱) (b : ℬ) (ℓ n : ℤ) (x : M) : ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I →
    Φ.act (mode (P.YM u) ℓ b) n x = ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
        (mode (B.YM u) (ℓ - i) (Φ.act b (n + i) x) -
          negOnePow ℓ • Φ.act b (ℓ + n - i) (mode (A.YM u) i x)) := by
  obtain ⟨I₀, h⟩ := Φ.jacobi u b x ℓ 0 n
  refine ⟨I₀, fun I hI => ?_⟩
  have h1 := h I hI (I₀ + 1) (Nat.le_succ _)
  have hm : 0 ∈ range (I₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos I₀)
  rw [Finset.sum_eq_single (s := range (I₀ + 1)) 0 (fun i _ hi => by
      rw [cbz_zero_left, ite_eq_right (by exact_mod_cast hi), zero_smul])
      (fun hn => absurd hm hn)] at h1
  simp only [Nat.cast_zero, cbz_zero, one_smul, add_zero, zero_add, sub_zero] at h1
  exact h1.symm

/-- **The action on a module** as an intertwining operator of type `(A; W, A)`. -/
def ofModule (A : WeakModule W M) : WeakIntertwiner (adjointWeakModule W) A A where
  act :=
    { toFun := fun u n => mode (A.YM u) n
      map_add' := fun u v => by
        funext n
        rw [map_add, mode_add]
        rfl
      map_smul' := fun c u => by
        funext n
        rw [map_smul, mode_smul]
        rfl }
  truncation u x := by
    obtain ⟨L, hL⟩ := A.truncation u x
    exact ⟨L.toNat, fun n hn => hL n (by omega)⟩
  jacobi u v x ℓ m n := A.jacobi_sum u v x ℓ m n

omit [Module ℂ N] in
/-- A finite sum over the integers of terms that vanish outside `0 ≤ i < I₀`. -/
theorem finsum_int_eq_range {f : ℤ → N} {I₀ : ℕ} (h0 : ∀ i < 0, f i = 0)
    (h1 : ∀ i : ℤ, (I₀ : ℤ) ≤ i → f i = 0) {I : ℕ} (hI : I₀ ≤ I) :
    ∑ᶠ i : ℤ, f i = ∑ i ∈ range I, f i := by
  rw [finsum_eq_sum_of_support_subset (s := (range I).map Nat.castEmbedding) f fun i hi => ?_,
    Finset.sum_map]
  · rfl
  · have h2 : 0 ≤ i := not_lt.mp fun h => hi (h0 i h)
    have h3 : i < I₀ := not_le.mp fun h => hi (h1 i h)
    rw [Finset.coe_map]
    exact ⟨i.toNat, by simp only [Finset.coe_range, Set.mem_Iio]; omega, Int.toNat_of_nonneg h2⟩

/-- **The part of an intertwining operator between ordinary modules** with the exponents in the
class `s + ℤ`. -/
def ofIntertwiningOperator {A₁ : OrdVModule W ℬ} {A₂ : OrdVModule W M} {A₃ : OrdVModule W N}
    {Y : IntertwiningModes ℬ M N} (hY : IsIntertwiningOperator A₁ A₂ A₃ Y) (s : ℂ) :
    WeakIntertwiner A₁.toWeakModule A₂.toWeakModule A₃.toWeakModule where
  act :=
    { toFun := fun b n => Y (s + n) b
      map_add' := fun b c => by
        funext n
        rw [map_add]
        rfl
      map_smul' := fun a b => by
        funext n
        rw [map_smul]
        rfl }
  truncation b x := by
    obtain ⟨L, hL⟩ := hY.truncation b x s
    exact ⟨L.toNat, fun n hn => hL n (by omega)⟩
  jacobi u b x ℓ m n := by
    obtain ⟨L₁, hL₁⟩ := hY.truncation b x (s + n)
    obtain ⟨L₂, hL₂⟩ := A₂.truncation u x
    obtain ⟨L₃, hL₃⟩ := A₁.truncation u b
    refine ⟨(max L₁ (max (L₂ - m) (L₃ - ℓ))).toNat, fun I hI J hJ => ?_⟩
    have h := hY.jacobi u b x ℓ m (s + n)
    rw [finsum_int_eq_range (fun i hi => by rw [cbz_apply_neg ℓ hi, mul_zero, zero_smul])
        (fun i hi => by
          rw [hL₁ i (by omega), hL₂ (m + i) (by omega), map_zero, map_zero, smul_zero, sub_zero,
            smul_zero]) hI,
      finsum_int_eq_range (fun i hi => by rw [cbz_apply_neg m hi, zero_smul])
        (fun i hi => by rw [hL₃ (ℓ + i) (by omega), map_zero, LinearMap.zero_apply, smul_zero])
        hJ] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    · change ((-1 : ℂ) ^ i * cbz ℓ i) • (mode (A₃.YM u) (ℓ + m - i) (Y (s + (n + i : ℤ)) b x) -
        negOnePow ℓ • Y (s + (ℓ + n - i : ℤ)) b (mode (A₂.YM u) (m + i) x)) = _
      rw [show s + ((n + i : ℤ) : ℂ) = s + n + ((i : ℤ) : ℂ) by push_cast; ring,
        show s + ((ℓ + n - i : ℤ) : ℂ) = ℓ + (s + n) - ((i : ℤ) : ℂ) by push_cast; ring,
        negOnePow_natCast]
    · change _ = cbz m i • Y (s + (m + n - i : ℤ)) (mode (A₁.YM u) (ℓ + i) b) x
      rw [show s + ((m + n - i : ℤ) : ℂ) = m + (s + n) - ((i : ℤ) : ℂ) by push_cast; ring]

/-- **The restriction of an intertwining operator** along a homomorphism of vertex operator
algebras. -/
def comap {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℂ 𝒰] {U : VertexOperatorAlgebra 𝒰} {φ : 𝒰 →ₗ[ℂ] 𝒱}
    (hφ : IsVOAHom U W φ) : WeakIntertwiner (P.comap hφ) (A.comap hφ) (B.comap hφ) where
  act := Φ.act
  truncation := Φ.truncation
  jacobi u b x ℓ m n := Φ.jacobi (φ u) b x ℓ m n

/-- The restriction to the vectors `b` of a submodule. -/
def restrict (S : WeakModule.Submodule' P) : WeakIntertwiner S.toWeakModule A B where
  act := Φ.act ∘ₗ S.carrier.subtype
  truncation b := Φ.truncation b
  jacobi u b x ℓ m n := Φ.jacobi u b x ℓ m n

theorem restrict_act (S : WeakModule.Submodule' P) (b : S.carrier) (n : ℤ) (x : M) :
    (Φ.restrict S).act b n x = Φ.act (b : ℬ) n x := rfl

/-! ## Submodules -/

/-- **The submodule spanned by the vectors** `b₍ₙ₎x`, for `b` and `x` in submodules. -/
def span (S : WeakModule.Submodule' P) (T : WeakModule.Submodule' A) : WeakModule.Submodule' B where
  carrier := Submodule.span ℂ {y | ∃ b ∈ S.carrier, ∃ x ∈ T.carrier, ∃ n : ℤ, Φ.act b n x = y}
  act_mem u m y hy := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, x, hx, n, rfl⟩ := hy
      obtain ⟨J, hJ⟩ := Φ.comm u b m n x
      change mode (B.YM u) m (Φ.act b n x) ∈ _
      rw [sub_eq_iff_eq_add.mp (hJ J le_rfl)]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, S.act_mem u i hb, x, hx, _, rfl⟩))
        (Submodule.subset_span ⟨b, hb, _, T.act_mem u m hx, n, rfl⟩)
    | zero => rw [WeakModule.act_zero_right]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [WeakModule.act_add_right]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [WeakModule.act_smul_right]; exact Submodule.smul_mem _ c hy

theorem act_mem_span {S : WeakModule.Submodule' P} {T : WeakModule.Submodule' A} {b : ℬ}
    (hb : b ∈ S.carrier) {x : M} (hx : x ∈ T.carrier) (n : ℤ) :
    Φ.act b n x ∈ (Φ.span S T).carrier := Submodule.subset_span ⟨b, hb, x, hx, n, rfl⟩

/-- The vectors `x` with `b₍ₙ₎x ∈ R` for all `b` in a submodule. -/
def rightStab (S : WeakModule.Submodule' P) (R : WeakModule.Submodule' B) :
    WeakModule.Submodule' A where
  carrier :=
    { carrier := {x | ∀ b ∈ S.carrier, ∀ n : ℤ, Φ.act b n x ∈ R.carrier}
      zero_mem' := fun b _ n => by rw [map_zero]; exact R.carrier.zero_mem
      add_mem' := fun hx hy b hb n => by
        rw [map_add]
        exact R.carrier.add_mem (hx b hb n) (hy b hb n)
      smul_mem' := fun c x hx b hb n => by
        rw [map_smul]
        exact R.carrier.smul_mem c (hx b hb n) }
  act_mem u m x hx b hb n := by
    obtain ⟨J, hJ⟩ := Φ.comm u b m n x
    change Φ.act b n (mode (A.YM u) m x) ∈ _
    rw [← sub_sub_cancel (mode (B.YM u) m (Φ.act b n x)) (Φ.act b n (mode (A.YM u) m x)),
      hJ J le_rfl]
    exact R.carrier.sub_mem (R.act_mem u m (hx b hb n)) (R.carrier.sum_mem fun i _ =>
      R.carrier.smul_mem _ (hx _ (S.act_mem u i hb) _))

/-- The vectors `b` with `b₍ₙ₎x ∈ R` for all `x` in a submodule. -/
def leftStab (T : WeakModule.Submodule' A) (R : WeakModule.Submodule' B) :
    WeakModule.Submodule' P where
  carrier :=
    { carrier := {b | ∀ x ∈ T.carrier, ∀ n : ℤ, Φ.act b n x ∈ R.carrier}
      zero_mem' := fun x _ n => by rw [map_zero]; exact R.carrier.zero_mem
      add_mem' := fun hb hc x hx n => by
        rw [map_add]
        exact R.carrier.add_mem (hb x hx n) (hc x hx n)
      smul_mem' := fun c b hb x hx n => by
        rw [map_smul]
        exact R.carrier.smul_mem c (hb x hx n) }
  act_mem u m b hb x hx n := by
    obtain ⟨I, hI⟩ := Φ.iterate u b m n x
    change Φ.act (mode (P.YM u) m b) n x ∈ _
    rw [hI I le_rfl]
    exact R.carrier.sum_mem fun i _ => R.carrier.smul_mem _ (R.carrier.sub_mem
      (R.act_mem u _ (hb x hx _)) (R.carrier.smul_mem _ (hb _ (T.act_mem u _ hx) _)))

/-- **Locality**: for a state `u` and a vector `b` there is a `K` with
`∑_{i ≤ K} (−1)^i C(K, i) (u₍ₖ₊ₘ₋ᵢ₎b₍ₙ₊ᵢ₎ − (−1)^K b₍ₖ₊ₙ₋ᵢ₎u₍ₘ₊ᵢ₎) = 0`, `k = K`, for all `m`,
`n`. -/
theorem locality (u : 𝒱) (b : ℬ) : ∃ K : ℕ, ∀ (m n : ℤ) (x : M),
    ∑ i ∈ range (K + 1), ((-1 : ℂ) ^ i * cbz K i) •
      (mode (B.YM u) (K + m - i) (Φ.act b (n + i) x) -
        negOnePow K • Φ.act b (K + n - i) (mode (A.YM u) (m + i) x)) = 0 := by
  obtain ⟨L, hL⟩ := P.truncation u b
  refine ⟨L.toNat, fun m n x => ?_⟩
  obtain ⟨I₀, h⟩ := Φ.jacobi u b x (L.toNat : ℤ) m n
  have h1 := h (max I₀ (L.toNat + 1)) (le_max_left _ _) I₀ le_rfl
  rw [Finset.sum_eq_zero (s := range I₀) fun i _ => by
    rw [hL _ (by omega), map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]] at h1
  rw [← h1]
  refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_
  have hi' := Finset.mem_range.not.mp hi
  have h2 : cbz (L.toNat : ℤ) i = 0 := cbz_lt (by omega) (by omega)
  rw [h2, mul_zero, zero_smul]

/-- **The vectors `x` with `b₍ₙ₎x ∈ R`** for a single vector `b` and all `n` are a submodule. -/
def vecStab (b : ℬ) (R : WeakModule.Submodule' B) : WeakModule.Submodule' A where
  carrier :=
    { carrier := {x | ∀ n : ℤ, Φ.act b n x ∈ R.carrier}
      zero_mem' := fun n => by rw [map_zero]; exact R.carrier.zero_mem
      add_mem' := fun hx hy n => by
        rw [map_add]
        exact R.carrier.add_mem (hx n) (hy n)
      smul_mem' := fun c x hx n => by
        rw [map_smul]
        exact R.carrier.smul_mem c (hx n) }
  act_mem u m x hx n := by
    obtain ⟨K, hK⟩ := Φ.locality u b
    obtain ⟨T, hT⟩ := A.truncation u x
    -- descending induction on the index of the mode of `u`
    have key : ∀ (d : ℕ) (m n : ℤ), T - m ≤ d → Φ.act b n (mode (A.YM u) m x) ∈ R.carrier := by
      intro d
      induction d with
      | zero =>
        intro m n hm
        rw [hT m (by push_cast at hm; omega), map_zero]
        exact R.carrier.zero_mem
      | succ d ih =>
        intro m n hm
        have h1 := hK m (n - K) x
        rw [Finset.sum_range_succ'] at h1
        have h2 : ((-1 : ℂ) ^ 0 * cbz K ((0 : ℕ) : ℤ)) • (mode (B.YM u) (K + m - (0 : ℕ))
            (Φ.act b (n - K + (0 : ℕ)) x) - negOnePow K • Φ.act b (K + (n - K) - (0 : ℕ))
              (mode (A.YM u) (m + (0 : ℕ)) x)) ∈ R.carrier := by
          rw [eq_neg_of_add_eq_zero_right h1]
          refine R.carrier.neg_mem (R.carrier.sum_mem fun i _ => R.carrier.smul_mem _
            (R.carrier.sub_mem (R.act_mem u _ (hx _)) (R.carrier.smul_mem _ (ih _ _ ?_))))
          push_cast at hm ⊢
          omega
        rw [pow_zero, one_mul, Nat.cast_zero, cbz_zero, one_smul] at h2
        have h3 := R.carrier.sub_mem (R.act_mem u (K + m - 0) (hx (n - K + 0))) h2
        have h4 : mode (B.YM u) (K + m - 0) (Φ.act b (n - K + 0) x) -
            (mode (B.YM u) (K + m - 0) (Φ.act b (n - K + 0) x) - negOnePow K •
              Φ.act b (K + (n - K) - 0) (mode (A.YM u) (m + 0) x)) =
            negOnePow K • Φ.act b n (mode (A.YM u) m x) := by
          rw [sub_sub_cancel, add_zero, sub_zero, add_sub_cancel]
        change B.act u _ _ - _ ∈ _ at h3
        rw [WeakModule.act_def, h4] at h3
        have h5 := R.carrier.smul_mem (negOnePow K) h3
        rwa [smul_smul, negOnePow_mul_self, one_smul] at h5
    exact key (T - m).toNat m n (by omega)

end WeakIntertwiner

end

end VOA
