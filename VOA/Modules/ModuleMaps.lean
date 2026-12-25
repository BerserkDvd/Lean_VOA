/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.SimpleImage

/-!
# Maps between weak modules

General facts on weak modules of a vertex operator algebra:

* a module is determined by its modes (`WeakModule.eq_of_mode`);
* the Jacobi identity with finite sums (`WeakModule.jacobi_sum`, `WeakModule.ofJacobiSum`), and the
  modes of a product `u₍ℓ₎v` in terms of the modes of `u` and `v` (`WeakModule.product_mode`); a
  zero mode is a derivation (`WeakModule.zero_mode_mode`); the commutator formula
  (`WeakModule.mode_comm`) and the commutator with the energy `L₀` (`WeakModule.L0_mode`);
* the pullback of a module along a homomorphism of vertex operator algebras
  (`WeakModule.comap`), a submodule as a module (`WeakModule.Submodule'.toWeakModule`), and
  equivalences of modules (`WeakModule.Equiv`);
* the states whose modes are intertwined by a given linear map between two modules
  (`WeakModule.intertwined`): they contain the vacuum and are closed under all products.
-/

namespace VOA

open Module (End)
open Finset (range)

/-- An infinite sum over the integers whose terms vanish outside `0 ≤ i < I`. -/
theorem finsum_int_eq_sum_range {X : Type*} [AddCommMonoid X] (f : ℤ → X) (I : ℕ)
    (h1 : ∀ i : ℤ, i < 0 → f i = 0) (h2 : ∀ i : ℤ, (I : ℤ) ≤ i → f i = 0) :
    ∑ᶠ i, f i = ∑ i ∈ range I, f i := by
  rw [finsum_eq_sum_of_support_subset f (s := (range I).image fun i : ℕ => (i : ℤ))]
  · exact Finset.sum_image fun a _ b _ h => Int.ofNat_inj.mp h
  · intro i hi
    rw [Function.mem_support] at hi
    have h0 : 0 ≤ i := by
      by_contra h
      exact hi (h1 i (by omega))
    have h3 : i < I := by
      by_contra h
      exact hi (h2 i (by omega))
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i.toNat, by omega, by omega⟩

universe u v w

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-! ## §1  The Jacobi identity with finite sums -/

namespace WeakModule

variable {W : VertexOperatorAlgebra 𝒱} {M : Type v} [AddCommGroup M] [Module ℂ M]

/-- Two weak modules on the same space with the same modes are equal. -/
theorem eq_of_mode {A B : WeakModule W M}
    (h : ∀ (u : 𝒱) (n : ℤ) (x : M), mode (A.YM u) n x = mode (B.YM u) n x) : A = B := by
  have h1 : A.YM = B.YM := LinearMap.ext fun u => funext fun q => LinearMap.ext fun x => by
    have h2 := h u (-q - 1) x
    rwa [mode_apply, mode_apply, show -(-q - 1) - 1 = q by ring] at h2
  cases A
  cases B
  subst h1
  rfl

/-- **The Jacobi identity with finite sums**, over all sufficiently long ranges. -/
theorem jacobi_sum (A : WeakModule W M) (u v : 𝒱) (x : M) (ℓ m n : ℤ) :
    ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
          (mode (A.YM u) (ℓ + m - i) (mode (A.YM v) (n + i) x) -
            negOnePow ℓ • mode (A.YM v) (ℓ + n - i) (mode (A.YM u) (m + i) x)) =
        ∑ i ∈ range J, cbz m i • mode (A.YM (mode (W.Y u) (ℓ + i) v)) (m + n - i) x := by
  obtain ⟨N₁, h₁⟩ := A.truncation u x
  obtain ⟨N₂, h₂⟩ := A.truncation v x
  obtain ⟨N₃, h₃⟩ := W.regularity u v
  refine ⟨max (N₁ - m).toNat (max (N₂ - n).toNat (N₃ - ℓ).toNat), fun I hI J hJ => ?_⟩
  have hj := A.jacobi u v x ℓ m n
  rw [finsum_int_eq_sum_range _ I
      (fun i hi => by rw [cbz_apply_neg _ hi, mul_zero, zero_smul])
      (fun i hi => by rw [h₁ (m + i) (by omega), h₂ (n + i) (by omega), map_zero, map_zero,
        smul_zero, sub_zero, smul_zero]),
    finsum_int_eq_sum_range _ J
      (fun i hi => by rw [cbz_apply_neg _ hi, zero_smul])
      (fun i hi => by
        rw [PreVertexAlgebra.smul_def, h₃ (ℓ + i) (by omega), map_zero, mode_zero,
          LinearMap.zero_apply, smul_zero])] at hj
  simpa only [negOnePow_natCast, PreVertexAlgebra.smul_def] using hj

/-- **A weak module from the Jacobi identity with finite sums.** -/
def ofJacobiSum (YM : 𝒱 →ₗ[ℂ] (End ℂ M)⟦z^±⟧) (vacuum_YM : YM W.vacuum = 1)
    (truncation : ∀ (u : 𝒱) (x : M), ∃ N : ℤ, ∀ n : ℤ, N ≤ n → mode (YM u) n x = 0)
    (jacobi : ∀ (u v : 𝒱) (x : M) (ℓ m n : ℤ), ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
          (mode (YM u) (ℓ + m - i) (mode (YM v) (n + i) x) -
            negOnePow ℓ • mode (YM v) (ℓ + n - i) (mode (YM u) (m + i) x)) =
        ∑ i ∈ range J, cbz m i • mode (YM (mode (W.Y u) (ℓ + i) v)) (m + n - i) x) :
    WeakModule W M where
  YM := YM
  vacuum_YM := vacuum_YM
  truncation := truncation
  jacobi u v x ℓ m n := by
    obtain ⟨N₁, h₁⟩ := truncation u x
    obtain ⟨N₂, h₂⟩ := truncation v x
    obtain ⟨N₃, h₃⟩ := W.regularity u v
    obtain ⟨I₀, h⟩ := jacobi u v x ℓ m n
    set I := max I₀ (max (N₁ - m).toNat (max (N₂ - n).toNat (N₃ - ℓ).toNat)) with hI
    rw [finsum_int_eq_sum_range _ I
        (fun i hi => by rw [cbz_apply_neg _ hi, mul_zero, zero_smul])
        (fun i hi => by rw [h₁ (m + i) (by omega), h₂ (n + i) (by omega), map_zero, map_zero,
          smul_zero, sub_zero, smul_zero]),
      finsum_int_eq_sum_range _ I
        (fun i hi => by rw [cbz_apply_neg _ hi, zero_smul])
        (fun i hi => by
          rw [PreVertexAlgebra.smul_def, h₃ (ℓ + i) (by omega), map_zero, mode_zero,
            LinearMap.zero_apply, smul_zero])]
    simpa only [negOnePow_natCast, PreVertexAlgebra.smul_def] using
      h I (le_max_left _ _) I (le_max_left _ _)

/-- The modes of a finite sum of states. -/
theorem mode_YM_sum (A : WeakModule W M) {ι : Type*} (S : Finset ι) (F : ι → 𝒱) (n : ℤ) (x : M) :
    mode (A.YM (∑ i ∈ S, F i)) n x = ∑ i ∈ S, mode (A.YM (F i)) n x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero, mode_zero, LinearMap.zero_apply]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, mode_add, LinearMap.add_apply, ih]

/-- **The modes of a product** `u₍ℓ₎v` in terms of the modes of `u` and `v`. -/
theorem product_mode (A : WeakModule W M) (u v : 𝒱) (x : M) (ℓ n : ℤ) :
    ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → mode (A.YM (mode (W.Y u) ℓ v)) n x =
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
          (mode (A.YM u) (ℓ - i) (mode (A.YM v) (n + i) x) -
            negOnePow ℓ • mode (A.YM v) (ℓ + n - i) (mode (A.YM u) i x)) := by
  obtain ⟨I₀, h⟩ := A.jacobi_sum u v x ℓ 0 n
  refine ⟨I₀, fun I hI => ?_⟩
  have h1 := h I hI (I₀ + 1) (Nat.le_succ _)
  rw [Finset.sum_eq_single 0 (fun i _ hi => by
      rw [cbz_zero_left, ite_eq_right (by exact_mod_cast hi), zero_smul])
    (fun h0 => absurd (Finset.mem_range.mpr (Nat.succ_pos I₀)) h0)] at h1
  rw [Nat.cast_zero, cbz_zero_left, ite_eq_left rfl, one_smul, add_zero, zero_add, sub_zero] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => by rw [zero_add]

/-- The modes of a product, with a sum over any range beyond which the modes of the factors
vanish. -/
theorem product_mode_of_bound (A : WeakModule W M) (u v : 𝒱) (x : M) (ℓ n : ℤ) (I : ℕ)
    (hv : ∀ i : ℕ, I ≤ i → mode (A.YM v) (n + i) x = 0)
    (hu : ∀ i : ℕ, I ≤ i → mode (A.YM u) i x = 0) :
    mode (A.YM (mode (W.Y u) ℓ v)) n x =
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
          (mode (A.YM u) (ℓ - i) (mode (A.YM v) (n + i) x) -
            negOnePow ℓ • mode (A.YM v) (ℓ + n - i) (mode (A.YM u) i x)) := by
  obtain ⟨I₀, h⟩ := A.product_mode u v x ℓ n
  rw [h (max I₀ I) (le_max_left _ _)]
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => ?_
  have hi' : I ≤ i := not_lt.mp fun h => hi (Finset.mem_range.mpr h)
  rw [hv i hi', hu i hi', map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- **A zero mode acts by a derivation**: `u₍₀₎v₍ₖ₎x = (u₍₀₎v)₍ₖ₎x + v₍ₖ₎u₍₀₎x`. -/
theorem zero_mode_mode (A : WeakModule W M) (u v : 𝒱) (k : ℤ) (x : M) :
    mode (A.YM u) 0 (mode (A.YM v) k x) =
      mode (A.YM (mode (W.Y u) 0 v)) k x + mode (A.YM v) k (mode (A.YM u) 0 x) := by
  obtain ⟨I₀, h⟩ := A.jacobi_sum u v x 0 0 k
  have h1 := h (I₀ + 1) (Nat.le_succ _) (I₀ + 1) (Nat.le_succ _)
  have h0 : ∀ i ∈ range (I₀ + 1), i ≠ 0 → cbz 0 (i : ℤ) = 0 := fun i _ hi => by
    rw [cbz_zero_left, ite_eq_right (by exact_mod_cast hi)]
  have hm : 0 ∈ range (I₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos I₀)
  rw [Finset.sum_eq_single 0 (fun i hi hne => by rw [h0 i hi hne, mul_zero, zero_smul])
      (fun hn => absurd hm hn),
    Finset.sum_eq_single 0 (fun i hi hne => by rw [h0 i hi hne, zero_smul])
      (fun hn => absurd hm hn)] at h1
  have h2 : negOnePow 0 = 1 := by simp [negOnePow]
  simp only [Nat.cast_zero, cbz_zero, pow_zero, one_mul, one_smul, h2, add_zero, zero_add,
    sub_zero] at h1
  exact sub_eq_iff_eq_add.mp h1

/-- **The commutator formula**: the commutator of the modes of two states acting on a module. -/
theorem mode_comm (A : WeakModule W M) (u v : 𝒱) {I : ℕ}
    (hI : ∀ i : ℕ, I ≤ i → mode (W.Y u) i v = 0) (m n : ℤ) (x : M) :
    mode (A.YM u) m (mode (A.YM v) n x) - mode (A.YM v) n (mode (A.YM u) m x) =
      ∑ i ∈ range I, cbz m i • mode (A.YM (mode (W.Y u) i v)) (m + n - i) x := by
  obtain ⟨I₀, h⟩ := A.jacobi_sum u v x 0 m n
  have h1 := h (I₀ + 1) (Nat.le_succ _) (I₀ + I) (Nat.le_add_right _ _)
  have h0 : ∀ i ∈ range (I₀ + 1), i ≠ 0 → cbz 0 (i : ℤ) = 0 := fun i _ hi => by
    rw [cbz_zero_left, ite_eq_right (by exact_mod_cast hi)]
  have hm : 0 ∈ range (I₀ + 1) := Finset.mem_range.mpr (Nat.succ_pos I₀)
  rw [Finset.sum_eq_single 0 (fun i hi hne => by rw [h0 i hi hne, mul_zero, zero_smul])
      (fun hn => absurd hm hn)] at h1
  have h2 : negOnePow 0 = 1 := by simp [negOnePow]
  simp only [Nat.cast_zero, cbz_zero, pow_zero, one_mul, one_smul, h2, add_zero, zero_add,
    sub_zero] at h1
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left _ _)) fun i _ hi => ?_
  rw [hI i (not_lt.mp (mt Finset.mem_range.mpr hi)), map_zero, mode_zero, LinearMap.zero_apply,
    smul_zero]

/-- The modes of a translate: `(L₋₁u)₍ₙ₎ = −n u₍ₙ₋₁₎`. -/
theorem mode_T (A : WeakModule W M) (u : 𝒱) (n : ℤ) (x : M) :
    mode (A.YM (W.L (-1) u)) n x = (-(n : ℂ)) • mode (A.YM u) (n - 1) x :=
  act_T_covariance A u n x

/-- **The commutator of `L₀` with a mode**: `[L₀, u₍ₙ₎] = (L₀u)₍ₙ₎ − (n + 1) u₍ₙ₎`. -/
theorem L0_mode (A : WeakModule W M) (u : 𝒱) (n : ℤ) (x : M) :
    mode (A.YM W.conformalVector) 1 (mode (A.YM u) n x) =
      mode (A.YM u) n (mode (A.YM W.conformalVector) 1 x) + mode (A.YM (W.L 0 u)) n x -
        ((n : ℂ) + 1) • mode (A.YM u) n x := by
  obtain ⟨N, hN⟩ := W.regularity W.conformalVector u
  have hI : ∀ i : ℕ, N.toNat + 2 ≤ i → mode (W.Y W.conformalVector) i u = 0 :=
    fun i hi => hN i (by omega)
  have h1 := A.mode_comm W.conformalVector u hI 1 n x
  have h2 : ∑ i ∈ range (N.toNat + 2), cbz 1 i •
      mode (A.YM (mode (W.Y W.conformalVector) i u)) (1 + n - i) x =
      mode (A.YM (mode (W.Y W.conformalVector) 0 u)) (1 + n) x +
        mode (A.YM (mode (W.Y W.conformalVector) 1 u)) n x := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero (fun i _ => by
      rw [cbz_lt (by norm_num) (by push_cast; omega), zero_smul])]
    have e1 : cbz 1 1 = 1 := by simp [cbz, gBinom]
    rw [zero_add, zero_add, Nat.cast_one, Nat.cast_zero, e1, cbz_zero, one_smul, one_smul,
      sub_zero, show (1 : ℤ) + n - 1 = n by ring, add_comm]
  have h3 : mode (A.YM (mode (W.Y W.conformalVector) 0 u)) (1 + n) x =
      (-((1 + n : ℤ) : ℂ)) • mode (A.YM u) n x := by
    have h := A.mode_T u (1 + n) x
    rwa [show (1 : ℤ) + n - 1 = n by ring] at h
  have h4 : mode (W.Y W.conformalVector) 1 u = W.L 0 u := rfl
  rw [h2, h3, h4] at h1
  rw [sub_eq_iff_eq_add.mp h1]
  push_cast
  module

/-! ## §2  Pullback and intertwined states -/

section Comap

variable {𝒲 : Type w} [AddCommGroup 𝒲] [Module ℂ 𝒲] {T : VertexOperatorAlgebra 𝒲}
  {φ : 𝒱 →ₗ[ℂ] 𝒲}

/-- **The pullback of a weak module** along a homomorphism of vertex operator algebras. -/
def comap (A : WeakModule T M) (hφ : IsVOAHom W T φ) : WeakModule W M where
  YM := A.YM ∘ₗ φ
  vacuum_YM := by rw [LinearMap.comp_apply, hφ.map_vacuum, A.vacuum_YM]
  truncation u x := A.truncation (φ u) x
  jacobi u v x ℓ m n := by
    simpa only [LinearMap.comp_apply, hφ.map_smul] using A.jacobi (φ u) (φ v) x ℓ m n

@[simp] theorem comap_YM (A : WeakModule T M) (hφ : IsVOAHom W T φ) (u : 𝒱) :
    (A.comap hφ).YM u = A.YM (φ u) := rfl

end Comap

/-- **A weak submodule is a weak module.** -/
def Submodule'.toWeakModule {A : WeakModule W M} (P : Submodule' A) : WeakModule W P.carrier where
  YM :=
    { toFun := fun u e => (A.YM u e).restrict fun x hx => by
        have h := P.act_mem u (-e - 1) hx
        rwa [act_def, mode_apply, show -(-e - 1) - 1 = e by ring] at h
      map_add' := fun u v => by
        funext e
        ext x
        simp only [map_add, LinearMap.restrict_apply]
        rfl
      map_smul' := fun c u => by
        funext e
        ext x
        simp only [map_smul, LinearMap.restrict_apply]
        rfl }
  vacuum_YM := by
    funext e
    ext x
    change A.YM W.vacuum e x = _
    rw [A.vacuum_YM, FormalDist.one_apply, FormalDist.one_apply]
    split_ifs <;> rfl
  truncation u x := by
    obtain ⟨N, hN⟩ := A.truncation u x
    exact ⟨N, fun n hn => Subtype.ext (hN n hn)⟩
  jacobi u v x ℓ m n := by
    have key : ∀ f : ℤ → P.carrier, ((∑ᶠ i, f i : P.carrier) : M) = ∑ᶠ i, (f i : M) := fun f => by
      by_cases hf : (Function.support f).Finite
      · exact map_finsum P.carrier.subtype hf
      · have h2 : Function.support (fun i => (f i : M)) = Function.support f := by
          ext i
          simp
        rw [finsum_of_infinite_support hf, finsum_of_infinite_support (by rwa [h2])]
        rfl
    refine Subtype.ext ?_
    rw [key, key]
    exact A.jacobi u v x ℓ m n

@[simp] theorem Submodule'.toWeakModule_mode {A : WeakModule W M} (P : Submodule' A) (u : 𝒱) (n : ℤ)
    (x : P.carrier) : ((mode (P.toWeakModule.YM u) n x : P.carrier) : M) = mode (A.YM u) n x := rfl

/-- **An isomorphism of weak modules**: a linear equivalence that intertwines all modes.  The spaces
may lie in different universes; `WeakModuleEquiv` is the same notion for spaces in one universe. -/
structure Equiv (A : WeakModule W M) {N : Type w} [AddCommGroup N] [Module ℂ N]
    (B : WeakModule W N) where
  /-- The underlying linear equivalence. -/
  toLinearEquiv : M ≃ₗ[ℂ] N
  /-- The equivalence intertwines the modes. -/
  map_mode : ∀ (u : 𝒱) (n : ℤ) (x : M),
    toLinearEquiv (mode (A.YM u) n x) = mode (B.YM u) n (toLinearEquiv x)

variable {N : Type w} [AddCommGroup N] [Module ℂ N]

/-- **The states whose modes are intertwined** by a linear map between two weak modules. -/
def intertwined (A : WeakModule W M) (B : WeakModule W N) (f : M →ₗ[ℂ] N) : Submodule ℂ 𝒱 where
  carrier := {u | ∀ (n : ℤ) (x : M), f (mode (A.YM u) n x) = mode (B.YM u) n (f x)}
  add_mem' hu hv n x := by
    simp only [map_add, mode_add, LinearMap.add_apply, hu n x, hv n x]
  zero_mem' n x := by
    simp only [map_zero, mode_zero, LinearMap.zero_apply]
  smul_mem' c u hu n x := by
    simp only [map_smul, mode_smul, LinearMap.smul_apply, hu n x]

theorem mem_intertwined {A : WeakModule W M} {B : WeakModule W N} {f : M →ₗ[ℂ] N} {u : 𝒱} :
    u ∈ intertwined A B f ↔
      ∀ (n : ℤ) (x : M), f (mode (A.YM u) n x) = mode (B.YM u) n (f x) := Iff.rfl

theorem vacuum_mem_intertwined (A : WeakModule W M) (B : WeakModule W N) (f : M →ₗ[ℂ] N) :
    W.vacuum ∈ intertwined A B f := by
  intro n x
  rw [A.vacuum_YM, B.vacuum_YM, mode_one, mode_one]
  split_ifs <;> simp

/-- **The modes of a product are intertwined** by a pair of maps `f` (of the states) and `g` (of the
modules) that intertwines the modes of the factors, if `f` preserves the product. -/
theorem map_mode_product {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℂ 𝒲] {T : VertexOperatorAlgebra 𝒲}
    {A : WeakModule W M} {B : WeakModule T N} (f : 𝒱 →ₗ[ℂ] 𝒲) (g : M →ₗ[ℂ] N) {u v : 𝒱}
    (hu : ∀ (k : ℤ) (x : M), g (mode (A.YM u) k x) = mode (B.YM (f u)) k (g x))
    (hv : ∀ (k : ℤ) (x : M), g (mode (A.YM v) k x) = mode (B.YM (f v)) k (g x)) (ℓ : ℤ)
    (huv : f (mode (W.Y u) ℓ v) = mode (T.Y (f u)) ℓ (f v)) (k : ℤ) (x : M) :
    g (mode (A.YM (mode (W.Y u) ℓ v)) k x) =
      mode (B.YM (f (mode (W.Y u) ℓ v))) k (g x) := by
  obtain ⟨I, hI⟩ := A.product_mode u v x ℓ k
  obtain ⟨J, hJ⟩ := B.product_mode (f u) (f v) (g x) ℓ k
  rw [huv, hI (max I J) (le_max_left _ _), hJ (max I J) (le_max_right _ _), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_sub, map_smul, hu, hv, hv, hu]

/-- **The intertwined states are closed under all products.** -/
theorem product_mem_intertwined {A : WeakModule W M} {B : WeakModule W N} {f : M →ₗ[ℂ] N}
    {u v : 𝒱} (hu : u ∈ intertwined A B f) (hv : v ∈ intertwined A B f) (ℓ : ℤ) :
    mode (W.Y u) ℓ v ∈ intertwined A B f := by
  intro n x
  obtain ⟨I, hI⟩ := A.product_mode u v x ℓ n
  obtain ⟨J, hJ⟩ := B.product_mode u v (f x) ℓ n
  rw [hI (max I J) (le_max_left _ _), hJ (max I J) (le_max_right _ _), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_sub, map_smul, hu, hv, hv, hu]

end WeakModule

end VOA
