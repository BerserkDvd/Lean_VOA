/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Foundations.OperatorInsertion
import VOA.SphereCorrelators.RationalFunctions
import VOA.SphereCorrelators.VacuumFunctional

/-!
# Correlation functions on the sphere

Let `V` be a vertex superalgebra with a conformal vector (a `SuperNearVOA`) and let `ω` be a vacuum
functional on it.  The `n`-point function `⟨v₀(z₀) v₁(z₁) ⋯ v_{n-1}(z_{n-1})⟩` is a rational
function of the points.  As a function of `z₀` its only poles are at the other points, where the
polar parts are given by the operator products, and its value at `z₀ = ∞` is `ω(v₀) ⟨v₁(z₁) ⋯⟩`:

  `⟨v₀(z₀) v₁(z₁) ⋯⟩ = ω(v₀) ⟨v₁(z₁) ⋯⟩
      + ∑_j ± ∑_{m ≥ 0} (z₀ - z_j)^(-m-1) ⟨v₁(z₁) ⋯ (v₀₍ₘ₎ v_j)(z_j) ⋯⟩`.

The sign is the Koszul sign of `v₀` passing `v₁, …, v_{j-1}`.  Here this recursion is the
definition.  It treats the first insertion differently from the others; that the result does not
depend on the order of the insertions is proved in `SphereCorrelators.Permutation`.

## Main declarations

* `modeAt V p u j m w` — the mode `u₍ₘ₎` of a state of parity `p` acting on the `j`-th entry of the
  row `w`, with the Koszul signs of the earlier entries.
* `sphereCorr ω n` — **the `n`-point function**, a multilinear map from `n` states to the rational
  functions of `n` variables.
* `sphereCorr_succ`, `sphereCorr_succ_homog_zero`, `sphereCorr_succ_homog`, `sphereCorr_succ_range`
  — the recursion, in general, for a homogeneous first state, for homogeneous states with explicit
  signs, and with a finite range of summation.
* `sphereCorr_cons_vacuum` — the vacuum can be removed from the first position.
* `sphereCorr_koszulOp_all`, `sphereCorr_eq_zero_of_odd_sum` — invariance under `(-1)^F`; a
  correlation function with an odd number of odd insertions vanishes.
* `sphereCorr_one`, `sphereCorr_two` — one- and two-point functions.

## References

* P. Goddard, *Meromorphic conformal field theory* (1989); M. Gaberdiel and P. Goddard, *Axiomatic
  conformal field theory*, Comm. Math. Phys. 209 (2000), hep-th/9810019.
* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), for the recursion in the number of insertions.
-/

open scoped BigOperators

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-! ## The Koszul operators of a super near-VOA -/

/-- The operator that multiplies a state of parity `q` by the Koszul sign of `p` and `q`. -/
noncomputable abbrev koszulOp (V : SuperNearVOA 𝒱) (p : ZMod 2) : Module.End ℂ 𝒱 :=
  V.toParityGrading.koszulOp p

theorem koszulOp_parProj (V : SuperNearVOA 𝒱) (p q : ZMod 2) (x : 𝒱) :
    koszulOp V p (V.parProj q x) = koszul p q • V.parProj q x :=
  V.toParityGrading.koszulOp_homog p (V.parProj_mem q x)

theorem parProj_koszulOp (V : SuperNearVOA 𝒱) (p q : ZMod 2) (x : 𝒱) :
    V.parProj q (koszulOp V p x) = koszul p q • V.parProj q x := by
  rw [← koszulOp_parProj]
  exact homogProj_comm V.parity (koszulOp V p) (fun _ _ => V.toParityGrading.koszulOp_mem p) q x

@[simp] theorem koszulOp_vacuum (V : SuperNearVOA 𝒱) (p : ZMod 2) :
    koszulOp V p V.vacuum = V.vacuum := by
  rw [V.toParityGrading.koszulOp_homog p V.vacuum_parity, koszul_zero_right, one_smul]

/-- A Koszul operator passes the modes of a state of parity `p` with the Koszul sign. -/
theorem koszulOp_smul (V : SuperNearVOA 𝒱) {p : ZMod 2} {u : 𝒱} (hu : u ∈ V.parity p)
    (q : ZMod 2) (m : ℤ) (x : 𝒱) :
    koszulOp V q (V.smul u m x) = koszul q p • V.smul u m (koszulOp V q x) :=
  V.toParityGrading.koszulOp_apply_comm (f := mode (V.Y u) m)
    (fun _ _ hy => V.smul_mem_parity hu hy m) q x

/-- A vacuum functional is invariant under the Koszul operators. -/
theorem VacuumFunctional.map_koszulOp {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V)
    (p : ZMod 2) (x : 𝒱) : ω (koszulOp V p x) = ω x := by
  refine LinearMap.congr_fun (f := ω.toLinearMap ∘ₗ koszulOp V p) (g := ω.toLinearMap)
    (V.toParityGrading.linearMap_ext fun q y hy => ?_) x
  rw [LinearMap.comp_apply, V.toParityGrading.koszulOp_homog p hy, map_smul]
  rcases zmod2_cases q with rfl | rfl
  · rw [koszul_zero_right, one_smul]
  · rw [ω.map_odd y hy, smul_zero]

/-! ## Modes acting on an insertion -/

/-- The mode `u₍ₘ₎` of a state `u` of parity `p`, acting on the `j`-th entry of a row of states; the
earlier entries contribute their Koszul signs. -/
noncomputable def modeAt (V : SuperNearVOA 𝒱) (p : ZMod 2) (u : 𝒱) {n : ℕ}
    (j : Fin n) (m : ℤ) (w : Fin n → 𝒱) : Fin n → 𝒱 :=
  V.toParityGrading.actAt p (V.smul u m) j w

section modeAt

variable (V : SuperNearVOA 𝒱) (p : ZMod 2) (u : 𝒱) {n : ℕ}

theorem modeAt_lt {i j : Fin n} (hij : i < j) (m : ℤ) (w : Fin n → 𝒱) :
    modeAt V p u j m w i = koszulOp V p (w i) :=
  V.toParityGrading.actAt_lt p _ hij w

theorem modeAt_self (j : Fin n) (m : ℤ) (w : Fin n → 𝒱) :
    modeAt V p u j m w j = V.smul u m (w j) :=
  V.toParityGrading.actAt_self p _ j w

theorem modeAt_gt {i j : Fin n} (hji : j < i) (m : ℤ) (w : Fin n → 𝒱) :
    modeAt V p u j m w i = w i :=
  V.toParityGrading.actAt_gt p _ hji w

/-- Only the `j`-th entry depends on the state `u`. -/
theorem modeAt_eq_update (u' : 𝒱) (j : Fin n) (m m' : ℤ) (w : Fin n → 𝒱) :
    modeAt V p u j m w = Function.update (modeAt V p u' j m' w) j (V.smul u m (w j)) :=
  V.toParityGrading.actAt_eq_update p _ _ j w

theorem modeAt_update (j i : Fin n) (m : ℤ) (w : Fin n → 𝒱) (x : 𝒱) :
    modeAt V p u j m (Function.update w i x) =
      Function.update (modeAt V p u j m w) i
        (if i < j then koszulOp V p x else if i = j then V.smul u m x else x) :=
  V.toParityGrading.actAt_update p _ j i w x

@[simp] theorem modeAt_cons_zero (m : ℤ) (x : 𝒱) (w : Fin n → 𝒱) :
    modeAt V p u 0 m (Fin.cons x w) = Fin.cons (V.smul u m x) w :=
  V.toParityGrading.actAt_cons_zero p _ x w

@[simp] theorem modeAt_cons_succ (j : Fin n) (m : ℤ) (x : 𝒱) (w : Fin n → 𝒱) :
    modeAt V p u j.succ m (Fin.cons x w) = Fin.cons (koszulOp V p x) (modeAt V p u j m w) :=
  V.toParityGrading.actAt_cons_succ p _ j x w

end modeAt

/-- Modes of states of parities `p` and `q` on different entries of a multilinear map commute up to
the Koszul sign. -/
theorem map_modeAt_modeAt {M : Type*} [AddCommGroup M] [Module ℂ M] (V : SuperNearVOA 𝒱) {n : ℕ}
    (F : MultilinearMap ℂ (fun _ : Fin n => 𝒱) M) {p q : ZMod 2} {u v : 𝒱} (hu : u ∈ V.parity p)
    (hv : v ∈ V.parity q) {k l : Fin n} (hkl : k ≠ l) (m s : ℤ) (w : Fin n → 𝒱) :
    F (modeAt V q v l s (modeAt V p u k m w)) =
      koszul p q • F (modeAt V p u k m (modeAt V q v l s w)) :=
  V.toParityGrading.map_actAt_actAt F (f := mode (V.Y u) m) (g := mode (V.Y v) s)
    (fun _ _ hy => V.smul_mem_parity hu hy m) (fun _ _ hy => V.smul_mem_parity hv hy s) hkl w

theorem modeAt_koszulOp (V : SuperNearVOA 𝒱) {p : ZMod 2} {u : 𝒱} (hu : u ∈ V.parity p)
    (q : ZMod 2) {n : ℕ} (j : Fin n) (m : ℤ) (w : Fin n → 𝒱) :
    (fun i => koszulOp V q (modeAt V p u j m w i)) =
      Function.update (modeAt V p u j m (fun i => koszulOp V q (w i))) j
        (koszul q p • V.smul u m (koszulOp V q (w j))) := by
  funext i
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Function.update_of_ne h.ne, modeAt_lt V p u h, modeAt_lt V p u h,
      ParityGrading.koszulOp_comm]
  · rw [Function.update_self, modeAt_self]
    exact koszulOp_smul V hu q m (w i)
  · rw [Function.update_of_ne h.ne', modeAt_gt V p u h, modeAt_gt V p u h]

/-! ## The recursion -/

/-- If the modes `u₍ₘ₎ x` are inserted in a function `f` with `f 0 = 0`, only finitely many of the
nonnegative ones contribute. -/
theorem finite_support_modes (V : SuperNearVOA 𝒱) {M : Type*} [Zero M] (u x : 𝒱) (f : ℕ → 𝒱 → M)
    (hf : ∀ m, f m 0 = 0) : (Function.support fun m : ℕ => f m (V.smul u (m : ℤ) x)).Finite := by
  obtain ⟨N, hN⟩ := V.regularity u x
  refine (Set.finite_Iio N.toNat).subset fun m hm => ?_
  by_contra hge
  rw [Set.mem_Iio, not_lt] at hge
  exact hm ((congrArg (f m) (hN (m : ℤ) (by omega))).trans (hf m))

/-- The modes `u₍ₘ₎` with large `m` annihilate finitely many given states. -/
theorem exists_forall_smul_eq_zero (V : SuperNearVOA 𝒱) (u : 𝒱) {ι : Type*} [Finite ι]
    (w : ι → 𝒱) : ∃ N : ℕ, ∀ j, ∀ m : ℕ, N ≤ m → V.smul u (m : ℤ) (w j) = 0 := by
  choose N hN using fun j => V.regularity u (w j)
  obtain ⟨M, hM⟩ := (Set.finite_range fun j => (N j).toNat).bddAbove
  refine ⟨M, fun j m hm => hN j m ?_⟩
  have h : (N j).toNat ≤ M := hM ⟨j, rfl⟩
  omega

section recursion

variable {V : SuperNearVOA 𝒱} {n : ℕ}

theorem map_modeAt_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : MultilinearMap ℂ (fun _ : Fin n => 𝒱) M) (p : ZMod 2) {u : 𝒱} {j : Fin n} {m : ℤ}
    {w : Fin n → 𝒱} (h : V.smul u m (w j) = 0) : S (modeAt V p u j m w) = 0 :=
  S.map_coord_zero j (by rw [modeAt_self, h])

/-- The polar part of an `(n + 1)`-point function at `z₀ = z_{j+1}` is a finite sum. -/
theorem finite_support_polar (S : MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat n)) (p : ZMod 2)
    (u : 𝒱) (j : Fin n) (w : Fin n → 𝒱) :
    (Function.support fun m : ℕ =>
      zPole (n + 1) 0 j.succ m * shift0 n (S (modeAt V p u j m w))).Finite := by
  simp only [modeAt_eq_update V p u 0 j _ 0 w]
  exact finite_support_modes V u (w j)
    (fun m x => zPole (n + 1) 0 j.succ m * shift0 n (S (Function.update (modeAt V p 0 j 0 w) j x)))
    fun m => by rw [S.map_update_zero, map_zero, mul_zero]

/-- One step of the recursion that defines the correlation functions: from a multilinear map `S` in
`n` states, with values in functions of `z₀, …, z_{n-1}`, to one in `n + 1` states. -/
noncomputable def recursionStep (ω : VacuumFunctional V)
    (S : MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat n)) :
    MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝒱) (MvRat (n + 1)) where
  toFun v :=
    ω (v 0) • shift0 n (S fun k => v k.succ) +
      ∑ p : ZMod 2, ∑ j : Fin n, ∑ᶠ m : ℕ, zPole (n + 1) 0 j.succ m *
        shift0 n (S (modeAt V p (V.parProj p (v 0)) j m fun k => v k.succ))
  map_update_add' := by
    intro inst v i x y
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), map_add,
        add_smul]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← finsum_add_distrib (finite_support_polar S p _ j _) (finite_support_polar S p _ j _)]
      refine finsum_congr fun m => ?_
      rw [modeAt_eq_update V p (V.parProj p x + V.parProj p y) 0 j m m, V.smul_add_left,
        S.map_update_add, ← modeAt_eq_update, ← modeAt_eq_update, map_add, mul_add]
    | succ i =>
      have htail : ∀ z : 𝒱, (fun k : Fin n => Function.update v i.succ z k.succ) =
          Function.update (fun k : Fin n => v k.succ) i z := fun z =>
        Function.update_comp_eq_of_injective v (Fin.succ_injective n) i z
      simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, htail, S.map_update_add, map_add,
        smul_add]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← finsum_add_distrib (finite_support_polar S p _ j _) (finite_support_polar S p _ j _)]
      refine finsum_congr fun m => ?_
      rw [modeAt_update, modeAt_update, modeAt_update, ← mul_add, ← map_add, ← S.map_update_add]
      congr 4
      split_ifs
      · exact map_add _ x y
      · exact V.smul_add_right _ _ x y
      · rfl
  map_update_smul' := by
    intro inst v i c x
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
    cases i using Fin.cases with
    | zero =>
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _), map_smul,
        smul_eq_mul, smul_add, mul_smul, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [smul_finsum' c (finite_support_polar S p _ j _)]
      refine finsum_congr fun m => ?_
      rw [modeAt_eq_update V p (c • V.parProj p x) 0 j m m, V.smul_smul_left, S.map_update_smul,
        ← modeAt_eq_update, map_smul, mul_smul_comm]
    | succ i =>
      have htail : ∀ z : 𝒱, (fun k : Fin n => Function.update v i.succ z k.succ) =
          Function.update (fun k : Fin n => v k.succ) i z := fun z =>
        Function.update_comp_eq_of_injective v (Fin.succ_injective n) i z
      simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, htail, S.map_update_smul,
        map_smul, smul_add, smul_comm _ c, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [smul_finsum' c (finite_support_polar S p _ j _)]
      refine finsum_congr fun m => ?_
      rw [modeAt_update, modeAt_update, ← mul_smul_comm, ← map_smul, ← S.map_update_smul]
      congr 4
      split_ifs
      · exact map_smul _ c x
      · exact V.smul_smul_right _ c _ x
      · rfl

end recursion

/-- **The `n`-point function on the sphere** `⟨v₀(z₀) ⋯ v_{n-1}(z_{n-1})⟩` of a super near-VOA with
a vacuum functional `ω`, as a multilinear map from `n` states to the rational functions of `n`
variables.  It is defined by recursion on `n`, see `sphereCorr_succ`. -/
noncomputable def sphereCorr {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) :
    ∀ n : ℕ, MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat n)
  | 0 => MultilinearMap.constOfIsEmpty ℂ _ 1
  | n + 1 => recursionStep ω (sphereCorr ω n)

theorem sphereCorr_zero {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) (v : Fin 0 → 𝒱) :
    sphereCorr ω 0 v = 1 := rfl

/-- The recursion for arbitrary insertions: the first state is split into its even and odd parts. -/
theorem sphereCorr_succ {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    (v : Fin (n + 1) → 𝒱) :
    sphereCorr ω (n + 1) v =
      (ω (v 0) : ℂ) • shift0 n (sphereCorr ω n (fun k => v k.succ)) +
      ∑ p : ZMod 2, ∑ j : Fin n,
        ∑ᶠ m : ℕ, zPole (n + 1) 0 j.succ m *
          shift0 n (sphereCorr ω n (modeAt V p (V.parProj p (v 0)) j m (fun k => v k.succ))) :=
  rfl

theorem sphereCorr_update_finsum {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    {ι : Type*} {f : ι → 𝒱} (hf : (Function.support f).Finite) (v : Fin n → 𝒱) (i : Fin n) :
    sphereCorr ω n (Function.update v i (∑ᶠ a : ι, f a)) =
      ∑ᶠ a : ι, sphereCorr ω n (Function.update v i (f a)) :=
  map_finsum ((sphereCorr ω n).toLinearMap v i) hf

/-- The polar parts in the recursion are finite sums. -/
theorem sphereCorr_finite_support {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    (p : ZMod 2) (u : 𝒱) (j : Fin n) (w : Fin n → 𝒱) :
    (Function.support fun m : ℕ =>
      zPole (n + 1) 0 j.succ m * shift0 n (sphereCorr ω n (modeAt V p u j m w))).Finite :=
  finite_support_polar (sphereCorr ω n) p u j w

/-! ## Homogeneous insertions -/

/-- The recursion for a homogeneous first state. -/
theorem sphereCorr_succ_homog_zero {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    {p : ZMod 2} {v : Fin (n + 1) → 𝒱} (hv0 : v 0 ∈ V.parity p) :
    sphereCorr ω (n + 1) v =
      (ω (v 0) : ℂ) • shift0 n (sphereCorr ω n (fun k => v k.succ)) +
      ∑ j : Fin n, ∑ᶠ m : ℕ, zPole (n + 1) 0 j.succ m *
        shift0 n (sphereCorr ω n (modeAt V p (v 0) j m (fun k => v k.succ))) := by
  rw [sphereCorr_succ, Finset.sum_eq_single p, V.parProj_of_mem hv0]
  · intro q _ hq
    refine Finset.sum_eq_zero fun j _ => finsum_eq_zero_of_forall_eq_zero fun m => ?_
    rw [V.parProj_of_mem_ne hq.symm hv0, map_modeAt_eq_zero _ q (V.smul_zero_leftε _ _), map_zero,
      mul_zero]
  · exact fun hp => absurd (Finset.mem_univ p) hp

/-- The recursion for a homogeneous first state, with a finite range of summation: `N` is a bound on
the order of the poles. -/
theorem sphereCorr_succ_range {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    {p : ZMod 2} {v : Fin (n + 1) → 𝒱} (hv0 : v 0 ∈ V.parity p) {N : ℕ}
    (hN : ∀ j : Fin n, ∀ m : ℕ, N ≤ m → V.smul (v 0) (m : ℤ) (v j.succ) = 0) :
    sphereCorr ω (n + 1) v =
      (ω (v 0) : ℂ) • shift0 n (sphereCorr ω n (fun k => v k.succ)) +
      ∑ j : Fin n, ∑ m ∈ Finset.range N, zPole (n + 1) 0 j.succ m *
        shift0 n (sphereCorr ω n (modeAt V p (v 0) j m (fun k => v k.succ))) := by
  rw [sphereCorr_succ_homog_zero ω hv0]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hge
  exact hm (by
    dsimp only
    rw [map_modeAt_eq_zero (sphereCorr ω n) p (w := fun k => v k.succ) (hN j m (not_lt.mp hge)),
      map_zero, mul_zero])

/-- On homogeneous entries the Koszul signs of `modeAt` can be collected in front. -/
theorem map_modeAt_homog {M : Type*} [AddCommGroup M] [Module ℂ M] (V : SuperNearVOA 𝒱) {n : ℕ}
    (S : MultilinearMap ℂ (fun _ : Fin n => 𝒱) M) (p : ZMod 2) (u : 𝒱) (j : Fin n) (m : ℤ)
    {r : Fin n → ZMod 2} {w : Fin n → 𝒱} (hw : ∀ i, w i ∈ V.parity (r i)) :
    S (modeAt V p u j m w) =
      (∏ i ∈ Finset.Iio j, koszul p (r i)) • S (Function.update w j (V.smul u m (w j))) :=
  V.toParityGrading.map_actAt_homog S p _ j hw

/-- **The recursion for homogeneous insertions**, with explicit Koszul signs. -/
theorem sphereCorr_succ_homog {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    {q : Fin (n + 1) → ZMod 2} {v : Fin (n + 1) → 𝒱}
    (hv : ∀ i : Fin (n + 1), v i ∈ V.parity (q i)) :
    sphereCorr ω (n + 1) v =
      (ω (v 0) : ℂ) • shift0 n (sphereCorr ω n (fun k => v k.succ)) +
      ∑ j : Fin n, (∏ i ∈ Finset.Iio j, koszul (q 0) (q i.succ)) •
        ∑ᶠ m : ℕ, zPole (n + 1) 0 j.succ m *
          shift0 n (sphereCorr ω n
            (Function.update (fun k => v k.succ) j (V.smul (v 0) (m : ℤ) (v j.succ)))) := by
  rw [sphereCorr_succ_homog_zero ω (hv 0)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_finsum' _ (finite_support_modes V (v 0) (v j.succ)
    (fun m x => zPole (n + 1) 0 j.succ m *
      shift0 n (sphereCorr ω n (Function.update (fun k => v k.succ) j x)))
    fun m => by rw [(sphereCorr ω n).map_update_zero, map_zero, mul_zero])]
  refine finsum_congr fun m => ?_
  rw [map_modeAt_homog V _ (q 0) (v 0) j m fun k => hv k.succ, map_smul, mul_smul_comm]

/-- The vacuum in the first position can be removed. -/
theorem sphereCorr_cons_vacuum {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    (w : Fin n → 𝒱) :
    sphereCorr ω (n + 1) (Fin.cons V.vacuum w) = shift0 n (sphereCorr ω n w) := by
  rw [sphereCorr_succ_homog_zero ω (v := Fin.cons V.vacuum w) V.vacuum_parity]
  simp only [Fin.cons_zero, Fin.cons_succ, ω.apply_vacuum, one_smul]
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun j _ => finsum_eq_zero_of_forall_eq_zero fun m => ?_
  have h0 : V.smul V.vacuum (m : ℤ) (w j) = 0 := by
    rw [SuperVertexAlgebra.smul_def, V.vacuum_Y, mode_one, ite_eq_right (by omega),
      LinearMap.zero_apply]
  rw [map_modeAt_eq_zero _ 0 h0, map_zero, mul_zero]

/-! ## Invariance under the parity automorphism -/

/-- Applying one Koszul operator to all insertions does not change a correlation function. -/
theorem sphereCorr_koszulOp_all {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) (q : ZMod 2) :
    ∀ (n : ℕ) (v : Fin n → 𝒱),
      sphereCorr ω n (fun i => koszulOp V q (v i)) = sphereCorr ω n v := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro v
    rw [sphereCorr_succ, sphereCorr_succ, ω.map_koszulOp, ih fun k => v k.succ]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
      finsum_congr fun m => ?_)
    rw [← ih (modeAt V p (V.parProj p (v 0)) j m fun k => v k.succ),
      modeAt_koszulOp V (V.parProj_mem p (v 0)), parProj_koszulOp, ← V.smul_smul_left,
      ← modeAt_eq_update]

/-- **A correlation function with an odd number of odd insertions vanishes.** -/
theorem sphereCorr_eq_zero_of_odd_sum {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) {n : ℕ}
    {q : Fin n → ZMod 2} {v : Fin n → 𝒱} (hv : ∀ i : Fin n, v i ∈ V.parity (q i))
    (hodd : ∑ i : Fin n, q i = 1) :
    sphereCorr ω n v = 0 := by
  have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, koszul 1 (q i) = koszul 1 (∑ i ∈ s, q i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, koszul_add_right, ih]
  have hinv := sphereCorr_koszulOp_all ω 1 n v
  rw [show (fun i => koszulOp V 1 (v i)) = fun i => koszul 1 (q i) • v i from
      funext fun i => V.toParityGrading.koszulOp_homog 1 (hv i),
    MultilinearMap.map_smul_univ, hprod, hodd, koszul_one_one, neg_one_smul] at hinv
  have h2 : (2 : ℂ) • sphereCorr ω n v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hinv.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ## One- and two-point functions -/

/-- **The one-point function**: `⟨v₀(z₀)⟩ = ω(v₀)`. -/
theorem sphereCorr_one {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) (v : Fin 1 → 𝒱) :
    sphereCorr ω 1 v = (ω (v 0) : ℂ) • (1 : MvRat 1) := by
  rw [sphereCorr_succ, sphereCorr_zero, map_one]
  simp

/-- **The two-point function**:
`⟨v₀(z₀) v₁(z₁)⟩ = ω(v₀) ω(v₁) + ∑_{m ≥ 0} ω(v₀₍ₘ₎ v₁) (z₀ - z₁)^(-m-1)`. -/
theorem sphereCorr_two {V : SuperNearVOA 𝒱} (ω : VacuumFunctional V) (v : Fin 2 → 𝒱) :
    sphereCorr ω 2 v =
      (ω (v 0) * ω (v 1)) • (1 : MvRat 2) +
      ∑ᶠ m : ℕ, ω (V.smul (v 0) (m : ℤ) (v 1)) • zPole 2 0 1 m := by
  rw [sphereCorr_succ]
  congr 1
  · rw [sphereCorr_one, map_smul, map_one, smul_smul]
    rfl
  · simp only [Fin.sum_univ_one]
    have hterm : ∀ (p : ZMod 2) (m : ℕ),
        zPole 2 0 (0 : Fin 1).succ m * shift0 1
            (sphereCorr ω 1 (modeAt V p (V.parProj p (v 0)) 0 m fun k => v k.succ)) =
          ω (V.smul (V.parProj p (v 0)) (m : ℤ) (v 1)) • zPole 2 0 1 m := by
      intro p m
      rw [sphereCorr_one, modeAt_self, map_smul, map_one, mul_smul_comm, mul_one]
      rfl
    have hfin := fun p : ZMod 2 =>
      sphereCorr_finite_support ω p (V.parProj p (v 0)) (0 : Fin 1) (fun k => v k.succ)
    refine (Fin.sum_univ_two _).trans ?_
    refine (finsum_add_distrib (hfin 0) (hfin 1)).symm.trans (finsum_congr fun m => ?_)
    rw [hterm 0 m, hterm 1 m, ← add_smul, ← map_add, ← V.smul_add_left, V.parProj_zero_add_one]

end VOA.SphereCorrelators
