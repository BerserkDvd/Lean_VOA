/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Core.ModeCommutant
import VOA.Modules.ContragredientClose
import VOA.Modules.ModuleOfFields

/-!
# Contravariant pairings of two modules

Let `M` and `M'` be modules of a vertex operator algebra `W`, and let `θ` be a linear map of `W`,
for example the identity or an involution.  A pairing `B : M × M' → ℂ` is *contravariant*, twisted
by `θ`, if for a state `a` of weight `p`

  `B(a₍ₖ₎u, x) = (−1)^p ∑_j 1/j! B(u, (L₁^j θa)₍₂ₚ₋ₖ₋₂₋ⱼ₎x)`   (`Contravariant`).

For `θ = 1` this is the relation between the modes on a module and on its contragredient module.

**Theorem** (`contravariant_of_generators`).  Let `θ` preserve the vacuum, the weights and the
products with a set of generators of `W`.  A pairing that is contravariant for the generators is
contravariant.  For generators of weight one that are killed by `L₁` this means
`B(g₍ₖ₎u, x) = −B(u, (θg)₍₋ₖ₎x)` (`isContra_of_current`).

The modes on the right side are the adjoint modes `dualAdj` of `Modules.ContragredientTransport`.
They satisfy the Borcherds identity (`dualAdjResidualMvecAt_gen`), so the adjoint modes of a product
are given by those of the factors (`dualAdj_product`).

`OrdVModule.ofEnergy` makes an ordinary module out of a weak module with an energy grading.

## Main declarations

* `eigenspace_eq_piece`, **`OrdVModule.ofEnergy`**.
* `dualAdj_product`, `IsContra`, `IsContra.product`, `IsTwist`, `isContra_of_generators`.
* **`Contravariant`**, **`contravariant_of_generators`**, `isContra_of_current`,
  `Contravariant.eq_sum`.
* `VertexOperatorAlgebra.InvariantForm.IsFullyInvariant.current` — the currents for an invariant
  form.

## References
* I. Frenkel, Y.-Z. Huang and J. Lepowsky, *On axiomatic approaches to vertex operator algebras and
  modules*, Mem. Amer. Math. Soc. 104 (1993), no. 494.
-/

namespace VOA

open Module (End)
open Finset (range)

noncomputable section

universe u v

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}

/-! ## §1  Ordinary modules from the energy -/

section Energy

variable {M : Type v} [AddCommGroup M] [Module ℂ M] {T : End ℂ M} {h : ℂ} {G : ℕ → Submodule ℂ M}
  (hG : ∀ d, ∀ x ∈ G d, T x = (h + d) • x) (htop : ⨆ d, G d = ⊤)

include hG in
theorem piece_le_eigenspace (d : ℕ) : G d ≤ T.eigenspace (h + d) := fun x hx =>
  Module.End.mem_eigenspace_iff.mpr (hG d x hx)

include hG htop in
/-- The eigenspaces of an operator that is `h + d` on the pieces `G d` of a space. -/
theorem eigenspace_eq_piece (d : ℕ) : T.eigenspace (h + d) = G d := by
  refine le_antisymm ?_ (piece_le_eigenspace hG d)
  have h1 : (⊤ : Submodule ℂ M) = G d ⊔ ⨆ e ∈ {e | e ≠ d}, G e := by
    rw [← htop]
    refine le_antisymm (iSup_le fun e => ?_)
      (sup_le (le_iSup _ d) (iSup₂_le fun e _ => le_iSup _ e))
    by_cases he : e = d
    · exact he ▸ le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le e he le_rfl)
  have h2 : Disjoint (T.eigenspace (h + d)) (⨆ e ∈ {e | e ≠ d}, G e) := by
    refine ((Module.End.eigenspaces_iSupIndep T) (h + d)).mono_right (iSup₂_le fun e he => ?_)
    refine (piece_le_eigenspace hG e).trans (le_iSup₂_of_le (h + e) (fun h0 => he ?_) le_rfl)
    exact Nat.cast_injective (add_left_cancel h0)
  have h3 : T.eigenspace (h + d) = G d ⊔ T.eigenspace (h + d) ⊓ ⨆ e ∈ {e | e ≠ d}, G e := by
    rw [inf_comm, ← sup_inf_assoc_of_le _ (piece_le_eigenspace hG d), ← h1, top_inf_eq]
  rw [h3, h2.eq_bot, sup_bot_eq]

include hG htop in
theorem eigenspace_eq_bot {a : ℂ} (ha : ∀ d : ℕ, a ≠ h + d) : T.eigenspace a = ⊥ := by
  have h2 : Disjoint (T.eigenspace a) (⨆ d, G d) := by
    refine ((Module.End.eigenspaces_iSupIndep T) a).mono_right (iSup_le fun e => ?_)
    exact (piece_le_eigenspace hG e).trans (le_iSup₂_of_le (h + e) (ha e).symm le_rfl)
  rwa [htop, disjoint_top] at h2

end Energy

/-- **An ordinary module** from a weak module that is a sum of finite-dimensional subspaces `G d`,
`d ≥ 0`, on which the energy `L₀` is `h + d`. -/
def OrdVModule.ofEnergy {M : Type v} [AddCommGroup M] [Module ℂ M] (A : WeakModule W M) (h : ℂ)
    (G : ℕ → Submodule ℂ M)
    (hG : ∀ d, ∀ x ∈ G d, mode (A.YM W.conformalVector) 1 x = (h + d) • x) (htop : ⨆ d, G d = ⊤)
    (hfin : ∀ d, FiniteDimensional ℂ (G d)) : OrdVModule W M where
  toWeakModule := A
  weight a := (mode (A.YM W.conformalVector) 1).eigenspace a
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨Module.End.eigenspaces_iSupIndep _, eq_top_iff.mpr (htop ▸ iSup_le fun d => ?_)⟩
    exact (piece_le_eigenspace hG d).trans (le_iSup _ (h + d))
  L0_weight a x hx := Module.End.mem_eigenspace_iff.mp hx
  finrank a := by
    by_cases ha : ∃ d : ℕ, a = h + d
    · obtain ⟨d, rfl⟩ := ha
      rw [eigenspace_eq_piece hG htop d]
      exact hfin d
    · rw [eigenspace_eq_bot hG htop fun d hd => ha ⟨d, hd⟩]
      infer_instance
  boundedBelow := ⟨h.re, fun a ha => by
    by_cases h1 : ∃ d : ℕ, a = h + d
    · obtain ⟨d, rfl⟩ := h1
      rw [Complex.add_re, Complex.natCast_re]
      exact le_add_of_nonneg_right (Nat.cast_nonneg d)
    · exact absurd (eigenspace_eq_bot hG htop fun d hd => h1 ⟨d, hd⟩) ha⟩

/-! ## §2  Contravariant pairings -/

section Contra

variable {M : Type v} [AddCommGroup M] [Module ℂ M] {M' : Type u} [AddCommGroup M'] [Module ℂ M']

/-- **The adjoint modes of a product**, with finite sums. -/
theorem dualAdj_product (N : OrdVModule W M') {p q : ℤ} {s a : 𝒱} (hs : s ∈ W.grading p)
    (ha : a ∈ W.grading q) (ℓ k : ℤ) {β : ℂ} {x : M'} (hx : x ∈ N.weight β) :
    ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I →
      dualAdj N (p + q - ℓ - 1) (W.smul s ℓ a) k β x =
        ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz ℓ i) •
          (dualAdj N q a (k + i) (matchIdx p (ℓ - i) β) (dualAdj N p s (ℓ - i) β x) -
            negOnePow ℓ • dualAdj N p s i (matchIdx q (ℓ + k - i) β)
              (dualAdj N q a (ℓ + k - i) β x)) := by
  obtain ⟨K₁, hK₁⟩ := dualAdj_eventually_zero_below N hs hx
  obtain ⟨K₂, hK₂⟩ := dualAdj_eventually_zero_below N ha hx
  refine ⟨(max (ℓ - K₁) (ℓ + k - K₂)).toNat, fun I hI => ?_⟩
  have h := dualAdjResidualMvecAt_gen N hs ha ℓ 0 k hx
  unfold DualAdjResidualMvecAt at h
  rw [finsum_int_eq_sum_range _ I
      (fun i hi => by rw [cbz_apply_neg _ hi, mul_zero, zero_smul])
      (fun i hi => by
        rw [hK₁ (ℓ + 0 - i) (by omega), hK₂ (ℓ + k - i) (by omega), dualAdj_zero_vec N ha,
          dualAdj_zero_vec N hs, smul_zero, sub_zero, smul_zero]),
    finsum_eq_single _ (0 : ℤ) (fun i hi => by rw [cbz_zero_left, ite_eq_right hi, zero_smul]),
    cbz_zero_left, ite_eq_left rfl, one_smul, add_zero, zero_add, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negOnePow_natCast, zero_add]

variable (A : WeakModule W M) (N : OrdVModule W M') (θ : 𝒱 →ₗ[ℂ] 𝒱) (B : M →ₗ[ℂ] M' →ₗ[ℂ] ℂ)

/-- A state `a` of weight `p` is contravariant for a pairing `B` of two modules, twisted by `θ`: the
modes of `a` are adjoint to the adjoint modes of `θ a`. -/
def IsContra (p : ℤ) (a : 𝒱) : Prop :=
  ∀ (k : ℤ) (u : M) (β : ℂ), ∀ x ∈ N.weight β,
    B (mode (A.YM a) k u) x = B u (dualAdj N p (θ a) k β x)

variable {A N θ B}

theorem IsContra.zero (p : ℤ) : IsContra A N θ B p 0 := fun k u β x hx => by
  rw [map_zero, mode_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, map_zero,
    dualAdj_zero_state N _ _ hx, map_zero]

theorem IsContra.add {p : ℤ} {a b : 𝒱} (ha : θ a ∈ W.grading p) (hb : θ b ∈ W.grading p)
    (h : IsContra A N θ B p a) (h' : IsContra A N θ B p b) : IsContra A N θ B p (a + b) :=
  fun k u β x hx => by
  rw [map_add, mode_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h k u β x hx,
    h' k u β x hx, ← map_add, map_add θ, dualAdj_clean N ha k hx, dualAdj_clean N hb k hx,
    dualAdj_clean N (Submodule.add_mem _ ha hb) k hx, ← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  rw [map_add, map_add, mode_add, LinearMap.add_apply, smul_add]

theorem IsContra.smul_const {p : ℤ} {a : 𝒱} (ha : θ a ∈ W.grading p) (h : IsContra A N θ B p a)
    (c : ℂ) : IsContra A N θ B p (c • a) := fun k u β x hx => by
  rw [map_smul, mode_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h k u β x hx,
    ← map_smul, map_smul θ, dualAdj_clean N ha k hx,
    dualAdj_clean N (Submodule.smul_mem _ c ha) k hx, smul_comm, Finset.smul_sum]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  rw [map_smul, map_smul, mode_smul, LinearMap.smul_apply, smul_comm]

/-- The vacuum is contravariant. -/
theorem IsContra.vacuum (h1 : θ W.vacuum = W.vacuum) : IsContra A N θ B 0 W.vacuum :=
  fun k u β x hx => by
  rw [h1, dualAdj_clean N W.vacuum_mem k hx, A.vacuum_YM, zpow_zero, one_smul,
    show (0 : ℤ).toNat + 1 = 1 from rfl, Finset.sum_range_one, pow_zero, Module.End.one_apply,
    N.vacuum_YM, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, mode_one, mode_one]
  by_cases hk : k = -1
  · subst hk
    norm_num
  · rw [ite_eq_right hk, ite_eq_right (by push_cast; omega), LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **The products of contravariant states are contravariant.** -/
theorem IsContra.product {p q : ℤ} {s a : 𝒱} (hs : θ s ∈ W.grading p) (ha : θ a ∈ W.grading q)
    (h : IsContra A N θ B p s) (h' : IsContra A N θ B q a) {ℓ : ℤ}
    (hθ : θ (W.smul s ℓ a) = W.smul (θ s) ℓ (θ a)) :
    IsContra A N θ B (p + q - ℓ - 1) (W.smul s ℓ a) := fun k u β x hx => by
  obtain ⟨I₁, h1⟩ := A.product_mode s a u ℓ k
  obtain ⟨I₂, h2⟩ := dualAdj_product N hs ha ℓ k hx
  rw [hθ, h2 _ (le_max_right I₁ I₂)]
  refine (congrArg (fun y => B y x) (h1 _ (le_max_left I₁ I₂))).trans ?_
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    map_smul, map_sub, map_smul, h (ℓ - i) _ β x hx, h' (k + i) u _ _ (dualAdj_mem N _ _ _ _ _),
    h' (ℓ + k - i) _ β x hx, h i u _ _ (dualAdj_mem N _ _ _ _ _)]

/-- **A twist** for contravariant pairings, on a vertex operator algebra with a set `G` of
generators: a linear map that preserves the vacuum, the weights and the products with the
generators. -/
structure IsTwist (W : VertexOperatorAlgebra 𝒱) (G : Set 𝒱) (θ : 𝒱 →ₗ[ℂ] 𝒱) : Prop where
  vacuum : θ W.vacuum = W.vacuum
  grading : ∀ {d : ℤ} {a : 𝒱}, a ∈ W.grading d → θ a ∈ W.grading d
  smul : ∀ g ∈ G, ∀ (n : ℤ) (a : 𝒱), θ (W.smul g n a) = W.smul (θ g) n (θ a)

/-- **It is enough to check contravariance on homogeneous generators.** -/
theorem isContra_of_generators {G : Set 𝒱} (hG : W.GeneratedBy G) (hθ : IsTwist W G θ)
    (hh : ∀ g ∈ G, ∃ p, g ∈ W.grading p ∧ IsContra A N θ B p g) {p : ℤ} {a : 𝒱}
    (ha : a ∈ W.grading p) : IsContra A N θ B p a := by
  let S : Submodule ℂ 𝒱 :=
    { carrier := {a | ∀ p, IsContra A N θ B p (piHom W p a)}
      zero_mem' := fun p => by
        rw [map_zero]
        exact IsContra.zero p
      add_mem' := fun {a b} ha hb p => by
        rw [map_add]
        exact (ha p).add (hθ.grading (piHom_mem W p a)) (hθ.grading (piHom_mem W p b)) (hb p)
      smul_mem' := fun c a ha p => by
        rw [map_smul]
        exact (ha p).smul_const (hθ.grading (piHom_mem W p a)) c }
  have hS : S = ⊤ := by
    refine hG S (fun p => ?_) fun g hg n a ha p => ?_
    · by_cases hp : p = 0
      · subst hp
        rw [piHom_of_mem W W.vacuum_mem]
        exact IsContra.vacuum hθ.vacuum
      · rw [piHom_of_mem_ne W (Ne.symm hp) W.vacuum_mem]
        exact IsContra.zero p
    · obtain ⟨d, hd, hgC⟩ := hh g hg
      have h1 := ModeCommutant.mode_piHom hd n (p - d + n + 1) a
      rw [show d + (p - d + n + 1) - n - 1 = p by ring] at h1
      rw [← h1]
      have h2 := hgC.product (hθ.grading hd) (hθ.grading (piHom_mem W (p - d + n + 1) a))
        (ha (p - d + n + 1)) (hθ.smul g hg n (piHom W (p - d + n + 1) a))
      rwa [show d + (p - d + n + 1) - n - 1 = p by ring] at h2
  have h1 : a ∈ S := hS ▸ Submodule.mem_top
  have h2 := h1 p
  rwa [piHom_of_mem W ha] at h2

end Contra

/-- **A contravariant pairing** of two weak modules, twisted by a linear map `θ` of the algebra: for
a state `a` of weight `p`

  `B(a₍ₖ₎u, x) = (−1)^p ∑_j 1/j! B(u, (L₁^j θa)₍₂ₚ₋ₖ₋₂₋ⱼ₎x)`. -/
def Contravariant {M : Type*} [AddCommGroup M] [Module ℂ M] {M' : Type*} [AddCommGroup M']
    [Module ℂ M'] (A : WeakModule W M) (A' : WeakModule W M') (θ : 𝒱 →ₗ[ℂ] 𝒱)
    (B : M →ₗ[ℂ] M' →ₗ[ℂ] ℂ) : Prop :=
  ∀ (p : ℤ), ∀ a ∈ W.grading p, ∀ (k : ℤ) (u : M) (x : M'),
    B (mode (A.YM a) k u) x = (-1 : ℂ) ^ p • ∑ j ∈ range (p.toNat + 1), ((j.factorial : ℂ)⁻¹) •
      B u (mode (A'.YM ((W.L 1 ^ j) (θ a))) (2 * p - k - 2 - j) x)

section Contravariant

variable {M : Type v} [AddCommGroup M] [Module ℂ M] {M' : Type u} [AddCommGroup M'] [Module ℂ M']
  {A : WeakModule W M} {N : OrdVModule W M'} {θ : 𝒱 →ₗ[ℂ] 𝒱} {B : M →ₗ[ℂ] M' →ₗ[ℂ] ℂ}

/-- **A pairing that is contravariant for generators is contravariant.** -/
theorem contravariant_of_generators {G : Set 𝒱} (hG : W.GeneratedBy G) (hθ : IsTwist W G θ)
    (hh : ∀ g ∈ G, ∃ p, g ∈ W.grading p ∧ IsContra A N θ B p g) :
    Contravariant A N.toWeakModule θ B := by
  intro p a ha k u x
  have h1 := isContra_of_generators hG hθ hh ha
  have hx : x ∈ ⨆ β, N.weight β := by
    rw [N.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem β x hx =>
    rw [h1 k u β x hx, dualAdj_clean N (hθ.grading ha) k hx, map_smul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  | zero => simp only [map_zero, smul_zero, Finset.sum_const_zero]
  | add x y _ _ hx hy =>
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]

/-- Contravariance for a primary state of weight one: `B(g₍ₖ₎u, x) = −B(u, (θg)₍₋ₖ₎x)`. -/
theorem isContra_of_current {g : 𝒱} (hg : θ g ∈ W.grading 1) (h1 : W.L 1 (θ g) = 0)
    (h : ∀ (k : ℤ) (u : M) (x : M'), B (mode (A.YM g) k u) x =
      -B u (mode (N.YM (θ g)) (-k) x)) : IsContra A N θ B 1 g := fun k u β x hx => by
  rw [h, dualAdj_clean N hg k hx, show (1 : ℤ).toNat + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, h1, map_zero, mode_zero, LinearMap.zero_apply,
    smul_zero, add_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    zpow_one, map_smul, smul_eq_mul, neg_one_mul,
    show 2 * 1 - k - 2 - ((0 : ℕ) : ℤ) = -k by push_cast; ring]

end Contravariant

/-- **A primary state of weight one is skew-adjoint** for an invariant form:
`(g₍ₖ₎a, b) = −(a, g₍₋ₖ₎b)`. -/
theorem VertexOperatorAlgebra.InvariantForm.IsFullyInvariant.current
    {B : VertexOperatorAlgebra.InvariantForm W} (hB : B.IsFullyInvariant) {g : 𝒱}
    (hg : g ∈ W.grading 1) (h1 : W.L 1 g = 0) (k : ℤ) (a b : 𝒱) :
    B.form (W.smul g k a) b = -B.form a (W.smul g (-k) b) := by
  rw [hB 1 g hg k a b, show (1 : ℤ).toNat + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, h1, PreVertexAlgebra.smul_def,
    PreVertexAlgebra.smul_def, map_zero, mode_zero, LinearMap.zero_apply, map_zero, smul_zero,
    add_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, zpow_one,
    neg_one_smul, show 2 * 1 - k - 2 - ((0 : ℕ) : ℤ) = -k by push_cast; ring,
    PreVertexAlgebra.smul_def]

/-- The range of the sum in the contravariance may be enlarged. -/
theorem Contravariant.eq_sum {M : Type*} [AddCommGroup M] [Module ℂ M] {M' : Type*}
    [AddCommGroup M'] [Module ℂ M'] {A : WeakModule W M} {A' : WeakModule W M'} {θ : 𝒱 →ₗ[ℂ] 𝒱}
    {B : M →ₗ[ℂ] M' →ₗ[ℂ] ℂ} (h : Contravariant A A' θ B) {p : ℕ} {a : 𝒱}
    (ha : a ∈ W.grading p) (hθ : θ a ∈ W.grading p) {K : ℕ} (hK : p < K) (k : ℤ) (u : M)
    (x : M') :
    B (mode (A.YM a) k u) x = (-1 : ℂ) ^ p • ∑ j ∈ range K, ((j.factorial : ℂ)⁻¹) •
      B u (mode (A'.YM ((W.L 1 ^ j) (θ a))) (2 * p - k - 2 - j) x) := by
  rw [h p a ha k u x, zpow_natCast, Int.toNat_natCast]
  refine congrArg _ (Finset.sum_subset (Finset.range_subset_range.mpr hK) fun j _ hj => ?_)
  rw [Finset.mem_range, not_lt] at hj
  rw [W.L_one_pow_eq_zero hθ (by omega), map_zero, mode_zero, LinearMap.zero_apply, map_zero,
    smul_zero]

end

end VOA
