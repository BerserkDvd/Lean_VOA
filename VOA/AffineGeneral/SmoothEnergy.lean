/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.WeylModule
import VOA.Examples.CosetStressTensor

/-!
# The energy of smooth modules, and the irreducibility of Weyl modules

The energy of a smooth module of level `k` is the zero mode `L₀` of the Sugawara vector of `V^k(𝔤)`
(`SmoothModule.energy`).  It satisfies `[L₀, x₍ₙ₎] = −n x₍ₙ₎`, and on a vector killed by the
positive modes it is the Casimir operator divided by `2(k + h)`, `h` the dual Coxeter number
(`SmoothModule.energy_primary`).  So if the Casimir operator is a scalar `c` on `E`, the Weyl module
`V^k(E)` has the conformal weights `c / (2(k + h)) + d`, `d = 0, 1, …` (`weyl_energy_piece`).

**A criterion for irreducibility** (`weyl_irreducible_of_casimir`).  Let `E` be an irreducible
representation of `𝔤` on which the Casimir operator is the scalar `c`.  If for `d > 0` the number
`c + 2(k + h)d` is not an eigenvalue of the Casimir operator on the piece of degree `d` of `V^k(E)`,
then `V^k(E)` is irreducible.  Indeed a submodule is graded; its vectors of the lowest degree `d`
are killed by the positive modes, so on them the Casimir operator is `c + 2(k + h)d`.

## Main declarations

* `WeakModule.energy`, `WeakModule.energy_mode`.
* `SmoothModule.energy`, `SmoothModule.energy_op`, `SmoothModule.energy_eq`,
  `SmoothModule.energy_congr`, **`SmoothModule.energy_primary`**.
* `SmoothModule.submodule`, `SmoothModule.irreducible_iff` — submodules in terms of the currents.
* `repCasimir`, **`weyl_energy`**, `weyl_energy_piece`.
* **`weyl_irreducible_of_casimir`**.
-/

namespace VOA

open Module (End)
open Finset (range)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## §1  The energy and the modes on a weak module -/

namespace WeakModule

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}
  {M : Type*} [AddCommGroup M] [Module ℂ M] (A : WeakModule W M)

/-- **The energy** `L₀` of a weak module. -/
def energy : End ℂ M := mode (A.YM W.conformalVector) 1

/-- **The energy and the modes**: `[L₀, v₍ₙ₎] = (β − n − 1) v₍ₙ₎` for a state `v` of conformal
weight `β`. -/
theorem energy_mode {β : ℤ} {v : 𝒱} (hv : v ∈ W.grading β) (n : ℤ) (x : M) :
    A.energy (mode (A.YM v) n x) =
      mode (A.YM v) n (A.energy x) + ((β : ℂ) - n - 1) • mode (A.YM v) n x := by
  refine (A.L0_mode v n x).trans ?_
  rw [W.L_zero_grading v hv, map_smul, mode_smul, LinearMap.smul_apply]
  change mode (A.YM v) n (A.energy x) + _ - _ = _
  module

end WeakModule

/-! ## §2  The energy of a smooth module -/

namespace AffineGeneral

open VOA.AffineLie VacuumCurrents

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LieData κ ι) {k : ℂ}
  (hk : k + D.h ≠ 0)

namespace SmoothModule

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (A : SmoothModule κ k X)

/-- **The energy** of a smooth module: the zero mode `L₀` of the Sugawara vector. -/
def energy : End ℂ X := (A.toWeakModule D hk).energy

theorem energy_op (n : ℤ) (x : 𝔤) (u : X) :
    A.energy D hk (A.op n x u) = A.op n x (A.energy D hk u) - (n : ℂ) • A.op n x u := by
  have h := (A.toWeakModule D hk).energy_mode (v := currentState D k x) (β := 1)
    (currentState_mem_grading D k x) n u
  rw [A.toWeakModule_current] at h
  refine h.trans ?_
  change A.op n x (A.energy D hk u) + _ = _
  push_cast
  module

/-- The Sugawara vector as a sum of products of currents. -/
theorem conformalVector_eq : (affineVOA D k hk).conformalVector = (2 * (k + D.h))⁻¹ • ∑ i,
    mode ((affineVOA D k hk).Y (currentState D k (D.basis i))) (-1)
      (currentState D k (D.dual i)) := by
  refine (universal_sugawara D k).trans (congrArg ((2 * (k + D.h))⁻¹ • ·)
    (Finset.sum_congr rfl fun i _ => ?_))
  exact (currentState_smul D hk (D.basis i) (-1) _).symm

/-- **The energy as a sum of products of two modes of the currents.** -/
theorem energy_eq (u : X) : ∃ I : ℕ, A.energy D hk u =
    (2 * (k + D.h))⁻¹ • ∑ i, ∑ j ∈ range (I + 1),
    (A.op (-1 - j) (D.basis i) (A.op (1 + j) (D.dual i) u) +
      A.op (-j) (D.dual i) (A.op j (D.basis i) u)) := by
  classical
  choose f hf using fun i => A.smooth (D.basis i) u
  choose g hg using fun i => A.smooth (D.dual i) u
  let I : ℕ := Finset.univ.sup fun i => (f i).toNat + (g i).toNat
  have hI : ∀ i, (f i).toNat + (g i).toNat ≤ I := fun i =>
    Finset.le_sup (f := fun i => (f i).toNat + (g i).toNat) (Finset.mem_univ i)
  refine ⟨I, ?_⟩
  rw [energy, WeakModule.energy, conformalVector_eq, map_smul, mode_smul, LinearMap.smul_apply,
    WeakModule.mode_YM_sum]
  refine congrArg ((2 * (k + D.h))⁻¹ • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [(A.toWeakModule D hk).product_mode_of_bound _ _ u (-1) 1 (I + 1)
    (fun j hj => by rw [A.toWeakModule_current, hg i _ (by have := hI i; omega)])
    (fun j hj => by rw [A.toWeakModule_current, hf i _ (by have := hI i; omega)])]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (-1 : ℂ) ^ j * cbz (-1) j = 1 := by
    rw [cbz_apply_nonneg _ (Int.natCast_nonneg j), Int.toNat_natCast, gBinom_neg_one, ← mul_pow,
      neg_one_mul, neg_neg, one_pow]
  simp only [A.toWeakModule_current]
  rw [h1, one_smul, show negOnePow (-1) = -1 by simp [negOnePow], neg_smul, one_smul,
    sub_neg_eq_add,
    show (-1 : ℤ) + 1 - j = -j by ring]

/-- **The energy modulo a subspace that is stable under the currents**: if the positive modes map
`u` into the subspace, the energy of `u` is the Casimir operator divided by `2(k + h)`, up to a
vector of the subspace. -/
theorem energy_congr {P : Submodule ℂ X} (hP : ∀ (n : ℤ) (x : 𝔤), ∀ v ∈ P, A.op n x v ∈ P) {u : X}
    (hu : ∀ n : ℤ, 0 < n → ∀ x, A.op n x u ∈ P) :
    A.energy D hk u - (2 * (k + D.h))⁻¹ • ∑ i, A.op 0 (D.dual i) (A.op 0 (D.basis i) u) ∈ P := by
  obtain ⟨I, hI⟩ := A.energy_eq D hk u
  rw [hI, ← smul_sub, ← Finset.sum_sub_distrib]
  refine P.smul_mem _ (P.sum_mem fun i _ => ?_)
  rw [Finset.sum_range_succ', add_sub_assoc]
  refine P.add_mem (P.sum_mem fun j _ => P.add_mem ?_ ?_) ?_
  · exact hP _ _ _ (hu _ (by positivity) _)
  · exact hP _ _ _ (hu _ (by positivity) _)
  · rw [Nat.cast_zero, neg_zero, add_sub_cancel_right]
    exact hP _ _ _ (hu _ (by norm_num) _)

/-- **The energy of a vector killed by the positive modes** is the Casimir operator divided by
`2(k + h)`. -/
theorem energy_primary {u : X} (hu : ∀ n : ℤ, 0 < n → ∀ x, A.op n x u = 0) :
    A.energy D hk u =
      (2 * (k + D.h))⁻¹ • ∑ i, A.op 0 (D.dual i) (A.op 0 (D.basis i) u) := by
  have h := A.energy_congr D hk (P := ⊥) (fun n x v hv => by
      rw [Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero])
    fun n hn x => by rw [hu n hn x]; exact Submodule.zero_mem _
  rwa [Submodule.mem_bot, sub_eq_zero] at h

/-- **A subspace that is stable under the currents is a submodule** of the module of the affine
vertex algebra. -/
def submodule (S : Submodule ℂ X) (h : ∀ (n : ℤ) (x : 𝔤), ∀ u ∈ S, A.op n x u ∈ S) :
    (A.toWeakModule D hk).Submodule' :=
  (affineVOA_generatedBy D hk).submodule _ S (by
    rintro _ ⟨x, rfl⟩ n u hu
    rw [A.toWeakModule_current]
    exact h n x u hu)

/-- The energy preserves the subspaces that are stable under the currents. -/
theorem energy_mem {S : Submodule ℂ X} (h : ∀ (n : ℤ) (x : 𝔤), ∀ u ∈ S, A.op n x u ∈ S) {u : X}
    (hu : u ∈ S) : A.energy D hk u ∈ S :=
  (A.submodule D hk S h).act_mem (affineVOA D k hk).conformalVector 1 hu

/-- **Irreducibility** in terms of the currents. -/
theorem irreducible_iff : (A.toWeakModule D hk).IsIrreducible ↔ Nontrivial X ∧
    ∀ S : Submodule ℂ X, (∀ (n : ℤ) (x : 𝔤), ∀ u ∈ S, A.op n x u ∈ S) → S = ⊥ ∨ S = ⊤ := by
  refine and_congr_right fun _ => ⟨fun h S hS => h (A.submodule D hk S hS), fun h P => h _ ?_⟩
  intro n x u hu
  rw [← A.toWeakModule_current D hk]
  exact P.act_mem _ n hu

end SmoothModule

/-! ## §3  The energy of a Weyl module -/

section Weyl

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E)

/-- The Casimir operator of a representation of `𝔤`. -/
def repCasimir : End ℂ E := ∑ i, ρ (D.dual i) * ρ (D.basis i)

omit [FiniteDimensional ℂ 𝔤] in
theorem repCasimir_apply (e : E) : repCasimir D ρ e = ∑ i, ρ (D.dual i) (ρ (D.basis i) e) := by
  rw [repCasimir, LinearMap.sum_apply]
  rfl

variable {ρ} {c : ℂ} (hc : ∀ e, repCasimir D ρ e = c • e)

include hc in
/-- **The energy of a Weyl module**: if the Casimir operator is `c` on `E`, the energy of the
vectors of degree `d` of the Weyl module is `c / (2(k + h)) + d`. -/
theorem weyl_energy (u : WeylModule D.invariant k ρ) :
    (weylSmooth D.invariant ρ).energy D hk u =
      ((2 * (k + D.h))⁻¹ * c) • u - weylRep D.invariant ρ (ell0 κ D.invariant) u := by
  let f := (weylSmooth D.invariant (k := k) ρ).energy D hk + weylRep D.invariant ρ
    (ell0 κ D.invariant)
  have h : LinearMap.eqLocus f (((2 * (k + D.h))⁻¹ * c) •
    (1 : End ℂ (WeylModule D.invariant k ρ))) =
      ⊤ := by
    refine weyl_current_induction D.invariant ρ (fun e => ?_) fun n x v hv => ?_
    · change (weylSmooth D.invariant ρ).energy D hk (weylBottom D.invariant ρ e) +
        weylRep D.invariant ρ (ell0 κ D.invariant) (weylBottom D.invariant ρ e) =
          ((2 * (k + D.h))⁻¹ * c) • weylBottom D.invariant ρ e
      have hj := weylBottom_isBottomMap D.invariant (k := k) ρ
      rw [weylRep_ell0_bottom, add_zero, SmoothModule.energy_primary D hk _ fun n hn x =>
        hj.positive n x e hn, mul_smul, ← map_smul _ c e, ← hc, repCasimir_apply, map_sum]
      refine congrArg ((2 * (k + D.h))⁻¹ • ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [hj.zero_mode, hj.zero_mode]
    · have hv' : (weylSmooth D.invariant ρ).energy D hk v +
        weylRep D.invariant ρ (ell0 κ D.invariant) v = ((2 * (k + D.h))⁻¹ * c) • v := hv
      change (weylSmooth D.invariant ρ).energy D hk ((weylSmooth D.invariant ρ).op n x v) +
        weylRep D.invariant ρ (ell0 κ D.invariant) ((weylSmooth D.invariant ρ).op n x v) =
          ((2 * (k + D.h))⁻¹ * c) • (weylSmooth D.invariant ρ).op n x v
      have e := congrArg ((weylSmooth D.invariant ρ).op n x) hv'
      rw [map_add, map_smul] at e
      rw [SmoothModule.energy_op, ← e, weylSmooth_op, weylSmooth_op, weylSmooth_op,
        rep_comm D.invariant _ (ell0 κ D.invariant), ell0_lie_ofLoop, map_smul,
          LinearMap.smul_apply]
      abel
  have h1 := LinearMap.congr_fun (LinearMap.eqLocus_eq_top.mp h) u
  exact eq_sub_of_add_eq h1

include hc in
/-- The homogeneous pieces are the eigenspaces of the energy. -/
theorem weyl_energy_piece {d : ℤ} {u : WeylModule D.invariant k ρ}
    (hu : u ∈ weylPiece D.invariant ρ d) :
    (weylSmooth D.invariant ρ).energy D hk u = ((2 * (k + D.h))⁻¹ * c + d) • u := by
  rw [weyl_energy D hk hc, (mem_weylPiece D.invariant ρ).mp hu]
  module

/-! ## §4  Irreducibility -/

omit [FiniteDimensional ℂ 𝔤] in
/-- The components of a vector of a subspace stable under the energy lie in the subspace. -/
theorem weyl_component {S : Submodule ℂ (WeylModule D.invariant k ρ)}
    (hS : ∀ u ∈ S, weylRep D.invariant ρ (ell0 κ D.invariant) u ∈ S) (s : Finset ℕ)
    (f : ℕ → WeylModule D.invariant k ρ) (hf : ∀ d : ℕ, f d ∈ weylPiece D.invariant ρ d)
    (h : ∑ d ∈ s, f d ∈ S) : ∀ d ∈ s, f d ∈ S := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact fun d hd => absurd hd (Finset.notMem_empty d)
  | insert a s ha ih =>
    have hg := ih (fun d => ((a : ℂ) - d) • f d) (fun d => Submodule.smul_mem _ _ (hf d)) (by
      have h1 := S.add_mem (hS _ h) (S.smul_mem (a : ℂ) h)
      rw [Finset.sum_insert ha, map_add, map_sum, smul_add, Finset.smul_sum,
        (mem_weylPiece D.invariant ρ).mp (hf a)] at h1
      have h2 : ∑ d ∈ s, ((a : ℂ) - d) • f d = -((a : ℤ) : ℂ) • f a +
          ∑ d ∈ s, weylRep D.invariant ρ (ell0 κ D.invariant) (f d) +
            ((a : ℂ) • f a + ∑ d ∈ s, (a : ℂ) • f d) := by
        rw [Finset.sum_congr rfl fun d _ => (mem_weylPiece D.invariant ρ).mp (hf d)]
        have h3 : ∑ d ∈ s, ((a : ℂ) - d) • f d =
            ∑ d ∈ s, -((d : ℤ) : ℂ) • f d + ∑ d ∈ s, (a : ℂ) • f d := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          push_cast
          module
        rw [h3]
        push_cast
        module
      rwa [h2])
    have hs : ∀ d ∈ s, f d ∈ S := fun d hd => by
      have hne : (a : ℂ) - d ≠ 0 := sub_ne_zero.mpr fun e => ha (Nat.cast_injective e ▸ hd)
      exact (S.smul_mem_iff hne).mp (hg d hd)
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · rw [Finset.sum_insert ha] at h
      exact (S.add_mem_iff_left (S.sum_mem hs)).mp h
    · exact hs d hd

include hc in
/-- **A criterion for the irreducibility of a Weyl module.**  Let `E` be an irreducible `𝔤`-module
on which the Casimir operator is the scalar `c`.  If for `d > 0` the number `c + 2(k + h)d` is not
an eigenvalue of the Casimir operator on the vectors of degree `d` of the Weyl module, the Weyl
module is irreducible. -/
theorem weyl_irreducible_of_casimir [Nontrivial E]
    (hE : ∀ F : Submodule ℂ E, (∀ x, ∀ e ∈ F, ρ x e ∈ F) → F = ⊥ ∨ F = ⊤)
    (h : ∀ d : ℕ, 0 < d → ∀ u ∈ weylPiece D.invariant (k := k) ρ d,
      ∑ i, (weylSmooth D.invariant ρ).op 0 (D.dual i) ((weylSmooth D.invariant ρ).op 0
        (D.basis i) u) =
        (c + 2 * (k + D.h) * d) • u → u = 0) :
    ((weylSmooth D.invariant (k := k) ρ).toWeakModule D hk).IsIrreducible := by
  classical
  refine (SmoothModule.irreducible_iff D hk _).mpr ⟨?_, fun S hS => ?_⟩
  · obtain ⟨e, he⟩ := exists_ne (0 : E)
    exact ⟨weylBottom D.invariant ρ e, 0, fun h0 =>
      he (weylBottom_injective D.invariant ρ (h0.trans (map_zero _).symm))⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  have hell : ∀ u ∈ S, weylRep D.invariant ρ (ell0 κ D.invariant) u ∈ S := fun u hu => by
    have h1 := weyl_energy D hk hc u
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq'] at h1
    rw [h1]
    exact S.sub_mem (S.smul_mem _ hu) (SmoothModule.energy_mem D hk _ hS hu)
  -- a homogeneous vector of `S` of the least degree
  have hex : ∃ d : ℕ, ∃ u ∈ S, u ∈ weylPiece D.invariant ρ d ∧ u ≠ 0 := by
    obtain ⟨u, hu, hne⟩ := S.ne_bot_iff.mp hbot
    have h1 : u ∈ ⨆ d : ℕ, weylPiece D.invariant (k := k) ρ d := by
      rw [iSup_weylPiece]
      exact Submodule.mem_top
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h1
    by_contra hno
    push Not at hno
    exact hne (Finset.sum_eq_zero fun d hd => hno d _
      (weyl_component D hell _ f hf hu d hd) (hf d))
  obtain ⟨hdS, hmin⟩ := Nat.find_spec hex, fun m => Nat.find_min (m := m) hex
  set d := Nat.find hex
  obtain ⟨u, huS, hud, hune⟩ := hdS
  have hp : ∀ n : ℤ, 0 < n → ∀ x, (weylSmooth D.invariant ρ).op n x u = 0 := fun n hn x => by
    have h1 := weylSmooth_op_mem D.invariant ρ hud n x
    by_contra hne
    rcases lt_or_ge ((d : ℤ) - n) 0 with hd | hd
    · rw [weylPiece_eq_bot D.invariant ρ hd] at h1
      exact hne h1
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hd
      rw [hm] at h1
      exact hmin m (by omega) ⟨_, hS n x u huS, h1, hne⟩
  have hd0 : d = 0 := by
    by_contra hd0
    refine hune (h d (Nat.pos_of_ne_zero hd0) u hud ?_)
    have h1 := weyl_energy_piece D hk hc hud
    rw [SmoothModule.energy_primary D hk _ hp] at h1
    have h2 : (2 * (k + D.h)) ≠ 0 := mul_ne_zero two_ne_zero hk
    have h3 := congrArg ((2 * (k + D.h)) • ·) h1
    simp only [smul_smul, mul_inv_cancel₀ h2, one_smul] at h3
    rw [h3]
    congr 1
    rw [mul_add, mul_inv_cancel_left₀ h2, Int.cast_natCast]
  rw [hd0, Nat.cast_zero, weylPiece_zero] at hud
  obtain ⟨e, rfl⟩ := hud
  have hF : S.comap (weylBottom D.invariant ρ) = ⊤ := by
    refine (hE _ fun x e he => ?_).resolve_left fun h0 => hune ?_
    · rw [Submodule.mem_comap, ← (weylBottom_isBottomMap D.invariant (k := k) ρ).zero_mode]
      exact hS 0 x _ he
    · have : e ∈ S.comap (weylBottom D.invariant ρ) := huS
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]
  refine weyl_current_induction D.invariant ρ (fun e => ?_) hS
  have : e ∈ S.comap (weylBottom D.invariant ρ) := by
    rw [hF]
    exact Submodule.mem_top
  exact this

end Weyl

end AffineGeneral

end

end VOA
