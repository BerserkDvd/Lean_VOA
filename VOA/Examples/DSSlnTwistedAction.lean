/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnEnergy
import VOA.Examples.DSSlnHom
import VOA.Examples.EvenJacobi
import VOA.Examples.LiJacobi

/-!
# The twisted modes of the Drinfeld–Sokolov complex and the differential with a shifted character

Let `μ : Fin N → ℤ` and let `f_r = μ_{r+1} − μ_r ≥ 0`.  The current `h = ∑_t μ_t Ĵ_tt` of the
complex of `𝔰𝔩_N` (`Data.hcur`) has integral charges, and its *twisted modes* of a state `a` of
charge `q` are

  `a^μ₍ₙ₎ = ∑_k (E_k a)₍ₙ₊q₋ₖ₎`

with Li's operators `E_k` of `h` (`Examples.LiOperators`, `Examples.LiJacobi`); they are extended
linearly to all states (`Data.Hom.twMode`).  For even states they satisfy the Jacobi identity
(`Hom.twMode_jacobi`).  The ghosts `c^{r,r+1}` of the simple roots have the charge `f_r` and are
killed by the positive modes of `h`, so the differential with the character shifted by the modes
`f_r` (`Examples.DSSlnTwisted`) is `Q₀` plus the twisted modes of index zero of these ghosts.

**Theorem** (`Hom.Qt_twMode`).  `Q' (a^μ₍ₙ₎x) = (Qa)^μ₍ₙ₎x ± a^μ₍ₙ₎(Q'x)` for the differential `Q`
of the reduction and the differential `Q'` with the shifted character.

This is proved for a homomorphism `D₀ → D` of complexes (`Examples.DSSlnHom`), a state `a` of `D₀`
and a vector `x` of `D`: the identity gives the action of the complex on itself, and the square-zero
extension by a module gives the action on the complex of the module.

So the closed states of the reduction act by their twisted modes on the cohomology with the shifted
character, and exact states act by zero (`Examples.DSSlnInducedAction`).  In conformal field theory
this is the module of the reduction obtained from a module of the affine algebra by the spectral
flow of the coweight `μ`.

## The proof

The differential `Q₀` commutes with the modes of the diagonal hatted currents, hence with Li's
operators (`Hom.twMode_deriv`).  For the ghosts the statement is Li's identity (`LiOp.E_mode`) for
`c₍₀₎a`:

  `∑_k (E_k (c₍₀₎a))₍ₙ₊p₊q₋ₖ₎ = ∑_i ∑_j C(p, j) (c₍ⱼ₎(E_i a))₍ₙ₊p₊q₋ᵢ₋ⱼ₎ = [c₍ₚ₎, a^μ₍ₙ₎]`.

## Main declarations

* `DSSln.Data.eq_top_of_stable`, `Stress.iSup_weight`, `iSup_charge` — the gradings of the complex.
* `DSSln.Data.hcur`, `liE`, `liE_comm`, `liE_mem_hatSpan`, `liE_c`, `Stress.exists_liE_eq_zero`.
* `DSSln.Data.Hom.twMode`, `Hom.twMode_of_mem`, **`Hom.twMode_jacobi`**.
* `DSSln.Data.Hom.twMode_deriv`, `Hom.Gh_twMode`, `Hom.odd_twMode`, **`Hom.Qt_twMode`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)
open Finset (range)

noncomputable section

/-! ## §1  The gradings of the complex -/

section General

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- An operator that shifts the eigenvalues of `A` by an integer preserves the span of the
eigenvectors with integral eigenvalues. -/
theorem iSup_eigenspace_stable {A B : End ℂ M} {δ : ℤ} (hB : Shift A B (δ : ℂ)) :
    ∀ y ∈ ⨆ q : ℤ, End.eigenspace A (q : ℂ), B y ∈ ⨆ q : ℤ, End.eigenspace A (q : ℂ) := by
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | mem q x hx =>
    refine Submodule.mem_iSup_of_mem (q + δ) (End.mem_eigenspace_iff.mpr ?_)
    rw [hB.apply_eigen (End.mem_eigenspace_iff.mp hx)]
    push_cast
    rfl

/-- The same for natural numbers. -/
theorem iSup_eigenspace_stable_nat {A B : End ℂ M} {δ : ℕ} (hB : Shift A B (δ : ℂ)) :
    ∀ y ∈ ⨆ q : ℕ, End.eigenspace A (q : ℂ), B y ∈ ⨆ q : ℕ, End.eigenspace A (q : ℂ) := by
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | mem q x hx =>
    refine Submodule.mem_iSup_of_mem (q + δ) (End.mem_eigenspace_iff.mpr ?_)
    rw [hB.apply_eigen (End.mem_eigenspace_iff.mp hx)]
    push_cast
    rfl

/-- The zero mode of an even state shifts the modes of its eigenvectors. -/
theorem shift_zero_mode {W : SuperVertexAlgebra M} (H : TranslationCovariant W) {h u : M} {δ : ℂ}
    {p : ZMod 2} (hh : h ∈ W.parity 0) (hp : u ∈ W.parity p)
      (hu : mode (W.Y h) 0 u = δ • u) (n : ℤ) :
    Shift (mode (W.Y h) 0) (mode (W.Y u) n) δ := by
  intro x
  have h1 := zero_mode_comm H hh hp n x
  rwa [koszul_zero_left, one_smul, hu, map_smul, mode_smul, LinearMap.smul_apply] at h1

end General

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  {D : Data W N ℓ} {S : M}

/-- A subspace that contains the vacuum and is stable under the creation modes of the generators is
the whole complex. -/
theorem eq_top_of_stable (hF : D.Free) {T : Submodule ℂ M} (hvac : W.vacuum ∈ T)
    (hop : ∀ x, ∀ y ∈ T, op W D.gen₁ x y ∈ T) : T = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine (Submodule.span_le.mpr ?_ : _ ≤ T) (hF.span x)
  rintro _ ⟨e, rfl⟩
  refine sprod_mem (fun l t y hy => ?_) _ (sprod_mem (fun l t y hy => ?_) _
    (sprod_mem (fun l t y hy => ?_) _ hvac))
  · exact pow_mem_of_stable (hop _) _ (pow_mem_of_stable (hop _) _ hy)
  · exact pow_mem_of_stable (hop _) _ (pow_mem_of_stable (hop _) _ hy)
  · exact pow_mem_of_stable (hop _) _ hy

/-- **The weights of the complex are natural numbers.** -/
theorem Stress.iSup_weight (hS : D.Stress S) (hF : D.Free) :
    ⨆ h : ℕ, End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ) = ⊤ := by
  have h1 : ∀ {u : M}, Conf D.H (D.om S) u 1 → ∀ n : ℕ,
      Shift (mode (W.Y (D.om S)) 1) (mode (W.Y u) (-(n : ℤ) - 1)) ((n + 1 : ℕ) : ℂ) := fun hu n =>
    (hu.shift hS.om_even _).congr (by push_cast; ring)
  have hhd : ∀ p m' : ℕ, Conf D.H (D.om S) (hd D.J p m') 1 := fun p m' =>
    Conf.sum _ fun r _ => Conf.sum _ fun s _ => by
      split_ifs
      · exact hS.conf_J r s
      · exact Conf.zero _
  refine eq_top_of_stable hF ?_ ?_
  · exact Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.mpr (by
      rw [(W.creation _).2 1 (by norm_num), Nat.cast_zero, zero_smul]))
  · rintro ⟨u, n⟩
    cases u with
    | e γ => exact iSup_eigenspace_stable_nat (h1 (hS.conf_J γ.i γ.j) n)
    | b γ => exact iSup_eigenspace_stable_nat (h1 (hS.conf_b γ.i γ.j) n)
    | x γ => exact iSup_eigenspace_stable_nat (h1 (hhd _ _) n)
    | c γ =>
      exact iSup_eigenspace_stable_nat (δ := n) (((hS.conf_c γ.i γ.j).shift hS.om_even _).congr (by
        push_cast
        ring))
    | p d => exact iSup_eigenspace_stable_nat (h1 (hhd _ _) n)

/-- A vector of the complex whose weight is not a natural number vanishes. -/
theorem Stress.eq_zero_of_not_nat (hS : D.Stress S) (hF : D.Free) {v : M} {e : ℂ}
    (h : mode (W.Y (D.om S)) 1 v = e • v) (he : ∀ m : ℕ, e ≠ m) : v = 0 := by
  have hv : v ∈ ⨆ h : ℕ, End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ) := by
    rw [hS.iSup_weight hF]
    exact Submodule.mem_top
  refine Submodule.disjoint_def.mp ((End.eigenspaces_iSupIndep (mode (W.Y (D.om S)) 1)) e) v
    (End.mem_eigenspace_iff.mpr h) ?_
  refine (iSup_le fun m => ?_ :
    (⨆ m : ℕ, End.eigenspace (mode (W.Y (D.om S)) 1) (m : ℂ)) ≤ _) hv
  exact le_iSup₂_of_le (m : ℂ) (fun h => he m h.symm) le_rfl

/-! ## §2  The current of an integral coweight -/

variable (D) in
/-- **The current of an integral coweight**, `∑_t μ_t Ĵ_tt`. -/
def hcur (μ : Fin N → ℤ) : M := ∑ t, (μ t : ℂ) • D.Jhat t t

variable (μ : Fin N → ℤ)

theorem hcur_even : D.hcur μ ∈ W.parity 0 :=
  Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (D.Jhat_even t t)

theorem hcur_mode (n : ℤ) (x : M) :
    mode (W.Y (D.hcur μ)) n x = ∑ t, (μ t : ℂ) • mode (W.Y (D.Jhat t t)) n x := by
  rw [hcur, mode_Y_sum]
  simp only [map_smul, mode_smul, LinearMap.smul_apply]

theorem sum_rootWt (r s : Fin N) : ∑ t, (μ t : ℂ) * (rootWt r s t : ℂ) = ((μ r - μ s : ℤ) : ℂ) := by
  simp only [rootWt, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub,
    mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The charge of an operator with a weight. -/
theorem shift_hcur {A : End ℂ M} {δ : Fin N → ℤ}
    (hA : ∀ t, Shift (mode (W.Y (D.Jhat t t)) 0) A (δ t : ℂ)) :
    Shift (mode (W.Y (D.hcur μ)) 0) A (∑ t, (μ t : ℂ) * (δ t : ℂ)) := by
  intro x
  rw [hcur_mode, hcur_mode, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hA t, map_smul, smul_add, mul_smul]

theorem ite_rootWt (X : Fin N → Fin N → M) (r s t : Fin N) :
    ((if t = r then X t s else 0) - (if s = t then X r t else 0)) = (rootWt r s t : ℂ) • X r s := by
  rw [rootWt]
  by_cases h1 : t = r <;> by_cases h2 : t = s
  · subst h1 h2
    simp
  · subst h1
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm h2), ite_eq_left rfl, ite_eq_right h2]
    simp
  · subst h2
    rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl]
    simp
  · rw [ite_eq_right h1, ite_eq_right (Ne.symm h2), ite_eq_right h1, ite_eq_right h2]
    simp

theorem wt_J (r s t : Fin N) :
    mode (W.Y (D.Jhat t t)) 0 (D.J r s) = (rootWt r s t : ℂ) • D.J r s := by
  have h0 := D.J_J t t r s 0
  have h1 := D.Gam_mode_J t t r s 0
  rw [Nat.cast_zero] at h0 h1
  rw [Jhat, map_add, mode_add, LinearMap.add_apply, h0, h1, add_zero, ite_eq_left rfl]
  exact ite_rootWt D.J r s t

theorem wt_b (a b t : Fin N) :
    mode (W.Y (D.Jhat t t)) 0 (D.b a b) = (rootWt a b t : ℂ) • D.b a b := by
  have h0 := D.Jhat_mode_b t t a b 0
  rw [Nat.cast_zero] at h0
  rw [h0]
  by_cases hab : a < b
  · rw [ite_eq_left ⟨rfl, hab⟩, ← ite_rootWt D.b a b t]
    congr 1
    by_cases h : t = b
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · rw [ite_eq_right (fun h => hab h.2), D.b_of_not_lt hab, smul_zero]

theorem shift_wt_J (r s t : Fin N) (n : ℤ) :
    Shift (mode (W.Y (D.Jhat t t)) 0) (mode (W.Y (D.J r s)) n) (rootWt r s t : ℂ) :=
  shift_zero_mode D.H (D.Jhat_even t t) (D.J_even r s) (wt_J r s t) n

theorem shift_wt_b (a b t : Fin N) (n : ℤ) :
    Shift (mode (W.Y (D.Jhat t t)) 0) (mode (W.Y (D.b a b)) n) (rootWt a b t : ℂ) :=
  shift_zero_mode D.H (D.Jhat_even t t) (D.b_odd a b) (wt_b a b t) n

/-- The charges of the modes of the generators. -/
theorem charge_J (r s : Fin N) (n : ℤ) :
    Shift (mode (W.Y (D.hcur μ)) 0) (mode (W.Y (D.J r s)) n) ((μ r - μ s : ℤ) : ℂ) :=
  (shift_hcur μ fun t => shift_wt_J r s t n).congr (sum_rootWt μ r s)

theorem charge_b (a b : Fin N) (n : ℤ) :
    Shift (mode (W.Y (D.hcur μ)) 0) (mode (W.Y (D.b a b)) n) ((μ a - μ b : ℤ) : ℂ) :=
  (shift_hcur μ fun t => shift_wt_b a b t n).congr (sum_rootWt μ a b)

theorem charge_c (a b : Fin N) (n : ℤ) :
    Shift (mode (W.Y (D.hcur μ)) 0) (mode (W.Y (D.c a b)) n) ((μ b - μ a : ℤ) : ℂ) :=
  (shift_hcur μ fun t => shift_wt_c a b t n).congr (sum_rootWt μ b a)

/-- **The charges of the complex are integers.** -/
theorem iSup_charge (hF : D.Free) :
    ⨆ q : ℤ, End.eigenspace (mode (W.Y (D.hcur μ)) 0) (q : ℂ) = ⊤ := by
  set T := ⨆ q : ℤ, End.eigenspace (mode (W.Y (D.hcur μ)) 0) (q : ℂ) with hT
  have hhd : ∀ (p m' : ℕ) (n : ℤ), ∀ y ∈ T, mode (W.Y (hd D.J p m')) n y ∈ T := by
    intro p m' n y hy
    rw [hd, mode_Y_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mode_Y_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    split_ifs
    · exact iSup_eigenspace_stable (charge_J μ r s n) y hy
    · rw [map_zero, mode_zero]
      exact Submodule.zero_mem _
  refine eq_top_of_stable hF ?_ ?_
  · exact Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.mpr (by
      rw [(W.creation _).2 0 le_rfl, Int.cast_zero, zero_smul]))
  · rintro ⟨u, n⟩ y hy
    cases u with
    | e γ => exact iSup_eigenspace_stable (charge_J μ γ.i γ.j _) y hy
    | b γ => exact iSup_eigenspace_stable (charge_b μ γ.i γ.j _) y hy
    | x γ => exact hhd _ _ _ y hy
    | c γ => exact iSup_eigenspace_stable (charge_c μ γ.i γ.j _) y hy
    | p d => exact hhd _ _ _ y hy

/-- The state is a current. -/
theorem hcur_isCurrent : ∃ c : ℂ, LiOp.IsCurrent W (D.hcur μ) c := by
  have h : ∀ (j : ℕ), mode (W.Y (D.hcur μ)) j (D.hcur μ) =
      if j = 1 then (∑ t, ∑ s, (μ t : ℂ) * ((μ s : ℂ) * ((ℓ + N) * kd N t t s s))) •
        W.vacuum else 0 := by
    intro j
    conv_lhs => rw [hcur_mode]
    simp only [hcur, map_sum, map_smul, Jhat_mode_diag]
    by_cases hj : j = 1
    · simp only [hj, ite_true, Finset.sum_smul, Finset.smul_sum, smul_smul]
    · simp only [hj, ite_false, smul_zero, Finset.sum_const_zero]
  exact ⟨_, ⟨hcur_even μ, by
    have h1 := h 1
    rw [ite_eq_left rfl, Nat.cast_one] at h1
    exact h1, fun j hj => by rw [h, ite_eq_right hj]⟩⟩

/-! ## §3  Li's operators of the current -/

variable (D) in
/-- Li's operators of the current of a coweight. -/
abbrev liE (μ : Fin N → ℤ) (k : ℕ) : End ℂ M := LiOp.E W (D.hcur μ) k

/-- A property of the modes of positive index of the current passes to Li's operators. -/
theorem liE_induction {P : ℕ → End ℂ M → Prop} (h0 : P 0 1)
    (hstep : ∀ (k m : ℕ) (A : End ℂ M), m ≤ k → P (k - m) A →
      P (k + 1) (A * mode (W.Y (D.hcur μ)) ((m : ℤ) + 1)))
    (hsum : ∀ (k : ℕ) (s : Finset ℕ) (A : ℕ → End ℂ M) (c : ℕ → ℂ), (∀ m ∈ s, P k (A m)) →
      P k (∑ m ∈ s, c m • A m)) : ∀ k, P k (D.liE μ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      rw [liE, LiOp.E_zero]
      exact h0
    | succ k =>
      have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have h1 : D.liE μ (k + 1) = ∑ m ∈ Finset.range (k + 1), (((k : ℂ) + 1)⁻¹ * (-1 : ℂ) ^ m) •
          (D.liE μ (k - m) * mode (W.Y (D.hcur μ)) ((m : ℤ) + 1)) := by
        ext x
        have h := LiOp.E_succ W (D.hcur μ) k x
        have h2 := congrArg (fun y => ((k : ℂ) + 1)⁻¹ • y) h
        simp only [smul_smul, inv_mul_cancel₀ hk, one_smul] at h2
        rw [liE, h2, Finset.smul_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun m _ => by
          rw [LinearMap.smul_apply, Module.End.mul_apply, smul_smul]
      rw [h1]
      exact hsum _ _ _ _ fun m hm => hstep k m _ (by rw [Finset.mem_range] at hm; omega)
        (ih _ (by omega))

/-- Li's operators lower the weight. -/
theorem Stress.shift_liE (hS : D.Stress S) (k : ℕ) :
    Shift (mode (W.Y (D.om S)) 1) (D.liE μ k) (-(k : ℂ)) := by
  refine liE_induction (P := fun k A => Shift (mode (W.Y (D.om S)) 1) A (-(k : ℂ))) μ ?_
    (fun k m A hm hA => ?_) (fun k s A c hA => Shift.sum _ fun m hm => (hA m hm).smul _) k
  · exact Shift.one.congr (by simp)
  · have h1 : Conf D.H (D.om S) (D.hcur μ) 1 := Conf.sum _ fun t _ => (hS.conf_Jhat t t).smul _
    refine (hA.mul (h1.shift hS.om_even _)).congr ?_
    rw [Nat.cast_sub hm]
    push_cast
    ring

/-- **Li's operators of large index kill a given vector.** -/
theorem Stress.exists_liE_eq_zero (hS : D.Stress S) (hF : D.Free) (v : M) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → D.liE μ k v = 0 := by
  have hv : v ∈ ⨆ h : ℕ, End.eigenspace (mode (W.Y (D.om S)) 1) (h : ℂ) := by
    rw [hS.iSup_weight hF]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => exact ⟨0, fun k _ => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨K₁, h₁⟩ := hx
    obtain ⟨K₂, h₂⟩ := hy
    exact ⟨max K₁ K₂, fun k hk => by
      rw [map_add, h₁ k ((le_max_left _ _).trans hk), h₂ k ((le_max_right _ _).trans hk), add_zero]⟩
  | mem h x hx =>
    refine ⟨h + 1, fun k hk => hS.eq_zero_of_not_nat hF
      ((hS.shift_liE μ k).apply_eigen (End.mem_eigenspace_iff.mp hx)) fun m hm => ?_⟩
    have h1 : (h : ℂ) = ((m + k : ℕ) : ℂ) := by
      push_cast
      linear_combination hm
    have h2 : h = m + k := by exact_mod_cast h1
    omega

/-- An operator that commutes with the modes of the diagonal hatted currents commutes with Li's
operators. -/
theorem liE_comm {A : End ℂ M} (hA : ∀ (t : Fin N) (n : ℤ) (x : M),
    A (mode (W.Y (D.Jhat t t)) n x) = mode (W.Y (D.Jhat t t)) n (A x)) (k : ℕ) (x : M) :
    A (D.liE μ k x) = D.liE μ k (A x) := by
  have h1 : ∀ (n : ℤ) (x : M), A (mode (W.Y (D.hcur μ)) n x) = mode (W.Y (D.hcur μ)) n (A x) :=
    fun n x => by
      rw [hcur_mode, hcur_mode, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul, hA]
  refine liE_induction (P := fun _ B => ∀ x, A (B x) = B (A x)) μ (fun x => rfl)
    (fun k m B _ hB x => ?_) (fun k s B c hB x => ?_) k x
  · rw [Module.End.mul_apply, Module.End.mul_apply, hB, h1]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun m hm => by rw [hB m hm]

/-- Li's operators preserve the span of the hatted monomials. -/
theorem liE_mem_hatSpan (hF : D.Free) (k : ℕ) {v : M} (hv : v ∈ D.hatSpan) :
    D.liE μ k v ∈ D.hatSpan := by
  refine liE_induction (P := fun _ B => ∀ v ∈ D.hatSpan, B v ∈ D.hatSpan) μ (fun v hv => hv)
    (fun k m B _ hB v hv => ?_) (fun k s B c hB v hv => ?_) k v hv
  · refine hB _ ?_
    rw [hcur_mode]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (D.mode_mem_hatSpan hF (D.Jhat_mem_hatSpan hF le_rfl) hv _)
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (hB m hm v hv)

/-- Li's operators of positive index kill the states killed by the positive modes of the current. -/
theorem liE_succ_eq_zero {v : M} (hv : ∀ m : ℕ, mode (W.Y (D.hcur μ)) ((m : ℤ) + 1) v = 0) (k : ℕ) :
    D.liE μ (k + 1) v = 0 := by
  have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h := LiOp.E_succ W (D.hcur μ) k v
  rw [Finset.sum_eq_zero fun m _ => by rw [hv m, map_zero, smul_zero]] at h
  exact (smul_eq_zero.mp h).resolve_left hk

theorem liE_c (a b : Fin N) (k : ℕ) : D.liE μ (k + 1) (D.c a b) = 0 := by
  refine liE_succ_eq_zero μ (fun m => ?_) k
  rw [hcur_mode]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h := D.Jhat_mode_c t t a b (m + 1)
  rw [ite_eq_right (by omega)] at h
  rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, h, smul_zero]

/-! ## §4  The twisted modes -/

variable (D) in
/-- Li's operators of the current of a coweight act locally nilpotently. -/
abbrev LiNilpotent (μ : Fin N → ℤ) : Prop := LiOp.Nilpotent W (D.hcur μ)

variable {μ}

/-- An operator that commutes with the diagonal hatted currents preserves the charges. -/
theorem apply_mem_charge {X : End ℂ M} (hX : ∀ (t : Fin N) (n : ℤ) (x : M),
    X (mode (W.Y (D.Jhat t t)) n x) = mode (W.Y (D.Jhat t t)) n (X x)) {q : ℂ} {a : M}
    (ha : a ∈ End.eigenspace (mode (W.Y (D.hcur μ)) 0) q) :
    X a ∈ End.eigenspace (mode (W.Y (D.hcur μ)) 0) q := by
  rw [End.mem_eigenspace_iff] at ha ⊢
  rw [← map_smul, ← ha, hcur_mode, hcur_mode, map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul, hX]

/-- An identity that is linear in the state of a twisted mode may be checked on the states of a
charge. -/
theorem charge_induction (hF : D.Free) (μ : Fin N → ℤ) {P : M → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hP : ∀ (q : ℤ) (a : M), a ∈ End.eigenspace (mode (W.Y (D.hcur μ)) 0) (q : ℂ) → P a) (a : M) :
    P a := by
  have ha : a ∈ ⨆ q : ℤ, End.eigenspace (mode (W.Y (D.hcur μ)) 0) (q : ℂ) := by
    rw [iSup_charge μ hF]
    exact Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mem q x hx => exact hP q x hx

/-- The parity operator commutes with the modes of the even states. -/
theorem sgn_mode_even {u : M} (hu : u ∈ W.parity 0) (n : ℤ) (x : M) :
    BRST.sgn W (mode (W.Y u) n x) = mode (W.Y u) n (BRST.sgn W x) := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp x
  have e₀ := W.parity_mode u hu x₀ h₀ n
  have e₁ := W.parity_mode u hu x₁ h₁ n
  rw [zero_add] at e₀ e₁
  rw [map_add, map_add, map_add, BRST.sgn_even e₀, BRST.sgn_odd e₁, BRST.sgn_even h₀,
    BRST.sgn_odd h₁,
    map_add, map_neg]

theorem cbz_natCast (m : ℤ) (j : ℕ) : cbz m (j : ℤ) = gBinom m j := by
  rw [cbz_apply_nonneg m (Int.natCast_nonneg j), Int.toNat_natCast]

/-- **The commutator of a mode of an odd state with a mode of any state**, with a finite sum over a
long range. -/
theorem odd_comm_apply (H : TranslationCovariant W) {w : M} (hw : w ∈ W.parity 1) (u : M) :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → (∀ j : ℕ, J₀ ≤ j → mode (W.Y w) j u = 0) ∧ ∀ (m n : ℤ) (x : M),
      mode (W.Y w) m (mode (W.Y u) n x) = mode (W.Y (BRST.sgn W u)) n (mode (W.Y w) m x) +
        ∑ j ∈ range J, cbz m j • mode (W.Y (mode (W.Y w) j u)) (m + n - j) x := by
  obtain ⟨u₀, h₀, u₁, h₁, rfl⟩ := (BRST.parGrading W).exists_parity_decomp u
  obtain ⟨K₀, hK₀⟩ := W.regularity w u₀
  obtain ⟨K₁, hK₁⟩ := W.regularity w u₁
  refine ⟨max K₀.toNat K₁.toNat, fun J hJ => ⟨fun j hj => ?_, fun m n x => ?_⟩⟩
  · rw [map_add, hK₀ j (by omega), hK₁ j (by omega), add_zero]
  · have e₀ := comm_apply H hw h₀ J (fun j hj => hK₀ j (by omega)) m n x
    have e₁ := comm_apply H hw h₁ J (fun j hj => hK₁ j (by omega)) m n x
    rw [koszul_zero_right, one_smul] at e₀
    rw [show koszul (1 : ZMod 2) 1 = -1 from by simp [koszul], neg_one_smul] at e₁
    simp only [map_add, mode_add, LinearMap.add_apply, BRST.sgn_even h₀, BRST.sgn_odd h₁, e₀, e₁,
      map_neg, mode_neg, LinearMap.neg_apply, cbz_natCast, smul_add, Finset.sum_add_distrib]
    abel

/-- Li's operators on the product with a state that they fix. -/
theorem liE_zero_mode {w : M} {p : ℤ} (hp : mode (W.Y (D.hcur μ)) 0 w = (p : ℂ) • w)
    (hw : ∀ k : ℕ, D.liE μ (k + 1) w = 0) (a : M) (k : ℕ) :
    D.liE μ k (mode (W.Y w) 0 a) =
      ∑ i ∈ range (k + 1), cbz p ((k - i : ℕ) : ℤ) • mode (W.Y w) ((k - i : ℕ) : ℤ)
        (D.liE μ i a) := by
  obtain ⟨c, hc⟩ := hcur_isCurrent (D := D) μ
  rw [liE, LiOp.E_mode D.H hc k w hp 0 a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LiOp.B, LinearMap.sum_apply, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun r _ => ?_), zero_add,
    LiOp.E_zero, Module.End.one_apply, LinearMap.smul_apply]
  · simp only [Nat.cast_zero, sub_zero, zero_add]
  · have h := hw r
    rw [liE] at h
    rw [h, map_zero, mode_zero, smul_zero, LinearMap.zero_apply]

/-! ## §5  The twisted modes of the states of a second complex -/

namespace Hom

variable {M₀ : Type*} [AddCommGroup M₀] [Module ℂ M₀] {W₀ : SuperVertexAlgebra M₀}
  {D₀ : Data W₀ N ℓ} (φ : D₀.Hom D) (hn : D₀.LiNilpotent μ)

/-- The fields of the states of `D₀` on the space of `D`. -/
def fields : M₀ →ₗ[ℂ] (End ℂ M)⟦z^±⟧ := W.Y ∘ₗ φ.ι

variable (hF : D₀.Free)

/-- **The twisted modes of the states of `D₀`** on the space of `D`: `∑_k (E_k a)₍ₙ₊q₋ₖ₎` for a
state `a` of charge `q` for the current of the coweight, with Li's operators `E_k`
(`Examples.LiJacobi`). -/
def twMode (n : ℤ) : M₀ →ₗ[ℂ] End ℂ M where
  toFun a := mode (LiOp.flowY hn φ.fields (iSup_charge μ hF) a) n
  map_add' a b := by rw [map_add, mode_add]
  map_smul' c a := by rw [map_smul, mode_smul, RingHom.id_apply]

theorem twMode_of_mem {q : ℤ} {a : M₀}
    (ha : a ∈ End.eigenspace (mode (W₀.Y (D₀.hcur μ)) 0) (q : ℂ)) (n : ℤ) {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → D₀.liE μ k a = 0) (x : M) : φ.twMode hn hF n a x =
      ∑ k ∈ range K, mode (W.Y (φ.ι (D₀.liE μ k a))) (n + q - k) x := by
  change mode (LiOp.flowY hn φ.fields (iSup_charge μ hF) a) n x = _
  rw [LiOp.flowY_of_mem hn _ _ ha]
  exact LiOp.chargeY_mode hn φ.fields q a hK n x

/-- The twisted modes are truncated. -/
theorem twMode_truncation (a : M₀) (x : M) :
    ∃ B : ℤ, ∀ n : ℤ, B ≤ n → φ.twMode hn hF n a x = 0 :=
  LiOp.flowY_truncation hn φ.fields (iSup_charge μ hF) (fun u => W.regularity (φ.ι u) x) a

/-- **The Jacobi identity of the twisted modes** for even states. -/
theorem twMode_jacobi {a b : M₀} (ha : a ∈ W₀.parity 0) (hb : b ∈ W₀.parity 0) (x : M) (k m n : ℤ) :
    ∃ I₀ : ℕ, ∀ I : ℕ, I₀ ≤ I → ∀ J : ℕ, I₀ ≤ J →
      ∑ i ∈ range I, ((-1 : ℂ) ^ i * cbz k i) •
          (φ.twMode hn hF (k + m - i) a (φ.twMode hn hF (n + i) b x) -
            negOnePow k • φ.twMode hn hF (k + n - i) b (φ.twMode hn hF (m + i) a x)) =
        ∑ i ∈ range J, cbz m i • φ.twMode hn hF (m + n - i) (mode (W₀.Y a) (k + i) b) x := by
  obtain ⟨c, hc⟩ := hcur_isCurrent (D := D₀) μ
  refine LiOp.flowY_jacobi hn φ.fields (iSup_charge μ hF) D₀.H hc
    (fun k u hu => LiOp.E_mem_even hc.even k hu) (fun u hu => ?_) (fun u hu v hv ℓ m n => ?_) ha hb
    k m n
  · have h1 : u ∈ ⨆ q : ℤ, End.eigenspace (mode (W₀.Y (D₀.hcur μ)) 0) (q : ℂ) := by
      rw [iSup_charge μ hF]
      exact Submodule.mem_top
    obtain ⟨t, g, hg, rfl⟩ := GradedCount.exists_sum h1
    have h2 := GradedCount.mem_of_sum_mem (c := fun q : ℤ => (q : ℂ)) Int.cast_injective
      (S := W₀.parity 0) (fun x hx => by
        have h := W₀.parity_mode _ hc.even x hx 0
        rwa [zero_add] at h) t g (fun q _ => End.mem_eigenspace_iff.mp (hg q)) hu
    exact Submodule.sum_mem _ fun q hq => Submodule.mem_iSup_of_mem q ⟨h2 q hq, hg q⟩
  · have h1 := D.H.even_jacobi_sum (φ.ι_parity 0 u hu) (φ.ι_parity 0 v hv) x ℓ m n
    simp only [← φ.ι_mode] at h1
    exact h1

/-- **The twisted modes and the derivations.**  Let `X(u₍ₙ₎x) = (X₀u)₍ₙ₎x + (Pu)₍ₙ₎(Xx)` for the
states `u` of the algebra, where `X₀` and `P` commute with the diagonal hatted currents.  Then the
same holds for the twisted modes. -/
theorem twMode_deriv {X : End ℂ M} {X₀ P : End ℂ M₀} (hX : ∀ (u : M₀) (n : ℤ) (x : M),
      X (mode (W.Y (φ.ι u)) n x) = mode (W.Y (φ.ι (X₀ u))) n x + mode (W.Y (φ.ι (P u))) n (X x))
    (hXJ : ∀ (t : Fin N) (n : ℤ) (x : M₀),
      X₀ (mode (W₀.Y (D₀.Jhat t t)) n x) = mode (W₀.Y (D₀.Jhat t t)) n (X₀ x))
    (hPJ : ∀ (t : Fin N) (n : ℤ) (x : M₀),
      P (mode (W₀.Y (D₀.Jhat t t)) n x) = mode (W₀.Y (D₀.Jhat t t)) n (P x)) (a : M₀) (n : ℤ)
    (x : M) :
    X (φ.twMode hn hF n a x) = φ.twMode hn hF n (X₀ a) x + φ.twMode hn hF n (P a) (X x) := by
  refine charge_induction hF μ (P := fun a => X (φ.twMode hn hF n a x) =
    φ.twMode hn hF n (X₀ a) x + φ.twMode hn hF n (P a) (X x)) ?_ (fun a b ha hb => ?_)
      (fun q a ha => ?_) a
  · simp only [map_zero, LinearMap.zero_apply, add_zero]
  · simp only [map_add, LinearMap.add_apply, ha, hb]
    abel
  · obtain ⟨K, hK⟩ := hn a
    rw [φ.twMode_of_mem hn hF ha n hK, φ.twMode_of_mem hn hF (apply_mem_charge hXJ ha) n
        (fun k hk => by rw [← liE_comm μ hXJ, hK k hk, map_zero]),
      φ.twMode_of_mem hn hF (apply_mem_charge hPJ ha) n
        (fun k hk => by rw [← liE_comm μ hPJ, hK k hk, map_zero]),
      map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hX, liE_comm μ hXJ, liE_comm μ hPJ]

/-- **The commutator of the differential of the zero character with a twisted mode.** -/
theorem Q_zero_twMode (a : M₀) (n : ℤ) (x : M) :
    D.Q 0 (φ.twMode hn hF n a x) =
      φ.twMode hn hF n (D₀.Q 0 a) x + φ.twMode hn hF n (BRST.sgn W₀ a) (D.Q 0 x) :=
  φ.twMode_deriv hn hF (fun u n x => by
      rw [φ.ι_Q, φ.ι_sgn]
      exact odd_zeroMode_deriv (zeroModeCommutator_of_translation D.H) (D.q_odd 0) (φ.ι u) x n)
    (fun t n x => D₀.Q_zero_comm_diag t n x) (fun t n x => sgn_mode_even (D₀.Jhat_even t t) n x)
    a n x

/-- **The commutator of the ghost number with a twisted mode.** -/
theorem Gh_twMode (a : M₀) (n : ℤ) (x : M) :
    D.Gh (φ.twMode hn hF n a x) = φ.twMode hn hF n (D₀.Gh a) x + φ.twMode hn hF n a (D.Gh x) :=
  φ.twMode_deriv hn hF (X := D.Gh) (X₀ := D₀.Gh) (P := 1)
    (fun u n x => by rw [Data.Gh_mode, φ.ι_Gh, Module.End.one_apply])
    (fun t n x => by
      have h := D₀.shift_Gh_Jhat t t n x
      rwa [zero_smul, add_zero] at h) (fun _ _ _ => rfl) a n x

/-- **The commutator of the twisted mode of index zero of an odd state** `w` that is killed by the
positive modes of the current, of the charge `p`: this twisted mode is `w₍ₚ₎`. -/
theorem odd_twMode {w : M₀} (hw1 : w ∈ W₀.parity 1) {p : ℤ}
    (hp : mode (W₀.Y (D₀.hcur μ)) 0 w = (p : ℂ) • w) (hw : ∀ k : ℕ, D₀.liE μ (k + 1) w = 0)
    (a : M₀) (n : ℤ) (x : M) :
    mode (W.Y (φ.ι w)) p (φ.twMode hn hF n a x) = φ.twMode hn hF n (mode (W₀.Y w) 0 a) x +
      φ.twMode hn hF n (BRST.sgn W₀ a) (mode (W.Y (φ.ι w)) p x) := by
  refine charge_induction hF μ (P := fun a => mode (W.Y (φ.ι w)) p (φ.twMode hn hF n a x) =
    φ.twMode hn hF n (mode (W₀.Y w) 0 a) x +
      φ.twMode hn hF n (BRST.sgn W₀ a) (mode (W.Y (φ.ι w)) p x)) ?_
    (fun a b ha hb => ?_) (fun q a ha => ?_) a
  · simp only [map_zero, LinearMap.zero_apply, add_zero]
  · simp only [map_add, LinearMap.add_apply, ha, hb]
    abel
  · have hsgn : ∀ (t : Fin N) (n : ℤ) (x : M₀), BRST.sgn W₀ (mode (W₀.Y (D₀.Jhat t t)) n x) =
        mode (W₀.Y (D₀.Jhat t t)) n (BRST.sgn W₀ x) :=
      fun t n x => sgn_mode_even (D₀.Jhat_even t t) n x
    -- the product has the charge `p + q`
    have hwa : mode (W₀.Y w) 0 a ∈
        End.eigenspace (mode (W₀.Y (D₀.hcur μ)) 0) ((p + q : ℤ) : ℂ) := by
      rw [End.mem_eigenspace_iff,
        (shift_zero_mode D₀.H (hcur_even μ) hw1 hp 0).apply_eigen (End.mem_eigenspace_iff.mp ha)]
      push_cast
      ring_nf
    obtain ⟨K₀, hK₀⟩ := hn a
    choose J hJ using fun i : ℕ => odd_comm_apply D.H (φ.ι_parity 1 w hw1) (φ.ι (D₀.liE μ i a))
    obtain ⟨K₁, hK₁⟩ := hn (mode (W₀.Y w) 0 a)
    -- a bound for all sums
    set K := K₀ + K₁ + ∑ i ∈ range K₀, J i with hKdef
    have hJK : ∀ i, i < K₀ → J i ≤ ∑ i ∈ range K₀, J i := fun i hi =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    let ψ : ℕ → ℕ → M := fun i j => cbz p (j : ℤ) •
      mode (W.Y (mode (W.Y (φ.ι w)) j (φ.ι (D₀.liE μ i a)))) (p + (n + q - i) - j) x
    have hψ : ∀ i j, K < i + j → ψ i j = 0 := by
      intro i j hij
      by_cases hi : K₀ ≤ i
      · simp only [ψ, hK₀ i hi, map_zero, mode_zero, LinearMap.zero_apply, smul_zero]
      · have hi' := hJK i (by omega)
        simp only [ψ, (hJ i (J i) le_rfl).1 j (by omega), map_zero, mode_zero, LinearMap.zero_apply,
          smul_zero]
    have hψ0 : ∀ i j, K₀ ≤ i → ψ i j = 0 := fun i j hi => by
      simp only [ψ, hK₀ i hi, map_zero, mode_zero, LinearMap.zero_apply, smul_zero]
    have h1 : φ.twMode hn hF n (mode (W₀.Y w) 0 a) x =
        ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), ψ i j := by
      rw [φ.twMode_of_mem hn hF hwa n (K := K + 1)
        (fun k hk => hK₁ k (by omega)), LiOp.sum_square_eq K ψ hψ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [liE_zero_mode hp hw, map_sum, map_sum, mode_finset_sum, LinearMap.sum_apply,
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have e1 : k + 1 - 1 - j = k - j := by omega
      have e2 : k - (k - j) = j := by omega
      rw [e1, e2, map_smul, map_smul, mode_smul, LinearMap.smul_apply, φ.ι_mode]
      simp only [ψ]
      congr 3
      rw [Nat.cast_sub (by omega)]
      ring
    have h2 : φ.twMode hn hF n a x =
        ∑ i ∈ range (K + 1), mode (W.Y (φ.ι (D₀.liE μ i a))) (n + q - i) x := by
      rw [φ.twMode_of_mem hn hF ha n (K := K + 1)
        (fun k hk => hK₀ k (by omega))]
    have h3 : ∀ y, φ.twMode hn hF n (BRST.sgn W₀ a) y = ∑ i ∈ range (K + 1),
        mode (W.Y (BRST.sgn W (φ.ι (D₀.liE μ i a)))) (n + q - i) y := fun y => by
      rw [φ.twMode_of_mem hn hF (apply_mem_charge hsgn ha) n (K := K + 1)
        (fun k hk => by rw [← liE_comm μ hsgn, hK₀ k (by omega), map_zero])]
      exact Finset.sum_congr rfl fun i _ => by rw [← liE_comm μ hsgn, φ.ι_sgn]
    rw [h1, h2, h3, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : K₀ ≤ i
    · rw [Finset.sum_eq_zero fun j _ => hψ0 i j hi, hK₀ i hi]
      simp only [map_zero, mode_zero, LinearMap.zero_apply, add_zero]
    · have hi' := hJK i (by omega)
      rw [(hJ i (K + 1) (by omega)).2 p (n + q - i) x, add_comm]

/-- **The commutator of the differential with the shifted character with a twisted mode**: for the
modes `f_r = μ_{r+1} − μ_r` it is the twisted mode of the image of the state under the differential
of the complex of the algebra. -/
theorem Qt_twMode (χ : ℂ) {f : Fin N → ℕ}
    (hf : ∀ r s : Fin N, s.val = r.val + 1 → (f r : ℤ) = μ s - μ r) (a : M₀) (n : ℤ) (x : M) :
    D.Qt χ f (φ.twMode hn hF n a x) =
      φ.twMode hn hF n (D₀.Q χ a) x + φ.twMode hn hF n (BRST.sgn W₀ a) (D.Qt χ f x) := by
  have h1 : ∀ r s : Fin N, chi χ r s • mode (W.Y (D.c r s)) (f r) (φ.twMode hn hF n a x) =
      φ.twMode hn hF n (chi χ r s • mode (W₀.Y (D₀.c r s)) 0 a) x +
        φ.twMode hn hF n (BRST.sgn W₀ a) (chi χ r s • mode (W.Y (D.c r s)) (f r) x) := by
    intro r s
    by_cases h : s.val = r.val + 1
    · have hc : mode (W₀.Y (D₀.hcur μ)) 0 (D₀.c r s) = ((μ s - μ r : ℤ) : ℂ) • D₀.c r s := by
        have h2 := (charge_c (D := D₀) μ r s (-1)).apply_eigen (x := W₀.vacuum) (μ := 0) (by
          rw [(W₀.creation _).2 0 le_rfl, zero_smul])
        rwa [(W₀.creation _).1, zero_add] at h2
      rw [hf r s h, ← φ.ι_c, φ.odd_twMode hn hF (D₀.c_odd r s) hc (liE_c μ r s) a n x]
      simp only [map_smul, LinearMap.smul_apply, smul_add]
    · have h0 : chi χ r s = 0 := by
        rw [chi, ite_eq_right h]
      simp only [h0, zero_smul, map_zero, LinearMap.zero_apply, add_zero]
  have h2 : D₀.Q χ a = D₀.Q 0 a + ∑ r, ∑ s, chi χ r s • mode (W₀.Y (D₀.c r s)) 0 a := by
    rw [← Qt_zero_shift, Qt_apply]
    simp only [Nat.cast_zero]
  rw [h2, Qt_apply, Qt_apply, φ.Q_zero_twMode]
  simp only [h1, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_add_distrib]
  abel

end Hom

/-- The parity operator preserves the closed states. -/
theorem Q_sgn_eq_zero {χ : ℂ} {a : M} (ha : D.Q χ a = 0) : D.Q χ (BRST.sgn W a) = 0 :=
  (D.differential χ).sgn_mem_ker ha

end Data

end

end VOA.DSSln
