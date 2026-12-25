/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnTwisted

/-!
# The ghost number on the Drinfeld–Sokolov complex

The ghost number (`Data.Gh`) is diagonalizable with integral eigenvalues on a freely generated
complex of `𝔰𝔩_N` (`iSup_ghost`), the differential raises it by one (`shift_Gh_Qt`), and it is
nonnegative on the span of the monomials in the hatted currents of the lower triangular matrices and
the ghosts `c` (`hatSpan_le_ghost`).  So for the differential with a shifted character of
`Examples.DSSlnTwisted` the cohomology in ghost number zero (`Data.CohZero`), the closed vectors of
ghost number zero modulo the exact ones, is the space of the closed vectors of ghost number zero in
this span (`hatCohEquiv`).

## Main declarations

* `DSSln.hatValue`, `Data.eigen_hatState` — eigenvalues on the monomials in the hatted generators.
* `DSSln.Data.Gh`, `shift_Gh`, `shift_Gh_Qt`, `iSup_ghost`, `hatSpan_le_ghost`.
* `DSSln.exists_component`, `exists_graded_rep`.
* `DSSln.Data.exists_hat_rep`, `hat_exact_eq_zero`.
* `DSSln.Data.CohZero`, `hatClosed`, **`hatCohEquiv`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)

noncomputable section

variable {N : ℕ}

/-! ## §1  Eigenvectors of operators that shift the generators -/

/-- The sum over the letters of a monomial in the hatted generators of the values of a function. -/
def hatValue (δ : Sp N × ℕ → ℕ) (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) : ℕ :=
  ∑ l ∈ κ₂.support, ((κ₂ l).1 * δ (Sp.x (ofLex l).1, (ofLex l).2) +
      (κ₂ l).2.val * δ (Sp.c (ofLex l).1, (ofLex l).2)) +
    ∑ ν ∈ ω.support, ω ν * δ (Sp.p (ofLex ν).1, (ofLex ν).2)

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- **The monomials in the hatted generators are eigenvectors** of every operator that kills the
vacuum and is shifted by the creation modes of the generators. -/
theorem eigen_hatState {E : End ℂ M} {δ : Sp N × ℕ → ℕ}
    (h : ∀ x, Shift E (op W D.gen₂ x) (δ x : ℂ)) (h0 : E W.vacuum = 0)
    (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    E (D.hatState κ₂ ω) = (hatValue δ κ₂ ω : ℂ) • D.hatState κ₂ ω := by
  have h1 : ∀ (ν : Slot3 N) (k : ℕ), Shift E (powOp (slotP W D.gen₂) ν k)
      ((k * δ (Sp.p (ofLex ν).1, (ofLex ν).2) : ℕ) : ℂ) := fun ν k => by
    refine ((h (Sp.p (ofLex ν).1, (ofLex ν).2)).pow k).congr ?_
    push_cast
    rfl
  have h2 : ∀ (l : Slot N) (t : ℕ × Fin 2), Shift E (pairOp (slotX W D.gen₂) (slotC W D.gen₂) l t)
      ((t.1 * δ (Sp.x (ofLex l).1, (ofLex l).2) + t.2.val * δ (Sp.c (ofLex l).1, (ofLex l).2) : ℕ) :
        ℂ) := fun l t => by
    refine (((h (Sp.x (ofLex l).1, (ofLex l).2)).pow t.1).mul
      ((h (Sp.c (ofLex l).1, (ofLex l).2)).pow t.2.val)).congr ?_
    push_cast
    rfl
  have h3 := (Shift.sprod (fun (ν : Slot3 N) k => k * δ (Sp.p (ofLex ν).1, (ofLex ν).2)) h1
    ω).apply_eigen (x := W.vacuum) (μ := 0) (by rw [h0, zero_smul])
  have h4 := (Shift.sprod (fun (l : Slot N) (t : ℕ × Fin 2) =>
    t.1 * δ (Sp.x (ofLex l).1, (ofLex l).2) +
    t.2.val * δ (Sp.c (ofLex l).1, (ofLex l).2)) h2 κ₂).apply_eigen h3
  rw [hatState, h4, hatValue]
  congr 1
  push_cast
  ring

/-! ## §2  The ghost number -/

theorem g_even : D.g ∈ W.parity 0 :=
  Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => D.Bc_even r s r s

/-- **The ghost number**: `1` for the ghosts `c`, `−1` for the ghosts `b` and `0` for the
currents. -/
def Gh : End ℂ M := -mode (W.Y D.g) 0

theorem Gh_apply (x : M) : D.Gh x = -mode (W.Y D.g) 0 x := rfl

theorem Gh_vacuum : D.Gh W.vacuum = 0 := by
  rw [Gh_apply, (W.creation _).2 0 le_rfl, neg_zero]

/-- The ghost number of the modes of a state with a ghost number. -/
theorem shift_Gh {u : M} {δ : ℂ} {p : ZMod 2} (hp : u ∈ W.parity p) (hu : D.Gh u = δ • u) (n : ℤ) :
    Shift D.Gh (mode (W.Y u) n) δ := by
  intro x
  have h := zero_mode_comm D.H D.g_even hp n x
  rw [koszul_zero_left, one_smul] at h
  have hu' : mode (W.Y D.g) 0 u = -(δ • u) := by rw [← hu, Gh_apply, neg_neg]
  rw [Gh_apply, h, hu', map_neg, mode_neg, map_smul, mode_smul, Gh_apply, map_neg]
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, neg_add, neg_neg]

theorem Gh_c (a b : Fin N) : D.Gh (D.c a b) = (1 : ℂ) • D.c a b := by
  rw [Gh_apply, one_smul, g, mode_Y_sum]
  simp only [mode_Y_sum]
  have h : ∀ r s : Fin N, mode (W.Y (D.B r s (D.c r s))) 0 (D.c a b) =
      if a = r ∧ b = s then -D.c a b else 0 := by
    intro r s
    have h1 := D.Bc_mode_c r s r s a b 0
    rw [Nat.cast_zero] at h1
    rw [h1]
    by_cases h2 : a = r ∧ b = s
    · obtain ⟨rfl, rfl⟩ := h2
      rw [ite_eq_left (⟨rfl, rfl⟩ : a = a ∧ b = b)]
      by_cases h3 : a < b
      · rw [ite_eq_left ⟨rfl, rfl, rfl, h3⟩]
      · rw [ite_eq_right (fun hh => h3 hh.2.2.2), D.c_of_not_lt h3, neg_zero]
    · rw [ite_eq_right (fun hh => h2 ⟨hh.2.1.symm, hh.2.2.1.symm⟩), ite_eq_right h2]
  simp only [h]
  rw [sum_pair a b fun _ _ => -D.c a b, neg_neg]

theorem Gh_b (a b : Fin N) : D.Gh (D.b a b) = (-1 : ℂ) • D.b a b := by
  rw [Gh_apply, neg_one_smul, g, mode_Y_sum]
  simp only [mode_Y_sum]
  have h : ∀ r s : Fin N, mode (W.Y (D.B r s (D.c r s))) 0 (D.b a b) =
      if a = r ∧ b = s then D.b a b else 0 := by
    intro r s
    have h1 := D.Bc_mode_b r s r s a b 0
    rw [Nat.cast_zero] at h1
    rw [h1]
    by_cases h2 : a = r ∧ b = s
    · obtain ⟨rfl, rfl⟩ := h2
      rw [ite_eq_left (⟨rfl, rfl⟩ : a = a ∧ b = b)]
      by_cases h3 : a < b
      · rw [ite_eq_left ⟨rfl, rfl, rfl, h3⟩]
      · rw [ite_eq_right (fun hh => h3 hh.2.2.2), D.b_of_not_lt h3]
    · rw [ite_eq_right (fun hh => h2 ⟨hh.2.1.symm, hh.2.2.1.symm⟩), ite_eq_right h2]
  simp only [h]
  rw [sum_pair a b fun _ _ => D.b a b]

theorem Gh_J (r s : Fin N) : D.Gh (D.J r s) = (0 : ℂ) • D.J r s := by
  rw [Gh_apply, zero_smul, g, mode_Y_sum]
  simp only [mode_Y_sum]
  have h : ∀ a b : Fin N, mode (W.Y (D.B a b (D.c a b))) 0 (D.J r s) = 0 := fun a b => by
    have h1 := D.Bc_mode_J a b a b r s 0
    rwa [Nat.cast_zero] at h1
  simp only [h, Finset.sum_const_zero, neg_zero]

theorem shift_Gh_c (a b : Fin N) (n : ℤ) : Shift D.Gh (mode (W.Y (D.c a b)) n) 1 :=
  D.shift_Gh (D.c_odd a b) (D.Gh_c a b) n

theorem shift_Gh_b (a b : Fin N) (n : ℤ) : Shift D.Gh (mode (W.Y (D.b a b)) n) (-1) :=
  D.shift_Gh (D.b_odd a b) (D.Gh_b a b) n

theorem shift_Gh_J (r s : Fin N) (n : ℤ) : Shift D.Gh (mode (W.Y (D.J r s)) n) 0 :=
  D.shift_Gh (D.J_even r s) (D.Gh_J r s) n

theorem Gh_Bc (a b d e : Fin N) : D.Gh (D.B a b (D.c d e)) = 0 := by
  have h := (D.shift_Gh_b a b (-1)).apply_eigen (D.Gh_c d e)
  rw [B, h, add_neg_cancel, zero_smul]

/-- The hatted currents have ghost number zero. -/
theorem Gh_Jhat (r s : Fin N) : D.Gh (D.Jhat r s) = (0 : ℂ) • D.Jhat r s := by
  rw [Jhat, Gam, map_add, map_sub, map_sum, map_sum, D.Gh_J, zero_smul, zero_smul]
  simp only [D.Gh_Bc, Finset.sum_const_zero, sub_zero, add_zero]

theorem shift_Gh_Jhat (r s : Fin N) (n : ℤ) : Shift D.Gh (mode (W.Y (D.Jhat r s)) n) 0 :=
  D.shift_Gh (D.Jhat_even r s) (D.Gh_Jhat r s) n

theorem shift_Gh_hd (p m' : ℕ) (n : ℤ) : Shift D.Gh (mode (W.Y (hd D.Jhat p m')) n) 0 := by
  refine D.shift_Gh (p := 0) ?_ ?_ n
  · refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
    split_ifs
    · exact D.Jhat_even r s
    · exact Submodule.zero_mem _
  · rw [zero_smul, hd, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs
    · rw [D.Gh_Jhat, zero_smul]
    · rw [map_zero]

/-- The differential of the zero character has ghost number one. -/
theorem Gh_q_zero : D.Gh (D.q 0) = (1 : ℂ) • D.q 0 := by
  have h1 : ∀ r s : Fin N, D.Gh (mode (W.Y (D.Jchi 0 r s)) (-1) (D.c r s)) =
      (1 : ℂ) • mode (W.Y (D.Jchi 0 r s)) (-1) (D.c r s) := by
    intro r s
    rw [D.Jchi_mode, chi_zero, zero_smul, add_zero,
      (D.shift_Gh_J r s (-1)).apply_eigen (D.Gh_c r s), add_zero]
  have h2 : ∀ i j k : Fin N, D.Gh (D.C i j (D.C j k (D.b i k))) =
      (1 : ℂ) • D.C i j (D.C j k (D.b i k)) := by
    intro i j k
    rw [(D.shift_Gh_c i j (-1)).apply_eigen ((D.shift_Gh_c j k (-1)).apply_eigen (D.Gh_b i k))]
    norm_num
  rw [q, cub, map_sub, smul_sub]
  simp only [map_sum, Finset.smul_sum, h1, h2]

/-- **The differential raises the ghost number by one.** -/
theorem shift_Gh_Qt (χ : ℂ) (f : Fin N → ℕ) : Shift D.Gh (D.Qt χ f) 1 := by
  refine (D.shift_Gh (D.q_odd 0) D.Gh_q_zero 0).add ?_
  exact Shift.sum _ fun r _ => Shift.sum _ fun s _ => (D.shift_Gh_c r s _).smul _

end Data

/-! ## §3  The decomposition by the ghost number -/

section Components

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The component of an eigenvalue, for an operator that is diagonalizable with integral
eigenvalues. -/
theorem exists_component {A : End ℂ M} (hA : ⨆ g : ℤ, End.eigenspace A (g : ℂ) = ⊤) (g₀ : ℤ) :
    ∃ π : End ℂ M, (∀ x ∈ End.eigenspace A (g₀ : ℂ), π x = x) ∧
      ∀ g : ℤ, g ≠ g₀ → ∀ x ∈ End.eigenspace A (g : ℂ), π x = 0 := by
  have hind := (End.eigenspaces_iSupIndep A).comp (Int.cast_injective (α := ℂ))
  have hc : IsCompl (End.eigenspace A (g₀ : ℂ)) (⨆ (g : ℤ) (_ : g ≠ g₀),
    End.eigenspace A (g : ℂ)) := by
    refine ⟨hind g₀, codisjoint_iff.mpr ?_⟩
    rw [← iSup_split_single (fun g : ℤ => End.eigenspace A (g : ℂ)) g₀, hA]
  refine ⟨(End.eigenspace A (g₀ : ℂ)).subtype ∘ₗ
    (End.eigenspace A (g₀ : ℂ)).projectionOnto _ hc, fun x hx => ?_, fun g hg x hx => ?_⟩
  · have h := Submodule.projectionOnto_apply_left hc ⟨x, hx⟩
    exact congrArg Subtype.val h
  · have h : x ∈ ⨆ (g : ℤ) (_ : g ≠ g₀), End.eigenspace A (g : ℂ) :=
      Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem hg hx)
    have h1 := (Submodule.projectionOnto_apply_eq_zero_iff hc).mpr h
    rw [LinearMap.comp_apply, h1, map_zero]

/-- **The components of an operator of degree one**: if `Q` raises the eigenvalue by one, a vector
of eigenvalue zero that is the sum of a vector of `S` and of the image of a vector is the sum of a
vector of `S` of eigenvalue zero and of the image of a vector of eigenvalue `−1`. -/
theorem exists_graded_rep {A Q : End ℂ M} (hA : ⨆ g : ℤ, End.eigenspace A (g : ℂ) = ⊤)
    (hQ : Shift A Q 1) {S : Submodule ℂ M} (hS : S ≤ ⨆ g : ℤ,
      S ⊓ End.eigenspace A (g : ℂ)) {z w y : M}
    (hz : A z = 0) (hw : w ∈ S) (h : z - w = Q y) :
    ∃ w₀ ∈ S, A w₀ = 0 ∧ ∃ y₀, A y₀ = -y₀ ∧ z - w₀ = Q y₀ := by
  obtain ⟨π, h1, h2⟩ := exists_component hA 0
  obtain ⟨ρ, h3, h4⟩ := exists_component hA (-1)
  have hcomp : ∀ y, π (Q y) = Q (ρ y) := by
    intro y
    have hy : y ∈ ⨆ g : ℤ, End.eigenspace A (g : ℂ) := hA ▸ Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mem g x hx =>
      have hx' := End.mem_eigenspace_iff.mp hx
      have hQx : Q x ∈ End.eigenspace A ((g + 1 : ℤ) : ℂ) := by
        rw [End.mem_eigenspace_iff, hQ.apply_eigen hx']
        push_cast
        rfl
      by_cases hg : g = -1
      · subst hg
        rw [h3 x hx, h1 _ hQx]
      · rw [h4 g hg x hx, h2 _ (by omega) _ hQx, map_zero]
  have hπS : ∀ w ∈ ⨆ g : ℤ, S ⊓ End.eigenspace A (g : ℂ), π w ∈ S ∧ A (π w) = 0 := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | zero => simp only [map_zero, Submodule.zero_mem, true_and]
    | add x y _ _ hx hy =>
      rw [map_add, map_add, hx.2, hy.2, add_zero]
      exact ⟨Submodule.add_mem _ hx.1 hy.1, rfl⟩
    | mem g x hx =>
      by_cases hg : g = 0
      · subst hg
        rw [h1 x hx.2]
        exact ⟨hx.1, by rw [End.mem_eigenspace_iff.mp hx.2, Int.cast_zero, zero_smul]⟩
      · rw [h2 g hg x hx.2, map_zero]
        exact ⟨Submodule.zero_mem _, rfl⟩
  have hρ : ∀ y, A (ρ y) = -ρ y := by
    intro y
    have hy : y ∈ ⨆ g : ℤ, End.eigenspace A (g : ℂ) := hA ▸ Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | zero => simp only [map_zero, neg_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, neg_add]
    | mem g x hx =>
      by_cases hg : g = -1
      · subst hg
        rw [h3 x hx, End.mem_eigenspace_iff.mp hx, Int.cast_neg, Int.cast_one, neg_one_smul]
      · rw [h4 g hg x hx, map_zero, neg_zero]
  refine ⟨π w, (hπS w (hS hw)).1, (hπS w (hS hw)).2, ρ y, hρ y, ?_⟩
  have hz' : z ∈ End.eigenspace A ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, hz, Int.cast_zero, zero_smul]
  rw [← hcomp, ← h, map_sub, h1 z hz']

end Components

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

/-- A subspace that is stable under the operators of the slots is stable under their products. -/
theorem _root_.VOA.DSSln.sprod_mem {Λ T : Type*} [LinearOrder Λ] [AddZeroClass T]
    {G : Λ → T → End ℂ M} {S : Submodule ℂ M} (h : ∀ l t, ∀ y ∈ S, G l t y ∈ S) (κ : Λ →₀ T) {y : M}
    (hy : y ∈ S) : sprod G κ y ∈ S := by
  rw [sprod]
  induction κ.support.sort (· ≤ ·) with
  | nil => exact hy
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact h _ _ _ ih

theorem _root_.VOA.DSSln.pow_mem_of_stable {A : End ℂ M} {S : Submodule ℂ M} (h : ∀ y ∈ S, A y ∈ S)
    (k : ℕ) {y : M} (hy : y ∈ S) : (A ^ k) y ∈ S := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h _ ih

/-- **The ghost number is diagonalizable with integral eigenvalues.** -/
theorem iSup_ghost (hF : D.Free) : ⨆ g : ℤ, End.eigenspace D.Gh (g : ℂ) = ⊤ := by
  set S := ⨆ g : ℤ, End.eigenspace D.Gh (g : ℂ) with hS
  -- the span of the eigenvectors is stable under the creation modes of the generators
  have key : ∀ {A : End ℂ M} (δ : ℤ), Shift D.Gh A (δ : ℂ) → ∀ y ∈ S, A y ∈ S := by
    intro A δ hA y hy
    induction hy using Submodule.iSup_induction' with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | mem g x hx =>
      refine Submodule.mem_iSup_of_mem (g + δ) (End.mem_eigenspace_iff.mpr ?_)
      rw [hA.apply_eigen (End.mem_eigenspace_iff.mp hx)]
      push_cast
      rfl
  have hhd : ∀ (p m' : ℕ) (n : ℤ), Shift D.Gh (mode (W.Y (hd D.J p m')) n) ((0 : ℤ) : ℂ) := by
    intro p m' n
    rw [Int.cast_zero]
    refine D.shift_Gh (p := 0) ?_ ?_ n
    · refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
      split_ifs
      · exact D.J_even r s
      · exact Submodule.zero_mem _
    · rw [zero_smul, hd, map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs
      · rw [D.Gh_J, zero_smul]
      · rw [map_zero]
  have hop : ∀ x, ∀ y ∈ S, op W D.gen₁ x y ∈ S := by
    rintro ⟨u, n⟩
    cases u with
    | e γ => exact key 0 (by rw [Int.cast_zero]; exact D.shift_Gh_J γ.i γ.j _)
    | b γ => exact key (-1) (by rw [Int.cast_neg, Int.cast_one]; exact D.shift_Gh_b γ.i γ.j _)
    | x γ => exact key 0 (hhd _ _ _)
    | c γ => exact key 1 (by rw [Int.cast_one]; exact D.shift_Gh_c γ.i γ.j _)
    | p d => exact key 0 (hhd _ _ _)
  have hvac : W.vacuum ∈ S := Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.mpr (by
    rw [D.Gh_vacuum, Int.cast_zero, zero_smul]))
  rw [eq_top_iff]
  intro x _
  refine (Submodule.span_le.mpr ?_ : _ ≤ S) (hF.span x)
  rintro _ ⟨e, rfl⟩
  refine sprod_mem (fun l t y hy => ?_) _ (sprod_mem (fun l t y hy => ?_) _
    (sprod_mem (fun l t y hy => ?_) _ hvac))
  · exact pow_mem_of_stable (hop _) _ (pow_mem_of_stable (hop _) _ hy)
  · exact pow_mem_of_stable (hop _) _ (pow_mem_of_stable (hop _) _ hy)
  · exact pow_mem_of_stable (hop _) _ hy

/-- The number of letters `c` of a monomial in the hatted generators. -/
def ghSp : Sp N × ℕ → ℕ
  | (Sp.c _, _) => 1
  | _ => 0

theorem shift_Gh_op (x : Sp N × ℕ) : Shift D.Gh (op W D.gen₂ x) (ghSp x : ℂ) := by
  obtain ⟨u, n⟩ := x
  cases u with
  | e γ =>
    change Shift D.Gh (mode (W.Y 0) _) ((0 : ℕ) : ℂ)
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | b γ =>
    change Shift D.Gh (mode (W.Y 0) _) ((0 : ℕ) : ℂ)
    rw [map_zero, mode_zero]
    exact Shift.zero _
  | x γ => exact (D.shift_Gh_hd _ _ _).congr Nat.cast_zero.symm
  | c γ => exact (D.shift_Gh_c γ.i γ.j _).congr Nat.cast_one.symm
  | p d => exact (D.shift_Gh_hd _ _ _).congr Nat.cast_zero.symm

/-- The monomials in the hatted generators have a nonnegative ghost number. -/
theorem hatSpan_le_ghost : D.hatSpan ≤ ⨆ g : ℕ, D.hatSpan ⊓ End.eigenspace D.Gh (g : ℂ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_iSup_of_mem (hatValue ghSp j.1 j.2) ⟨D.hatState_mem j.1 j.2,
    End.mem_eigenspace_iff.mpr (D.eigen_hatState D.shift_Gh_op D.Gh_vacuum j.1 j.2)⟩

theorem hatSpan_le_ghost' : D.hatSpan ≤ ⨆ g : ℤ, D.hatSpan ⊓ End.eigenspace D.Gh (g : ℂ) :=
  D.hatSpan_le_ghost.trans (iSup_le fun g => le_iSup_of_le (g : ℤ) (by rw [Int.cast_natCast]))

/-! ## §4  The cohomology in ghost number zero -/

section Cohomology

variable (χ : ℂ) (f : Fin N → ℕ) (hF : D.Free)

include hF in
/-- **A closed vector of ghost number zero** is a closed vector of ghost number zero in the span of
the hatted monomials, plus an exact vector. -/
theorem exists_hat_rep {z : M} (hz : D.Qt χ f z = 0) (hg : D.Gh z = 0) :
    ∃ w ∈ D.hatSpan, D.Gh w = 0 ∧ D.Qt χ f w = 0 ∧ ∃ y, D.Gh y = -y ∧ z - w = D.Qt χ f y := by
  obtain ⟨w, hw, -, y, h⟩ := D.closed_decomp_t χ f hF hz
  obtain ⟨w₀, hw₀, hg₀, y₀, hy₀, h₀⟩ := exists_graded_rep (D.iSup_ghost hF) (D.shift_Gh_Qt χ f)
    D.hatSpan_le_ghost' hg hw h
  refine ⟨w₀, hw₀, hg₀, ?_, y₀, hy₀, h₀⟩
  have h1 : D.Qt χ f (D.Qt χ f y₀) = 0 := DFunLike.congr_fun (D.Qt_sq χ f) y₀
  rw [← h₀, map_sub, hz, zero_sub, neg_eq_zero] at h1
  exact h1

include hF in
/-- **An exact vector of ghost number zero in the span of the hatted monomials vanishes.** -/
theorem hat_exact_eq_zero {w y : M} (hw : w ∈ D.hatSpan) (hg : D.Gh w = 0) (h : w = D.Qt χ f y) :
    w = 0 := by
  obtain ⟨t, ht, e⟩ := D.exact_hat_t χ f hF hw h
  have h1 : ∀ t ∈ ⨆ g : ℕ, D.hatSpan ⊓ End.eigenspace D.Gh (g : ℂ),
      D.Qt χ f t ∈ ⨆ (g : ℤ) (_ : g ≠ 0), End.eigenspace D.Gh (g : ℂ) := by
    intro t ht'
    induction ht' using Submodule.iSup_induction' with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | mem g x hx =>
      refine Submodule.mem_iSup_of_mem ((g : ℤ) + 1) (Submodule.mem_iSup_of_mem (by omega)
        (End.mem_eigenspace_iff.mpr ?_))
      rw [(D.shift_Gh_Qt χ f).apply_eigen (End.mem_eigenspace_iff.mp hx.2)]
      push_cast
      rfl
  have h0 : w ∈ End.eigenspace D.Gh ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, hg, Int.cast_zero, zero_smul]
  have hind := (End.eigenspaces_iSupIndep D.Gh).comp (Int.cast_injective (α := ℂ))
  exact Submodule.disjoint_def.mp (hind 0) w h0 (e ▸ h1 t (D.hatSpan_le_ghost ht))

/-- The closed vectors of ghost number zero. -/
def closedZero : Submodule ℂ M := LinearMap.ker (D.Qt χ f) ⊓ LinearMap.ker D.Gh

/-- The exact vectors of ghost number zero. -/
def exactZero : Submodule ℂ M := LinearMap.range (D.Qt χ f) ⊓ LinearMap.ker D.Gh

/-- **The cohomology in ghost number zero** of the complex with a shifted character. -/
def CohZero : Type _ := D.closedZero χ f ⧸ (D.exactZero χ f).comap (D.closedZero χ f).subtype

instance : AddCommGroup (D.CohZero χ f) :=
  inferInstanceAs (AddCommGroup (D.closedZero χ f ⧸ (D.exactZero χ f).comap
    (D.closedZero χ f).subtype))

instance : Module ℂ (D.CohZero χ f) :=
  inferInstanceAs (Module ℂ (D.closedZero χ f ⧸ (D.exactZero χ f).comap (D.closedZero χ f).subtype))

/-- The class of a closed vector of ghost number zero. -/
def cohZeroMk : D.closedZero χ f →ₗ[ℂ] D.CohZero χ f :=
  ((D.exactZero χ f).comap (D.closedZero χ f).subtype).mkQ

/-- The closed vectors of ghost number zero in the span of the hatted monomials. -/
def hatClosed : Submodule ℂ M := D.hatSpan ⊓ D.closedZero χ f

theorem mem_hatClosed {v : M} : v ∈ D.hatClosed χ f ↔
    v ∈ D.hatSpan ∧ D.Qt χ f v = 0 ∧ D.Gh v = 0 := Iff.rfl

/-- **The cohomology in ghost number zero is the space of the closed vectors of ghost number zero in
the span of the hatted monomials.** -/
def hatCohEquiv : D.hatClosed χ f ≃ₗ[ℂ] D.CohZero χ f :=
  LinearEquiv.ofBijective ((D.cohZeroMk χ f).comp (Submodule.inclusion inf_le_right)) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have h : (w : M) ∈ D.exactZero χ f := (Submodule.Quotient.mk_eq_zero
        ((D.exactZero χ f).comap (D.closedZero χ f).subtype)).mp (LinearMap.mem_ker.mp hw)
      obtain ⟨⟨y, hy⟩, hg⟩ := h
      exact Subtype.ext (D.hat_exact_eq_zero χ f hF w.2.1 hg hy.symm)
    · intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨w, hw, hg, hQ, y, -, h⟩ := D.exists_hat_rep χ f hF z.2.1 z.2.2
      refine ⟨⟨w, hw, hQ, hg⟩, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      refine ⟨⟨-y, ?_⟩, ?_⟩
      · rw [map_neg, ← h, neg_sub]
        rfl
      · have h1 : D.Gh w - D.Gh z = 0 := by
          rw [hg, show D.Gh (z : M) = 0 from z.2.2, sub_zero]
        rw [← map_sub] at h1
        exact h1)

theorem hatCohEquiv_apply (w : D.hatClosed χ f) :
    D.hatCohEquiv χ f hF w = D.cohZeroMk χ f ⟨w.1, w.2.2⟩ := rfl

end Cohomology

end Data

end

end VOA.DSSln
