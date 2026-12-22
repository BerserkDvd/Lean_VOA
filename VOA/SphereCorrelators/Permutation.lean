/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.Crossing
import VOA.SphereCorrelators.KoszulSymmetry
import Mathlib.GroupTheory.Perm.Sign

/-!
# Correlation functions under permutations of the insertions

The correlation functions do not depend on the order in which the insertions are written, up to the
Koszul sign: for a permutation `σ` and vectors `vᵢ` of parity `qᵢ`,

  `⟨v_{σ 0}(z_{σ 0}) ⋯ v_{σ (n-1)}(z_{σ (n-1)})⟩ = ε(σ, q) ⟨v₀(z₀) ⋯ v_{n-1}(z_{n-1})⟩`.

It is enough to exchange neighbours.  The exchange of the first two insertions is
`sphereCorr_swap_01`.  A permutation of the other insertions is treated by one step of the
recursion: in the polar part at `z_j` a mode of `v₀` acts on `v_j`, and this is compatible with
permutations (`ParityGrading.map_actAt_perm`).

## Main declarations

* `sphereCorr_perm`, `sphereCorr_isKoszulSymmetric` — **symmetry under permutations**, for
  homogeneous insertions.
* `sphereCorr_perm_ofVOA` — the same for a vertex operator algebra, where no signs occur and the
  insertions are arbitrary.
* `sphereCorr_insert_vacuum` — the vacuum can be removed from any position.
-/

open scoped BigOperators

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} {n : ℕ}

/-! ## Permutations of the insertions -/

/-- The symmetry of the `n`-point functions under `σ`. -/
private def IsSymm (ω : VacuumFunctional V) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (q : Fin n → ZMod 2) (v : Fin n → 𝒱), (∀ i, v i ∈ V.parity (q i)) →
    permAct σ (sphereCorr ω n (v ∘ σ)) = koszulPerm σ q • sphereCorr ω n v

private theorem isSymm_one (ω : VacuumFunctional V) : IsSymm ω (1 : Equiv.Perm (Fin n)) :=
  fun q v _ => by
    rw [permAct_one, koszulPerm_one, one_smul]
    rfl

private theorem IsSymm.mul {ω : VacuumFunctional V} {σ τ : Equiv.Perm (Fin n)} (hσ : IsSymm ω σ)
    (hτ : IsSymm ω τ) : IsSymm ω (σ * τ) := fun q v hv => by
  have h := hτ (q ∘ σ) (v ∘ σ) fun i => hv (σ i)
  rw [permAct_mul_apply, koszulPerm_mul, mul_smul, ← hσ q v hv, ← algHom_rat_smul, ← h]
  rfl

private theorem isSymm_swap_zero (ω : VacuumFunctional V) :
    IsSymm ω (Equiv.swap (0 : Fin (n + 2)) 1) := fun q v hv => by
  have hs : v ∘ Equiv.swap (0 : Fin (n + 2)) 1 =
      Fin.cons (v 1) (Fin.cons (v 0) fun k => v k.succ.succ) := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
    · simp
    · simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by simp [Fin.ext_iff])]
      rfl
  have h := sphereCorr_swap_01 ω (hv 0) (hv 1) fun k => v k.succ.succ
  rw [← hs, show Fin.cons (v 0) (Fin.cons (v 1) fun k => v k.succ.succ) = v by
    funext i
    refine Fin.cases rfl (fun i => Fin.cases rfl (fun k => rfl) i) i] at h
  have hk := koszulPerm_swap_adj (0 : Fin (n + 1)) q
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hk
  rw [h, hk, smul_smul, koszul_mul_self, one_smul]

/-- A permutation that fixes the first insertion: one step of the recursion. -/
private theorem IsSymm.decomposeFin {ω : VacuumFunctional V} {τ : Equiv.Perm (Fin n)}
    (h : IsSymm ω τ) : IsSymm ω (Equiv.Perm.decomposeFin.symm (0, τ)) := fun q v hv => by
  set σ := Equiv.Perm.decomposeFin.symm (0, τ) with hσ
  have h0 : σ 0 = 0 := by simp [hσ]
  have hs (i) : σ i.succ = (τ i).succ := by simp [hσ]
  have hshift (x) : permAct σ (shift0 n x) = shift0 n (permAct τ x) := by
    have : (permAct σ).comp (shift0 n) = (shift0 n).comp (permAct τ) := by
      rw [permAct, shift0, permAct, renameRat_comp, renameRat_comp]
      exact congrArg renameRat (Function.Embedding.ext hs)
    exact DFunLike.congr_fun this x
  -- A common bound on the order of the poles.
  obtain ⟨N, hN⟩ := exists_forall_smul_eq_zero V (v 0) v
  have ht : (fun k : Fin n => (v ∘ σ) k.succ) = (fun k => v k.succ) ∘ τ := by
    funext k
    exact congrArg v (hs k)
  have htail (i) : (fun k : Fin n => v k.succ) i ∈ V.parity (q i.succ) := hv i.succ
  rw [sphereCorr_succ_range ω (p := q 0) (N := N)
      (by rw [Function.comp_apply, h0]; exact hv 0)
      (by intro j m hm; rw [Function.comp_apply, Function.comp_apply, h0]; exact hN _ m hm),
    sphereCorr_succ_range ω (hv 0) fun j m hm => hN _ m hm, ht, Function.comp_apply, h0,
    koszulPerm_decomposeFin_symm, map_add, smul_add, algHom_rat_smul, hshift, h _ _ htail,
    algHom_rat_smul, smul_comm]
  congr 1
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_equiv τ (by simp) fun j _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have key : permAct τ (sphereCorr ω n (modeAt V (q 0) (v 0) j m ((fun k => v k.succ) ∘ τ))) =
      koszulPerm τ (fun i => q i.succ) •
        sphereCorr ω n (modeAt V (q 0) (v 0) (τ j) m fun k => v k.succ) :=
    V.toParityGrading.map_actAt_perm
      (F := (permAct τ).toLinearMap.compMultilinearMap (sphereCorr ω n)) (G := sphereCorr ω n)
      (f := V.smul (v 0) m) h (fun _ _ hx => V.smul_mem_parity (hv 0) hx m) j htail
  rw [map_mul, permAct_zPole, h0, hs, hshift, key, algHom_rat_smul, mul_smul_comm]

/-- **Symmetry under permutations of the insertions**, for homogeneous insertions. -/
theorem sphereCorr_perm (ω : VacuumFunctional V) (σ : Equiv.Perm (Fin n)) {q : Fin n → ZMod 2}
    {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ V.parity (q i)) :
    permAct σ (sphereCorr ω n (v ∘ σ)) = koszulPerm σ q • sphereCorr ω n v := by
  suffices h : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), IsSymm ω σ from h n σ q v hv
  intro n
  induction n with
  | zero =>
    intro σ
    rw [Subsingleton.elim σ 1]
    exact isSymm_one ω
  | succ n ih =>
    intro σ
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨k, rfl⟩ := h
      cases n with
      | zero => exact k.elim0
      | succ n =>
        cases k using Fin.cases with
        | zero => exact isSymm_swap_zero ω
        | succ k =>
          have hk : Equiv.swap k.succ.castSucc k.succ.succ =
              Equiv.Perm.decomposeFin.symm (0, Equiv.swap k.castSucc k.succ) := by
            ext i
            cases i using Fin.cases with
            | zero => simp [Equiv.swap_apply_def, (Fin.succ_ne_zero _).symm]
            | succ i =>
              simp only [Equiv.swap_apply_def, Equiv.Perm.decomposeFin_symm_apply_succ,
                Fin.castSucc_succ, Fin.succ_inj, Equiv.swap_self, Equiv.refl_apply]
              split_ifs <;> rfl
          change IsSymm ω (Equiv.swap k.succ.castSucc k.succ.succ)
          rw [hk]
          exact (ih _).decomposeFin
    | one => exact isSymm_one ω
    | mul _ _ _ _ h h' => exact h.mul h'

theorem sphereCorr_isKoszulSymmetric (ω : VacuumFunctional V) (n : ℕ) :
    IsKoszulSymmetric V.toParityGrading (sphereCorr ω n) :=
  fun σ _ _ hv => sphereCorr_perm ω σ hv

/-- **Symmetry under permutations of the insertions** for a vertex operator algebra.  All states are
even, so there are no signs, and the insertions are arbitrary. -/
theorem sphereCorr_perm_ofVOA (W : VertexOperatorAlgebra 𝒱) (hne : W.vacuum ≠ 0)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → 𝒱) :
    permAct σ (sphereCorr (VacuumFunctional.ofVOA W hne) n (v ∘ σ)) =
      sphereCorr (VacuumFunctional.ofVOA W hne) n v := by
  rw [sphereCorr_perm (VacuumFunctional.ofVOA W hne) σ (q := fun _ => 0) (v := v)
    fun _ => by exact Submodule.mem_top, koszulPerm_even, one_smul]

/-! ## The vacuum in any position -/

/-- **The vacuum can be removed from any position.** -/
theorem sphereCorr_insert_vacuum (ω : VacuumFunctional V) (i : Fin (n + 1)) (w : Fin n → 𝒱) :
    sphereCorr ω (n + 1) (Fin.insertNth (α := fun _ => 𝒱) i V.vacuum w) =
      renameRat (Fin.succAboveEmb i) (sphereCorr ω n w) :=
  (sphereCorr_isKoszulSymmetric ω (n + 1)).apply_insertNth_of_cons V.vacuum_parity
    (sphereCorr_cons_vacuum ω) i w

end VOA.SphereCorrelators
