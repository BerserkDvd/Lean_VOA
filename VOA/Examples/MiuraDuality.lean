/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LeeYangShortcutVirasoro
import VOA.Examples.WNDegenerate
import VOA.Modules.Transport

/-!
# Feigin–Frenkel duality for the Miura algebra `W_N`

Let `α ≠ −1` and let `α^∨ = −α/(α + 1)` be the *dual parameter*, so that `(α + 1)(α^∨ + 1) = 1`.

**Theorem** (`dualEquiv`, `dualEquiv_isVOAHom`, `dualEquiv_conformalVector`).  The algebra `W_N` at
the parameter `α^∨` is isomorphic to `W_N` at `α`, with the vacuum, all products and the conformal
vector.

This is the duality of Feigin and Frenkel for the principal `W`-algebra of `𝔰𝔩_N`, in the free field
realization, where it is a scaling of the bosons.  Let `c = −1/(α + 1)`.  If the bosons `J_a` have
the level `α + 1`, the bosons `J'_a = c J_a` have the level `c²(α + 1) = α^∨ + 1`; and since
`α^∨ = c α`, the factors of the Miura operator scale,

  `α^∨ ∂ + J'_a = c (α ∂ + J_a)`,

so the generators satisfy `W'^(r) = c^r W^(r)` (`scaleN_gen`).

## The second family of degenerate modules

The scaling takes the Fock module of momentum `p` to that of momentum `p/c` (`scaleN_fock`), and the
vertex operator of charge `q` to that of charge `q/c` (`scaleN_vop`).  So the degenerate module
`T_ν` of `Examples.WNDegenerate` at the parameter `α^∨` becomes a module of `W_N` at `α`: the
submodule `T^∨_ν` of the Fock module of momentum `−ν` that is the joint kernel of the *dual
screening operators*, the modes `ν_a − ν_{a+1}` of the vertex operators of charge
`−(α + 1)(e_a − e_{a+1})` (`dualDegenerate`, `dualDegenerateModule`, `dualDegenerateEquiv`).  It is
irreducible if the module `T_ν` at the dual parameter is irreducible
(`dualDegenerateModule_irreducible`).

## Main declarations

* `HeisenbergN.scaleN`, `scaleN_oscN`, `scaleN_vop` — the scaling of the bosons.
* `Miura.scaleN_isVOAHom`, `Miura.scaleN_gen`.
* `Miura.dualParam`, `dualParam_irrational`, `dual_conformalVector`, `mem_wSubmodule_iff`,
  `map_dual_wSubmodule`.
* **`Miura.dualEquiv`**, `coe_dualEquiv`, **`dualEquiv_isVOAHom`**, `dualEquiv_conformalVector`.
* `Miura.map_liE`, `scaleN_fock`, `dual_fock`.
* `Miura.dualDegenerate`, `map_degenerate`, **`dualDegenerateModule`**, `dualDegenerateEquiv`,
  **`dualDegenerateModule_irreducible`**.

## References
* B. Feigin and E. Frenkel, *Duality in W-algebras*, Internat. Math. Res. Notices 1991, no. 6,
  75–82.
* T. Arakawa, *Introduction to W-algebras and their representation theory*, in: Perspectives in Lie
  Theory, Springer INdAM Ser. 19 (2017), arXiv:1605.00138, Corollaries 5.20 and 5.21, for the
  duality of the algebras by the scaling of the bosons.
* T. Arakawa and E. Frenkel, *Quantum Langlands duality of representations of W-algebras*,
  Compos. Math. 155 (2019) 2235–2262, arXiv:1807.01536, for the modules.
-/

namespace VOA.HeisenbergN

open MvPolynomial
open Module (End)

noncomputable section

variable {N : ℕ}

/-! ## §1  The scaling of the bosons -/

/-- The scaling `X (n, a) ↦ c X (n, a)` of the polynomials of `N` bosons. -/
def scaleN (N : ℕ) (c : ℂ) : FockN N →ₐ[ℂ] FockN N := aeval fun i => c • X i

@[simp] theorem scaleN_X (c : ℂ) (i : ℕ × Fin N) : scaleN N c (X i) = c • X i := aeval_X _ _

theorem scaleN_scaleN (c d : ℂ) (p : FockN N) :
    scaleN N c (scaleN N d p) = scaleN N (c * d) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [algHom_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, scaleN_X, map_smul, smul_smul]
    rw [mul_comm d c]

theorem scaleN_one (p : FockN N) : scaleN N 1 p = p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [algHom_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, scaleN_X, one_smul]

/-- The scaling by a nonzero scalar as a linear equivalence. -/
def scaleEquiv (N : ℕ) {c : ℂ} (hc : c ≠ 0) : FockN N ≃ₗ[ℂ] FockN N :=
  LinearEquiv.ofLinearMap (scaleN N c).toLinearMap (scaleN N c⁻¹).toLinearMap
    (LinearMap.ext fun p => (scaleN_scaleN c c⁻¹ p).trans
      (by rw [mul_inv_cancel₀ hc, scaleN_one]; rfl))
    (LinearMap.ext fun p => (scaleN_scaleN c⁻¹ c p).trans
      (by rw [inv_mul_cancel₀ hc, scaleN_one]; rfl))

@[simp] theorem scaleEquiv_apply {c : ℂ} (hc : c ≠ 0) (p : FockN N) : scaleEquiv N hc p =
    scaleN N c p :=
  rfl

@[simp] theorem scaleEquiv_symm_apply {c : ℂ} (hc : c ≠ 0) (p : FockN N) :
    (scaleEquiv N hc).symm p = scaleN N c⁻¹ p := rfl

theorem pderiv_scaleN (c : ℂ) (i : ℕ × Fin N) (p : FockN N) :
    pderiv i (scaleN N c p) = c • scaleN N c (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp only [algHom_C, algebraMap_eq, pderiv_C, map_zero, smul_zero]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  | mul_X p j hp =>
    rw [map_mul, scaleN_X, Derivation.leibniz, Derivation.leibniz, hp,
      Derivation.map_smul, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, scaleN_X, smul_add, Pi.single_apply]
    split_ifs
    · simp only [mul_smul_comm, smul_mul_assoc, map_one, smul_smul]
    · simp only [mul_smul_comm, smul_mul_assoc, map_zero, smul_zero, mul_zero]

theorem dN_scaleN (c : ℂ) (p : FockN N) : dN N (scaleN N c p) = scaleN N c (dN N p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [algHom_C, ← algebraMap_eq, Derivation.map_algebraMap, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    obtain ⟨n, a⟩ := j
    rw [map_mul, scaleN_X, Derivation.leibniz, Derivation.leibniz, hp, Derivation.map_smul, dN_X]
    simp only [smul_eq_mul, map_add, map_mul, scaleN_X, map_smul, smul_mul_assoc, mul_smul_comm,
      smul_comm c]

/-- **The scaling intertwines the modes of the bosons** at the levels `κ' = c² κ` and `κ`. -/
theorem scaleN_oscN {κ κ' c : ℂ} (h : κ' = c ^ 2 * κ) (a : Fin N) (m : ℤ) (p : FockN N) :
    scaleN N c (oscN N κ' a m p) = c • oscN N κ a m (scaleN N c p) := by
  rcases lt_trichotomy m 0 with hm | hm | hm
  · rw [oscN_apply_neg N _ a hm, oscN_apply_neg N _ a hm, map_mul, scaleN_X, smul_mul_assoc]
  · subst hm
    rw [oscN_zero, oscN_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
  · rw [oscN_apply_pos N _ a hm, oscN_apply_pos N _ a hm, map_smul, map_smul, pderiv_scaleN, h]
    simp only [smul_smul]
    congr 1
    ring

theorem scaleN_sumDerivN (c : ℂ) (m : ℕ) (p : FockN N) :
    Miura.sumDerivN N m (scaleN N c p) = c • scaleN N c (Miura.sumDerivN N m p) := by
  rw [Miura.sumDerivN_apply, Miura.sumDerivN_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => pderiv_scaleN c _ p

/-! ## §2  The scaling and the vertex operators -/

theorem scaleN_linX (c : ℂ) (q : Fin N → ℂ) (n : ℕ) : scaleN N c (linX q n) = c • linX q n := by
  rw [linX, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, scaleN_X, smul_comm]

theorem linX_smul (c : ℂ) (q : Fin N → ℂ) (n : ℕ) : linX (c • q) n = c • linX q n := by
  rw [linX, linX, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem scaleN_gam {c : ℂ} (hc : c ≠ 0) (q : Fin N → ℂ) (β : ℂ) (m : ℕ) :
    scaleN N c (gam q ((c ^ 2)⁻¹ * β) m) = gam (c⁻¹ • q) β m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [gam_zero, gam_zero, map_one]
    | succ m =>
      have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      have h1 := congrArg (scaleN N c) (gam_succ q ((c ^ 2)⁻¹ * β) m)
      have h2 := gam_succ (c⁻¹ • q) β m
      rw [map_smul, map_smul, map_sum] at h1
      refine (smul_right_injective _ hm).eq_iff.mp (h1.trans (Eq.trans ?_ h2.symm))
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, scaleN_linX, linX_smul, ih _ (by omega), smul_mul_assoc,
        smul_mul_assoc, smul_smul,
        smul_smul]
      congr 1
      field_simp

theorem scaleN_gamZ {c : ℂ} (hc : c ≠ 0) (q : Fin N → ℂ) (β : ℂ) (i : ℤ) :
    scaleN N c (gamZ q ((c ^ 2)⁻¹ * β) i) = gamZ (c⁻¹ • q) β i := by
  rw [gamZ, gamZ]
  split_ifs
  · exact scaleN_gam hc q β _
  · exact map_zero _

theorem shiftHom_scaleN {c : ℂ} (hc : c ≠ 0) (q : Fin N → ℂ) (p : FockN N) :
    shiftHom (c⁻¹ • q) (scaleN N c p) = (shiftHom q p).map (scaleN N c).toRingHom := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [algHom_C, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    change Polynomial.C (algebraMap ℂ (FockN N) r) = (Polynomial.C (algebraMap ℂ (FockN N) r)).map _
    rw [Polynomial.map_C]
    exact congrArg Polynomial.C ((scaleN N c).commutes r).symm
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, Polynomial.map_mul, scaleN_X, map_smul,
      shiftHom_X, shiftHom_X]
    congr 1
    have e1 : (scaleN N c).toRingHom (X i) = c • X i := scaleN_X c i
    have e2 : (scaleN N c).toRingHom (MvPolynomial.C (q i.2)) = MvPolynomial.C (q i.2) :=
      (scaleN N c).commutes (q i.2)
    have e3 : c • (MvPolynomial.C ((c⁻¹ • q) i.2) : FockN N) = MvPolynomial.C (q i.2) := by
      rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, Pi.smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ hc]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [e1, e2, smul_sub, ← smul_mul_assoc, Polynomial.smul_C, Polynomial.smul_C, e3]

theorem scaleN_resMap {c : ℂ} (hc : c ≠ 0) (q : Fin N → ℂ) (β : ℂ) (j : ℤ)
    (P : Polynomial (FockN N)) :
    scaleN N c (resMap q ((c ^ 2)⁻¹ * β) j P) =
      resMap (c⁻¹ • q) β j (P.map (scaleN N c).toRingHom) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add]
  | monomial d x =>
    rw [resMap_monomial, map_mul, scaleN_gamZ hc, Polynomial.map_monomial, resMap_monomial]
    rfl

/-- **The scaling intertwines the vertex operators**: the charge `q` at the parameter `c⁻²β` goes to
the charge `c⁻¹q` at `β`. -/
theorem scaleN_vop {c : ℂ} (hc : c ≠ 0) (q : Fin N → ℂ) (β : ℂ) (j : ℤ) (p : FockN N) :
    scaleN N c (vop q ((c ^ 2)⁻¹ * β) j p) = vop (c⁻¹ • q) β j (scaleN N c p) := by
  rw [vop_apply, vop_apply, scaleN_resMap hc, shiftHom_scaleN hc]

end

end VOA.HeisenbergN

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End)

noncomputable section

variable {N : ℕ}

/-! ## §3  The scaling as an isomorphism of vertex algebras -/

section Hom

variable {α α' c : ℂ} (hα : α + 1 ≠ 0) (hα' : α' + 1 ≠ 0) (hκ : α' + 1 = c ^ 2 * (α + 1))

include hκ in
/-- **The scaling is a homomorphism** from the bosons at level `α' + 1 = c² (α + 1)` to the bosons
at level `α + 1`. -/
theorem scaleN_isVOAHom :
    IsVOAHom (ambient α' hα' N) (ambient α hα N) (scaleN N c).toLinearMap := by
  set S := LeeYangShortcut.intertwinedStates (ambient α' hα' N) (ambient α hα N)
    (scaleN N c).toLinearMap with hS
  have h1 : (1 : FockN N) ∈ S := by
    intro n x
    change scaleN N c ((ambient α' hα' N).smul (ambient α' hα' N).vacuum n x) =
      (ambient α hα N).smul (scaleN N c 1) n (scaleN N c x)
    rw [map_one]
    change _ = (ambient α hα N).smul (ambient α hα N).vacuum n (scaleN N c x)
    rw [PreVertexAlgebra.smul_vacuum_left, PreVertexAlgebra.smul_vacuum_left]
    split_ifs
    · rfl
    · exact map_zero _
  have hX : ∀ a : Fin N, (X (0, a) : FockN N) ∈ S := by
    intro a n x
    change scaleN N c (mode ((ambient α' hα' N).Y (X (0, a))) n x) =
      mode ((ambient α hα N).Y (scaleN N c (X (0, a)))) n (scaleN N c x)
    rw [scaleN_X, map_smul, mode_smul, LinearMap.smul_apply, ambient_mode_X, ambient_mode_X,
      scaleN_oscN hκ]
  have htop : ∀ x : FockN N, x ∈ S := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C r =>
      rw [show (MvPolynomial.C r : FockN N) = r • 1 by rw [MvPolynomial.smul_eq_C_mul, mul_one]]
      exact Submodule.smul_mem _ _ h1
    | add p q hp hq => exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      obtain ⟨n, a⟩ := i
      have h := LeeYangShortcut.intertwinedStates_product _ _ _ (hX a) hp (-(n : ℤ) - 1)
      have e : (ambient α' hα' N).smul (X (0, a)) (-(n : ℤ) - 1) p = p * X (n, a) := by
        change mode ((ambient α' hα' N).Y (X (0, a))) _ p = _
        rw [ambient_mode_X, oscN_apply_neg N _ a (by omega),
          show (-(-(n : ℤ) - 1) - 1).toNat = n by omega, mul_comm]
      rwa [e] at h
  exact ⟨map_one (scaleN N c), fun u n v => htop u n v⟩

include hκ in
/-- The scaling intertwines the modes of all states. -/
theorem scaleN_mode (u : FockN N) (n : ℤ) (v : FockN N) :
    scaleN N c (mode ((ambient α' hα' N).Y u) n v) =
      mode ((ambient α hα N).Y (scaleN N c u)) n (scaleN N c v) :=
  (scaleN_isVOAHom hα hα' hκ).map_smul u n v

theorem castSuccN_scaleN (c : ℂ) (p : FockN N) :
    castSuccN N (scaleN N c p) = scaleN (N + 1) c (castSuccN N p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [algHom_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    obtain ⟨n, a⟩ := i
    simp only [map_mul, hp, scaleN_X, castSuccN_X, map_smul]

/-- **The Miura generators scale by powers of `c`**, if `α' = c α`. -/
theorem scaleN_gen (h : α' = c * α) : ∀ N r : ℕ, scaleN N c (gen α' N r) = c ^ r • gen α N r
  | N, 0 => by rw [gen_zero, gen_zero, map_one, pow_zero, one_smul]
  | 0, r + 1 => by rw [gen_zero_rank, gen_zero_rank, map_zero, smul_zero]
  | N + 1, r + 1 => by
    rw [gen_succ_succ, gen_succ_succ, map_add, map_add, map_smul, map_mul, scaleN_X, ← dN_scaleN,
      ← castSuccN_scaleN, ← castSuccN_scaleN, scaleN_gen h N (r + 1), scaleN_gen h N r, h]
    simp only [map_smul, Derivation.map_smul, smul_mul_assoc, mul_smul_comm]
    module

end Hom

/-! ## §4  The dual parameter -/

/-- **The dual parameter** `α^∨ = −α/(α + 1)`: `(α + 1)(α^∨ + 1) = 1`. -/
def dualParam (α : ℂ) : ℂ := (α + 1)⁻¹ - 1

theorem dualParam_add_one (α : ℂ) : dualParam α + 1 = (α + 1)⁻¹ := sub_add_cancel _ _

theorem dualParam_ne {α : ℂ} (hα : α + 1 ≠ 0) : dualParam α + 1 ≠ 0 := by
  rw [dualParam_add_one]
  exact inv_ne_zero hα

/-- The dual parameter of an irrational parameter is irrational. -/
theorem dualParam_irrational {α : ℂ} (hκ : ∀ x : ℚ, α + 1 ≠ x) (x : ℚ) : dualParam α + 1 ≠ x :=
  fun h => hκ x⁻¹ (by rw [Rat.cast_inv, ← h, dualParam_add_one, inv_inv])

theorem dualParam_dualParam (α : ℂ) : dualParam (dualParam α) = α := by
  rw [dualParam, dualParam_add_one, inv_inv, add_sub_cancel_right]

theorem dualParam_eq {α : ℂ} (hα : α + 1 ≠ 0) : dualParam α = -(α + 1)⁻¹ * α := by
  rw [dualParam]
  field_simp
  ring

theorem dualParam_level (α : ℂ) (hα : α + 1 ≠ 0) :
    dualParam α + 1 = (-(α + 1)⁻¹) ^ 2 * (α + 1) := by
  rw [dualParam_add_one]
  field_simp

theorem dualScale_ne {α : ℂ} (hα : α + 1 ≠ 0) : -(α + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hα)

/-! ## §5  Feigin–Frenkel duality -/

section Dual

variable {α : ℂ} (hα : α + 1 ≠ 0)

/-- The scaling `J_a ↦ −J_a/(α + 1)` is a homomorphism from the bosons at the dual level. -/
theorem dual_isVOAHom : IsVOAHom (ambient (dualParam α) (dualParam_ne hα) N) (ambient α hα N)
    (scaleN N (-(α + 1)⁻¹)).toLinearMap :=
  scaleN_isVOAHom hα (dualParam_ne hα) (dualParam_level α hα)

include hα in
theorem dual_gen (N r : ℕ) :
    scaleN N (-(α + 1)⁻¹) (gen (dualParam α) N r) = (-(α + 1)⁻¹) ^ r • gen α N r :=
  scaleN_gen (dualParam_eq hα) N r

/-- The scaling takes the conformal vector to the conformal vector. -/
theorem dual_conformalVector (N : ℕ) :
    scaleN N (-(α + 1)⁻¹) (ambient (dualParam α) (dualParam_ne hα) N).conformalVector =
      (ambient α hα N).conformalVector := by
  have hm := (dual_isVOAHom (N := N) hα).map_smul
  have hm' : ∀ (u : FockN N) (n : ℤ) (v : FockN N), scaleN N (-(α + 1)⁻¹)
      ((ambient (dualParam α) (dualParam_ne hα) N).smul u n v) =
        (ambient α hα N).smul (scaleN N (-(α + 1)⁻¹) u) n (scaleN N (-(α + 1)⁻¹) v) := hm
  have hv : scaleN N (-(α + 1)⁻¹) (ambient (dualParam α) (dualParam_ne hα) N).vacuum =
      (ambient α hα N).vacuum := (dual_isVOAHom (N := N) hα).map_vacuum
  have h1 := dual_gen hα N 1
  rw [pow_one] at h1
  rw [conformalVector_eq, conformalVector_eq, map_sub, map_add, map_smul, map_smul, map_smul,
    PreVertexAlgebra.T_apply, PreVertexAlgebra.T_apply, hm', hm', hv, h1, dual_gen hα N 2]
  simp only [PreVertexAlgebra.smul_smul_left, PreVertexAlgebra.smul_smul_right, smul_smul,
    dualParam_add_one]
  have e1 : 1 / (2 * (α + 1)⁻¹) * (-(α + 1)⁻¹ * -(α + 1)⁻¹) = 1 / (2 * (α + 1)) := by
    field_simp
  have e2 : dualParam α * ((N : ℂ) - 1) / (2 * (α + 1)⁻¹) * -(α + 1)⁻¹ =
      α * ((N : ℂ) - 1) / (2 * (α + 1)) := by
    rw [dualParam_eq hα]
    field_simp
  have e3 : 1 / (α + 1)⁻¹ * (-(α + 1)⁻¹) ^ 2 = 1 / (α + 1) := by
    field_simp
  rw [e1, e2, e3]

end Dual

/-- The states of `W_N` are the states of the Miura algebra that the nonnegative modes of `W^(1)`
kill. -/
theorem mem_wSubmodule_iff {α : ℂ} (hα : α + 1 ≠ 0) {P : FockN N} : P ∈ wSubmodule α hα N ↔
    P ∈ (subalgebra α hα N).carrier ∧
      ∀ n : ℤ, 0 ≤ n → (ambient α hα N).smul (gen α N 1) n P = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, fun n hn => ?_⟩
    have h := congrArg Subtype.val (hx (genS α hα N 1) rfl n hn)
    rw [algebra_coe_smul] at h
    exact h
  · rintro ⟨h1, h2⟩
    refine ⟨⟨P, h1⟩, fun a ha n hn => ?_, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    refine Subtype.ext ?_
    rw [algebra_coe_smul]
    exact h2 n hn

section Dual

variable {n : ℕ} {α : ℂ} (hα : α + 1 ≠ 0)

/-- The scaling takes `W_N` at the dual parameter into `W_N`. -/
theorem dual_mem_wSubmodule {P : FockN (n + 2)}
    (hP : P ∈ wSubmodule (dualParam α) (dualParam_ne hα) (n + 2)) :
    scaleN (n + 2) (-(α + 1)⁻¹) P ∈ wSubmodule α hα (n + 2) := by
  have hm : ∀ (u : FockN (n + 2)) (k : ℤ) (v : FockN (n + 2)), scaleN (n + 2) (-(α + 1)⁻¹)
      ((ambient (dualParam α) (dualParam_ne hα) (n + 2)).smul u k v) =
        (ambient α hα (n + 2)).smul (scaleN (n + 2) (-(α + 1)⁻¹) u) k
          (scaleN (n + 2) (-(α + 1)⁻¹) v) := (dual_isVOAHom (N := n + 2) hα).map_smul
  have h1 := dual_gen hα (n + 2) 1
  rw [pow_one] at h1
  refine (mem_wSubmodule_iff hα).mpr ⟨?_, fun k hk => ?_⟩
  · refine (wSubmodule_le_of_gen (dualParam α) (dualParam_ne hα) n
      (S := (subalgebra α hα (n + 2)).carrier.comap (scaleN (n + 2) (-(α + 1)⁻¹)).toLinearMap)
      ?_ (fun u hu v hv k => ?_) fun r => ?_) hP
    · rw [Submodule.mem_comap]
      change scaleN (n + 2) (-(α + 1)⁻¹) 1 ∈ _
      rw [map_one]
      exact (subalgebra α hα (n + 2)).vacuum_mem
    · rw [Submodule.mem_comap]
      change scaleN (n + 2) (-(α + 1)⁻¹)
        ((ambient (dualParam α) (dualParam_ne hα) (n + 2)).smul u k v) ∈ _
      rw [hm]
      exact (subalgebra α hα (n + 2)).smul_mem _ hu k _ hv
    · rw [Submodule.mem_comap]
      change scaleN (n + 2) (-(α + 1)⁻¹) (gen (dualParam α) (n + 2) r) ∈ _
      rw [dual_gen hα]
      exact Submodule.smul_mem _ _ (gen_mem_subalgebra α hα (n + 2) r)
  · have h2 := congrArg (scaleN (n + 2) (-(α + 1)⁻¹))
      (((mem_wSubmodule_iff (dualParam_ne hα)).mp hP).2 k hk)
    rw [hm, h1, PreVertexAlgebra.smul_smul_left, map_zero] at h2
    exact (smul_eq_zero.mp h2).resolve_left (dualScale_ne hα)

/-- **The scaling takes `W_N` at the dual parameter onto `W_N`.** -/
theorem map_dual_wSubmodule :
    (wSubmodule (dualParam α) (dualParam_ne hα) (n + 2)).map
      (scaleEquiv (n + 2) (dualScale_ne hα)).toLinearMap = wSubmodule α hα (n + 2) := by
  refine le_antisymm ?_ fun Q hQ => ?_
  · rintro _ ⟨P, hP, rfl⟩
    exact dual_mem_wSubmodule hα hP
  · refine ⟨(scaleEquiv (n + 2) (dualScale_ne hα)).symm Q, ?_, LinearEquiv.apply_symm_apply _ _⟩
    have h1 : Q ∈ wSubmodule (dualParam (dualParam α)) (dualParam_ne
      (dualParam_ne hα)) (n + 2) := by
      rwa [← wSubmodule_congr (dualParam_dualParam α) hα]
    have h2 := dual_mem_wSubmodule (dualParam_ne hα) h1
    rw [dualParam_add_one, inv_inv] at h2
    rw [scaleEquiv_symm_apply, inv_neg, inv_inv]
    exact h2

/-- The states of `W_N` as polynomials in the bosons. -/
def wEquivSub (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) :
    ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1} ≃ₗ[ℂ]
      wSubmodule α hα (n + 2) :=
  Submodule.equivMapOfInjective _ Subtype.val_injective _

/-- **Feigin–Frenkel duality for `W_N`**: the scaling `J_a ↦ −J_a/(α + 1)` as a linear isomorphism
from `W_N` at the dual parameter `−α/(α + 1)` onto `W_N` at `α`. -/
def dualEquiv (n : ℕ) :
    ModeCommutant.commutant (algebra (dualParam α) (dualParam_ne hα) (n + 2))
        {genS (dualParam α) (dualParam_ne hα) (n + 2) 1} ≃ₗ[ℂ]
      ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1} :=
  (wEquivSub (dualParam α) (dualParam_ne hα) n).trans
    (((scaleEquiv (n + 2) (dualScale_ne hα)).ofSubmodules _ _ (map_dual_wSubmodule hα)).trans
      (wEquivSub α hα n).symm)

theorem coe_dualEquiv (x : ModeCommutant.commutant (algebra (dualParam α) (dualParam_ne hα) (n + 2))
      {genS (dualParam α) (dualParam_ne hα) (n + 2) 1}) :
    ((dualEquiv hα n x : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2)) =
      scaleN (n + 2) (-(α + 1)⁻¹)
        ((x : (subalgebra (dualParam α) (dualParam_ne hα) (n + 2)).carrier) : FockN (n + 2)) := by
  have h := congrArg Subtype.val ((wEquivSub α hα n).apply_symm_apply
    ((scaleEquiv (n + 2) (dualScale_ne hα)).ofSubmodules _ _ (map_dual_wSubmodule hα)
      (wEquivSub (dualParam α) (dualParam_ne hα) n x)))
  exact h

/-- **The duality preserves the vacuum and all products.** -/
theorem dualEquiv_isVOAHom : IsVOAHom (wAlgebra (dualParam α) (dualParam_ne hα) (n + 2) (by omega))
    (wAlgebra α hα (n + 2) (by omega)) (dualEquiv hα n).toLinearMap := by
  have hm := (dual_isVOAHom (N := n + 2) hα).map_smul
  refine ⟨Subtype.ext (Subtype.ext ?_), fun u k v => Subtype.ext (Subtype.ext ?_)⟩
  · refine (coe_dualEquiv hα _).trans ?_
    exact map_one (scaleN (n + 2) (-(α + 1)⁻¹))
  · refine (coe_dualEquiv hα _).trans ?_
    have h1 := (wAlgebra_isVOAHom (dualParam α) (dualParam_ne hα) (n + 2) (by omega)).map_smul u k v
    have h2 := (wAlgebra_isVOAHom α hα (n + 2) (by omega)).map_smul (dualEquiv hα n u) k
      (dualEquiv hα n v)
    have h1' := congrArg (Subtype.val) h1
    have h2' := congrArg (Subtype.val) h2
    rw [algebra_coe_smul] at h1' h2'
    refine (congrArg (scaleN (n + 2) (-(α + 1)⁻¹)) h1').trans
      (Eq.trans (hm _ _ _) (Eq.trans ?_ h2'.symm))
    exact congrArg₂ (fun a b => (ambient α hα (n + 2)).smul a k b) (coe_dualEquiv hα u).symm
      (coe_dualEquiv hα v).symm

/-- The conformal vector of `W_N` as a polynomial in the bosons. -/
theorem coe_wAlgebra_conformalVector (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) :
    (((wAlgebra α hα (n + 2) (by omega)).conformalVector : (subalgebra α hα (n + 2)).carrier) :
      FockN (n + 2)) = (ambient α hα (n + 2)).conformalVector -
        (1 / (2 * (((n + 2 : ℕ) : ℂ) * (α + 1)))) •
          (ambient α hα (n + 2)).smul (gen α (n + 2) 1) (-1) (gen α (n + 2) 1) := rfl

/-- **The duality preserves the conformal vector.** -/
theorem dualEquiv_conformalVector :
    dualEquiv hα n (wAlgebra (dualParam α) (dualParam_ne hα) (n + 2) (by omega)).conformalVector =
      (wAlgebra α hα (n + 2) (by omega)).conformalVector := by
  have hm : ∀ (u : FockN (n + 2)) (k : ℤ) (v : FockN (n + 2)), scaleN (n + 2) (-(α + 1)⁻¹)
      ((ambient (dualParam α) (dualParam_ne hα) (n + 2)).smul u k v) =
        (ambient α hα (n + 2)).smul (scaleN (n + 2) (-(α + 1)⁻¹) u) k
          (scaleN (n + 2) (-(α + 1)⁻¹) v) := (dual_isVOAHom (N := n + 2) hα).map_smul
  have h1 := dual_gen hα (n + 2) 1
  rw [pow_one] at h1
  have hn : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  refine Subtype.ext (Subtype.ext ((coe_dualEquiv hα _).trans ?_))
  rw [coe_wAlgebra_conformalVector, coe_wAlgebra_conformalVector, map_sub, map_smul,
    dual_conformalVector hα, hm, h1]
  simp only [PreVertexAlgebra.smul_smul_left, PreVertexAlgebra.smul_smul_right, smul_smul,
    dualParam_add_one]
  congr 2
  field_simp

end Dual

/-! ## §6  The Fock modules under the scaling -/

/-- A map that preserves the products takes Li's operators of a state to those of its image. -/
theorem map_liE {𝒱 𝒲 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup 𝒲] [Module ℂ 𝒲]
    {V : SuperVertexAlgebra 𝒱} {W : SuperVertexAlgebra 𝒲} {φ : 𝒱 →ₗ[ℂ] 𝒲}
    (hφ : ∀ (u : 𝒱) (n : ℤ) (v : 𝒱), φ (mode (V.Y u) n v) = mode (W.Y (φ u)) n (φ v)) (h : 𝒱)
    (k : ℕ) : ∀ x : 𝒱, φ (LiOp.E V h k x) = LiOp.E W (φ h) k (φ x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x
    cases k with
    | zero => rw [LiOp.E_zero, LiOp.E_zero, Module.End.one_apply, Module.End.one_apply]
    | succ k =>
      have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have h1 := congrArg φ (LiOp.E_succ V h k x)
      rw [map_smul, map_sum] at h1
      refine (smul_right_injective _ hk).eq_iff.mp
        (h1.trans (Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
          (LiOp.E_succ W (φ h) k (φ x)).symm))
      rw [map_smul, ih _ (by omega), hφ]

section Fock

variable {α α' c : ℂ} (hα : α + 1 ≠ 0) (hα' : α' + 1 ≠ 0) (hκ : α' + 1 = c ^ 2 * (α + 1))

include hα' hκ in
theorem scale_ne : c ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero, zero_mul] at hκ
  exact hα' hκ

include hα' hκ in
/-- The scaling takes the state of the momentum `p` to that of the momentum `p/c`. -/
theorem scaleN_momState (p : Fin N → ℂ) :
    scaleN N c (momState α' p) = momState α fun a => c⁻¹ * p a := by
  have hc : c ≠ 0 := scale_ne hα' hκ
  rw [momState, momState, currentStateN, currentStateN, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, scaleN_X, smul_smul, hκ]
  congr 1
  field_simp

include hκ in
/-- **The scaling takes the Fock module of momentum `p` to that of momentum `p/c`.** -/
theorem scaleN_fock (p : Fin N → ℂ) (u : FockN N) (n : ℤ) (x : FockN N) :
    scaleN N c (mode ((fock α' hα' p).YM u) n x) =
      mode ((fock α hα fun a => c⁻¹ * p a).YM (scaleN N c u)) n (scaleN N c x) := by
  obtain ⟨K, hK⟩ := LiOp.exists_E_eq_zero (momState_mem α' hα' p) u
  have hE : ∀ k, scaleN N c (LiOp.E (ambient α' hα' N).toPreVertexAlgebra.toSuper
    (momState α' p) k u) =
      LiOp.E (ambient α hα N).toPreVertexAlgebra.toSuper (momState α fun a => c⁻¹ * p a) k
        (scaleN N c u) := fun k => by
    rw [← scaleN_momState hα' hκ]
    exact map_liE (V := (ambient α' hα' N).toPreVertexAlgebra.toSuper)
      (W := (ambient α hα N).toPreVertexAlgebra.toSuper) (φ := (scaleN N c).toLinearMap)
      (scaleN_mode hα hα' hκ) (momState α' p) k u
  rw [fock_mode_eq_sum α' hα' p hK, fock_mode_eq_sum α hα _ (K := K) (fun k hk => by
    rw [← hE, hK k hk, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [scaleN_mode hα hα' hκ, hE]

end Fock

/-! ## §7  The second family of degenerate modules -/

/-- **The degenerate module `T^∨_ν` of the second family**, as a space of polynomials: the joint
kernel of the dual screening operators, the modes `ν_a − ν_{a+1}` of the vertex operators of charge
`−(α + 1)(e_a − e_{a+1})`, on the polynomials without the sum of the bosons. -/
def dualDegenerate (α : ℂ) (ν : Fin N → ℤ) : Submodule ℂ (FockN N) :=
  centred N ⊓ ⨅ (a : Fin N) (b : Fin N) (_ : b.val = a.val + 1),
    LinearMap.ker (vop (-(α + 1) • pairQ a b) (α + 1)⁻¹ (ν a - ν b))

theorem mem_dualDegenerate {α : ℂ} {ν : Fin N → ℤ} {P : FockN N} : P ∈ dualDegenerate α ν ↔
    (∀ l, sumDerivN N l P = 0) ∧ ∀ a b : Fin N, b.val = a.val + 1 →
      vop (-(α + 1) • pairQ a b) (α + 1)⁻¹ (ν a - ν b) P = 0 := by
  rw [dualDegenerate, Submodule.mem_inf, mem_centred]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

theorem scaleN_eq_zero_iff {c : ℂ} (hc : c ≠ 0) {P : FockN N} : scaleN N c P = 0 ↔ P = 0 :=
  (scaleEquiv N hc).map_eq_zero_iff

section Second

variable {α : ℂ} (hα : α + 1 ≠ 0)

include hα in
/-- **The scaling takes the first family at the dual parameter to the second family.** -/
theorem scaleN_mem_dualDegenerate (ν : Fin N → ℤ) (P : FockN N) :
    scaleN N (-(α + 1)⁻¹) P ∈ dualDegenerate α ν ↔ P ∈ degenerate (dualParam α) ν := by
  have hc := dualScale_ne hα
  have hv : ∀ a b : Fin N, vop (-(α + 1) • pairQ a b) (α + 1)⁻¹ (ν a - ν b)
      (scaleN N (-(α + 1)⁻¹) P) =
        scaleN N (-(α + 1)⁻¹) (vop (pairQ a b) (dualParam α + 1)⁻¹ (ν a - ν b) P) := by
    intro a b
    have h := scaleN_vop hc (pairQ a b) (α + 1)⁻¹ (ν a - ν b) P
    have e1 : ((-(α + 1)⁻¹) ^ 2)⁻¹ * (α + 1)⁻¹ = (dualParam α + 1)⁻¹ := by
      rw [dualParam_add_one]
      field_simp
    have e2 : (-(α + 1)⁻¹)⁻¹ = -(α + 1) := by rw [inv_neg, inv_inv]
    rw [e1, e2] at h
    exact h.symm
  rw [mem_dualDegenerate, mem_degenerate]
  refine and_congr (forall_congr' fun l => ?_) (forall_congr' fun a => forall_congr' fun b =>
    imp_congr_right fun _ => ?_)
  · rw [scaleN_sumDerivN, smul_eq_zero_iff_right hc, scaleN_eq_zero_iff hc]
  · rw [hv, scaleN_eq_zero_iff hc]

theorem map_degenerate (ν : Fin N → ℤ) :
    (degenerate (dualParam α) ν).map (scaleEquiv N (dualScale_ne hα)).toLinearMap =
      dualDegenerate α ν := by
  ext Q
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact (scaleN_mem_dualDegenerate hα ν P).mpr hP
  · intro hQ
    have h : scaleN N (-(α + 1)⁻¹) ((scaleEquiv N (dualScale_ne hα)).symm Q) = Q :=
      (scaleEquiv N (dualScale_ne hα)).apply_symm_apply Q
    exact ⟨(scaleEquiv N (dualScale_ne hα)).symm Q,
      (scaleN_mem_dualDegenerate hα ν _).mp (h.symm ▸ hQ), h⟩

include hα in
/-- For a dominant weight the module contains the vector `1`. -/
theorem one_mem_dualDegenerate {ν : Fin N → ℤ}
    (hν : ∀ a b : Fin N, b.val = a.val + 1 → ν b ≤ ν a) : (1 : FockN N) ∈ dualDegenerate α ν := by
  have h := (scaleN_mem_dualDegenerate hα ν 1).mpr (one_mem_degenerate _ hν)
  rwa [map_one] at h

/-- The scaling takes the Fock module of momentum `(α^∨ + 1)ν` at the dual parameter to the Fock
module of momentum `−ν`. -/
theorem dual_fock (ν : Fin N → ℤ) (u : FockN N) (k : ℤ) (x : FockN N) :
    scaleN N (-(α + 1)⁻¹)
        (mode ((fock (dualParam α) (dualParam_ne hα) (momentum (dualParam α) ν)).YM u) k x) =
      mode ((fock α hα fun a => -(ν a : ℂ)).YM (scaleN N (-(α + 1)⁻¹) u)) k
        (scaleN N (-(α + 1)⁻¹) x) := by
  have h := scaleN_fock hα (dualParam_ne hα) (dualParam_level α hα) (momentum (dualParam α) ν) u k x
  have e : (fun a => (-(α + 1)⁻¹)⁻¹ * momentum (dualParam α) ν a) = fun a => -(ν a : ℂ) := by
    funext a
    rw [momentum, dualParam_add_one, inv_neg, inv_inv, neg_mul, ← mul_assoc, mul_inv_cancel₀ hα,
      one_mul]
  rwa [e] at h

end Second

section SecondModule

variable (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) (ν : Fin (n + 2) → ℤ)

/-- The modes of the states of `W_N` on the Fock module of momentum `−ν` preserve the module of the
second family. -/
theorem mode_mem_dualDegenerate {u : FockN (n + 2)} (hu : u ∈ wSubmodule α hα (n + 2)) (k : ℤ)
    {P : FockN (n + 2)} (hP : P ∈ dualDegenerate α ν) :
    mode ((fock α hα fun a => -(ν a : ℂ)).YM u) k P ∈ dualDegenerate α ν := by
  rw [← map_dual_wSubmodule hα] at hu
  rw [← map_degenerate hα] at hP
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨P', hP', rfl⟩ := hP
  have h := dual_fock hα ν u' k P'
  change mode ((fock α hα fun a => -(ν a : ℂ)).YM (scaleN (n + 2) (-(α + 1)⁻¹) u')) k
    (scaleN (n + 2) (-(α + 1)⁻¹) P') ∈ _
  rw [← h]
  exact (scaleN_mem_dualDegenerate hα ν _).mpr
    (mode_mem_degenerate (dualParam α) (dualParam_ne hα) n ν hu' k hP')

/-- The module of the second family as a submodule of the Fock module of momentum `−ν`. -/
def dualDegenerateSub : Submodule' (wFock α hα n fun a => -(ν a : ℂ)) where
  carrier := dualDegenerate α ν
  act_mem u k _ hx := mode_mem_dualDegenerate α hα n ν (coe_mem_wSubmodule α hα n u) k hx

/-- **The degenerate module `T^∨_ν` of `W_N`**, by free fields. -/
def dualDegenerateModule :
    WeakModule (wAlgebra α hα (n + 2) (by omega)) (dualDegenerate α ν) :=
  (dualDegenerateSub α hα n ν).toWeakModule

theorem dualDegenerateModule_mode
    (u : ModeCommutant.commutant (algebra α hα (n + 2)) {genS α hα (n + 2) 1}) (k : ℤ)
    (x : dualDegenerate α ν) :
    ((mode ((dualDegenerateModule α hα n ν).YM u) k x : dualDegenerate α ν) : FockN (n + 2)) =
      mode ((fock α hα fun a => -(ν a : ℂ)).YM
        ((u : (subalgebra α hα (n + 2)).carrier) : FockN (n + 2))) k x := rfl

/-- The inverse of an isomorphism of vertex algebras is a homomorphism. -/
theorem _root_.VOA.IsVOAHom.of_symm {𝒱 𝒲 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup 𝒲]
    [Module ℂ 𝒲] {V : VertexOperatorAlgebra 𝒱} {W : VertexOperatorAlgebra 𝒲} (e : 𝒱 ≃ₗ[ℂ] 𝒲)
    (h : IsVOAHom V W e.toLinearMap) : IsVOAHom W V e.symm.toLinearMap where
  map_vacuum := e.symm_apply_eq.mpr h.map_vacuum.symm
  map_smul u n v := e.symm_apply_eq.mpr (by
    have h1 := h.map_smul (e.symm u) n (e.symm v)
    refine Eq.trans ?_ h1.symm
    change _ = W.smul (e (e.symm u)) n (e (e.symm v))
    rw [e.apply_symm_apply, e.apply_symm_apply])

/-- The degenerate module of the first family at the dual parameter, as a module of `W_N` through
the duality. -/
def dualPullback : WeakModule (wAlgebra α hα (n + 2) (by omega)) (degenerate (dualParam α) ν) :=
  (degenerateModule (dualParam α) (dualParam_ne hα) n ν).comap
    (IsVOAHom.of_symm (dualEquiv hα n) (dualEquiv_isVOAHom hα))

/-- **The second family is the first family at the dual parameter**, through the duality of
`W_N`. -/
def dualDegenerateEquiv : (dualPullback α hα n ν).Equiv (dualDegenerateModule α hα n ν) where
  toLinearEquiv := (scaleEquiv (n + 2) (dualScale_ne hα)).ofSubmodules _ _ (map_degenerate hα ν)
  map_mode u k x := by
    refine Subtype.ext ?_
    rw [dualDegenerateModule_mode]
    change scaleN (n + 2) (-(α + 1)⁻¹) ((mode ((degenerateModule (dualParam α)
      (dualParam_ne hα) n ν).YM
      ((dualEquiv hα n).symm u)) k x : degenerate (dualParam α) ν) : FockN (n + 2)) = _
    rw [degenerateModule_mode, dual_fock hα]
    congr 3
    rw [← coe_dualEquiv, LinearEquiv.apply_symm_apply]

/-- **The modules of the second family are irreducible** if the module of the first family at the
dual parameter `−α/(α + 1)` is irreducible. -/
theorem dualDegenerateModule_irreducible {ν : Fin (n + 2) → ℤ}
    (h : (degenerateModule (dualParam α) (dualParam_ne hα) n ν).IsIrreducible) :
    (dualDegenerateModule α hα n ν).IsIrreducible :=
  (dualDegenerateEquiv α hα n ν).symm.irreducible (comap_irreducible h
    (IsVOAHom.of_symm (dualEquiv hα n) (dualEquiv_isVOAHom hα)) (dualEquiv hα n).symm.surjective)

end SecondModule

end

end VOA.Miura
