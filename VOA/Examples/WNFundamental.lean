/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnReductionImage
import VOA.Examples.DSSlnWeylReduction
import VOA.Examples.WNTwoLabelIrreducible

/-!
# The fundamental modules of `W_N`, and irreducibility at every irrational level

Let `N = n + 2`, and let the level `κ = α + 1` of the bosons be irrational.

**Theorem** (`Miura.fundamentalBound`).  For the fundamental weight `ω_m`, `1 ≤ m ≤ N − 1`, the
module `T_{0,ω_m}` of the second family is spanned by at most `C(N, m)` vectors modulo the products
`u₍₋ₖ₎b`, `k ≥ 1`, with the states `u` of `W_N` of positive weight.

**Theorem** (`Miura.twoLabelModule_irreducible_of_irrational`).  For all dominant weights `ν`, `μ`
the module `T_{ν,μ}` with two labels, which the vector `1` generates in the Fock module of momentum
`κν − μ`, is irreducible.

The second theorem follows from the first by `Examples.WNTwoLabelIrreducible`.  For the first let
`F` be the irreducible representation of `𝔰𝔩_N` with the highest weight `(0, …, 0, −1, …, −1)`, `m`
entries `−1`.  Its weights are the permutations of the highest weight with multiplicity one, so
`dim F ≤ C(N, m)` (`Miura.card_fundamental`).  The Miura image of the principal reduction of the
Weyl module `V^ℓ(F)`, `ℓ = κ − N`, is a submodule of the Fock module of momentum `−ω_m` that is
spanned by `dim F` vectors modulo the products (`Examples.DSSlnReductionImage`), and by the
selection rule it is `T_{0,ω_m}` (`Miura.eq_fundamental_of_bound`).

## Main declarations

* `Miura.card_fundamental`, `DSSln.weylInduced_even`.
* **`Miura.fundamentalBound`**.
* **`Miura.twoLabelModule_irreducible_of_irrational`**, `Miura.one_mem_of_irrational`,
  `Miura.tInt_mem_twoLabelSub`.
-/

/-! ## §1  The weights of the fundamental representations -/

namespace VOA.Miura

open TypeAWeyl TypeAWeyl.Action AffineGeneral.MatrixCurrent DSSln
open Module (End finrank)

noncomputable section

variable {n : ℕ}

/-- **The dimension of a fundamental representation.**  Let an irreducible representation have the
highest weight `(0, …, 0, −1, …, −1)` with `m` entries `−1`, and let `η_j` be the weights of a basis
of weight vectors. The basis has at most `C(N, m)` vectors: the weights are the permutations of the
highest weight, with multiplicity one. -/
theorem card_fundamental {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    {A : Action (n + 2) F} (hA : A.Irreducible) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n + 1) {v : F}
    (hv : A.IsHighest (dualWeight (fund m)) v) (h0 : v ≠ 0) {J : Type*} [Fintype J]
    {η : J → Fin (n + 2) → ℤ} (hsum : ∀ j, ∑ t, η j t = ∑ t, dualWeight (fund (n := n) m) t)
    (hle : ∀ (a : Fin (n + 2) → ℤ), (∀ i j, i < j → a i ≤ a j) → ∀ j,
      coval a (dualWeight (fund m)) ≤ coval a (η j))
    (hcount : ∀ f : (Fin (n + 2) → ℤ) → ℤ, ∑ j, f (η j) =
      ∑ᶠ w, (finrank ℂ (A.space ⊤ w) : ℤ) * f w) : Fintype.card J ≤ (n + 2).choose m := by
  classical
  have hst : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  -- the multiplicities
  have hmult : ∀ w, ((Finset.univ.filter fun j => η j = w).card : ℤ) = finrank ℂ (A.space ⊤ w) := by
    intro w
    have h1 := hcount fun w' => if w' = w then 1 else 0
    rw [finsum_eq_single _ w fun w' hw' => by rw [ite_eq_right hw', mul_zero], ite_eq_left rfl,
      mul_one] at h1
    rw [← h1, Finset.card_filter]
    push_cast
    rfl
  have hperm : ∀ j (π : Equiv.Perm (Fin (n + 2))), ∃ j', η j' = η j ∘ π := fun j π => by
    have h1 := hmult (η j ∘ π)
    rw [hst.finrank_space_perm, ← hmult] at h1
    have h2 : 0 < (Finset.univ.filter fun i => η i = η j).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have h3 : 0 < (Finset.univ.filter fun i => η i = η j ∘ π).card := by
      have h4 : (Finset.univ.filter fun i => η i = η j ∘ π).card =
        (Finset.univ.filter fun i => η i = η j).card := by exact_mod_cast h1
      omega
    obtain ⟨j', hj'⟩ := Finset.card_pos.mp h3
    exact ⟨j', (Finset.mem_filter.mp hj').2⟩
  -- the entries
  have hlow : ∀ j t, -1 ≤ η j t := by
    intro j t
    obtain ⟨j', hj'⟩ := hperm j (Equiv.swap t (Fin.last (n + 1)))
    have h1 := hle (fun i => if i = Fin.last (n + 1) then 1 else 0) (fun i i' hi => by
      have h2 : i ≠ Fin.last (n + 1) := (hi.trans_le (Fin.le_last i')).ne
      rw [ite_eq_right h2]
      split_ifs <;> norm_num) j'
    simp only [coval, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hj',
      Function.comp_apply, Equiv.swap_apply_right] at h1
    rw [dualWeight_apply, Fin.rev_last, fund, ite_eq_left (show (0 : Fin (n + 2)).val < m from hm1)]
      at h1
    exact h1
  have hupp : ∀ j t, η j t ≤ 0 := by
    intro j t
    obtain ⟨j', hj'⟩ := hperm j (Equiv.swap t 0)
    have h1 := hle (fun i => if i = 0 then -1 else 0) (fun i i' hi => by
      have h2 : i' ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hi).ne'
      rw [ite_eq_right h2]
      split_ifs <;> norm_num) j'
    simp only [coval, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hj', Function.comp_apply, Equiv.swap_apply_right] at h1
    rw [dualWeight_apply, Fin.rev_zero, fund, ite_eq_right (by simpa using hm)] at h1
    omega
  -- the sets of the entries `−1`
  let T : J → Finset (Fin (n + 2)) := fun j => Finset.univ.filter fun t => η j t = -1
  have hT : ∀ j t, η j t = -ind (T j) t := fun j t => by
    have h1 := hlow j t
    have h2 := hupp j t
    by_cases h3 : η j t = -1
    · have h4 : t ∈ T j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      rw [ind, ite_eq_left h4, h3]
    · have h4 : t ∉ T j := fun h => h3 (Finset.mem_filter.mp h).2
      rw [ind, ite_eq_right h4]
      omega
  have hsumf : ∑ t, dualWeight (fund (n := n) m) t = -m := by
    have h1 : ∑ t, dualWeight (fund (n := n) m) t = -∑ t, fund (n := n) m t := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
    rw [h1, sum_fund m (by omega)]
  have hTc : ∀ j, (T j).card = m := fun j => by
    have h1 := (hsum j).trans hsumf
    simp only [hT j, Finset.sum_neg_distrib, sum_ind] at h1
    omega
  -- the multiplicity one
  have hone : finrank ℂ (A.space ⊤ (dualWeight (fund m))) ≤ 1 := by
    have h1 : A.space ⊤ (dualWeight (fund m)) ≤ Submodule.span ℂ {v} := fun x hx => by
      by_cases hx0 : x = 0
      · rw [hx0]
        exact Submodule.zero_mem _
      · rcases hA.weight_cone hv h0 hx hx0 with ⟨-, c, rfl⟩ | h
        · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
        · exact absurd h (lt_irrefl _)
    exact (Submodule.finrank_mono h1).trans (finrank_span_singleton h0).le
  have hinj : Function.Injective η := fun j j' h => by
    obtain ⟨π, hπ⟩ := exists_perm (n := n) (by omega : m ≤ n + 2) (hTc j)
    have h1 : dualWeight (fund m) = η j ∘ (Fin.revPerm.trans π) := funext fun t => by
      rw [Function.comp_apply, Equiv.trans_apply, hT j, dualWeight_apply]
      exact congrArg Neg.neg (hπ _).symm
    have h2 := hmult (η j)
    rw [← hst.finrank_space_perm (η j) (Fin.revPerm.trans π), ← h1] at h2
    have h3 : (Finset.univ.filter fun i => η i = η j).card ≤ 1 := by
      have h4 : (Finset.univ.filter fun i => η i = η j).card =
        finrank ℂ (A.space ⊤ (dualWeight (fund m))) := by exact_mod_cast h2
      omega
    exact Finset.card_le_one.mp h3 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) j'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
  have hTinj : Function.Injective T := fun j j' h => hinj (funext fun t => by rw [hT j, hT j', h])
  calc Fintype.card J = (Finset.univ : Finset J).card := Finset.card_univ.symm
    _ ≤ (Finset.powersetCard m (Finset.univ : Finset (Fin (n + 2)))).card :=
      Finset.card_le_card_of_injOn T (fun j _ => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hTc j⟩) hTinj.injOn
    _ = (n + 2).choose m := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end

end VOA.Miura

/-! ## §2  The bottom of the complex of a Weyl module -/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN MvPolynomial Miura WeakModule TypeAWeyl TypeAWeyl.Action
open scoped TensorProduct
open Module (End finrank)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-- **The bottom vectors of the complex of a Weyl module are even.** -/
theorem weylInduced_even (n : ℕ) (ℓ : ℂ) (hℓ : ℓ + (slD n).h ≠ 0) {F : Type*} [AddCommGroup F]
    [Module ℂ F] [FiniteDimensional ℂ F] {σ : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ End ℂ F} {z : ℂ}
    (hz : ∀ e, repCasimir (slD n) σ e = z • e) (φ : F) : (weylInduced n ℓ hℓ hz).bot φ ∈
      (TensorVA.tensorSVA (weylGraded (slD n) hℓ hz).extension.toSuper (ghM n).W
        (DSMor.parityCompatible_toSuper _) (ghM n).compatible
          (weyl_gradingHyp n ℓ hℓ hz)).parity 0 :=
  rTensor_mem_tenParity _ _ _ (fun _ _ => map_mem_parity_toSuper _ _ _ _ _) 0
    (TensorVA.tensorSVA _ _ _ _ (ds_gradingHyp n ℓ hℓ)).vacuum_parity

end

end VOA.DSSln

/-! ## §3  The bound -/

namespace VOA.Miura

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent
open DSSln HeisenbergN WeakModule TypeAWeyl TypeAWeyl.Action
open Module (End finrank)

noncomputable section

variable {n : ℕ} {α : ℂ} {hα : α + 1 ≠ 0}

/-- **The fundamental modules of the second family satisfy the bound** at every irrational level:
the module `T_{0,ω_m}` is spanned by at most `C(N, m)` vectors modulo the products `u₍₋ₖ₎b` with
states `u` of `W_N` of positive weight. -/
theorem fundamentalBound (hκ : ∀ x : ℚ, α + 1 ≠ x) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n + 1) :
    FundamentalBound α hα n m := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ℂ, α = ℓ + ((n + 2 : ℕ) : ℂ) - 1 :=
    ⟨α + 1 - ((n + 2 : ℕ) : ℂ), by ring⟩
  have hℓ : ℓ + (slD n).h ≠ 0 := by
    rw [slD_h]
    intro h
    refine hα ?_
    push_cast
    linear_combination h
  have hdom : ∀ r s : Fin (n + 2), r < s → dualWeight (fund m) s ≤ dualWeight (fund m) r :=
    fun r s hrs => by
      rw [dualWeight_apply, dualWeight_apply, neg_le_neg_iff]
      exact le_of_step (fund_dominant m) (Fin.rev_le_rev.mpr hrs.le)
  obtain ⟨F, _, _, ρ, φ, _, hE, hφ⟩ := exists_irreducible_rep hdom
  obtain ⟨J, _, b, δ, η, j₀, H, HB, hj₀, hη, hsum, hle, hcount, -⟩ :=
    exists_weylWeights n ℓ hℓ (exists_repCasimir ρ hE).choose_spec hE hφ
  have hF := dsData_free n ℓ hℓ
  have hS := dsData_stress n ℓ hℓ
  have hε : (fun j => flowGap (fun _ : Fin (n + 2) => 0) (dualWeight (fund m)) (η j)) j₀ = 0 := by
    change flowGap _ (dualWeight (fund m)) (η j₀) = 0
    rw [hη, flowGap, sub_self, Int.toNat_zero]
  have hσ : ∀ r s : Fin (n + 2), s.val = r.val + 1 → (((0 : ℕ) : ℤ)) =
      (0 : Fin (n + 2) → ℤ) (Fin.rev s) - (0 : Fin (n + 2) → ℤ) (Fin.rev r) := fun r s _ => by simp
  have hp : ∀ t : Fin (n + 2), ∑ a, theta t a * (twoLabelMomentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) 0
      (fund m) a - momentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) 0 a) =
        (dualWeight (fund m) t : ℂ) - mean (dualWeight (fund m)) := fun t => by
    rw [← sum_theta_dualWeight n (dualWeight (fund m)) t, dualWeight_dualWeight]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [twoLabelMomentum]
    ring
  obtain ⟨v, hC⟩ := H.exists_c1Span (HB fun _ => 0) hε hF hS
    (weylInduced_even n ℓ hℓ (exists_repCasimir ρ hE).choose_spec)
      (Data.liNilpotent_rev hS hF 0) hσ hα
      hp
  have hcard : Nat.card J ≤ (n + 2).choose m := by
    rw [Nat.card_eq_fintype_card]
    exact card_fundamental (irreducible_shift hE (mean (dualWeight (fund m)))) hm1 hm hφ.isHighest
      hφ.ne_zero hsum hle hcount
  have h1 := eq_fundamental_of_bound hκ (by omega)
    (H.imageSub_le_iSup hF (Data.liNilpotent_rev hS hF 0) hσ hα hp (HB fun _ => 0) hε hS)
    (H.one_mem_imageSub hF (Data.liNilpotent_rev hS hF 0) hσ hα hp)
    (fun y hy l => H.imageSub_centred hF (Data.liNilpotent_rev hS hF 0) hσ hα hp hy l) hC hcard
  have key : ∀ (R : Submodule' (wFock (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα n
      (twoLabelMomentum (ℓ + ((n + 2 : ℕ) : ℂ) - 1) 0 (fund m)))) (g : ℤ → Submodule ℂ R.carrier)
        (v : J → R.carrier), R.toWeakModule.C1Span Set.univ g v →
          R = twoLabelSub (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα n 0 (fund m) →
            FundamentalBound (ℓ + ((n + 2 : ℕ) : ℂ) - 1) hα n m := by
    rintro _ g v hC rfl
    exact ⟨J, inferInstance, g, v, hC, hcard⟩
  exact key _ _ v hC h1

section Irreducible

variable (hκ : ∀ x : ℚ, α + 1 ≠ x) {ν μ : Fin (n + 2) → ℤ}
  (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
  (hμ : ∀ a b : Fin (n + 2), b.val = a.val + 1 → μ b ≤ μ a)

include hκ hν hμ

/-- **The modules of `W_N` with two labels are irreducible at every irrational level**: the module
`T_{ν,μ}` for dominant weights `ν`, `μ`. -/
theorem twoLabelModule_irreducible_of_irrational : (twoLabelModule α hα n ν μ).IsIrreducible :=
  twoLabelModule_irreducible hκ hν (fun _ h1 h2 => fundamentalBound hκ h1 h2) hμ

/-- **Every nonzero submodule contains the vector** `1`: in the polynomials without the sum of the
bosons, in the Fock module of momentum `κν − μ` for dominant weights `ν`, `μ` at an irrational
level. -/
theorem one_mem_of_irrational (P : Submodule' (wFock α hα n (twoLabelMomentum α ν μ)))
    (hP : ∀ y ∈ P.carrier, ∀ l, sumDerivN (n + 2) l y = 0) (hne : P.carrier ≠ ⊥) :
    (1 : FockN (n + 2)) ∈ P.carrier :=
  one_mem_of_ne_bot hκ hν (fun _ h1 h2 => fundamentalBound hκ h1 h2) hμ P hP hne

/-- **The products of the fundamental modules with the modules with two labels**, at an irrational
level. -/
theorem tInt_mem_twoLabelSub {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n + 1) {b x : FockN (n + 2)}
    (hb : b ∈ (twoLabelSub α hα n 0 (fund m)).carrier)
    (hx : x ∈ (twoLabelSub α hα n ν μ).carrier) (k : ℤ) :
    (tInt α hα n ν μ (fund m)).act b k x ∈ (twoLabelSub α hα n ν (μ + fund m)).carrier := by
  obtain ⟨J, _, g, v, hC, hcard⟩ := fundamentalBound (hα := hα) hκ hm1 hm
  exact tInt_mem_of_bound hκ hν hμ (by omega) (twoLabelSub_le_iSup (hα := hα) 0 (fund m))
    (one_mem_twoLabelSub α hα n 0 (fund m)) (fun y hy l =>
      twoLabel_centred 0 (fund m) hy l) hC hcard
    hb hx k

end Irreducible

end

end VOA.Miura
