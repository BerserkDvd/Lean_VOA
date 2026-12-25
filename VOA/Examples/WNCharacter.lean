/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LevelOneHighest
import VOA.Examples.SpectralFlowSln
import VOA.Examples.WNLevelOne
import VOA.Representation.MatrixCharacter

/-!
# The characters of the degenerate modules of `W_N`

Let `N = n + 2`, let `μ` be a dominant weight, `μ_i ≥ μ_{i+1}`, and `ν = −μ ∘ rev`.  At the
parameter `α = 0` the degenerate module `T_ν` of `Examples.WNDegenerate` has the graded dimensions

  `∑_d dim (T_ν)_d q^d = ∑_σ sgn(σ) q^{∑_i (i − μ_i)(i − σ(i))} / ∏_{j ≥ 1} (1 − q^j)^{N−1}`

(`finrank_degenerate_zero`).  With the character formula of `Representation.MatrixCharacter` this is
the product of the character `∏_{s=2}^N ∏_{j ≥ s} (1 − q^j)⁻¹` of `W_N` and of the character of the
irreducible representation `F` of `𝔤𝔩_N` of highest weight `μ`, graded by the height of the weights
above `μ` (`finrank_degenerate_eq_character`):

  `ch T_ν = ch W_N · ∑_η dim F[η] q^{ht(η) − ht(μ)}`.

## The proof

At `α = 0` the module is the space of the highest weight vectors of weight `μ` in a module of level
one of the affine Lie algebra of `𝔰𝔩_N` (`Examples.LevelOneHighest`), whose weight spaces are Fock
spaces of `N − 1` bosons.  Weyl's formula for the multiplicities gives the alternating sum.

## Main declarations

* `oscCount` — the number of the monomials in the creation modes of bosons.
* `finrank_lowest_flow`, `finrank_highest_flow` — highest weight vectors in the modules of level
  one.
* **`finrank_degenerate_zero`**.
* `genCount`, `genCount_eq` — the character of `W_N`, as an alternating sum.
* **`finrank_degenerate_eq_character`**.
-/

namespace VOA.Miura

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent DSSln
open LieAlgebra.SpecialLinear TypeAWeyl HeisenbergN MvPolynomial WeakModule
open Module (End finrank)
open PowerSeries (coeff)
open QSeries QSeries.JTP

noncomputable section

/-- The number of the monomials of degree `k` in the creation modes of `r` bosons; zero for negative
`k`. -/
def oscCount (r : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then coeff k.toNat (reciprocalEuler ^ r : PowerSeries ℤ) else 0

theorem oscCount_of_neg {r : ℕ} {k : ℤ} (hk : k < 0) : oscCount r k = 0 :=
  ite_eq_right (not_le.mpr hk)

theorem groundEnergy_weight {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    groundEnergy (weight σ) = Action.height (weight σ) := by
  rw [groundEnergy, Action.normSq_weight]
  omega

theorem groundEnergy_neg {N : ℕ} (u : Fin N → ℤ) : groundEnergy (-u) = groundEnergy u := by
  rw [groundEnergy, groundEnergy, normSq, normSq]
  simp only [Pi.neg_apply, neg_sq]

/-! ## §1  The lowest and the highest weight vectors at level one -/

section Model

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}
  {B : VacuumCurrents (form (Fin (n + 2))) 1 W.vacuum} (C : CartanModel W B)

include C

theorem finrank_sector {u : Fin (n + 2) → ℤ} (hu : ∑ i, u i = 0) (d : ℤ) :
    (finrank ℂ (sector W B u d) : ℤ) = oscCount (n + 1) (d - groundEnergy u) := by
  by_cases hd : 0 ≤ d - groundEnergy u
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hd
    have h := C.sector_dimension u hu k
    rw [oscCount, ite_eq_left hd, hk, show d = groundEnergy u + (k : ℤ) by omega]
    exact h
  · have h : sector W B u d = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => C.below hx (by omega)
    rw [h, finrank_bot, oscCount, ite_eq_right hd, Nat.cast_zero]

variable (hi : (matrixAction B).Integral)

include hi in
/-- The weight spaces of the spectral flow. -/
theorem flow_space (w u : Fin (n + 2) → ℤ) (d : ℤ) :
    (flowAction B w).space (flowGrade W B w d) u =
      sector W B (u - w) (d - ∑ i, w i * (u - w) i) := by
  have hE : ∀ (i : Fin (n + 2)) (x : V), (flowAction B w).E i i x =
      B.op 0 (axis i) x + (w i : ℂ) • x := fun i x => by
    rw [flowAction_E, ite_eq_left rfl, sub_self]
    rfl
  refine le_antisymm (fun x hx => ?_) fun x hx => ⟨Submodule.mem_iSup_of_mem _ hx, fun i => ?_⟩
  · have h1 : ∀ t, B.op 0 (axis t) x = (((u - w) t : ℤ) : ℂ) • x := fun t => by
      have h2 := hx.2 t
      rw [hE] at h2
      rw [eq_sub_of_add_eq h2, ← sub_smul, Pi.sub_apply, Int.cast_sub]
    have h2 : x ∈ (flowGraded C hi w).piece (d + ∑ i, w i * w i) := by
      rw [flowGraded_piece, add_sub_cancel_right]
      exact hx.1
    have h3 := mem_sector_of_flow C hi h1 h2
    rwa [show d + ∑ i, w i * w i - ∑ i, w i * (u - w) i - ∑ i, w i * w i =
      d - ∑ i, w i * (u - w) i by ring] at h3
  · rw [hE, ((sector_mem W B).mp hx).2, ← add_smul, Pi.sub_apply]
    push_cast
    rw [sub_add_cancel]

include hi in
/-- **The number of the lowest weight vectors** of weight `w` in the spectral flow `M_w`. -/
theorem finrank_lowest_flow {w : Fin (n + 2) → ℤ} (hw : ∀ i j : Fin (n + 2), i < j → w i ≤ w j)
    (d : ℤ) :
    (finrank ℂ ((flowAction B w).lowest (flowGrade W B w d) w) : ℤ) =
      ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
        oscCount (n + 1) (d - ∑ i, ((i.val : ℤ) + w i) * weight σ i) := by
  have := flowGrade_finite C w d
  rw [(flowGrade_stable C w d).finrank_lowest hw]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [flow_space C hi, add_sub_cancel_right, finrank_sector C (weight_sum σ), groundEnergy_weight]
  congr 2
  rw [Action.height, sub_sub, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

include hi in
/-- **The number of the highest weight vectors** of weight `μ` in the spectral flow `M_μ`. -/
theorem finrank_highest_flow {μ : Fin (n + 2) → ℤ} (hμ : ∀ i j : Fin (n + 2), i < j → μ j ≤ μ i)
    (d : ℤ) :
    (finrank ℂ ((flowAction B μ).highest (flowGrade W B μ d) μ) : ℤ) =
      ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
        oscCount (n + 1) (d - ∑ i, ((i.val : ℤ) - μ i) * weight σ i) := by
  have := flowGrade_finite C μ d
  rw [(flowGrade_stable C μ d).finrank_highest hμ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h0 : ∑ i, (-weight σ) i = 0 := by
    rw [Finset.sum_congr rfl fun i _ => Pi.neg_apply (weight σ) i, Finset.sum_neg_distrib,
      weight_sum, neg_zero]
  rw [flow_space C hi, show μ - weight σ - μ = -weight σ by abel, finrank_sector C h0,
    groundEnergy_neg, groundEnergy_weight]
  congr 2
  rw [Action.height, sub_sub, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply]; ring)

/-- The number of the singlets of `W` in a degree, as an alternating sum. -/
theorem card_traceParts (d : ℕ) :
    (Nat.card (TraceParts n d) : ℤ) =
      ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
        oscCount (n + 1) (d - Action.height (weight σ)) := by
  rw [← C.singlet_count d, singlet_weyl W B C.real C.one]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [finrank_sector C (weight_sum σ), groundEnergy_weight]

/-- The highest weight vectors of the spectral flow for the matrix units. -/
theorem highest_le_flowHighest (μ : Fin (n + 2) → ℤ) (d : ℕ) :
    (flowAction B μ).highest (flowGrade W B μ d) μ ≤
      flowHighest C hi μ μ ⊓ (flowGraded C hi μ).piece (extremalDegree μ μ + d) := fun x hx => by
  refine ⟨(mem_flowHighest C hi μ μ).mpr ⟨fun r s hrs => ?_, fun t => ?_⟩, ?_⟩
  · have h1 := hx.2.upper r s hrs
    rw [flowAction_E, ite_eq_right hrs.ne, zero_smul, add_zero] at h1
    rw [flowCur_root C hi μ hrs.ne, zero_add]
    exact h1
  · have h1 := hx.2.diag t
    rw [flowAction_E, ite_eq_left rfl, sub_self] at h1
    have h2 : B.op 0 (axis t) x = 0 := add_eq_right.mp h1
    rw [flowCur_axis, ite_eq_left rfl, h2, zero_add]
    rfl
  · have h1 : extremalDegree μ μ + d - ∑ i, μ i * μ i = d := by
      rw [extremalDegree, sub_self, show groundEnergy (0 : Fin (n + 2) → ℤ) = 0 by
        simp [groundEnergy, normSq]]
      simp
    rw [flowGraded_piece, h1]
    exact hx.1

include hi in
/-- **The graded dimensions of the degenerate modules at `α = 0`.** -/
theorem finrank_degenerate_of_model {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ i j : Fin (n + 2), i < j → μ j ≤ μ i) (d : ℕ) :
    (finrank ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) :
      ℤ) = ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
        oscCount (n + 1) (d - ∑ i, ((i.val : ℤ) - μ i) * weight σ i) := by
  have := gradingWN_finiteDimensional (n + 2) d
  have hfin : FiniteDimensional ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d :
      Submodule ℂ (FockN (n + 2))) := Submodule.finiteDimensional_of_le inf_le_right
  refine le_antisymm ?_ ?_
  · -- the lowest weight vectors of the spectral flow by `-μ`
    have h1 := finrank_lowest_flow C hi (w := -μ) (fun i j hij => neg_le_neg (hμ i j hij)) d
    simp only [Pi.neg_apply, ← sub_eq_add_neg] at h1
    rw [← h1]
    have := flowGrade_finite C (-μ) d
    have hf2 : FiniteDimensional ℂ ((flowAction B (-μ)).lowest (flowGrade W B (-μ) d) (-μ)) :=
      Submodule.finiteDimensional_of_le fun x hx => hx.1
    have hmem : ∀ P ∈ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d :
        Submodule ℂ (FockN (n + 2))), ((creOp B).toLinearMap.flip W.vacuum) P ∈
          (flowAction B (-μ)).lowest (flowGrade W B (-μ) d) (-μ) := fun P hP => by
      have hc : P ∈ centredGrading (n + 2) d :=
        mem_centredGrading.mpr ⟨hP.2, ((mem_degenerate 0).mp hP.1).1⟩
      refine ⟨Submodule.mem_iSup_of_mem 0 ?_, isLowest_of_degenerate C (-μ) hP.1⟩
      have h2 := creOp_vac_mem_sector C hc
      simpa using h2
    let f := (((creOp B).toLinearMap.flip W.vacuum).restrict hmem)
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro P hP
      exact Subtype.ext (eq_zero_of_creOp_vac B C.nonzero _ P.1 rfl
        ((mem_degenerate 0).mp P.2.1).1 (congrArg Subtype.val (LinearMap.mem_ker.mp hP)))
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hinj
  · rw [← finrank_highest_flow C hi hμ d]
    obtain ⟨v, hv⟩ := exists_extremal C (μ - μ) (by simp)
    have := (flowGraded C hi μ).finite (extremalDegree μ μ + d)
    have h1 := finrank_flowHighest_le C hi (w := μ) (μ := μ) rfl hv d
    have h2 : FiniteDimensional ℂ (flowHighest C hi μ μ ⊓
        (flowGraded C hi μ).piece (extremalDegree μ μ + d) : Submodule ℂ V) :=
      Submodule.finiteDimensional_of_le inf_le_right
    exact_mod_cast (Submodule.finrank_mono (highest_le_flowHighest C hi μ d)).trans h1

end Model

/-! ## §2  The characters -/

variable {n : ℕ}

/-- **The graded dimensions of the degenerate modules at `α = 0`**: for a dominant weight `μ` and
`ν = −μ ∘ rev`,

  `∑_d dim (T_ν)_d q^d = ∑_σ sgn(σ) q^{∑_i (i − μ_i)(i − σ(i))} / ∏_{j ≥ 1} (1 − q^j)^{N−1}`. -/
theorem finrank_degenerate_zero {μ : Fin (n + 2) → ℤ}
    (hμ : ∀ i j : Fin (n + 2), i < j → μ j ≤ μ i) (d : ℕ) :
    (finrank ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) :
      ℤ) = ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
        oscCount (n + 1) (d - ∑ i, ((i.val : ℤ) - μ i) * weight σ i) :=
  finrank_degenerate_of_model (l1_cartanModel n) (l1_integral n) hμ d

/-- The number of the monomials of degree `k` in the creation modes of the generators of `W_N`; zero
for negative `k`. -/
def genCount (n : ℕ) (k : ℤ) : ℤ := if 0 ≤ k then (Nat.card (TraceParts n k.toNat) : ℤ) else 0

/-- **The character of `W_N`**, as an alternating sum. -/
theorem genCount_eq (k : ℤ) : genCount n k =
    ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
      oscCount (n + 1) (k - Action.height (weight σ)) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [genCount, ite_eq_left hk, Int.toNat_natCast]
    exact card_traceParts (l1_cartanModel n) d
  · rw [genCount, ite_eq_right hk]
    refine (Finset.sum_eq_zero fun σ _ => ?_).symm
    have h1 : 0 ≤ Action.height (weight σ) := by
      by_cases hσ : σ = 1
      · rw [hσ, Action.weight_one]
        simp [Action.height]
      · exact (Action.height_weight_pos hσ).le
    rw [oscCount_of_neg (by omega), mul_zero]

theorem height_orbit (μ : Fin (n + 2) → ℤ) (τ : Equiv.Perm (Fin (n + 2))) :
    Action.height ((μ - stair (n + 2)) ∘ (τ⁻¹ : Equiv.Perm (Fin (n + 2))) + stair (n + 2)) =
      Action.height μ + ∑ i, ((i.val : ℤ) - μ i) * weight τ i := by
  have h1 : Action.height
      ((μ - stair (n + 2)) ∘ (τ⁻¹ : Equiv.Perm (Fin (n + 2))) + stair (n + 2)) =
      ∑ i, (((τ i).val : ℤ) * (μ i - i.val) + (i.val : ℤ) * i.val) := by
    rw [Finset.sum_add_distrib, Action.height_add]
    congr 1
    rw [Action.height, ← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, show (τ⁻¹ : Equiv.Perm (Fin (n + 2))) (τ i) = i from
      τ.symm_apply_apply i]
    rfl
  rw [h1, Action.height, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight]
  ring

/-- **The character of a degenerate module and that of a representation.**  Let `F` be an
irreducible finite-dimensional representation of the matrix units with highest weight `μ`, graded by
the height of the weights above `μ`.  Then at `α = 0`

  `ch T_ν = ch W_N · ch F`,  `ν = −μ ∘ rev`. -/
theorem finrank_degenerate_eq_character {F : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] {A : Action (n + 2) F} (hA : A.Irreducible) {μ : Fin (n + 2) → ℤ}
    {v : F} (hv : A.IsHighest μ v) (h0 : v ≠ 0) (d : ℕ) :
    (finrank ℂ (degenerate 0 (dualWeight μ) ⊓ gradingWN (n + 2) d : Submodule ℂ (FockN (n + 2))) :
      ℤ) = ∑ᶠ η, (finrank ℂ (A.space ⊤ η) : ℤ) *
        genCount n (d - (Action.height η - Action.height μ)) := by
  have htop : A.Stable ⊤ := fun _ _ _ _ => Submodule.mem_top
  have hμ : ∀ i j : Fin (n + 2), i < j → μ j ≤ μ i := fun i j hij =>
    hv.dominant htop Submodule.mem_top h0 hij
  have h1 := hA.sum_character hv h0 (stair (n + 2)) fun x =>
    oscCount (n + 1) (d + Action.height μ - x)
  simp only [← Action.height_eq_coval] at h1
  rw [finrank_degenerate_zero hμ d]
  have h2 : ∑ τ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign τ : ℤ) * oscCount (n + 1)
      (d + Action.height μ - Action.height ((μ - stair (n + 2)) ∘ τ + stair (n + 2))) =
        ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℤ) *
          oscCount (n + 1) (d - ∑ i, ((i.val : ℤ) - μ i) * weight σ i) := by
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (n + 2))))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Equiv.inv_apply, Equiv.Perm.sign_inv, height_orbit]
    congr 2
    ring
  rw [← h2, ← h1]
  have hfin : (Function.support fun η => (finrank ℂ (A.space ⊤ η) : ℤ)).Finite := by
    refine htop.finite_weights.subset fun η hη => ?_
    by_contra h3
    refine hη ?_
    have h4 : A.space ⊤ η = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => by
      by_contra hx0
      exact h3 ⟨x, hx, hx0⟩
    change ((finrank ℂ (A.space ⊤ η) : ℕ) : ℤ) = 0
    rw [h4, finrank_bot, Nat.cast_zero]
  simp only [mul_finsum]
  rw [← finsum_sum_comm]
  · refine finsum_congr fun η => ?_
    rw [genCount_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show (d : ℤ) + Action.height μ - (Action.height η + Action.height (weight σ)) =
      d - (Action.height η - Action.height μ) - Action.height (weight σ) by ring]
    ring
  · refine fun σ _ => hfin.subset fun η hη h3 => hη ?_
    change _ * (_ * _) = (0 : ℤ)
    rw [show (finrank ℂ (A.space ⊤ η) : ℤ) = 0 from h3, zero_mul, mul_zero]

end

end VOA.Miura
