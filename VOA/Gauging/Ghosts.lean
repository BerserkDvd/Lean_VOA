/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.GaugeTensor
import VOA.Examples.GhostPowerEnergy
import VOA.Gauging.StressTensor

/-!
# The ghosts of a gauged system

One pair of ghosts of weights one and zero for each vector of a basis of the gauge algebra.
`GhostPower.power` constructs them in positive rank. Rank zero is the vertex algebra `ℂ`, so
`ghostPower n` exists for every `n` and the zero Lie algebra needs no separate treatment.

## Main definitions and results

* `ghostPower`: the ghosts of any rank, and `ghostSpace`, the same as a `Space`.
* `GhostPower.stressTensor`: their stress tensor, of central charge `-2 n`.
* `weight_zero_clean`: if weight zero in the matter algebra consists of multiples of a nonzero
  vacuum, so does the part of weight zero in the total algebra killed by the zero modes of the
  antighosts, the ghost fields of weight one.
* `ComplexFermion.Family.weight_zero_of_mem_grading`: then the same holds for the states of weight
  zero and ghost number at most zero.
-/

namespace VOA.AffineGeneral.Gauging

open Sl2SemiInfinite
open scoped TensorProduct
open RelativeEnergy (GhostPower)

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {U : Space M}

/-- No ghosts. -/
def _root_.VOA.RelativeEnergy.GhostPower.zero : GhostPower 0 where
  space := ℂ
  sva := unitSpace.va
  par := unitSpace.par
  nat := unitSpace_natSupported
  nz := by
    rw [unitSpace_vacuum]
    exact one_ne_zero
  gen a := a.elim0
  odd a := a.elim0
  weight a := a.elim0
  cov := unitSpace.cov
  product a := a.elim0
  generated S hv _ x := by
    have := S.smul_mem x hv
    rwa [unitSpace_vacuum, smul_eq_mul, mul_one] at this
  clean x _ _ := Submodule.mem_span_singleton.mpr ⟨x, by
    rw [unitSpace_vacuum, smul_eq_mul, mul_one]⟩

/-- The ghost algebra of rank `n`. -/
def ghostPower : (n : ℕ) → GhostPower n
  | 0 => .zero
  | n + 1 => .power n

/-- The ghosts used for gauging, as a `Space`. -/
abbrev ghostSpace {n : ℕ} (P : GhostPower n) : Space P.space :=
  ⟨P.sva, P.cov, P.par, .of_natSupported P.nat⟩

/-! ### The stress tensor -/

section Stress

variable {n : ℕ} (P : GhostPower n)

/-- The antighosts are primary of weight one. -/
theorem _root_.VOA.RelativeEnergy.GhostPower.primary_ψ (a : Fin n) :
    Primary (ghostSpace P) (Gauge.stress P.fields) 1 (P.fields.ψ a) :=
  .of_reverse P.stress_even (P.fields.odd a 0)
    (by rw [P.b_stress a 0 le_rfl, ite_eq_right zero_ne_one, sub_self, zero_smul])
    (by rw [P.b_stress a 1 zero_le_one, ite_eq_left rfl, one_smul])
    fun m hm => by rw [P.b_stress a m (by omega), ite_eq_right (by omega)]

/-- The ghosts are primary of weight zero. -/
theorem _root_.VOA.RelativeEnergy.GhostPower.primary_χ (a : Fin n) :
    Primary (ghostSpace P) (Gauge.stress P.fields) 0 (P.fields.χ a) :=
  .of_reverse P.stress_even (P.fields.odd a 1)
    (by rw [P.c_stress a 0 le_rfl, ite_eq_left rfl, zero_sub, neg_one_smul])
    (by rw [P.c_stress a 1 zero_le_one, ite_eq_right one_ne_zero, zero_smul])
    fun m hm => by rw [P.c_stress a m (by omega), ite_eq_right (by omega)]

/-- The stress tensor of `n` ghost pairs of weights one and zero has central charge `-2 n`. -/
def _root_.VOA.RelativeEnergy.GhostPower.stressTensor : StressTensor (ghostSpace P) (-2 * n) :=
  .ofPrimary (J := Fin n × Fin 2) (fun j => P.fields.gen j.1 j.2)
    (fun j => if j.2 = 0 then 1 else 0) (fun _ => 1) (fun j => P.fields.odd j.1 j.2)
    (fun j => P.fields.weight j.1 j.2)
    (fun S hv hs => Submodule.eq_top_iff'.mpr (P.generated S hv fun i a k x hx => by
      have := hs (i, a) (-k - 1) x hx
      rwa [mode_apply, show -(-k - 1) - 1 = k by ring] at this))
    (Gauge.stress P.fields) P.stress_even
    (Submodule.sum_mem _ fun a _ => by
      have := P.sva.grading_mode _ (P.fields.weight a 1) _ (P.fields.weight a 0) (-2)
      norm_num at this
      exact this)
    (fun ⟨a, i⟩ => by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact P.primary_ψ a
      · exact P.primary_χ a)
    (by
      rw [Gauge.stress, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      refine ((P.primary_χ a).two_bilinear (P.primary_ψ a) P.stress_even
        (P.fields.odd a 1)).trans ?_
      rw [mul_zero, zero_smul])
    (by
      have h (a : Fin n) : mode ((ghostSpace P).va.Y (Gauge.stress P.fields)) 3
          (mode (P.sva.Y (P.fields.χ a)) (-2) (P.fields.ψ a)) = -P.sva.vacuum := by
        refine ((P.primary_χ a).three_bilinear (P.primary_ψ a) P.stress_even
          (P.fields.odd a 1)).trans ?_
        change (3 * 0 - 1 : ℂ) • mode (P.sva.Y (P.fields.χ a)) 0 (P.fields.ψ a) = _
        rw [P.fields.product a a 1 0 0 le_rfl, ite_eq_left ⟨rfl, by decide, rfl⟩]
        module
      conv_lhs => rw [Gauge.stress, map_sum]
      refine (Finset.sum_congr rfl fun a _ => h a).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      change _ = _ • P.sva.vacuum
      module)

@[simp] theorem _root_.VOA.RelativeEnergy.GhostPower.stressTensor_vector :
    P.stressTensor.vector = Gauge.stress P.fields := rfl

end Stress

/-! ### Weight zero -/

/-- If weight zero in the matter algebra consists of multiples of a nonzero vacuum, a vector of
weight zero killed by all `b_a(0)` is a multiple of the vacuum of the total algebra. -/
theorem weight_zero_clean {n : ℕ} (P : GhostPower n)
    (h0 : U.va.grading 0 ≤ Submodule.span ℂ {U.va.vacuum}) (hne : U.va.vacuum ≠ 0)
    {x : M ⊗[ℂ] P.space} (hx : x ∈ (U.tensor (ghostSpace P)).va.grading 0)
    (hb : ∀ a, mode ((U.tensor (ghostSpace P)).va.Y
      ((ghosts U (ghostSpace P) P.fields).ψ a)) 0 x = 0) :
    x ∈ Submodule.span ℂ {(U.tensor (ghostSpace P)).va.vacuum} := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ P.sva.grading 0, U.va.vacuum ⊗ₜ[ℂ] y = x := by
    refine TensorVA.tenSub_induction (motive := fun x => ∃ y ∈ P.sva.grading 0,
      U.va.vacuum ⊗ₜ[ℂ] y = x) ⟨0, Submodule.zero_mem _, TensorProduct.tmul_zero _ _⟩ ?_ ?_ ?_
      (weight_zero_le (W := ghostSpace P) (.inr (im_eq_zero_of_natSupported P.nat)) hx)
    · rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      exact ⟨y + z, Submodule.add_mem _ hy hz, TensorProduct.tmul_add _ _ _⟩
    · rintro c _ ⟨y, hy, rfl⟩
      exact ⟨c • y, Submodule.smul_mem _ _ hy, TensorProduct.tmul_smul _ _ _⟩
    · intro m hm y hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (h0 hm)
      exact ⟨c • y, Submodule.smul_mem _ _ hy, (TensorProduct.smul_tmul _ _ _).symm⟩
  obtain ⟨ε, hε⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  have hy0 (a : Fin n) : mode (P.sva.Y (P.gen a 0)) 0 y = 0 := by
    have h : U.va.vacuum ⊗ₜ[ℂ] mode (P.sva.Y (P.gen a 0)) 0 y = 0 :=
      (tenY_right_unit U.va P.sva _ _ (-0 - 1)).symm.trans (hb a)
    have := congrArg ((TensorProduct.lid ℂ P.space).toLinearMap ∘ₗ LinearMap.rTensor P.space ε) h
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hε, one_smul, map_zero] using this
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (P.clean y hy hy0)
  exact Submodule.mem_span_singleton.mpr ⟨c, (TensorProduct.tmul_smul _ _ _).symm⟩

/-- If the states of weight zero annihilated by all antighost zero modes are the multiples of the
vacuum, so are the states of weight zero and ghost number at most zero.  An antighost zero mode
lowers the ghost number, so it maps such a state to a multiple of the vacuum of negative ghost
number, that is, to zero. -/
theorem _root_.VOA.ComplexFermion.Family.weight_zero_of_mem_grading {ι : Type*} [DecidableEq ι]
    [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℂ V] {W : SuperVertexAlgebra V}
    (F : ComplexFermion.Family ι W)
    (h0 : ∀ x ∈ W.grading 0, (∀ a, mode (W.Y (F.ψ a)) 0 x = 0) →
      x ∈ Submodule.span ℂ {W.vacuum}) {g : ℤ} (hg : g ≤ 0) {x : V} (hx : x ∈ W.grading 0)
    (hgx : x ∈ F.grading g) : x ∈ Submodule.span ℂ {W.vacuum} := by
  have key (s : Finset ι) : ∀ g ≤ 0, ∀ x ∈ W.grading 0, x ∈ F.grading g →
      (∀ a ∉ s, mode (W.Y (F.ψ a)) 0 x = 0) → x ∈ Submodule.span ℂ {W.vacuum} := by
    induction s using Finset.induction_on with
    | empty => exact fun _ _ x hx _ h => h0 x hx fun a => h a (Finset.notMem_empty a)
    | insert r s hr ih =>
      intro g hg x hx hgx h
      have hw : mode (W.Y (F.ψ r)) 0 x ∈ W.grading 0 := by
        have := W.grading_mode _ (F.weight r 0) _ hx 0
        norm_num at this
        exact this
      have hn : F.number (mode (W.Y (F.ψ r)) 0 x) =
          ((g - 1 : ℤ) : ℂ) • mode (W.Y (F.ψ r)) 0 x := by
        rw [F.number_derivation (F.odd r 0), F.number_ψ, map_neg, mode_neg, LinearMap.neg_apply,
          (F.mem_grading g x).mp hgx, map_smul, Int.cast_sub, Int.cast_one]
        module
      -- The state `b_r(0) x` is a multiple of the vacuum of ghost number `g - 1 < 0`.
      have hz : mode (W.Y (F.ψ r)) 0 x = 0 := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <| ih (g - 1) (by omega) _ hw
          ((F.mem_grading _ _).mpr hn) fun a ha => by
            have hcar := LinearMap.congr_fun (F.car a r 0 0 0 0) x
            rw [ite_eq_right (by simp), LinearMap.add_apply, Module.End.mul_apply,
              Module.End.mul_apply] at hcar
            by_cases har : a = r
            · subst har
              rw [← two_smul ℂ] at hcar
              exact (smul_eq_zero.mp hcar).resolve_left two_ne_zero
            · rwa [h a (by simp [har, ha]), map_zero, add_zero] at hcar
        rw [← hc, map_smul, F.number_zero W.vacuum (fun _ => (W.creation _).2)
          (fun _ => (W.creation _).2), smul_zero, hc] at hn
        exact (smul_eq_zero.mp hn.symm).resolve_left (by exact_mod_cast (by omega : g - 1 ≠ 0))
      refine ih g hg x hx hgx fun a ha => ?_
      by_cases har : a = r
      · rw [har, hz]
      · exact h a (by simp [har, ha])
  exact key Finset.univ g hg x hx hgx fun a ha => absurd (Finset.mem_univ a) ha

end
end VOA.AffineGeneral.Gauging
