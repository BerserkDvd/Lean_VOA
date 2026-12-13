/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2HorizontalCount
import VOA.Examples.Sl2LevelOneCartan

/-!
# Comparing Cartan descendants at charges zero and two

Apply identical polynomials in the negative Cartan modes to the vacuum
and to the raising current. The two outputs have weights differing by one.
If the second vanishes, so does the first. This avoids choosing bases
or evaluating Gram determinants for either oscillator space.
-/

namespace VOA.Sl2LevelOneCartan

open AffineVOA Sl2SemiInfinite Sl2CosetConcrete Sl2DiagonalProjection Sl2Sugawara Module

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : VertexOperatorAlgebra M}
  (B : AffineSl2Action W.toPreVertexAlgebra.toSuper 1)

local notation "H" => Jop B 2

/-- Two descendants formed using the same homogeneous creation polynomial. -/
inductive Paired : ℤ → M → M → Prop where
  | vac : Paired 0 W.vacuum (B.current 0)
  | zero (d) : Paired d 0 0
  | add {d x y u v} : Paired d x y → Paired d u v → Paired d (x + u) (y + v)
  | smul {d x y} (c : ℂ) : Paired d x y → Paired d (c • x) (c • y)
  | create {d x y} (m : ℤ) (hm : 0 < m) : Paired d x y →
      Paired (d+m) (H (-m) x) (H (-m) y)

theorem cartan_comm (i j : ℤ) (x : M) :
    H i (H j x) = H j (H i x) +
      (if i+j = 0 then (i : ℂ) * 2 else 0) • x := by
  have h := Jop_comm B 2 2 i j x
  rw [sub_eq_iff_eq_add.mp h, add_comm]
  simp [fabc, kappa, ite_smul]

variable {B} {d : ℤ} {x y : M}

theorem Paired.weights (h : Paired B d x y) :
    x ∈ chargeSpace W B d 0 ∧ y ∈ chargeSpace W B (d+1) 2 := by
  have step (m : ℤ) (hm : 0 < m) (n : ℤ) (a : ℂ) {u : M}
      (hu : u ∈ chargeSpace W B n a) : H (-m) u ∈ chargeSpace W B (n+m) a := by
    obtain ⟨hg,ha⟩ := (mem_chargeSpace W B).mp hu
    apply (mem_chargeSpace W B).mpr
    refine ⟨?_, ?_⟩
    · have hw := W.smul_mem_grading (weight_one B 2) hg (-m)
      rw [show 1+n- -m-1 = n+m by omega] at hw
      exact hw
    rw [cartan_comm, ha, map_smul, ite_eq_right (by omega), zero_smul, add_zero]
  induction h with
  | vac =>
    rw [mem_chargeSpace, mem_chargeSpace, zero_add]
    refine ⟨⟨W.vacuum_mem, ?_⟩, weight_one B 0, ?_⟩
    · rw [zero_smul]
      exact W.smul_vacuum_zero _
    · simpa [Fin.sum_univ_three, fabc] using B.current_product_zero 2 0
  | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add _ _ h g => exact ⟨Submodule.add_mem _ h.1 g.1, Submodule.add_mem _ h.2 g.2⟩
  | smul c _ h => exact ⟨Submodule.smul_mem _ c h.1, Submodule.smul_mem _ c h.2⟩
  | @create d _ _ m hm _ h =>
    exact ⟨step m hm d 0 h.1, (show d+1+m = d+m+1 by omega) ▸ step m hm (d+1) 2 h.2⟩

/-- Positive modes act on both polynomials by the same contraction. -/
theorem Paired.lower (h : Paired B d x y) (i : ℤ) (hi : 0 < i) :
    Paired B (d-i) (H i x) (H i y) := by
  induction h with
  | vac =>
    have hx : H i W.vacuum = 0 := (W.creation _).2 i hi.le
    have hy : H i (B.current 0) = 0 := by
      by_cases he : i = 1
      · subst i
        simpa [kappa] using B.current_product_one 2 0
      exact B.current_product_high 2 0 i (by omega)
    rw [hx, hy]
    exact .zero _
  | zero => rw [map_zero]; exact .zero _
  | add _ _ h g => rw [map_add, map_add]; exact h.add g
  | smul c _ h => rw [map_smul, map_smul]; exact h.smul c
  | @create d x y m hm h ih =>
    rw [cartan_comm B i (-m) x, cartan_comm B i (-m) y]
    have ht := ih.create m hm
    rw [show d-i+m = d+m-i by omega] at ht
    apply ht.add
    split
    · rw [show d+m-i = d by omega]
      exact h.smul _
    · rw [zero_smul, zero_smul]
      exact .zero _

theorem Paired.negative (h : Paired B d x y) : d < 0 → x = 0 ∧ y = 0 := by
  induction h with
  | vac => omega
  | zero => simp
  | add _ _ ha hb => intro hn; simp [ha hn, hb hn]
  | smul c _ ha => intro hn; simp [ha hn]
  | create i hi _ ha => intro hn; simp [ha (by omega)]

theorem Paired.low (h : Paired B d x y) (hd : d ≤ 0) :
    ∃ c : ℂ, x = c • W.vacuum ∧ y = c • B.current 0 := by
  induction h with
  | vac => exact ⟨1, (one_smul _ _).symm, (one_smul _ _).symm⟩
  | zero => exact ⟨0, (zero_smul _ _).symm, (zero_smul _ _).symm⟩
  | add _ _ ih ig =>
    obtain ⟨c,rfl,rfl⟩ := ih hd
    obtain ⟨t,rfl,rfl⟩ := ig hd
    exact ⟨c+t, (add_smul _ _ _).symm, (add_smul _ _ _).symm⟩
  | smul c _ ih =>
    obtain ⟨t,rfl,rfl⟩ := ih hd
    exact ⟨c*t, (mul_smul _ _ _).symm, (mul_smul _ _ _).symm⟩
  | create m hm h _ =>
    obtain ⟨hx,hy⟩ := h.negative (by omega)
    rw [hx, hy, map_zero]
    exact ⟨0, (zero_smul _ _).symm, (zero_smul _ _).symm⟩

variable (hv : W.vacuum ≠ 0)
  (hw : W.conformalVector = (1 / 4 : ℂ) • Jop B 2 (-1) (B.current 2))

include hv hw in
theorem Paired.left_zero (h : Paired B d x y) (hy : y = 0) : x = 0 := by
  subst y
  induction j : d.toNat using Nat.strong_induction_on generalizing d x with
  | h n ih =>
    by_cases hd : d ≤ 0
    · obtain ⟨c,rfl,e⟩ := h.low hd
      have he : B.current 0 ≠ 0 := by
        intro hz
        have hp := B.current_product_one 1 0
        simp [hz, kappa] at hp
        exact hv hp.symm
      rw [(smul_eq_zero.mp e.symm).resolve_right he, zero_smul]
    obtain ⟨hg,ha⟩ := (mem_chargeSpace W B).mp h.weights.1
    have hp (i : ℤ) (hi : 0 < i) : H i x = 0 := by
      have hl := h.lower i hi
      rw [map_zero] at hl
      exact ih _ (by omega : (d-i).toNat < n) hl rfl
    have e := cartan_primary B hw hp ha
    rw [W.L_zero_grading _ hg, zero_pow (by decide : 2 ≠ 0), zero_div, zero_smul] at e
    exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast (by omega : d ≠ 0))


variable (B)

/-- The space of paired outputs at vacuum weight d. -/
def pairs (d : ℤ) : Submodule ℂ (M × M) where
  carrier := {v | Paired B d v.1 v.2}
  zero_mem' := .zero d
  add_mem' h g := h.add g
  smul_mem' c _ h := h.smul c

/-- All paired first outputs with one extra mode of index minus one. -/
def withOne (n : ℤ) : Submodule ℂ M :=
  (pairs B (n-1)).map ((H (-1)).comp (LinearMap.fst ℂ M M))

theorem mem_withOne (h : Paired B (d - 1) x y) : H (-1) x ∈ withOne B d :=
  ⟨(x,y),h,rfl⟩

include hv hw in
theorem withOne_bound (n : ℤ) :
    FiniteDimensional ℂ (withOne B n) ∧
      finrank ℂ (withOne B n) ≤ finrank ℂ (chargeSpace W B n 2) := by
  let P := pairs B (n-1)
  let f : P →ₗ[ℂ] chargeSpace W B n 2 :=
    ((LinearMap.snd ℂ M M).comp P.subtype).codRestrict _ fun p => by
      have hp : Paired B (n-1) p.val.1 p.val.2 := p.property
      simpa using hp.weights.2
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p h
    have hz : p.val.2 = 0 := congrArg Subtype.val h
    have hp : Paired B (n-1) p.val.1 p.val.2 := p.property
    exact Subtype.ext (Prod.ext (hp.left_zero hv hw hz) hz)
  have := chargeSpace_finite W B n 2
  have : FiniteDimensional ℂ P := Module.Finite.of_injective f hi
  unfold withOne
  exact ⟨inferInstance, (Submodule.finrank_map_le _ P).trans
    (LinearMap.finrank_le_finrank_of_injective hi)⟩

end
end VOA.Sl2LevelOneCartan
