/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.Sl2CosetCoinvariants

/-!
# An upper bound on horizontal sl₂ coinvariants

For a cyclic affine vacuum algebra every current word is a Cartan
eigenvector. Hence charge zero surjects onto horizontal coinvariants.
The lowering operator embeds charge two in the kernel of this map.
The argument works on each conformal weight, with no character formula.
-/

namespace VOA.Sl2Sugawara

open AffineVOA Sl2SemiInfinite Sl2DiagonalProjection VacuumMoments Module

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  (W : VertexOperatorAlgebra M) {l : ℂ} (B : AffineSl2Action W.toPreVertexAlgebra.toSuper l)

local notation "E" => Jop B 0 0
local notation "F" => Jop B 1 0
local notation "H" => Jop B 2 0
local notation "Q" => Submodule.mkQ (horizontalRelations B)

/-- The Cartan eigenspace of charge a at a fixed conformal weight. -/
def chargeSpace (n : ℤ) (a : ℂ) : Submodule ℂ M :=
  W.grading n ⊓ LinearMap.ker (H - a • LinearMap.id)

theorem mem_chargeSpace {x : M} {n : ℤ} {a : ℂ} :
    x ∈ chargeSpace W B n a ↔ x ∈ W.grading n ∧ H x = a • x := by
  simp [chargeSpace, sub_eq_zero]

private theorem charge_word (w : Word (Fin 3)) :
    ∃ a : ℂ, H (act W B.current w W.vacuum) = a • act W B.current w W.vacuum := by
  induction w with
  | nil =>
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact W.smul_vacuum_zero _
  | cons in' w ih =>
    obtain ⟨i,n⟩ := in'
    obtain ⟨a,ha⟩ := ih
    let x := act W B.current w W.vacuum
    have hc := Jop_comm B 2 i 0 n x
    change H x = a • x at ha
    rw [ha, map_smul] at hc
    rw [act_cons]
    change ∃ b : ℂ, H (Jop B i n x) = b • Jop B i n x
    fin_cases i
    · refine ⟨2 + a, ?_⟩
      rw [add_smul]
      apply sub_eq_iff_eq_add.mp
      simpa [Fin.sum_univ_three, fabc] using hc
    · refine ⟨-2 + a, ?_⟩
      rw [add_smul]
      apply sub_eq_iff_eq_add.mp
      simpa [Fin.sum_univ_three, fabc] using hc
    · refine ⟨a, ?_⟩
      simpa [Fin.sum_univ_three, fabc, sub_eq_zero] using hc

theorem neutral_surjects (hg : Cyclic W B.current) (n : ℤ) :
    (W.grading n).map Q = (chargeSpace W B n 0).map Q := by
  refine le_antisymm ?_ (Submodule.map_mono inf_le_left)
  suffices h : ∀ x, Q (piHom W n x) ∈ (chargeSpace W B n 0).map Q by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [piHom_of_mem W hx] using h x
  intro x
  have hx : x ∈ Submodule.span ℂ (Set.range fun w => act W B.current w W.vacuum) :=
    hg.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    obtain ⟨a,ha⟩ := charge_word W B w
    let y := act W B.current w W.vacuum
    have h : H (piHom W n y) = a • piHom W n y := by
      have e := ModeCommutant.mode_piHom (weight_one B 2) 0 n y
      change H (piHom W n y) = piHom W _ (H y) at e
      change H y = a • y at ha
      rwa [show (1:ℤ) + n - 0 - 1 = n by omega, ha, map_smul] at e
    by_cases hz : a = 0
    · exact Submodule.mem_map_of_mem ((mem_chargeSpace W B).mpr
        ⟨piHom_mem W n y, hz ▸ h⟩)
    have hm : H (piHom W n y) ∈ horizontalRelations B :=
      (le_iSup (fun i => LinearMap.range (Jop B i 0)) 2) ⟨_,rfl⟩
    rw [h, Submodule.smul_mem_iff _ hz] at hm
    have he : Q (piHom W n y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
    exact he.symm ▸ Submodule.zero_mem _

/-- A charge-two vector killed by the lowering operator is zero. -/
theorem lowering_injective {n : ℤ} {x : M} (hx : x ∈ chargeSpace W B n 2)
    (hz : F x = 0) : x = 0 := by
  obtain ⟨hg, ha⟩ := (mem_chargeSpace W B).mp hx
  have stable (i : Fin 3) (y : M) (hy : y ∈ W.grading n) : Jop B i 0 y ∈ W.grading n := by
    have e := W.smul_mem_grading (weight_one B i) hy 0
    rw [show (1:ℤ) + n - 0 - 1 = n by omega] at e
    exact e
  have := W.finrank n
  obtain ⟨r,hr⟩ := ZeroEigenspace.eventually_zero H E two_ne_zero (he B) (W.grading n)
    (stable 2) (stable 0)
  have hpow (s : ℕ) : H ((E ^ s) x) = (2 + 2 * (s : ℂ)) • (E ^ s) x := by
    induction s with
    | zero => simpa using ha
    | succ s ih =>
      rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.mp (he B _), ih,
        map_smul, ← add_smul, Nat.cast_succ]
      congr 1
      ring
  have hfe (y : M) : F (E y) - E (F y) = (-H) y := by
    rw [LinearMap.neg_apply, ← ef B, neg_sub]
  have hhe (y : M) : (-H) (E y) - E ((-H) y) = (-2 : ℂ) • E y := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_smul, ← he B, neg_sub,
      neg_sub_neg]
  by_contra hne
  obtain ⟨s,hs,hs'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun i => (E ^ i) x = 0) (by simpa using hne) ⟨r,hr x hg⟩
  have heq := Sl2Casimir.raising_lowering F E (-H) hfe hhe x s
  rw [hs', map_zero, hz, map_zero, zero_add, LinearMap.neg_apply, hpow, ← neg_smul,
    ← add_smul, smul_smul] at heq
  have hn : (s : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have hm : (s : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : s + 2 ≠ 0)
  rw [show -(2 + 2 * (s : ℂ)) + s = -(s + 2 : ℂ) by ring] at heq
  exact hs ((smul_eq_zero.mp heq.symm).resolve_left (mul_ne_zero hn (neg_ne_zero.mpr hm)))


theorem chargeSpace_finite (n : ℤ) (a : ℂ) : FiniteDimensional ℂ (chargeSpace W B n a) := by
  have := W.finrank n
  exact Submodule.finiteDimensional_of_le (show chargeSpace W B n a ≤ W.grading n from inf_le_left)

/-- The charge-two space contributes at least its dimension in independent
relations among the neutral representatives of horizontal coinvariants. -/
theorem coinvariants_add_two_le_zero (hg : Cyclic W B.current) (n : ℤ) :
    finrank ℂ ((W.grading n).map Q) + finrank ℂ (chargeSpace W B n 2) ≤
      finrank ℂ (chargeSpace W B n 0) := by
  let Z := chargeSpace W B n 0
  let P := chargeSpace W B n 2
  let f := (Q).domRestrict Z
  have hF (x : P) : F x.val ∈ Z := by
    obtain ⟨hx,ha⟩ := (mem_chargeSpace W B).mp x.property
    apply (mem_chargeSpace W B).mpr
    refine ⟨?_, ?_⟩
    · have heq := W.smul_mem_grading (weight_one B 1) hx 0
      rw [show (1:ℤ) + n - 0 - 1 = n by omega] at heq
      exact heq
    rw [sub_eq_iff_eq_add.mp (hf B x.val), ha, map_smul, neg_smul, neg_add_cancel,
      zero_smul]
  let g : P →ₗ[ℂ] Z := ((F).comp P.subtype).codRestrict Z hF
  have hker (x : P) : g x ∈ LinearMap.ker f := by
    change Q (F x.val) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (le_iSup (fun i => LinearMap.range (Jop B i 0)) 1) ⟨_,rfl⟩
  let g' := g.codRestrict (LinearMap.ker f) hker
  have hi : Function.Injective g' := by
    intro x y heq
    have he : F x.val = F y.val := congrArg
      (fun z : LinearMap.ker f => z.val.val) heq
    exact Subtype.ext (sub_eq_zero.mp (lowering_injective W B
      (P.sub_mem x.property y.property) (by rw [map_sub, he, sub_self])))
  have : FiniteDimensional ℂ Z := chargeSpace_finite W B n 0
  rw [neutral_surjects W B hg, ← LinearMap.range_domRestrict]
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hi) _).trans
    f.finrank_range_add_finrank_ker.le

end
end VOA.Sl2Sugawara
