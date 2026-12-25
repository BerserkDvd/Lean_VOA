/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.MiuraDuality

/-!
# The modules of `W_N` with two labels, by free fields

Let `N = n + 2`, let `κ = α + 1 ≠ 0` be the level of the bosons, and let `ν`, `ν'` be two integral
weights. The **module with two labels** `T_{ν,ν'}` of `W_N` is the submodule of the Fock module of
momentum `κν − ν'` that the vector `1` generates (`Miura.twoLabelSub`, `Miura.twoLabelModule`).

* Feigin–Frenkel duality exchanges the labels: the scaling of the bosons is an isomorphism of
  `T_{ν',ν}` at the dual parameter `−α/(α + 1)` with `T_{ν,ν'}` at `α`
  (`Miura.scaleN_mem_twoLabel`).
* Let `ν` be a dominant weight.  If the degenerate module `T_ν` is irreducible, it is `T_{ν,0}`; if
  the degenerate module `T^∨_ν` of the second family is irreducible, it is `T_{0,ν}`
  (`Miura.twoLabelSub_zero_right`, `Miura.twoLabelSub_zero_left`).

## Main declarations

* `WeakModule.Submodule'.generated`, `WeakModule.Submodule'.generated_le`,
  `WeakModule.Submodule'.generated_eq` — the submodule that a vector generates.
* **`Miura.twoLabelSub`**, `Miura.twoLabelModule`, `Miura.one_mem_twoLabelSub`.
* `Miura.twoLabelSub_zero_right`, `Miura.twoLabelSub_zero_left`.
* **`Miura.scaleN_mem_twoLabel`**.
-/

namespace VOA.WeakModule

variable {𝒱 M : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] [AddCommGroup M] [Module ℂ M]
  {W : VertexOperatorAlgebra 𝒱} {A : WeakModule W M}

/-- **The submodule that a vector generates**: the intersection of the submodules that contain
it. -/
def Submodule'.generated (A : WeakModule W M) (x : M) : Submodule' A where
  carrier := sInf {p | ∃ S : Submodule' A, S.carrier = p ∧ x ∈ p}
  act_mem u k y hy := by
    rw [Submodule.mem_sInf] at hy ⊢
    rintro p ⟨S, rfl, hx⟩
    exact S.act_mem u k (hy _ ⟨S, rfl, hx⟩)

theorem Submodule'.mem_generated (A : WeakModule W M) (x : M) : x ∈ (generated A x).carrier :=
  Submodule.mem_sInf.mpr fun _ h => h.choose_spec.2

theorem Submodule'.generated_le {x : M} (S : Submodule' A) (hx : x ∈ S.carrier) :
    (generated A x).carrier ≤ S.carrier := sInf_le ⟨S, rfl, hx⟩

/-- A nonzero vector of an irreducible submodule generates this submodule. -/
theorem Submodule'.generated_eq {x : M} (S : Submodule' A) (hx : x ∈ S.carrier) (h0 : x ≠ 0)
    (hS : S.toWeakModule.IsIrreducible) : (generated A x).carrier = S.carrier := by
  refine le_antisymm (S.generated_le hx) fun y hy => ?_
  let R : Submodule' S.toWeakModule :=
    { carrier := (generated A x).carrier.comap S.carrier.subtype
      act_mem := fun u k z hz => (generated A x).act_mem u k hz }
  rcases hS.2 R with h | h
  · exfalso
    have h1 : (⟨x, hx⟩ : S.carrier) ∈ R.carrier := mem_generated A x
    rw [h, Submodule.mem_bot] at h1
    exact h0 (congrArg Subtype.val h1)
  · have h1 : (⟨y, hy⟩ : S.carrier) ∈ R.carrier := h ▸ Submodule.mem_top
    exact h1

end VOA.WeakModule

namespace VOA.Miura

open MvPolynomial HeisenbergN WeakModule
open Module (End finrank)

noncomputable section

/-! ## §1  The module with two labels -/

/-- The momentum `κν − ν'`. -/
def twoLabelMomentum {N : ℕ} (α : ℂ) (ν ν' : Fin N → ℤ) (a : Fin N) : ℂ := momentum α ν a - ν' a

variable (α : ℂ) (hα : α + 1 ≠ 0) (n : ℕ) (ν ν' : Fin (n + 2) → ℤ)

/-- **The module `T_{ν,ν'}` of `W_N` with two labels**, as a submodule of the Fock module of
momentum `κν − ν'`: the submodule that the vector `1` generates. -/
def twoLabelSub : Submodule' (wFock α hα n (twoLabelMomentum α ν ν')) := Submodule'.generated _ 1

/-- **The module `T_{ν,ν'}` of `W_N` with two labels.** -/
def twoLabelModule : WeakModule (wAlgebra α hα (n + 2) (by omega))
    (twoLabelSub α hα n ν ν').carrier :=
  (twoLabelSub α hα n ν ν').toWeakModule

theorem one_mem_twoLabelSub : (1 : FockN (n + 2)) ∈ (twoLabelSub α hα n ν ν').carrier :=
  Submodule'.mem_generated _ _

/-! ## §2  One label -/

theorem twoLabelMomentum_zero_right {N : ℕ} (ν : Fin N → ℤ) :
    twoLabelMomentum α ν 0 = momentum α ν := funext fun a => by
  rw [twoLabelMomentum, Pi.zero_apply, Int.cast_zero, sub_zero]

theorem twoLabelMomentum_zero_left {N : ℕ} (ν : Fin N → ℤ) :
    twoLabelMomentum α 0 ν = fun a => -(ν a : ℂ) := funext fun a => by
  rw [twoLabelMomentum, momentum, Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub]

/-- **The first family**: `T_{ν,0} = T_ν`, if this module is irreducible. -/
theorem twoLabelSub_zero_right (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hirr : (degenerateModule α hα n ν).IsIrreducible) :
    (twoLabelSub α hα n ν 0).carrier = degenerate α ν := by
  have h : ∀ p, p = momentum α ν →
      (Submodule'.generated (wFock α hα n p) 1).carrier = degenerate α ν := by
    rintro _ rfl
    exact (degenerateSub α hα n ν).generated_eq (one_mem_degenerate α hν) one_ne_zero hirr
  exact h _ (twoLabelMomentum_zero_right α ν)

/-- **The second family**: `T_{0,ν} = T^∨_ν`, if this module is irreducible. -/
theorem twoLabelSub_zero_left (hν : ∀ a b : Fin (n + 2), b.val = a.val + 1 → ν b ≤ ν a)
    (hirr : (dualDegenerateModule α hα n ν).IsIrreducible) :
    (twoLabelSub α hα n 0 ν).carrier = dualDegenerate α ν := by
  have h : ∀ p, p = (fun a => -(ν a : ℂ)) →
      (Submodule'.generated (wFock α hα n p) 1).carrier = dualDegenerate α ν := by
    rintro _ rfl
    exact (dualDegenerateSub α hα n ν).generated_eq (one_mem_dualDegenerate hα hν) one_ne_zero hirr
  exact h _ (twoLabelMomentum_zero_left α ν)

/-! ## §3  Duality -/

/-- The scaling takes the Fock module of momentum `κ^∨ν' − ν` at the dual parameter to that of
momentum `κν − ν'`. -/
theorem dual_fock_twoLabel (u : FockN (n + 2)) (k : ℤ) (x : FockN (n + 2)) :
    scaleN (n + 2) (-(α + 1)⁻¹) (mode ((fock (dualParam α) (dualParam_ne hα)
        (twoLabelMomentum (dualParam α) ν' ν)).YM u) k x) =
      mode ((fock α hα (twoLabelMomentum α ν ν')).YM (scaleN (n + 2) (-(α + 1)⁻¹) u)) k
        (scaleN (n + 2) (-(α + 1)⁻¹) x) := by
  have h := scaleN_fock hα (dualParam_ne hα) (dualParam_level α hα)
    (twoLabelMomentum (dualParam α) ν' ν) u k x
  have e : (fun a => (-(α + 1)⁻¹)⁻¹ * twoLabelMomentum (dualParam α) ν' ν a) =
      twoLabelMomentum α ν ν' := by
    funext a
    rw [twoLabelMomentum, twoLabelMomentum, momentum, momentum, dualParam_add_one, inv_neg, inv_inv]
    field_simp
    ring
  rwa [e] at h

/-- The scaling takes a submodule of the Fock module at the dual parameter to a submodule. -/
def scaleSub (T : Submodule' (wFock (dualParam α) (dualParam_ne hα) n
    (twoLabelMomentum (dualParam α) ν' ν))) :
    Submodule' (wFock α hα n (twoLabelMomentum α ν ν')) where
  carrier := T.carrier.map (scaleEquiv (n + 2) (dualScale_ne hα)).toLinearMap
  act_mem u k y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨mode ((wFock (dualParam α) (dualParam_ne hα) n _).YM ((dualEquiv hα n).symm u)) k x,
      T.act_mem _ k hx, ?_⟩
    have h := dual_fock_twoLabel α hα n ν ν'
      ((((dualEquiv hα n).symm u) : (subalgebra (dualParam α) (dualParam_ne hα) (n + 2)).carrier) :
        FockN (n + 2)) k x
    rw [← coe_dualEquiv hα, LinearEquiv.apply_symm_apply] at h
    exact h

/-- The preimage under the scaling of a submodule of the Fock module of momentum `κν − ν'`. -/
def unscaleSub (T : Submodule' (wFock α hα n (twoLabelMomentum α ν ν'))) :
    Submodule' (wFock (dualParam α) (dualParam_ne hα) n (twoLabelMomentum (dualParam α) ν' ν)) where
  carrier := T.carrier.comap (scaleEquiv (n + 2) (dualScale_ne hα)).toLinearMap
  act_mem u k x hx := by
    have h := dual_fock_twoLabel α hα n ν ν'
      ((u : (subalgebra (dualParam α) (dualParam_ne hα) (n + 2)).carrier) : FockN (n + 2)) k x
    rw [← coe_dualEquiv hα] at h
    change scaleN (n + 2) (-(α + 1)⁻¹) _ ∈ T.carrier
    exact h.symm ▸ T.act_mem (dualEquiv hα n u) k hx

/-- **Feigin–Frenkel duality exchanges the two labels**: the scaling of the bosons takes `T_{ν',ν}`
at the dual parameter onto `T_{ν,ν'}`. -/
theorem scaleN_mem_twoLabel :
    (twoLabelSub (dualParam α) (dualParam_ne hα) n ν' ν).carrier.map
      (scaleEquiv (n + 2) (dualScale_ne hα)).toLinearMap = (twoLabelSub α hα n ν ν').carrier := by
  have h1 : (scaleEquiv (n + 2) (dualScale_ne hα)).toLinearMap 1 = (1 : FockN (n + 2)) :=
    map_one (scaleN (n + 2) (-(α + 1)⁻¹))
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) ?_
  · refine Submodule'.generated_le (unscaleSub α hα n ν ν' (twoLabelSub α hα n ν ν')) ?_
    exact Submodule.mem_comap.mpr (h1.symm ▸ one_mem_twoLabelSub α hα n ν ν')
  · exact Submodule'.generated_le (scaleSub α hα n ν ν' (twoLabelSub _ _ n ν' ν))
      ⟨1, one_mem_twoLabelSub _ _ n ν' ν, h1⟩

end

end VOA.Miura
