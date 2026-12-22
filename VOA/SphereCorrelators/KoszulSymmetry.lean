/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.Foundations.OperatorInsertion
import VOA.SphereCorrelators.LaurentExpansion
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Functions of several insertions with permutation symmetry

Let `F` be a multilinear map that assigns to `n` states a rational function of `n` points, one for
each state.  It is symmetric if an exchange of two states, together with their points, changes it
only by the Koszul sign.  For such a function it is enough to know what happens at one position:

* if it vanishes for a given state at one position, then it vanishes for this state at any position;
* if a state, such as the vacuum, can be removed from the first position, then it can be removed
  from any position;
* the expansion where the first two points collide determines the expansion where the first point
  collides with any other point.

## Main declarations

* `IsKoszulSymmetric P F` — the symmetry, for a parity grading `P` of the space of states.
* `IsKoszulSymmetric.apply_cons` — a state can be moved to the first position.
* `IsKoszulSymmetric.apply_insertNth_eq_zero`, `IsKoszulSymmetric.apply_insertNth_of_cons`,
  `IsKoszulSymmetric.laurentSlot_coeff` — the three statements above.
-/

namespace VOA.SphereCorrelators

variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {P : ParityGrading 𝒱} {n : ℕ}

/-- A multilinear map `F` from `n` states to the rational functions of `n` points is **symmetric**,
if for every permutation `σ` and all states `vᵢ` of parity `qᵢ`

  `F(v_{σ 0}, …, v_{σ (n-1)})(z_{σ 0}, …, z_{σ (n-1)}) = ε(σ, q) F(v₀, …, v_{n-1})(z₀, …, z_{n-1})`,

with the Koszul sign `ε(σ, q)` of the permutation. -/
def IsKoszulSymmetric (P : ParityGrading 𝒱) (F : MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat n)) :
    Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (q : Fin n → ZMod 2) (v : Fin n → 𝒱), (∀ i, v i ∈ P.parity (q i)) →
    permAct σ (F (v ∘ σ)) = koszulPerm σ q • F v

namespace IsKoszulSymmetric

/-- A state in the position `i` can be moved to the first position. -/
theorem apply_cons {F : MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝒱) (MvRat (n + 1))}
    (hF : IsKoszulSymmetric P F) (i : Fin (n + 1)) {p : ZMod 2} {x : 𝒱} (hx : x ∈ P.parity p)
    {q : Fin n → ZMod 2} {w : Fin n → 𝒱} (hw : ∀ k, w k ∈ P.parity (q k)) :
    permAct i.cycleRange.symm (F (Fin.cons x w)) =
      koszulPerm i.cycleRange.symm (i.insertNth p q) • F (i.insertNth x w) := by
  have h := hF i.cycleRange.symm (i.insertNth p q) (i.insertNth x w)
    (i.forall_iff_succAbove.mpr ⟨by simpa using hx, fun k => by simpa using hw k⟩)
  rwa [Fin.insertNth_comp_cycleRange_symm] at h

/-- **If the function vanishes for a state `x` at the position `i`, then it vanishes for `x` at any
position.**  The state need not be homogeneous, provided that the function vanishes when the number
of odd states is odd. -/
theorem apply_insertNth_eq_zero
    {F : MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝒱) (MvRat (n + 1))} (hF : IsKoszulSymmetric P F)
    (hodd : ∀ (q : Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → 𝒱), (∀ i, v i ∈ P.parity (q i)) →
      ∑ i, q i = 1 → F v = 0)
    {i : Fin (n + 1)} {x : 𝒱} (h : ∀ w : Fin n → 𝒱, F (i.insertNth x w) = 0) (j : Fin (n + 1))
    (w : Fin n → 𝒱) : F (j.insertNth x w) = 0 := by
  suffices hj : F.curryMid j x = 0 from DFunLike.congr_fun hj w
  refine P.multilinearMap_ext fun q w hw => ?_
  -- Only the component of `x` with the total parity of the other states contributes.
  obtain ⟨y, hy, y', hy', rfl⟩ : ∃ y ∈ P.parity (∑ k, q k), ∃ y' ∈ P.parity (∑ k, q k + 1),
      y + y' = x := by
    obtain ⟨x₀, h₀, x₁, h₁, hx⟩ := P.exists_parity_decomp x
    rcases zmod2_cases (∑ k, q k) with hq | hq <;> rw [hq]
    · exact ⟨x₀, h₀, x₁, by simpa using h₁, hx⟩
    · exact ⟨x₁, h₁, x₀, by simpa [CharTwo.add_self_eq_zero] using h₀, by rw [add_comm, hx]⟩
  have hred (k : Fin (n + 1)) : F (k.insertNth (y + y') w) = F (k.insertNth y w) := by
    have hzero : F (k.insertNth y' w) = 0 := by
      refine hodd (k.insertNth (∑ k, q k + 1) q) _
        (k.forall_iff_succAbove.mpr ⟨by simpa using hy', fun l => by simpa using hw l⟩) ?_
      rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    have hadd := DFunLike.congr_fun ((F.curryMid k).map_add y y') w
    exact hadd.trans ((congrArg _ hzero).trans (add_zero _))
  have hcons : F (Fin.cons y w) = 0 := by
    have h' := hF.apply_cons i hy hw
    rw [← hred i, h w, smul_zero] at h'
    exact (map_eq_zero_iff _ (permAct _).toRingHom.injective).mp h'
  have h' := hF.apply_cons j hy hw
  rw [hcons, map_zero] at h'
  change F (j.insertNth (y + y') w) = 0
  rw [hred j]
  exact (smul_eq_zero.mp h'.symm).resolve_left (koszulPerm_ne_zero _ _)

/-- **An even state that can be removed from the first position can be removed from any
position.** -/
theorem apply_insertNth_of_cons
    {F : MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝒱) (MvRat (n + 1))} (hF : IsKoszulSymmetric P F)
    {G : MultilinearMap ℂ (fun _ : Fin n => 𝒱) (MvRat n)} {e : 𝒱} (he : e ∈ P.parity 0)
    (h : ∀ w : Fin n → 𝒱, F (Fin.cons e w) = shift0 n (G w)) (i : Fin (n + 1)) (w : Fin n → 𝒱) :
    F (i.insertNth e w) = renameRat (Fin.succAboveEmb i) (G w) := by
  suffices hi : F.curryMid i e =
      (renameRat (Fin.succAboveEmb i)).toLinearMap.compMultilinearMap G from
    DFunLike.congr_fun hi w
  refine P.multilinearMap_ext fun q w hw => ?_
  have h' := hF.apply_cons i he hw
  rw [h, koszulPerm_cycleRange_symm] at h'
  simp only [Fin.insertNth_apply_same, koszul_zero_left, Finset.prod_const_one, one_smul] at h'
  refine h'.symm.trans ?_
  have hren : (permAct i.cycleRange.symm).comp (shift0 n) = renameRat (Fin.succAboveEmb i) := by
    rw [permAct, shift0, renameRat_comp]
    congr 1
    ext k
    simp
  exact DFunLike.congr_fun hren _

/-- **The expansion where the first two points collide determines the expansion where the first
point collides with any other point.**  Let the operator `f` have the parity of `u`.  If
`G(f v₀, v₁, …)` is the coefficient of `(z₀ - z₁)^r` in `F(u, v₀, v₁, …)`, then
`± G(v₀, …, f v_j, …)`, with the Koszul sign of the states before `v_j`, is the coefficient of
`(z₀ - z_{j+1})^r`. -/
theorem laurentSlot_coeff
    {F : MultilinearMap ℂ (fun _ : Fin (n + 2) => 𝒱) (MvRat (n + 2))}
    {G : MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝒱) (MvRat (n + 1))}
    (hF : IsKoszulSymmetric P F) (hG : IsKoszulSymmetric P G)
    {p : ZMod 2} {u : 𝒱} (hu : u ∈ P.parity p) {f : 𝒱 → 𝒱}
    (hf : ∀ q, ∀ x ∈ P.parity q, f x ∈ P.parity (p + q)) {r : ℤ}
    (h : ∀ (q : Fin (n + 1) → ZMod 2) (v : Fin (n + 1) → 𝒱), (∀ i, v i ∈ P.parity (q i)) →
      (laurentSlot (n + 1) 0 (F (Fin.cons u v))).coeff r = G (P.actAt p f 0 v))
    (j : Fin (n + 1)) {q : Fin (n + 1) → ZMod 2} {v : Fin (n + 1) → 𝒱}
    (hv : ∀ i, v i ∈ P.parity (q i)) :
    (laurentSlot (n + 1) j (F (Fin.cons u v))).coeff r = G (P.actAt p f j v) := by
  -- A permutation that brings the state `v_j` to the first position.
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = j := ⟨Equiv.swap 0 j, by simp⟩
  have hcomp : (Fin.cons u v : Fin (n + 2) → 𝒱) ∘ Equiv.Perm.decomposeFin.symm (0, σ) =
      Fin.cons u (v ∘ σ) := by
    funext i
    cases i using Fin.cases <;> simp
  have hF' := hF (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons p q) (Fin.cons u v)
    (Fin.cases hu hv)
  rw [hcomp, koszulPerm_decomposeFin_symm] at hF'
  have hleft := laurentSlot_permAct_tail σ 0 (F (Fin.cons u (v ∘ σ))) r
  rw [hF', hσ, h (q ∘ σ) (v ∘ σ) fun i => hv (σ i), algHom_laurent_smul, HahnSeries.coeff_smul]
    at hleft
  have hright := P.map_actAt_perm (F := (permAct σ).toLinearMap.compMultilinearMap G) (G := G)
    (hG σ) hf 0 hv
  rw [hσ] at hright
  exact smul_right_injective _ (koszulPerm_ne_zero σ q) (hleft.trans hright)

end IsKoszulSymmetric

end VOA.SphereCorrelators
