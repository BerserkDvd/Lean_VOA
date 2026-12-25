/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Mathlib.RingTheory.Flat.Basic
import VOA.Examples.DSSlnInduced

/-!
# The cohomology of the complex of an induced module

Let `I` be an induced module of the complex of `𝔰𝔩_N` with a finite-dimensional bottom `E`
(`Examples.DSSlnInduced`).  Its complex is the space of the vectors `R f v`, `f ∈ E`, `v ∈ W₀`
(`Induced.space`), with the differential of the principal character shifted by a family of natural
numbers `σ`: `Q₀ + ∑_r c^{r,r+1}₍σ_r₎` (`Data.Qt`).  For `σ = 0` this is the differential `Q` of the
principal character.  The *reduction* of the module with the shift `σ` is the cohomology in ghost
number zero (`Induced.CohX`).

**The first elimination.**  The currents of the strictly upper triangular matrices are, up to
constants and products of ghosts, the images of the ghosts `b_rs`.  So the complex is a sum of
Koszul complexes on them and the ghosts `b`, with the hatted span as the inert part
(`Induced.hypX`), and the reduction is the space of the closed vectors of ghost number zero in the
hatted span (`Induced.hatCohX`): there are no exact ones, because the ghost numbers in the hatted
span are not negative (`Induced.hat_exactX`).

## Main declarations

* `Induced.space`, `Induced.hatVec`, `Induced.hypX`, `Induced.total_hatVec`.
* `Induced.closedX`, `Induced.exactX`, **`Induced.CohX`**, `Induced.cohMk`.
* `Induced.exists_hat_repX`, `Induced.hat_exactX`, `Induced.hatClosedX`, **`Induced.hatCohX`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

/-- **Representatives of ghost number zero.**  Let `Q` be a differential that raises the ghost
number `G` by one, on a space `T` on which `G` is diagonalizable with integral eigenvalues, and let
`S ⊆ T` be spanned by eigenvectors of `G` with natural eigenvalues.  If a closed vector `z` of ghost
number zero is a vector of `S` plus an exact vector, then it is a closed vector of `S` of ghost
number zero plus an exact vector. -/
theorem exists_closed_rep {M : Type*} [AddCommGroup M] [Module ℂ M] {G Q : End ℂ M}
    (hsq : ∀ y, Q (Q y) = 0) (hGQ : Shift G Q 1) {T S : Submodule ℂ M} (hGT : ∀ y ∈ T, G y ∈ T)
    (hQT : ∀ y ∈ T, Q y ∈ T) (hT : ∀ y : T, y ∈ ⨆ g : ℤ, End.eigenspace (G.restrict hGT) (g : ℂ))
    (hST : S ≤ T) (hS : S ≤ ⨆ g : ℕ, S ⊓ End.eigenspace G (g : ℂ)) {z w y : M} (hz : z ∈ T)
    (hQz : Q z = 0) (hGz : G z = 0) (hw : w ∈ S) (hy : y ∈ T) (h : z - w = Q y) :
    ∃ w₀ ∈ S, Q w₀ = 0 ∧ G w₀ = 0 ∧ ∃ y₀ ∈ T, z - w₀ = Q y₀ := by
  let A : End ℂ T := G.restrict hGT
  let B : End ℂ T := Q.restrict hQT
  have hB : Shift A B 1 := fun x => Subtype.ext (hGQ x.1)
  have hS' : S.comap T.subtype ≤ ⨆ g : ℤ, S.comap T.subtype ⊓ End.eigenspace A (g : ℂ) := by
    intro x hx
    obtain ⟨t, u, hu, hsum⟩ := GradedCount.exists_sum (hS hx)
    have h2 : x = ∑ g ∈ t, (⟨u g, hST (hu g).1⟩ : T) := Subtype.ext (by
      rw [Submodule.coe_sum]
      exact hsum.symm)
    rw [h2]
    refine Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem (g : ℤ) ⟨(hu g).1, ?_⟩
    refine End.mem_eigenspace_iff.mpr (Subtype.ext ?_)
    rw [Int.cast_natCast]
    exact End.mem_eigenspace_iff.mp (hu g).2
  obtain ⟨w₀, hw₀, hg₀, y₀, -, h₀⟩ := exists_graded_rep (A := A) (Q := B)
    (eq_top_iff.mpr fun x _ => hT x) hB hS' (z := ⟨z, hz⟩) (w := ⟨w, hST hw⟩) (y := ⟨y, hy⟩)
    (Subtype.ext hGz) hw (Subtype.ext h)
  have h1 : z - w₀ = Q y₀ := congrArg Subtype.val h₀
  refine ⟨w₀, hw₀, ?_, congrArg Subtype.val hg₀, y₀, y₀.2, h1⟩
  have h2 := hsq y₀
  rw [← h1, map_sub, hQz, zero_sub, neg_eq_zero] at h2
  exact h2

/-- If `Q` raises the eigenvalue of `G` by one, a vector of eigenvalue zero that is the image of a
combination of eigenvectors with natural eigenvalues vanishes. -/
theorem eq_zero_of_exact_rep {M : Type*} [AddCommGroup M] [Module ℂ M] {G Q : End ℂ M}
    (hGQ : Shift G Q 1) {S : Submodule ℂ M} (hS : S ≤ ⨆ g : ℕ, S ⊓ End.eigenspace G (g : ℂ))
    {w t : M} (hg : G w = 0) (ht : t ∈ S) (h : w = Q t) : w = 0 := by
  have h1 : ∀ t ∈ ⨆ g : ℕ, S ⊓ End.eigenspace G (g : ℂ),
      Q t ∈ ⨆ (g : ℤ) (_ : g ≠ 0), End.eigenspace G (g : ℂ) := by
    intro t ht'
    refine Submodule.iSup_induction _ (motive := fun t => Q t ∈ _) ht' (fun g x hx => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy
    refine Submodule.mem_iSup_of_mem ((g : ℤ) + 1) (Submodule.mem_iSup_of_mem (by omega)
      (End.mem_eigenspace_iff.mpr ?_))
    rw [hGQ.apply_eigen (End.mem_eigenspace_iff.mp hx.2)]
    push_cast
    rfl
  have h0 : w ∈ End.eigenspace G ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, hg, Int.cast_zero, zero_smul]
  have hind := (End.eigenspaces_iSupIndep G).comp (Int.cast_injective (α := ℂ))
  exact Submodule.disjoint_def.mp (hind 0) w h0 (h ▸ h1 t (hS ht))

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §1  The complex -/

/-- **The space of the complex** of the induced module, as a subspace of `W`. -/
def space : Submodule ℂ M := LinearMap.range (TensorProduct.lift I.R)

theorem R_mem_space (f : E) (v : M₀) : I.R f v ∈ I.space := ⟨f ⊗ₜ v, TensorProduct.lift.tmul f v⟩

/-- For the complex of the algebra itself the complex is the whole space. -/
theorem _root_.VOA.DSSln.Data.self_space_eq_top (D₀ : Data W₀ N ℓ) : D₀.self.space = ⊤ :=
  eq_top_iff.mpr fun x _ => ⟨(1 : ℂ) ⊗ₜ x, one_smul ℂ x⟩

theorem hatX_le_space : I.hatX ≤ I.space :=
  iSup_le fun f => by
    rintro _ ⟨v, -, rfl⟩
    exact I.R_mem_space f v

section Basis

variable {J : Type*} (b : Module.Basis J ℂ E)

/-- Independent vectors of `W₀`, applied to the vectors of a basis of the bottom, are
independent. -/
theorem R_li {κ : Type*} {v : κ → M₀} (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ fun p : J × κ => I.R (b p.1) (v p.2) :=
  (b.linearIndependent.tmul_of_flat_left hv).map' (TensorProduct.lift I.R)
    (LinearMap.ker_eq_bot.mpr I.R_injective)

theorem R_eq_sum [Fintype J] (f : E) (v : M₀) : I.R f v = ∑ j, b.repr f j • I.R (b j) v := by
  conv_lhs => rw [← b.sum_repr f, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply]

/-- The monomials in the hatted generators on the vectors of a basis of the bottom. -/
def hatVec (p : J × Idx₂ N) : M := I.R (b p.1) (D₀.hatState p.2.1 p.2.2)

theorem hatVec_li (hF : D₀.Free) : LinearIndependent ℂ (I.hatVec b) :=
  I.R_li b (Data.hat_li hF)

theorem hatVec_mem (p : J × Idx₂ N) : I.hatVec b p ∈ I.hatX :=
  I.R_mem_hatX _ (D₀.hatState_mem _ _)

/-- The monomials on the bottom span. -/
theorem inert_hatVec [Finite J] : inert (I.hatVec b) = I.hatX := by
  cases nonempty_fintype J
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun f => ?_)
  · rintro _ ⟨p, rfl⟩
    exact I.hatVec_mem b p
  · rintro _ ⟨v, hv, rfl⟩
    rw [I.R_eq_sum b]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    change v ∈ (inert (I.hatVec b)).comap (I.R (b j))
    refine Submodule.span_le.mpr ?_ hv
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(j, i), rfl⟩

/-- The part of the differential of the character commutes with `R f`. -/
theorem Pt_R (σ : Fin N → ℕ) (f : E) (v : M₀) : D.Pt 1 σ (I.R f v) = I.R f (D₀.Pt 1 σ v) := by
  simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, I.R_c]

theorem Pt_mem_hatX (hF : D₀.Free) (σ : Fin N → ℕ) {y : M} (hy : y ∈ I.hatX) :
    D.Pt 1 σ y ∈ I.hatX := by
  simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  rw [← I.ι_c]
  exact Submodule.smul_mem _ _ (I.mode_mem_hatX hF (D₀.c_mem_hatSpan hF r s) _ hy)

theorem Q_zero_mem_hatX (hF : D₀.Free) {y : M} (hy : y ∈ I.hatX) : D.Q 0 y ∈ I.hatX := by
  have h : D.Q 0 y = D.Q 1 y - D.Pt 1 (fun _ => 0) y := by
    rw [← D.Qt_zero_shift 1, Qt, LinearMap.add_apply, add_sub_cancel_right]
  rw [h]
  exact Submodule.sub_mem _ (I.Q_mem_hatX hF hy) (I.Pt_mem_hatX hF _ hy)

/-- **The differential preserves the span of the hatted monomials on the bottom.** -/
theorem Qt_mem_hatX (hF : D₀.Free) (σ : Fin N → ℕ) {y : M} (hy : y ∈ I.hatX) :
    D.Qt 1 σ y ∈ I.hatX := by
  rw [Qt, LinearMap.add_apply]
  exact Submodule.add_mem _ (I.Q_zero_mem_hatX hF hy) (I.Pt_mem_hatX hF σ hy)

theorem R_slotUt (σ : Fin N → ℕ) (f : E) (l : Slot N) (v : M₀) :
    I.R f (D₀.slotUt 1 σ l v) = D.slotUt 1 σ l (I.R f v) := by
  rw [D₀.slotUt_eq, D.slotUt_eq, LinearMap.add_apply, LinearMap.add_apply, map_add, I.R_slotU,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, Module.End.one_apply,
    Module.End.one_apply]

/-- The operators `(Q b)ᵏ b^ε` of the slots commute with `R f`. -/
theorem R_pairOp (σ : Fin N → ℕ) (f : E) (l : Slot N) (t : ℕ × Fin 2) (v : M₀) :
    I.R f (pairOp (D₀.slotUt 1 σ) (slotB W₀ D₀.gen₁) l t v) =
      pairOp (D.slotUt 1 σ) (slotB W D.gen₁) l t (I.R f v) := by
  rw [pairOp, pairOp, End.mul_apply, End.mul_apply, I.R_pow f (I.R_slotUt σ f l),
    I.R_pow f (I.R_slotB f l)]

theorem vec_hatVec (σ : Fin N → ℕ) (κ : Slot N →₀ ℕ × Fin 2) (p : J × Idx₂ N) :
    vec (pairOp (D.slotUt 1 σ) (slotB W D.gen₁)) (I.hatVec b) (κ, p) =
      I.R (b p.1) (vec (pairOp (D₀.slotUt 1 σ) (slotB W₀ D₀.gen₁))
        (fun j : Idx₂ N => D₀.hatState j.1 j.2) (κ, p.2)) := by
  rw [vec, vec, hatVec, I.R_sprod (b p.1) (I.R_pairOp σ (b p.1))]

/-- **The Koszul structure of the first elimination** on the complex of the induced module. -/
theorem hypX [Finite J] (hF : D₀.Free) (σ : Fin N → ℕ) : Hyp Rule.oddToEven (D.Qt 1 σ)
    (pairOp (D.slotUt 1 σ) (slotB W D.gen₁)) (I.hatVec b) where
  QQ := D.Qt_sq 1 σ
  G0 := pairOp_zero _ _
  QG l t y _ := pairOp_QG (D.Qt 1 σ) (D.Qt_slotUt 1 σ) (D.Qt_slotB 1 σ) l t y
  QS p := by
    rw [I.inert_hatVec b]
    exact I.Qt_mem_hatX hF σ (I.hatVec_mem b p)
  li := by
    have h1 := I.R_li b (D₀.hypt 1 σ hF).li
    have h2 : Function.Injective fun q : (Slot N →₀ ℕ × Fin 2) × (J × Idx₂ N) =>
        ((q.2.1, (q.1, q.2.2)) : J × ((Slot N →₀ ℕ × Fin 2) × Idx₂ N)) := fun q q' h => by
      obtain ⟨κ, j, i⟩ := q
      obtain ⟨κ', j', i'⟩ := q'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    have h3 : vec (pairOp (D.slotUt 1 σ) (slotB W D.gen₁)) (I.hatVec b) =
        (fun p : J × ((Slot N →₀ ℕ × Fin 2) × Idx₂ N) => I.R (b p.1)
          (vec (pairOp (D₀.slotUt 1 σ) (slotB W₀ D₀.gen₁))
            (fun j : Idx₂ N => D₀.hatState j.1 j.2) p.2)) ∘
          fun q : (Slot N →₀ ℕ × Fin 2) × (J × Idx₂ N) => (q.2.1, (q.1, q.2.2)) :=
      funext fun q => I.vec_hatVec b σ q.1 q.2
    rw [h3]
    exact h1.comp _ h2

/-- The Koszul vectors span the complex. -/
theorem total_hatVec [Finite J] (hF : D₀.Free) (σ : Fin N → ℕ) :
    total (pairOp (D.slotUt 1 σ) (slotB W D.gen₁)) (I.hatVec b) = I.space := by
  cases nonempty_fintype J
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨⟨κ, p⟩, rfl⟩
    rw [I.vec_hatVec]
    exact I.R_mem_space _ _
  · rintro _ ⟨t, rfl⟩
    induction t with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul f v =>
      rw [TensorProduct.lift.tmul, I.R_eq_sum b]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      change v ∈ (total (pairOp (D.slotUt 1 σ) (slotB W D.gen₁)) (I.hatVec b)).comap (I.R (b j))
      refine Submodule.span_le.mpr ?_ (D₀.totalt_eq_top 1 σ hF v)
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(i.1, (j, i.2)), I.vec_hatVec b σ i.1 (j, i.2)⟩

end Basis

/-! ## §2  The cohomology in ghost number zero -/

/-- **The vectors of ghost number zero of the hatted span of the module are even**, if the bottom
is. -/
theorem even_of_Gh (heven : ∀ f, I.bot f ∈ W.parity 0) {y : M} (hy : y ∈ I.hatX) (hg : D.Gh y = 0) :
    y ∈ W.parity 0 := by
  -- the parity of a word is the parity of its ghost number
  have h1 : ∀ (f : E) (w : List (Sp N × ℕ)), ∃ g : ℕ, I.R f (st W₀ D₀.gen₂ w) ∈
      End.eigenspace D.Gh (g : ℂ) ⊓ W.parity (g : ZMod 2) := by
    intro f w
    induction w with
    | nil =>
      refine ⟨0, End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · rw [st_nil, I.Gh_R, Nat.cast_zero, zero_smul, D₀.Gh_vacuum, map_zero]
      · rw [Nat.cast_zero]
        exact heven f
    | cons x w ih =>
      obtain ⟨g, h2, h3⟩ := ih
      by_cases h0 : D.gen₂ x.1 = 0
      · refine ⟨0, ?_⟩
        rw [st_cons, I.R_op, op, h0, map_zero, mode_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
      · have h4 : spPar x.1 = (ghSp x : ZMod 2) := by
          obtain ⟨u, n⟩ := x
          cases u with
          | e γ => exact absurd rfl h0
          | b γ => exact absurd rfl h0
          | x γ => simp [spPar, ghSp]
          | c γ => simp [spPar, ghSp]
          | p d => simp [spPar, ghSp]
        refine ⟨g + ghSp x, End.mem_eigenspace_iff.mpr ?_, ?_⟩
        · rw [st_cons, I.R_op, (D.shift_Gh_op x).apply_eigen (End.mem_eigenspace_iff.mp h2)]
          push_cast
          rfl
        · rw [st_cons, I.R_op, op, Nat.cast_add, ← h4, add_comm]
          exact W.parity_mode _ (D.gen₂_par x.1) _ h3 _
  have h2 : y ∈ ⨆ g : ℕ, End.eigenspace D.Gh (g : ℂ) ⊓ W.parity (g : ZMod 2) := by
    refine I.hatX_induction (C := fun y => y ∈ ⨆ g : ℕ, End.eigenspace D.Gh (g : ℂ) ⊓
      W.parity (g : ZMod 2)) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun f w => ?_)
      (fun c _ => Submodule.smul_mem _ c) hy
    obtain ⟨g, hg⟩ := h1 f w
    exact Submodule.mem_iSup_of_mem g hg
  obtain ⟨t, u, hu, rfl⟩ := GradedCount.exists_sum h2
  have h3 := GradedCount.mem_of_sum_mem (E := D.Gh) (c := fun d : ℕ => (d : ℂ)) Nat.cast_injective
    (S := LinearMap.ker D.Gh) (fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hx, map_zero]) t u (fun d _ => End.mem_eigenspace_iff.mp (hu d).1) hg
  refine Submodule.sum_mem _ fun d hd => ?_
  by_cases hd0 : d = 0
  · have h4 := (hu d).2
    rwa [hd0, Nat.cast_zero, ← hd0] at h4
  · have h4 : D.Gh (u d) = 0 := h3 d hd
    rw [End.mem_eigenspace_iff.mp (hu d).1] at h4
    rw [(smul_eq_zero.mp h4).resolve_left (Nat.cast_ne_zero.mpr hd0)]
    exact Submodule.zero_mem _

/-- The states of ghost number zero in the hatted span of the algebra are even. -/
theorem _root_.VOA.DSSln.Data.even_of_Gh (D₀ : Data W₀ N ℓ) {a : M₀} (ha : a ∈ D₀.hatSpan)
    (h : D₀.Gh a = 0) : a ∈ W₀.parity 0 :=
  D₀.self.even_of_Gh (fun f => (W₀.parity 0).smul_mem f W₀.vacuum_parity) (by rwa [D₀.self_hatX]) h

variable (σ : Fin N → ℕ)

/-- The closed vectors of ghost number zero of the complex. -/
def closedX : Submodule ℂ M := I.space ⊓ (LinearMap.ker (D.Qt 1 σ) ⊓ LinearMap.ker D.Gh)

/-- The exact vectors of ghost number zero of the complex. -/
def exactX : Submodule ℂ M := I.space.map (D.Qt 1 σ) ⊓ LinearMap.ker D.Gh

/-- **The reduction of the induced module**: the cohomology of its complex in ghost number zero. -/
def CohX : Type _ := I.closedX σ ⧸ (I.exactX σ).comap (I.closedX σ).subtype

instance : AddCommGroup (I.CohX σ) :=
  inferInstanceAs (AddCommGroup (I.closedX σ ⧸ (I.exactX σ).comap (I.closedX σ).subtype))

instance : Module ℂ (I.CohX σ) :=
  inferInstanceAs (Module ℂ (I.closedX σ ⧸ (I.exactX σ).comap (I.closedX σ).subtype))

/-- The class of a closed vector of ghost number zero. -/
def cohMk : I.closedX σ →ₗ[ℂ] I.CohX σ := ((I.exactX σ).comap (I.closedX σ).subtype).mkQ

/-- The closed vectors of ghost number zero in the span of the hatted monomials on the bottom. -/
def hatClosedX : Submodule ℂ M := I.hatX ⊓ (LinearMap.ker (D.Qt 1 σ) ⊓ LinearMap.ker D.Gh)

theorem hatClosedX_le : I.hatClosedX σ ≤ I.closedX σ := inf_le_inf_right _ I.hatX_le_space

theorem Gh_mem_space {y : M} (hy : y ∈ I.space) : D.Gh y ∈ I.space := by
  obtain ⟨t, rfl⟩ := hy
  induction t with
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | tmul f v => rw [TensorProduct.lift.tmul, I.Gh_R]; exact I.R_mem_space _ _

/-- The ghost numbers in the span of the hatted monomials on the bottom are not negative. -/
theorem hatX_le_ghost : I.hatX ≤ ⨆ g : ℕ, I.hatX ⊓ End.eigenspace D.Gh (g : ℂ) := by
  refine iSup_le fun f => ?_
  rintro _ ⟨v, hv, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun v => I.R f v ∈ _) (D₀.hatSpan_le_ghost hv)
    (fun g x hx => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy
  refine Submodule.mem_iSup_of_mem g ⟨I.R_mem_hatX f hx.1, End.mem_eigenspace_iff.mpr ?_⟩
  rw [I.Gh_R, End.mem_eigenspace_iff.mp hx.2, map_smul]

/-- The ghost number is diagonalizable on the complex. -/
theorem space_ghost (hgh : ⨆ g : ℤ, End.eigenspace D₀.Gh (g : ℂ) = ⊤) (y : I.space) :
    y ∈ ⨆ g : ℤ, End.eigenspace (D.Gh.restrict fun _ h => I.Gh_mem_space h) (g : ℂ) := by
  obtain ⟨y, t, rfl⟩ := y
  induction t with
  | add x y hx hy =>
    have h := Submodule.add_mem _ hx hy
    convert h using 1
    exact Subtype.ext (map_add _ x y)
  | tmul f v =>
    have hv : v ∈ ⨆ g : ℤ, End.eigenspace D₀.Gh (g : ℂ) := hgh ▸ Submodule.mem_top
    let φ : M₀ →ₗ[ℂ] I.space := LinearMap.codRestrict I.space (I.R f) (I.R_mem_space f)
    have h : φ v ∈ ⨆ g : ℤ, End.eigenspace (D.Gh.restrict fun _ h => I.Gh_mem_space h) (g : ℂ) := by
      refine Submodule.iSup_induction _ (motive := fun v => φ v ∈ _) hv (fun g x hx => ?_)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy
      refine Submodule.mem_iSup_of_mem g (End.mem_eigenspace_iff.mpr (Subtype.ext ?_))
      change D.Gh (I.R f x) = (g : ℂ) • I.R f x
      rw [I.Gh_R, End.mem_eigenspace_iff.mp hx, map_smul]
    have e : (⟨TensorProduct.lift I.R (f ⊗ₜ v), f ⊗ₜ v, rfl⟩ : I.space) = φ v :=
      Subtype.ext (TensorProduct.lift.tmul f v)
    exact e ▸ h

section Elimination

variable [FiniteDimensional ℂ E] (hF : D₀.Free)

include hF

/-- **The differential preserves the complex.** -/
theorem Q_mem_space {y : M} (hy : y ∈ I.space) : D.Qt 1 σ y ∈ I.space := by
  rw [← I.total_hatVec (Module.finBasis ℂ E) hF σ] at hy ⊢
  exact Q_mem_total (I.hypX (Module.finBasis ℂ E) hF σ) hy

/-- **Every closed vector of ghost number zero** is a closed vector in the span of the hatted
monomials on the bottom, plus an exact vector. -/
theorem exists_hat_repX {z : M} (hz : z ∈ I.closedX σ) :
    ∃ w ∈ I.hatClosedX σ, ∃ y ∈ I.space, z - w = D.Qt 1 σ y := by
  obtain ⟨w, hw, -, y, hy, h⟩ := closed_decomp (I.hypX (Module.finBasis ℂ E) hF σ)
    (z := z) (by rw [I.total_hatVec _ hF σ]; exact hz.1) hz.2.1
  rw [I.inert_hatVec] at hw
  rw [I.total_hatVec _ hF σ] at hy
  obtain ⟨w₀, hw₀, h1, h2, h3⟩ := exists_closed_rep
    (fun y => LinearMap.congr_fun (D.Qt_sq 1 σ) y) (D.shift_Gh_Qt 1 σ)
    (fun _ h => I.Gh_mem_space h) (fun _ h => I.Q_mem_space σ hF h)
    (I.space_ghost (D₀.iSup_ghost hF)) I.hatX_le_space I.hatX_le_ghost hz.1 hz.2.1 hz.2.2 hw hy h
  exact ⟨w₀, ⟨hw₀, h1, h2⟩, h3⟩

/-- **An exact vector of ghost number zero in the span of the hatted monomials on the bottom
vanishes.** -/
theorem hat_exactX {w y : M} (hw : w ∈ I.hatX) (hg : D.Gh w = 0) (hy : y ∈ I.space)
    (h : w = D.Qt 1 σ y) : w = 0 := by
  obtain ⟨t, ht, e⟩ := exact_inert (I.hypX (Module.finBasis ℂ E) hF σ)
    (by rw [I.inert_hatVec]; exact hw) (by rw [I.total_hatVec _ hF σ]; exact hy) h
  rw [I.inert_hatVec] at ht
  exact eq_zero_of_exact_rep (D.shift_Gh_Qt 1 σ) I.hatX_le_ghost hg ht e

/-- **The reduction is the space of the closed vectors of ghost number zero in the span of the
hatted monomials on the bottom.** -/
def hatCohX : I.hatClosedX σ ≃ₗ[ℂ] I.CohX σ :=
  LinearEquiv.ofBijective ((I.cohMk σ).comp (Submodule.inclusion (I.hatClosedX_le σ))) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have h : (w : M) ∈ I.exactX σ := (Submodule.Quotient.mk_eq_zero
        ((I.exactX σ).comap (I.closedX σ).subtype)).mp (LinearMap.mem_ker.mp hw)
      obtain ⟨⟨y, hy, e⟩, -⟩ := h
      exact Subtype.ext (I.hat_exactX σ hF w.2.1 w.2.2.2 hy e.symm)
    · intro x
      obtain ⟨z, rfl⟩ := ((I.exactX σ).comap (I.closedX σ).subtype).mkQ_surjective x
      obtain ⟨w, hw, y, hy, h⟩ := I.exists_hat_repX σ hF z.2
      refine ⟨⟨w, hw⟩, ((Submodule.Quotient.eq _).mpr ?_).symm⟩
      refine ⟨⟨y, hy, h.symm⟩, ?_⟩
      change D.Gh ((z : M) - w) = 0
      rw [map_sub, LinearMap.mem_ker.mp z.2.2.2, LinearMap.mem_ker.mp hw.2.2, sub_zero])

theorem hatCohX_apply (w : I.hatClosedX σ) :
    I.hatCohX σ hF w = I.cohMk σ ⟨w.1, I.hatClosedX_le σ w.2⟩ := rfl

end Elimination

end Data.Induced

end

end VOA.DSSln
