/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.DSSlnGrading
import VOA.Examples.HeisenbergNFock

/-!
# The Miura map of the Drinfeld–Sokolov complex of `𝔰𝔩_N`

Let the complex of `𝔰𝔩_N` be freely generated (`DSSln.Data.Free`).  The *Miura map*
`DSSln.Data.miura` is the linear map from the complex to the Fock space of `N` bosons that, on
the span `hatSpan` of the monomials in the hatted generators, takes a monomial of depth zero —
a monomial in the creation modes of the sums of diagonal hatted currents `∑_{t ≤ i} Ĵ_tt` — to
the same monomial in the creation modes of the images of these sums, and the other monomials to
zero.  The image of `Ĵ_tt` is the boson `N − 1 − t` minus the mean of the bosons (`theta`).

On `hatSpan`, by the principal grading of `Examples.DSSlnGrading`:

* the Miura map kills every eigenvector of nonzero depth (`miura_eq_zero_of_eigen`), hence the
  modes of the hatted currents below the diagonal and of the ghosts `c`
  (`miura_shift_eq_zero`);
* it kills the image of the differential (`miura_Q`): the differential is the differential of
  the zero character, which preserves the depth and kills the monomials of depth zero, plus
  zero modes of ghosts, which raise the depth.

## Main declarations

* `DSSln.theta`, `thetaHd`, `oscθ`, `bpoly`, `oscθ_creation`, `oscθ_vacuum`, `oscθ_comm` — the
  bosons.
* `DSSln.Data.mode_mem_hatSpan`, `Q_mem_hatSpan` — the span of the hatted monomials is stable.
* `DSSln.muState`, `Data.hatBasis`, `Data.miura`, `miura_hatState` — **the Miura map.**
* `DSSln.Data.miura_eq_zero_of_eigen`, `miura_shift_eq_zero`, `miura_Q` — what it kills.
-/

namespace VOA.DSSln

open Module (End)
open RankedWords KoszulSlots NPCalc Sl2SemiInfinite HeisenbergN MvPolynomial

noncomputable section

variable {N : ℕ}

/-! ## §1  The bosons -/

/-- The coefficients of the image of the diagonal hatted current `Ĵ_tt`: the boson `N − 1 − t`,
minus the mean of the bosons. -/
def theta (t a : Fin N) : ℂ := (if a = Fin.rev t then 1 else 0) - 1 / N

/-- The coefficients of the image of the sum `∑_{t < m} Ĵ_tt` of diagonal hatted currents. -/
def thetaHd (m : ℕ) (a : Fin N) : ℂ := ∑ t : Fin N, if t.val < m then theta t a else 0

/-- The modes of the boson with coefficients `θ`, at level `κ`. -/
def oscθ (κ : ℂ) (θ : Fin N → ℂ) (m : ℤ) : End ℂ (FockN N) := ∑ a, θ a • oscN N κ a m

/-- The creation polynomial of the boson with coefficients `θ`, at depth `n`. -/
def bpoly (θ : Fin N → ℂ) (n : ℕ) : FockN N := ∑ a, θ a • X (n, a)

theorem oscθ_creation (κ : ℂ) (θ : Fin N → ℂ) (n : ℕ) (p : FockN N) :
    oscθ κ θ (-(n : ℤ) - 1) p = bpoly θ n * p := by
  simp only [oscθ, bpoly, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : (-(-(n : ℤ) - 1) - 1).toNat = n := by omega
  rw [oscN_apply_neg N κ a (by omega), e]

theorem oscθ_vacuum (κ : ℂ) (θ : Fin N → ℂ) {m : ℤ} (hm : 0 ≤ m) : oscθ κ θ m 1 = 0 := by
  simp only [oscθ, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (1 : FockN N) = vacuumN N from rfl, oscN_vacuum N κ a m hm, smul_zero]

theorem oscθ_mul (κ : ℂ) (θ₁ θ₂ : Fin N → ℂ) (m₁ m₂ : ℤ) :
    oscθ κ θ₁ m₁ * oscθ κ θ₂ m₂ =
      ∑ a, ∑ b, (θ₁ a * θ₂ b) • (oscN N κ a m₁ * oscN N κ b m₂) := by
  rw [oscθ, oscθ, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm]

/-- **The commutator of two modes of bosons.** -/
theorem oscθ_comm' (κ : ℂ) (θ θ' : Fin N → ℂ) (m n : ℤ) :
    oscθ κ θ m * oscθ κ θ' n - oscθ κ θ' n * oscθ κ θ m =
      (if m + n = 0 then (m : ℂ) * κ * ∑ a, θ a * θ' a else 0) • LinearMap.id := by
  rw [oscθ_mul, oscθ_mul,
    Finset.sum_comm (f := fun b a => (θ' b * θ a) • (oscN N κ b n * oscN N κ a m)),
    ← Finset.sum_sub_distrib]
  have e : ∀ a b : Fin N, (θ a * θ' b) • (oscN N κ a m * oscN N κ b n) -
      (θ' b * θ a) • (oscN N κ b n * oscN N κ a m) =
      ((θ a * θ' b) * (if a = b ∧ m + n = 0 then (m : ℂ) * κ else 0)) • LinearMap.id := by
    intro a b
    rw [mul_comm (θ' b) (θ a), ← smul_sub, oscN_comm, smul_smul]
  simp only [← Finset.sum_sub_distrib, e, ← Finset.sum_smul]
  congr 1
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a
      (fun b _ hb => by rw [ite_eq_right fun hh => hb hh.1.symm, mul_zero])
      (fun ha => absurd (Finset.mem_univ a) ha), ite_eq_left ⟨rfl, hmn⟩]
    ring
  · rw [ite_eq_right hmn]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right fun hh => hmn hh.2, mul_zero]

theorem oscθ_comm (κ : ℂ) (θ θ' : Fin N → ℂ) (m n : ℤ) (p : FockN N) :
    oscθ κ θ m (oscθ κ θ' n p) = oscθ κ θ' n (oscθ κ θ m p) +
      (if m + n = 0 then (m : ℂ) * κ * ∑ a, θ a * θ' a else 0) • p := by
  have h := LinearMap.congr_fun (oscθ_comm' κ θ θ' m n) p
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at h
  exact sub_eq_iff_eq_add'.mp h

/-- The image of a monomial in the hatted generators: the product of the creation polynomials of
its letters if it has depth zero, and zero otherwise. -/
def muState (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) : FockN N :=
  if hatDepth κ₂ ω = 0 then
    ∏ l ∈ κ₂.support, bpoly (thetaHd ((ofLex l).1.i.val + 1)) (ofLex l).2 ^ (κ₂ l).1
  else 0

/-- A monomial of depth zero has no ghosts, no generators of the diagonals, and only generators
of the roots of height one. -/
theorem hatDepth_eq_zero {κ₂ : Slot N →₀ ℕ × Fin 2} {ω : Slot3 N →₀ ℕ}
    (h : hatDepth κ₂ ω = 0) :
    ω = 0 ∧ ∀ l ∈ κ₂.support, (κ₂ l).2 = 0 ∧ (κ₂ l).1 * ((ofLex l).1.ht - 1) = 0 := by
  rw [hatDepth, Nat.add_eq_zero_iff, pairRank, powRank, Finset.sum_eq_zero_iff,
    Finset.sum_eq_zero_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    have e := h2 ν hν
    have hne := Finsupp.mem_support_iff.mp hν
    rw [rkP, depthSp, Nat.mul_eq_zero] at e
    rcases e with e | e
    · exact hne e
    · omega
  · have e := h1 l hl
    rw [Nat.add_eq_zero_iff] at e
    obtain ⟨e1, e2⟩ := e
    refine ⟨?_, ?_⟩
    · have hpos := (ofLex l).1.ht_pos
      rw [rkC, depthSp, Nat.mul_eq_zero] at e2
      rcases e2 with e2 | e2
      · exact Fin.ext e2
      · omega
    · rwa [rkX, depthSp] at e1

/-! ## §2  The span of the hatted monomials -/

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {ℓ : ℂ}
  (D : Data W N ℓ)

theorem hatState_mem (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.hatState κ₂ ω ∈ D.hatSpan :=
  Submodule.subset_span ⟨(κ₂, ω), rfl⟩

section Stable

variable (hF : D.Free)

include hF in
/-- **The modes of the vectors of the span of the hatted monomials preserve it.** -/
theorem mode_mem_hatSpan {u v : M} (hu : u ∈ D.hatSpan) (hv : v ∈ D.hatSpan) (m : ℤ) :
    mode (W.Y u) m v ∈ D.hatSpan := by
  obtain ⟨ρ, hρ⟩ := Data.hatSpan_eq_iSup hu
  obtain ⟨σ, hσ⟩ := Data.hatSpan_eq_iSup hv
  exact Data.F₂_le_hatSpan hF _ (mode_mem_F (D.gens₂ hF.trace) hρ hσ m)

include hF in
theorem gen₂_mem_hatSpan (s : Sp N) : D.gen₂ s ∈ D.hatSpan :=
  Data.F₂_le_hatSpan hF _ (gen_mem_F s)

include hF in
theorem Jhat_mem_hatSpan {r s : Fin N} (hsr : s ≤ r) : D.Jhat r s ∈ D.hatSpan :=
  Submodule.span_le.mpr (by
    rintro _ ⟨u, -, rfl⟩
    exact D.gen₂_mem_hatSpan hF u) (D.Jhat_mem_span hF.trace hsr)

include hF in
theorem c_mem_hatSpan (a b : Fin N) : D.c a b ∈ D.hatSpan := by
  by_cases h : a < b
  · exact D.gen₂_mem_hatSpan hF (Sp.c (LRoot.mk' a b h))
  · rw [D.c_of_not_lt h]
    exact Submodule.zero_mem _

include hF in
theorem Qc_mem_hatSpan {v : M} (hv : v ∈ D.hatSpan) : D.Qc v ∈ D.hatSpan :=
  D.mode_mem_hatSpan hF (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (D.c_mem_hatSpan hF r s)) hv 0

include hF in
theorem Q_zero_mem_hatSpan {v : M} (hv : v ∈ D.hatSpan) : D.Q 0 v ∈ D.hatSpan := by
  have h : D.Q 0 v = D.Q 1 v - D.Qc v := by
    rw [D.Q_one_eq, LinearMap.add_apply, add_sub_cancel_right]
  rw [h]
  exact Submodule.sub_mem _ (Data.Q_mem_hatSpan hF hv) (D.Qc_mem_hatSpan hF hv)

end Stable

theorem Dρ_mem_hatSpan {v : M} (hv : v ∈ D.hatSpan) : D.Dρ v ∈ D.hatSpan := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    rw [D.Dρ_hatState]
    exact Submodule.smul_mem _ _ (D.hatState_mem j.1 j.2)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The differential of the zero character commutes with the modes of a sum of diagonal hatted
currents. -/
theorem Q_zero_comm_hd (m' : ℕ) (n : ℤ) (x : M) :
    D.Q 0 (mode (W.Y (hd D.Jhat 0 m')) n x) = mode (W.Y (hd D.Jhat 0 m')) n (D.Q 0 x) := by
  rw [hd, map_sum, mode_finset_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, mode_finset_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : r.val = s.val + 0 ∧ s.val < m'
  · have hrs : r = s := Fin.ext (by omega)
    subst hrs
    rw [ite_eq_left h]
    exact D.Q_zero_comm_diag r n x
  · rw [ite_eq_right h, map_zero, mode_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]

/-- **The differential of the zero character kills the monomials of depth zero.** -/
theorem Q_zero_hatState {κ₂ : Slot N →₀ ℕ × Fin 2} {ω : Slot3 N →₀ ℕ}
    (h : hatDepth κ₂ ω = 0) : D.Q 0 (D.hatState κ₂ ω) = 0 := by
  obtain ⟨rfl, hκ⟩ := hatDepth_eq_zero h
  rw [hatState, sprod_zero, Module.End.one_apply, sprod]
  rw [comm_list_prod (D.Q 0) (fun l => pairOp (slotX W D.gen₂) (slotC W D.gen₂) l (κ₂ l)) _
    (fun l hl y => ?_) W.vacuum, D.Q_zero_vacuum, map_zero]
  obtain ⟨h1, h2⟩ := hκ l ((Finset.mem_sort _).mp hl)
  change D.Q 0 ((slotX W D.gen₂ l ^ (κ₂ l).1 * slotC W D.gen₂ l ^ (κ₂ l).2.val) y) =
    (slotX W D.gen₂ l ^ (κ₂ l).1 * slotC W D.gen₂ l ^ (κ₂ l).2.val) (D.Q 0 y)
  rw [h1, Fin.val_zero, pow_zero, mul_one]
  rcases Nat.mul_eq_zero.mp h2 with h3 | h3
  · rw [h3, pow_zero]
    rfl
  · refine comm_pow (D.Q 0) _ (fun z => ?_) _ y
    have e : D.gen₂ (Sp.x (ofLex l).1) = hd D.Jhat 0 ((ofLex l).1.i.val + 1) := by
      change hd D.Jhat ((ofLex l).1.ht - 1) _ = _
      rw [h3]
    change D.Q 0 (mode (W.Y (D.gen₂ (Sp.x (ofLex l).1))) _ z) =
      mode (W.Y (D.gen₂ (Sp.x (ofLex l).1))) _ (D.Q 0 z)
    rw [e]
    exact D.Q_zero_comm_hd _ _ z

/-! ## §3  The Miura map -/

/-- The basis of the span of the hatted monomials. -/
def hatBasis (hF : D.Free) : Module.Basis (Idx₂ N) ℂ D.hatSpan :=
  Module.Basis.span (D.hat_li hF)

theorem hatBasis_apply (hF : D.Free) (j : Idx₂ N) :
    (D.hatBasis hF j : M) = D.hatState j.1 j.2 :=
  congrArg Subtype.val (Module.Basis.span_apply (D.hat_li hF) j)

/-- A complement of the span of the hatted monomials. -/
def hatCompl : Submodule ℂ M := (Submodule.exists_isCompl D.hatSpan).choose

theorem hatCompl_spec : IsCompl D.hatSpan D.hatCompl :=
  (Submodule.exists_isCompl D.hatSpan).choose_spec

/-- **The Miura map**: on the span of the hatted monomials, the monomials of depth zero go to the
same monomials in the bosons, and the others to zero. -/
def miura (hF : D.Free) : M →ₗ[ℂ] FockN N :=
  ((D.hatBasis hF).constr ℂ fun j => muState j.1 j.2) ∘ₗ
    D.hatSpan.projectionOnto D.hatCompl D.hatCompl_spec

theorem miura_mem (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) :
    D.miura hF v = (D.hatBasis hF).constr ℂ (fun j => muState j.1 j.2) ⟨v, hv⟩ := by
  rw [miura, LinearMap.comp_apply]
  congr 1
  exact Submodule.projectionOnto_apply_left D.hatCompl_spec ⟨v, hv⟩

theorem miura_hatState (hF : D.Free) (κ₂ : Slot N →₀ ℕ × Fin 2) (ω : Slot3 N →₀ ℕ) :
    D.miura hF (D.hatState κ₂ ω) = muState κ₂ ω := by
  rw [D.miura_mem hF (D.hatState_mem κ₂ ω)]
  have e : (⟨D.hatState κ₂ ω, D.hatState_mem κ₂ ω⟩ : D.hatSpan) = D.hatBasis hF (κ₂, ω) :=
    Subtype.ext (D.hatBasis_apply hF (κ₂, ω)).symm
  rw [e, Module.Basis.constr_basis]

/-- The grading is diagonal in the coordinates of the basis. -/
theorem repr_Dρ (hF : D.Free) (x : D.hatSpan) (j : Idx₂ N) :
    (D.hatBasis hF).repr ⟨D.Dρ x, D.Dρ_mem_hatSpan x.2⟩ j =
      (hatDepth j.1 j.2 : ℂ) * (D.hatBasis hF).repr x j := by
  let DH : D.hatSpan →ₗ[ℂ] D.hatSpan := D.Dρ.restrict fun v hv => D.Dρ_mem_hatSpan hv
  have key : ((D.hatBasis hF).coord j).comp DH =
      (hatDepth j.1 j.2 : ℂ) • (D.hatBasis hF).coord j := by
    refine (D.hatBasis hF).ext fun i => ?_
    have e : DH (D.hatBasis hF i) = (hatDepth i.1 i.2 : ℂ) • D.hatBasis hF i := by
      refine Subtype.ext ?_
      change D.Dρ (D.hatBasis hF i : M) = _
      rw [D.hatBasis_apply, D.Dρ_hatState, Submodule.coe_smul, D.hatBasis_apply]
    rw [LinearMap.comp_apply, e, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    by_cases hij : i = j
    · subst hij
      rfl
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij), smul_zero, smul_zero]
  exact LinearMap.congr_fun key x

/-- **The Miura map kills the eigenvectors of nonzero depth** in the span of the hatted
monomials. -/
theorem miura_eq_zero_of_eigen (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) {δ : ℂ}
    (hδ : δ ≠ 0) (he : D.Dρ v = δ • v) : D.miura hF v = 0 := by
  have hc : ∀ j, ((hatDepth j.1 j.2 : ℂ) - δ) * (D.hatBasis hF).repr ⟨v, hv⟩ j = 0 := by
    intro j
    have h1 := D.repr_Dρ hF ⟨v, hv⟩ j
    have e : (⟨D.Dρ v, D.Dρ_mem_hatSpan hv⟩ : D.hatSpan) = δ • ⟨v, hv⟩ := Subtype.ext he
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [sub_mul, ← h1, sub_self]
  rw [D.miura_mem hF hv, Module.Basis.constr_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hd : hatDepth j.1 j.2 = 0
  · have h2 := hc j
    rw [hd, Nat.cast_zero, zero_sub, neg_mul, neg_eq_zero, mul_eq_zero] at h2
    rw [h2.resolve_left hδ, zero_smul]
  · rw [muState, ite_eq_right hd, smul_zero]

/-- **The Miura map kills the images of an operator that raises the depth**, on the span of the
hatted monomials. -/
theorem miura_shift_eq_zero (hF : D.Free) {A : End ℂ M} {d : ℕ} (hd : 1 ≤ d)
    (hA : Shift D.Dρ A d) (hAmem : ∀ v ∈ D.hatSpan, A v ∈ D.hatSpan) {v : M}
    (hv : v ∈ D.hatSpan) : D.miura hF (A v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    refine D.miura_eq_zero_of_eigen hF (hAmem _ (D.hatState_mem j.1 j.2))
      (δ := ((hatDepth j.1 j.2 + d : ℕ) : ℂ)) (Nat.cast_ne_zero.mpr (by omega)) ?_
    rw [hA.apply_eigen (D.Dρ_hatState j.1 j.2)]
    push_cast
    rfl
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, map_smul, hy, smul_zero]

/-- **The Miura map kills the image of the differential** on the span of the hatted monomials. -/
theorem miura_Q (hF : D.Free) {v : M} (hv : v ∈ D.hatSpan) : D.miura hF (D.Q 1 v) = 0 := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    have hmem := D.hatState_mem j.1 j.2
    rw [D.Q_one_eq, LinearMap.add_apply, map_add]
    have h2 : D.miura hF (D.Qc (D.hatState j.1 j.2)) = 0 :=
      D.miura_shift_eq_zero hF le_rfl (D.shift_Qc.congr Nat.cast_one.symm)
        (fun v hv => D.Qc_mem_hatSpan hF hv) hmem
    rw [h2, add_zero]
    by_cases hd : hatDepth j.1 j.2 = 0
    · rw [D.Q_zero_hatState hd, map_zero]
    · refine D.miura_eq_zero_of_eigen hF (D.Q_zero_mem_hatSpan hF hmem)
        (δ := (hatDepth j.1 j.2 : ℂ)) (Nat.cast_ne_zero.mpr hd) ?_
      rw [D.shift_Q_zero.apply_eigen (D.Dρ_hatState j.1 j.2), add_zero]
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, map_smul, hy, smul_zero]

end Data

end

end VOA.DSSln
