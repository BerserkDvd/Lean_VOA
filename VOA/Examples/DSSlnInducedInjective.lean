/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnReductionGeneration

/-!
# The Miura map of an induced module is injective at an irrational level

Let `I` be an induced module of the complex of `𝔰𝔩_N` with a finite-dimensional bottom, on which the
stress tensor of the currents is a scalar, whose weights are integral up to a common constant, and
in which the vectors killed by the strictly upper triangular matrices are the multiples of one
highest weight vector.

**Theorem** (`Induced.eq_zero_of_miuraX`).  At an irrational level the Miura map of the module is
injective on the closed vectors of ghost number zero in the hatted span, for every shift of the
principal character.

**Proof.**  The part of the character raises the depth, so the component of lowest depth of a closed
vector is closed for the zero character `Q₀`.  It is enough to show that a `Q₀`-closed vector `y` of
ghost number zero has the depth of the highest weight vector (`Induced.depth_zero_of_closed`): there
the Miura map is injective.  On `y` the energy is given by the Sugawara vector of the diagonal
hatted currents, since the difference of the two vectors is exact (`Induced.om_eq_sugC`).  If the
positive modes of these currents kill `y`, then `2κ` times the energy is the value of a quadratic
form on an integral weight, up to a constant, and the energy is that of the bottom plus a natural
number `h`; so `h = 0` at an irrational level `κ`.  Then `y` lies in the bottom
(`Induced.exists_bot`), and `Q₀ y = 0` means that it is a multiple of the highest weight vector
(`Induced.upper_eq_zero_of_closed`).

## Main declarations

* `Induced.hat_exact_zero`, `Induced.om_eq_sugC`.
* `Induced.Q_zero_bot`, `Induced.upper_eq_zero_of_closed`, `Induced.exists_bot`.
* `Induced.hatX_le_wt`, `Induced.hatX_le_quadA`, `Induced.quadA_eq`.
* `Induced.depth_zero_of_weight`, `Induced.depth_zero_of_closed`,
  `Induced.eq_zero_of_miuraX_depth_zero`, **`Induced.eq_zero_of_miuraX`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc HeisenbergN MvPolynomial Miura
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {S₀ : M₀} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §1  The energy of the closed vectors -/

section Energy

theorem ι_sugC : I.ι D₀.sugC = D.sugC := by
  simp only [sugC, map_smul, map_sub, map_sum, I.ι_mode, I.ι_Jhat, I.ι_T]

variable [FiniteDimensional ℂ E] (hF : D₀.Free)

include hF

/-- **An exact vector for the zero character** of ghost number zero in the hatted span vanishes: it
is exact for the principal character with a large shift, which does not see the vector. -/
theorem hat_exact_zero {w y : M} (hw : w ∈ I.hatX) (hg : D.Gh w = 0) (hy : y ∈ I.space)
    (h : w = D.Q 0 y) : w = 0 := by
  have h1 : ∀ p : Fin N × Fin N, ∃ K : ℕ, ∀ n : ℤ, (K : ℤ) ≤ n → mode (W.Y (D.c p.1 p.2)) n y = 0 :=
    fun p => by
      obtain ⟨K, hK⟩ := W.regularity (D.c p.1 p.2) y
      exact ⟨K.toNat, fun n hn => hK n (by omega)⟩
  choose K hK using h1
  refine I.hat_exactX (fun _ => Finset.univ.sup K) hF hw hg hy ?_
  rw [h, Qt_apply]
  symm
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  rw [hK (r, s) _ (by exact_mod_cast Finset.le_sup (f := K) (Finset.mem_univ (r, s))), smul_zero]

/-- **The energy of a closed vector** for the zero character, of ghost number zero in the hatted
span: it is given by the Sugawara vector of the diagonal hatted currents. -/
theorem om_eq_sugC (hS : D₀.Stress S₀) {e₀ : ℂ}
    (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f) (hκ : ℓ + N ≠ 0) {y : M}
    (hy : y ∈ I.hatX)
    (hg : D.Gh y = 0) (hQ : D.Q 0 y = 0) :
    mode (W.Y (D.om (I.ι S₀))) 1 y = mode (W.Y D.sugC) 1 y := by
  obtain ⟨c, z, h⟩ := hS.om_eq hF hκ
  have h1 : mode (W.Y (D.Q 0 (I.ι z))) 1 y = D.Q 0 (mode (W.Y (I.ι z)) 1 y) := by
    obtain ⟨a₀, h₀, a₁, h₁, hz⟩ := (BRST.parGrading W).exists_parity_decomp (I.ι z)
    have e₀ := D.Q_mode_even 0 h₀ y 1
    have e₁ := D.Q_mode_odd 0 h₁ y 1
    rw [hQ, map_zero, add_zero] at e₀
    rw [hQ, map_zero, sub_zero] at e₁
    rw [← hz, map_add, map_add, mode_add, LinearMap.add_apply, ← e₀, ← e₁, map_add, mode_add,
      LinearMap.add_apply, map_add]
  have hom : I.ι (D₀.om S₀) = D.om (I.ι S₀) := by
    have h2 : ∀ r s, I.ι (D₀.B r s (D₀.H.T (D₀.c r s))) = D.B r s (D.H.T (D.c r s)) := fun r s => by
      rw [B, I.ι_mode, I.ι_b, I.ι_T, I.ι_c]
    simp only [om, Gst, map_add, map_neg, map_sum, h2]
  have h2 : mode (W.Y (D.om (I.ι S₀))) 1 y - mode (W.Y D.sugC) 1 y =
      D.Q 0 (mode (W.Y (I.ι z)) 1 y) := by
    rw [← hom, h]
    simp only [map_add, map_smul, I.ι_vacuum, I.ι_sugC, I.ι_Q, mode_add, mode_smul,
      LinearMap.add_apply, LinearMap.smul_apply, h1, vacuum_mode]
    rw [ite_eq_right (by norm_num), smul_zero]
    abel
  have hgs : ∀ u : M, D.Gh u = 0 → D.Gh (mode (W.Y u) 1 y) = 0 := fun u hu => by
    rw [D.Gh_mode, hu, hg, map_zero, map_zero, mode_zero, LinearMap.zero_apply, add_zero]
  refine sub_eq_zero.mp (I.hat_exact_zero hF (Submodule.sub_mem _ ?_ ?_) ?_
    (I.mode_mem_space hF z 1 (I.hatX_le_space hy)) h2)
  · have h3 := (I.energy_hatX hS henergy).1 y hy
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h3
    have h4 := Submodule.add_mem _ h3 (Submodule.smul_mem _ e₀ hy)
    rwa [sub_add_cancel] at h4
  · rw [← I.ι_sugC]
    exact I.mode_mem_hatX hF (sugC_mem_hatSpan hF) 1 hy
  · rw [map_sub, hgs _ (I.stress hS).Gh_om, hgs _ Gh_sugC, sub_self]

end Energy

/-! ## §2  Closed vectors of the lowest energy -/

theorem eq_zero_of_bot (hF : D₀.Free) {f : E} (h : I.bot f = 0) : f = 0 := by
  have hvac : W₀.vacuum ≠ 0 := fun h0 => one_ne_zero (α := FockN N) (by
    rw [← D₀.miura_vacuum hF, h0, map_zero])
  refine (Module.forall_dual_apply_eq_zero_iff ℂ f).mp fun φ => ?_
  have h1 := I.comp_R φ f W₀.vacuum
  rw [show I.R f W₀.vacuum = 0 from h, map_zero] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_right hvac

/-- The differential of the zero character on the bottom: `Q₀ f = ∑_{r<s} c^rs₍₋₁₎(e_rs f)`. -/
theorem Q_zero_bot (f : E) : D.Q 0 (I.bot f) = ∑ r, ∑ s, D.C r s (I.bot (I.e r s f)) := by
  have h : D.Pt 1 (fun _ => 0) (I.bot f) = 0 := by
    rw [bot, I.Pt_R]
    have h5 : D₀.Pt 1 (fun _ => 0) W₀.vacuum = 0 := by
      simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => by
        rw [(W₀.creation _).2 _ (Int.natCast_nonneg _), smul_zero]
    rw [h5, map_zero]
  rw [← I.Q_bot, ← D.Qt_zero_shift 1, Qt, LinearMap.add_apply, h, add_zero]

/-- **A closed bottom vector is killed by the operators of the strictly upper triangular
matrices.** -/
theorem upper_eq_zero_of_closed (hF : D₀.Free) {f : E} (h : D.Q 0 (I.bot f) = 0)
    {r s : Fin N} (hrs : r < s) : I.e r s f = 0 := by
  refine I.eq_zero_of_bot hF ?_
  have h1 := congrArg (fun z => mode (W.Y (D.b r s)) 0 z) h
  rw [Q_zero_bot, map_zero, map_sum] at h1
  have h2 : ∀ t u, mode (W.Y (D.b r s)) 0 (D.C t u (I.bot (I.e t u f))) =
      if r = t ∧ s = u then I.bot (I.e t u f) else 0 := fun t u => by
    have hb : mode (W.Y (D.b r s)) 0 (I.bot (I.e t u f)) = 0 := by
      rw [bot, ← I.R_b, (W₀.creation _).2 0 le_rfl, map_zero]
    rw [C, D.anti_b_c, hb, map_zero, neg_zero, zero_add]
    by_cases hc : r = t ∧ s = u
    · rw [ite_eq_left hc, ite_eq_left ⟨by norm_num, hc.1, hc.2, hrs⟩]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.2.1, h.2.2.1⟩]
  simp only [map_sum, h2] at h1
  rw [Finset.sum_eq_single r (fun t _ ht => Finset.sum_eq_zero fun u _ =>
    ite_eq_right fun h => ht h.1.symm) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single s (fun u _ hu => ite_eq_right fun h => hu h.2.symm)
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, rfl⟩] at h1
  exact h1

section Bottom

variable {J : Type*} [Finite J] (b : Module.Basis J ℂ E)

include b in
/-- **The vectors of ghost number zero with the energy of the bottom** are the bottom vectors. -/
theorem exists_bot (hF : D₀.Free) (hS : D₀.Stress S₀) {e₀ : ℂ}
    (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f) {y : M} (hy : y ∈ I.hatX)
    (hg : D.Gh y = 0) (hw : mode (W.Y (D.om (I.ι S₀))) 1 y = e₀ • y) : ∃ f : E, y = I.bot f := by
  cases nonempty_fintype J
  obtain ⟨v, hv, rfl⟩ := I.exists_components b hy
  have h1 := fun j => I.components_killed b (T := D.Gh) (T₀ := fun _ => D₀.Gh)
    (fun j x _ => I.Gh_R _ x) hv hg j
  have h2 := fun j => I.components_killed b (T := mode (W.Y (D.om (I.ι S₀))) 1 - e₀ • 1)
    (T₀ := fun _ => mode (W₀.Y (D₀.om S₀)) 1) (fun j x hx => by
      rw [LinearMap.sub_apply, I.om_R hS (henergy _) hx, LinearMap.smul_apply, Module.End.one_apply,
        add_sub_cancel_right]) hv
    (by rw [LinearMap.sub_apply, hw, LinearMap.smul_apply, Module.End.one_apply, sub_self]) j
  choose c hc using fun j => hS.eq_smul_vacuum hF (hv j) (h1 j) (h2 j)
  refine ⟨∑ j, c j • b j, ?_⟩
  rw [bot, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j, map_smul, map_smul, LinearMap.smul_apply]

end Bottom

/-! ## §3  Closed vectors at an irrational level -/

section Irrational

variable {I} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {η : J → Fin N → ℤ} {c : ℂ}

/-- The diagonal hatted currents are the currents of the coordinate coweights. -/
theorem _root_.VOA.DSSln.hcur_single {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : SuperVertexAlgebra V} (B : Data U N ℓ) (t : Fin N) :
    B.hcur (Pi.single t 1) = B.Jhat t t := by
  rw [hcur, Finset.sum_eq_single t (fun s _ hs => by
    rw [Pi.single_eq_of_ne hs, Int.cast_zero, zero_smul]) (fun h => absurd (Finset.mem_univ _) h),
    Pi.single_eq_same, Int.cast_one, one_smul]

/-- The zero modes of the diagonal hatted currents on the vectors `R f v`. -/
theorem Jhat_R (hF : D₀.Free) (t : Fin N) {f : E} {a : ℂ} (hf : I.e t t f = a • f) {v : M₀}
    (hv : v ∈ D₀.hatSpan) : mode (W.Y (D.Jhat t t)) 0 (I.R f v) =
      I.R f (mode (W₀.Y (D₀.Jhat t t)) 0 v) + a • I.R f v := by
  have h2 := I.hcur_R (μ := Pi.single t 1) hF (f := f) (c := a) (by
    rw [hcur_single]
    have h3 := I.Jhat_bot t t 0 f
    rw [Nat.cast_zero, ite_eq_left rfl, hf] at h3
    rw [h3, bot, map_smul, LinearMap.smul_apply]
    rfl) hv
  rwa [hcur_single, hcur_single] at h2

/-- **The weights on the hatted span of the module**: the zero modes of the diagonal hatted currents
are integers up to the constant `c`, if this holds on the bottom. -/
theorem hatX_le_wt (hF : D₀.Free) (hη : ∀ j t, I.e t t (b j) = ((η j t : ℂ) - c) • b j) :
    I.hatX ≤ ⨆ w : Fin N → ℤ, ⨅ t : Fin N,
      End.eigenspace (mode (W.Y (D.Jhat t t)) 0) ((w t : ℂ) - c) := by
  cases nonempty_fintype J
  intro y hy
  obtain ⟨v, hv, rfl⟩ := I.exists_components b hy
  refine Submodule.sum_mem _ fun j _ => ?_
  have key : ∀ x ∈ ⨆ lam : Fin N → ℤ, D₀.hatSpan ⊓ D₀.wtSpace lam, I.R (b j) x ∈
      ⨆ w : Fin N → ℤ, ⨅ t : Fin N, End.eigenspace (mode (W.Y (D.Jhat t t)) 0) ((w t : ℂ) - c) := by
    intro x hx
    refine Submodule.iSup_induction _ (motive := fun x => I.R (b j) x ∈ _) hx (fun lam x hx => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy
    refine Submodule.mem_iSup_of_mem (fun t => η j t + lam t) ?_
    rw [Submodule.mem_iInf]
    intro t
    rw [End.mem_eigenspace_iff, Jhat_R hF t (hη j t) hx.1, hx.2 t, map_smul]
    push_cast
    module
  exact key _ (hatSpan_le_wtSpace hF (hv j))

/-- The quadratic form of the energy on the hatted span has integral eigenvalues up to a
constant. -/
theorem hatX_le_quadA (hF : D₀.Free) (hη : ∀ j t, I.e t t (b j) = ((η j t : ℂ) - c) • b j) :
    I.hatX ≤ ⨆ a : ℤ, End.eigenspace (D.quadA + ((N : ℂ) * c ^ 2) • 1) (a : ℂ) := by
  refine (hatX_le_wt hF hη).trans (iSup_le fun w y hy => ?_)
  rw [Submodule.mem_iInf] at hy
  have hw : ∀ t, mode (W.Y (D.Jhat t t)) 0 y = ((w t : ℂ) - c) • y := fun t =>
    End.mem_eigenspace_iff.mp (hy t)
  by_cases hy0 : y = 0
  · rw [hy0]
    exact Submodule.zero_mem _
  -- the sum of the weights
  have hsum : ∑ t, (w t : ℂ) = N * c := by
    have h1 : ∑ t, mode (W.Y (D.Jhat t t)) 0 y = 0 := by
      have h2 := D.sum_Jhat_diag (I.trace hF.trace)
      have h3 : mode (W.Y (∑ t, D.Jhat t t)) 0 y = 0 := by
        rw [h2, map_zero, mode_zero, LinearMap.zero_apply]
      rwa [NPCalc.mode_Y_sum] at h3
    simp only [hw, ← Finset.sum_smul] at h1
    have h2 := (smul_eq_zero.mp h1).resolve_right hy0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_eq_zero] at h2
    exact h2
  refine Submodule.mem_iSup_of_mem (∑ t, w t * w t + ∑ t, bgZ N t * w t)
    (End.mem_eigenspace_iff.mpr ?_)
  rw [quadA, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  have h1 : ∀ t, (mode (W.Y (D.Jhat t t)) 0 * mode (W.Y (D.Jhat t t)) 0) y =
      (((w t : ℂ) - c) * ((w t : ℂ) - c)) • y := fun t => by
    rw [Module.End.mul_apply, hw t, map_smul, hw t, smul_smul]
  have h2 : ∀ t, (bg N t • mode (W.Y (D.Jhat t t)) 0) y = (bg N t * ((w t : ℂ) - c)) • y :=
    fun t => by rw [LinearMap.smul_apply, hw t, smul_smul]
  simp only [h1, h2]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, LinearMap.smul_apply, Module.End.one_apply,
    ← add_smul]
  congr 1
  have h3 : ∑ t, ((w t : ℂ) - c) * ((w t : ℂ) - c) = ∑ t, (w t : ℂ) * w t - N * c ^ 2 := by
    have h4 : ∀ t, ((w t : ℂ) - c) * ((w t : ℂ) - c) = (w t : ℂ) * w t - 2 * c * w t + c ^ 2 :=
      fun t => by ring
    simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : ∑ t, bg N t * ((w t : ℂ) - c) = ∑ t, bg N t * (w t : ℂ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_bg, zero_mul, sub_zero]
  rw [h3, h4]
  push_cast
  simp only [bgZ_cast]
  ring

variable [FiniteDimensional ℂ E] {δ : J → ℕ} {c₀ : ℂ} {j₀ : J} {lam : Fin N → ℂ} {e₀ : ℂ}
  (H : I.Weights b δ c₀ j₀ lam) (hF : D₀.Free) (hS : D₀.Stress S₀)
  (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
  (hη : ∀ j t, I.e t t (b j) = ((η j t : ℂ) - c) • b j)
  (hhigh : ∀ f : E, (∀ r s, r < s → I.e r s f = 0) → ∃ a : ℂ, f = a • b j₀) (hκ : ℓ + N ≠ 0)

include hF hS henergy hκ

omit [Finite J] in
/-- **The energy of a closed vector that is killed by the positive modes** of the diagonal hatted
currents, in terms of the quadratic form. -/
theorem quadA_eq {y : M} (hy : y ∈ I.hatX) (hg : D.Gh y = 0) (hQ : D.Q 0 y = 0)
    (hk : ∀ (t : Fin N) (m : ℕ), mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) y = 0) {e : ℂ}
    (hw : mode (W.Y (D.om (I.ι S₀))) 1 y = e • y) : D.quadA y = (2 * (ℓ + N) * e) • y := by
  have h1 := I.om_eq_sugC hF hS henergy hκ hy hg hQ
  rw [hw, sugC_one hk] at h1
  have h3 : D.quadA y = ∑ t, mode (W.Y (D.Jhat t t)) 0 (mode (W.Y (D.Jhat t t)) 0 y) +
      ∑ t, bg N t • mode (W.Y (D.Jhat t t)) 0 y := by
    rw [quadA, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    rfl
  rw [h3, mul_smul, h1, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hκ), one_smul]

omit [Finite J] [FiniteDimensional ℂ E] hF hS henergy hκ in
/-- The highest weight vector of the bottom is closed for the zero character. -/
theorem Weights.Q_zero_bot_highest (H : I.Weights b δ c₀ j₀ lam) : D.Q 0 (I.bot (b j₀)) = 0 := by
  rw [Q_zero_bot]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  by_cases hrs : r < s
  · rw [H.upper r s hrs, bot, map_zero, LinearMap.zero_apply, map_zero]
  · rw [D.C_of_not_lt hrs, LinearMap.zero_apply]

include H hη hhigh

/-- **At an irrational level a homogeneous closed vector for the zero character** of ghost number
zero has the depth of the highest weight vector of the bottom. -/
theorem depth_zero_of_weight (hirr : ∀ q : ℚ, ℓ ≠ q) : ∀ (h : ℕ) {y : M}, y ∈ I.hatX → D.Gh y = 0 →
    D.Q 0 y = 0 → mode (W.Y (D.om (I.ι S₀))) 1 y = (e₀ + h) • y → (D.Dρ - c₀ • 1) y = 0 := by
  have hA : ∀ (t : Fin N) (n : ℤ) (y : M), (D.Dρ - c₀ • 1) (mode (W.Y (D.Jhat t t)) n y) =
      mode (W.Y (D.Jhat t t)) n ((D.Dρ - c₀ • 1) y) := fun t n y => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Dρ_comm_diag,
      map_sub, map_smul]
  have hbot : (D.Dρ - c₀ • 1) (I.bot (b j₀)) = 0 := by
    have h1 := I.Dρ_R (H.depth j₀) D₀.vacuum_mem_hatSpan
    rw [D₀.Dρ_vacuum, map_zero, zero_add, (H.zero j₀).mpr rfl, Nat.cast_zero, add_zero] at h1
    rw [LinearMap.sub_apply, bot, h1, LinearMap.smul_apply, Module.End.one_apply, sub_self]
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro y hy hg hQ hw
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    obtain ⟨f, rfl⟩ := I.exists_bot b hF hS henergy hy hg (by rw [hw, Nat.cast_zero, add_zero])
    obtain ⟨a, rfl⟩ := hhigh f fun r s hrs => I.upper_eq_zero_of_closed hF hQ hrs
    rw [bot, map_smul, LinearMap.smul_apply, map_smul]
    exact (congrArg (a • ·) hbot).trans (smul_zero a)
  · set z := (D.Dρ - c₀ • 1) y with hz
    have hzX : z ∈ I.hatX := by
      rw [hz, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Dρ_eq_sum]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ hy)
      rw [← I.ι_Jhat]
      exact I.mode_mem_hatX hF (D₀.Jhat_mem_hatSpan hF le_rfl) 0 hy
    have hzG : D.Gh z = 0 := by
      rw [hz, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul, hg,
        smul_zero, sub_zero, Dρ_eq_sum, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_smul, (D.shift_Gh_Jhat t t 0).apply_eigen (μ := 0) (by rw [hg, zero_smul]), add_zero,
        zero_smul, smul_zero]
    have hzQ : D.Q 0 z = 0 := by
      have h1 := D.shift_Q_zero y
      rw [hQ, map_zero, zero_smul, add_zero] at h1
      rw [hz, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul, hQ,
        smul_zero, sub_zero, ← h1]
    have hzw : mode (W.Y (D.om (I.ι S₀))) 1 z = (e₀ + h) • z := by
      have h1 : mode (W.Y (D.om (I.ι S₀))) 1 (D.Dρ y) = D.Dρ (mode (W.Y (D.om (I.ι S₀))) 1 y) :=
        ((I.stress hS).om_Dρ y).symm
      rw [hz, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul, h1,
        hw, map_smul]
      module
    -- the positive modes kill the vector
    have hk : ∀ (t : Fin N) (m : ℕ), mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) z = 0 := by
      intro t m
      rw [hz, ← hA]
      have hy' : mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) y ∈ I.hatX := by
        rw [← I.ι_Jhat]
        exact I.mode_mem_hatX hF (D₀.Jhat_mem_hatSpan hF le_rfl) _ hy
      have hw' : mode (W.Y (D.om (I.ι S₀))) 1 (mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) y) =
          (e₀ + ((h : ℂ) - (m + 1))) • mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) y := by
        rw [(((I.stress hS).conf_Jhat t t).shift (I.stress hS).om_even _).apply_eigen hw]
        congr 1
        push_cast
        ring
      by_cases hm : m + 1 ≤ h
      · refine ih (h - (m + 1)) (by omega) hy' ?_ ?_ ?_
        · rw [(D.shift_Gh_Jhat t t _).apply_eigen (μ := 0) (by rw [hg, zero_smul]),
          add_zero, zero_smul]
        · rw [D.Q_zero_comm_diag, hQ, map_zero]
        · rw [hw', Nat.cast_sub hm]
          push_cast
          rfl
      · rw [eq_zero_of_not_nat (I.energy_hatX hS henergy).2 hy' (c := (h : ℂ) - (m + 1)) (by
            rw [LinearMap.sub_apply, hw', LinearMap.smul_apply, Module.End.one_apply]
            module) fun d hd => hm ?_, map_zero]
        have h1 : (h : ℂ) = ((d + (m + 1) : ℕ) : ℂ) := by
          push_cast
          linear_combination hd
        have h2 : h = d + (m + 1) := by exact_mod_cast h1
        omega
    by_contra hne
    -- the quadratic form on the vector and on the highest weight vector
    have h1 := quadA_eq hF hS henergy hκ hzX hzG hzQ hk hzw
    obtain ⟨a, ha⟩ := integral_eigenvalue (hatX_le_quadA hF hη hzX) hne
      (c := 2 * (ℓ + N) * (e₀ + h) + N * c ^ 2) (by
        rw [LinearMap.add_apply, h1, LinearMap.smul_apply, Module.End.one_apply, ← add_smul])
    have hbk : ∀ (t : Fin N) (m : ℕ), mode (W.Y (D.Jhat t t)) (m + 1 : ℕ) (I.bot (b j₀)) = 0 :=
      fun t m => by rw [I.Jhat_bot, ite_eq_right (Nat.succ_ne_zero m)]
    have h2 := quadA_eq hF hS henergy hκ (I.bot_mem_hatX (b j₀))
      (by rw [bot, I.Gh_R, D₀.Gh_vacuum, map_zero]) H.Q_zero_bot_highest hbk (e := e₀) (by
        have h3 := I.om_R hS (henergy (b j₀)) D₀.vacuum_mem_hatSpan
        rwa [(W₀.creation _).2 1 zero_le_one, map_zero, zero_add] at h3)
    obtain ⟨a₀, ha₀⟩ := integral_eigenvalue (hatX_le_quadA hF hη (I.bot_mem_hatX (b j₀)))
      (fun h0 => b.ne_zero j₀ (I.eq_zero_of_bot hF h0)) (c := 2 * (ℓ + N) * e₀ + N * c ^ 2) (by
        rw [LinearMap.add_apply, h2, LinearMap.smul_apply, Module.End.one_apply, ← add_smul])
    have hh : (h : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    refine hirr ((a - a₀) / (2 * h) - N) ?_
    push_cast
    field_simp
    linear_combination ha - ha₀

/-- **At an irrational level the closed vectors for the zero character** of ghost number zero have
the depth of the highest weight vector of the bottom. -/
theorem depth_zero_of_closed (hirr : ∀ q : ℚ, ℓ ≠ q) {y : M} (hy : y ∈ I.hatX) (hg : D.Gh y = 0)
    (hQ : D.Q 0 y = 0) : (D.Dρ - c₀ • 1) y = 0 := by
  let K : Submodule ℂ M := I.hatX ⊓ (LinearMap.ker D.Gh ⊓ LinearMap.ker (D.Q 0))
  have hK : ∀ x ∈ K, (mode (W.Y (D.om (I.ι S₀))) 1 - e₀ • 1) x ∈ K := by
    rintro x ⟨h1, h2, h3⟩
    have h2' : D.Gh x = 0 := h2
    have h3' : D.Q 0 x = 0 := h3
    refine ⟨(I.energy_hatX hS henergy).1 x h1, LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, h2',
        D.Gh_mode, (I.stress hS).Gh_om, h2', map_zero, map_zero, mode_zero, LinearMap.zero_apply,
        smul_zero, add_zero, sub_zero]
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, h3',
        smul_zero, sub_zero, (I.stress hS).Q_om_mode, h3', map_zero]
  obtain ⟨B, g, hgK, hgE, -, hsum⟩ := exists_sum_range hK (v := y) ⟨hy, hg, hQ⟩
    ((I.energy_hatX hS henergy).2 hy)
  rw [← hsum, map_sum]
  refine Finset.sum_eq_zero fun h _ => depth_zero_of_weight H hF hS henergy hη hhigh hκ
    hirr h (hgK h).1
    (hgK h).2.1 (hgK h).2.2 ?_
  have h1 := hgE h
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_iff_eq_add] at h1
  rw [h1]
  module

omit [FiniteDimensional ℂ E] henergy hη hhigh in
/-- **The Miura map of the module is injective on the vectors of the depth of the highest weight
vector**, of ghost number zero in the hatted span. -/
theorem eq_zero_of_miuraX_depth_zero {y : M} (hy : y ∈ I.hatX) (hg : D.Gh y = 0)
    (hd : (D.Dρ - c₀ • 1) y = 0) (hm : I.miuraX hF (b.coord j₀) y = 0) : y = 0 := by
  cases nonempty_fintype J
  obtain ⟨v, hv, rfl⟩ := I.exists_components b hy
  have h1 := fun j => I.components_killed b (T := D.Gh) (T₀ := fun _ => D₀.Gh)
    (fun j x _ => I.Gh_R _ x) hv hg j
  have h2 := fun j => I.components_killed b (T := D.Dρ - c₀ • 1)
    (T₀ := fun j => D₀.Dρ + (δ j : ℂ) • 1) (fun j x hx => by
      rw [LinearMap.sub_apply, I.Dρ_R (H.depth j) hx, LinearMap.add_apply, map_add,
        LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply,
        map_smul]
      module) hv hd j
  have h3 : ∀ j, j ≠ j₀ → v j = 0 := fun j hj => by
    have h4 : δ j ≠ 0 := fun h => hj ((H.zero j).mp h)
    refine eq_zero_of_not_nat hatSpan_le_depth (hv j) (c := -(δ j : ℂ)) (by
      have h5 := h2 j
      rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply] at h5
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h5) fun d hd' => h4 ?_
    have h5 : ((δ j + d : ℕ) : ℂ) = 0 := by
      push_cast
      linear_combination -hd'
    have h6 : δ j + d = 0 := by exact_mod_cast h5
    omega
  rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [h3 j hj, map_zero])
    (fun h => absurd (Finset.mem_univ _) h)] at hm ⊢
  rw [miuraX_R, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    at hm
  have h4 := h2 j₀
  rw [(H.zero j₀).mpr rfl, Nat.cast_zero, zero_smul, add_zero] at h4
  rw [hS.eq_zero_of_miura_depth_zero hF hκ (hv j₀) (h1 j₀) h4 hm, map_zero]

/-- **At an irrational level the Miura map of the module is injective on the closed vectors** of
ghost number zero in the hatted span, for every shift of the principal character. -/
theorem eq_zero_of_miuraX (hirr : ∀ q : ℚ, ℓ ≠ q) {σ : Fin N → ℕ} {y : M}
    (hy : y ∈ I.hatClosedX σ) (hm : I.miuraX hF (b.coord j₀) y = 0) : y = 0 := by
  set A : End ℂ M := D.Dρ - c₀ • 1 with hA
  have hdep := D₀.hatSpan_of_shift hF (T := D₀.Dρ) (fun x => D₀.shift_gen₃ x.1 _) D₀.Dρ_vacuum
  have hAX := I.hatX_of_shift b (T := A) (T₀ := D₀.Dρ) (n := δ) (fun j x hx => by
    rw [hA, LinearMap.sub_apply, I.Dρ_R (H.depth j) hx, LinearMap.add_apply, map_add,
      LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply,
        Module.End.one_apply, map_smul]
    module) hdep.1 hdep.2
  let K : Submodule ℂ M := I.hatX ⊓ LinearMap.ker D.Gh
  have hK : ∀ x ∈ K, A x ∈ K := by
    rintro x ⟨h1, h2⟩
    have h2' : D.Gh x = 0 := h2
    refine ⟨hAX.1 x h1, LinearMap.mem_ker.mpr ?_⟩
    rw [hA, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, h2',
      smul_zero, sub_zero, Dρ_eq_sum, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [map_smul, (D.shift_Gh_Jhat t t 0).apply_eigen (μ := 0) (by rw [h2', zero_smul]), add_zero,
      zero_smul, smul_zero]
  obtain ⟨B, g, hgK, hgE, hgB, hsum⟩ := exists_sum_range hK (v := y) ⟨hy.1, hy.2.2⟩ (hAX.2 hy.1)
  have hQ0 : Shift A (D.Q 0) 0 := D.shift_Q_zero.sub_const c₀
  have hPt : Shift A (D.Pt 1 σ) 1 := (shift_Pt 1 σ).sub_const c₀
  -- the components of the equation `Q y = 0`
  let t : ℕ → M := fun d => D.Q 0 (g d) + if d = 0 then 0 else D.Pt 1 σ (g (d - 1))
  have ht : ∀ d : ℕ, t d ∈ End.eigenspace A (d : ℂ) := by
    intro d
    refine Submodule.add_mem _ (End.mem_eigenspace_iff.mpr ?_) ?_
    · have h := hQ0.apply_eigen (hgE d)
      rwa [add_zero] at h
    · split_ifs with h
      · exact Submodule.zero_mem _
      · refine End.mem_eigenspace_iff.mpr ?_
        rw [hPt.apply_eigen (hgE (d - 1)), Nat.cast_sub (by omega)]
        push_cast
        ring_nf
  have hts : ∑ d ∈ range (B + 1), t d = 0 := by
    have h1 : ∑ d ∈ range (B + 1), D.Q 0 (g d) = D.Q 0 y := by
      rw [Finset.sum_range_succ, hgB B le_rfl, map_zero, add_zero, ← map_sum, hsum]
    have h2 : ∑ d ∈ range (B + 1), (if d = 0 then 0 else D.Pt 1 σ (g (d - 1))) = D.Pt 1 σ y := by
      rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, ← hsum, map_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [ite_eq_right (Nat.succ_ne_zero d),
        Nat.add_sub_cancel]
    rw [Finset.sum_add_distrib, h1, h2, ← LinearMap.add_apply]
    exact hy.2.1
  have ht0 : ∀ d ∈ range (B + 1), t d = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero fun d : ℕ => End.eigenspace A (d : ℂ)).mp
      ((End.eigenspaces_iSupIndep A).comp Nat.cast_injective) (range (B + 1)) t
        (fun d _ => ht d) hts
  -- the components vanish, by induction
  have hmg : I.miuraX hF (b.coord j₀) (g 0) = 0 := by
    rw [← hsum, map_sum] at hm
    rcases Nat.eq_zero_or_pos B with hB | hB
    · rw [hgB 0 (by omega), map_zero]
    · rwa [Finset.sum_eq_single 0 (fun d _ hd => H.miuraX_eq_zero_of_eigen hF (hgK d).1
        (Nat.cast_ne_zero.mpr hd) (hgE d)) (fun h => absurd (Finset.mem_range.mpr hB) h)] at hm
  have key : ∀ d, g d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      by_cases hdB : B ≤ d
      · exact hgB d hdB
      · have h1 := ht0 d (Finset.mem_range.mpr (by omega))
        have h2 : D.Q 0 (g d) = 0 := by
          simp only [t] at h1
          split_ifs at h1 with h0
          · rwa [add_zero] at h1
          · rwa [ih (d - 1) (by omega), map_zero, add_zero] at h1
        have h3 := depth_zero_of_closed H hF hS henergy hη hhigh hκ hirr (hgK d).1 (hgK d).2 h2
        by_cases h0 : d = 0
        · subst h0
          exact eq_zero_of_miuraX_depth_zero H hF hS hκ (hgK 0).1 (hgK 0).2 h3 hmg
        · rw [← hA, hgE d] at h3
          exact (smul_eq_zero.mp h3).resolve_left (Nat.cast_ne_zero.mpr h0)
  rw [← hsum]
  exact Finset.sum_eq_zero fun d _ => key d

end Irrational

end Data.Induced

end

end VOA.DSSln
