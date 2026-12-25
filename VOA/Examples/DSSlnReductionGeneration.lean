/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.DSSlnReductionSpan
import VOA.Examples.DSSlnShiftedCount

/-!
# The reduction with a shifted character is spanned by products

Let `I` be an induced module of the complex of `𝔰𝔩_N`, and let the principal character be shifted by
the modes `σ_r = μ_{r+1} − μ_r` for a coweight `μ` with the current `h`.  For a state `a` of the
algebra that is closed for the shifted character and a vector `∑_q g_q` of the module that is closed
for the principal character, where `g_q` has the charge `c + q` for `h`, the *product of index `m`*
is

  `∑_i (−1)^i (T + h₍₋₁₎)^i/i! ∑_q (g_q)^h₍ᵢ₊ₘ₊q₎a`
    `= ± ∑_q ∑_{l,k} (−1)^{q+k} C_l a₍ₗ₊ₘ₊q₋ₖ₎(E_k g_q)`

(`Induced.prodX`, `Induced.exists_prodX_eq`), with Li's operators `E_k` of `h`, the coefficients
`C_l` of `exp (∑_{m ≥ 1} h₍₋ₘ₎ z^m/m)` and the twisted products `b^h₍ₙ₎x`
(`Examples.LiProducts`).  The left side is closed for the shifted character
(`Induced.Qt_prodX`), and the right side lies in the hatted span of the module.

**Theorem** (`Induced.exists_generators`).  The products of index `m` with `m + q_j < 0` of suitable
closed states `a_ζ` with lifts of the vectors `b_j` of a weight basis of the bottom, of the charges
`c + q_j`, span the closed vectors of ghost number zero of the hatted span.

The part of highest depth of the product is `± ∑_l C_l u₍ₗ₊ₘ₊q_j₎b_j` for the part of highest depth
`u` of `a` (`Induced.exists_prodX_sub_mem`), so the theorem follows from
`Examples.DSSlnReductionSpan`.  At every level the reduction with two labels is in this sense the
product of the two reductions with one label.

## Main declarations

* `Data.Qt_Tcur` — the differential commutes with `T + h₍₋₁₎`.
* `Induced.prodX`, `Induced.Qt_prodX`, `Induced.exists_prodX_eq`, `Induced.exists_prodX_mem`.
* `Induced.mode_mem_below`, `Induced.exists_prodX_sub_mem`.
* `Induced.hcur_R`, `Induced.hatX_le_charge`, `Induced.exists_principal_lift`.
* **`Induced.exists_generators`**.
-/

namespace VOA.DSSln

open Sl2SemiInfinite RankedWords KoszulSlots NPCalc DepthFiltration
open Module (End)
open scoped TensorProduct
open Finset (range)

noncomputable section

/-! ## §1  The operator `T + h₍₋₁₎` and the differential -/

namespace Data

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {W : SuperVertexAlgebra M} {N : ℕ} {ℓ : ℂ}
  {D : Data W N ℓ} {μ : Fin N → ℤ}

/-- An operator that commutes with `T + h₍₋₁₎` commutes with the divided powers. -/
theorem comm_divS {A : End ℂ M} (hA : ∀ v, A (D.Tcur μ v) = D.Tcur μ (A v)) (i : ℕ) (v : M) :
    A (LiOp.divS D.H (D.hcur μ) i v) = LiOp.divS D.H (D.hcur μ) i (A v) := by
  have h1 : ∀ (i : ℕ) (v : M), A ((D.Tcur μ ^ i) v) = (D.Tcur μ ^ i) (A v) := fun i => by
    induction i with
    | zero => intro v; rfl
    | succ i ih => intro v; rw [pow_succ', Module.End.mul_apply, hA, ih, Module.End.mul_apply]
  change A (((i.factorial : ℂ)⁻¹) • (D.Tcur μ ^ i) v) = ((i.factorial : ℂ)⁻¹) • (D.Tcur μ ^ i) (A v)
  rw [map_smul, h1]

theorem Q_zero_Tcur (v : M) : D.Q 0 (D.Tcur μ v) = D.Tcur μ (D.Q 0 v) := by
  rw [Tcur_apply, Tcur_apply, map_add]
  congr 1
  · exact D.Q_T 0 v
  · simp only [hcur_mode, map_sum, map_smul, D.Q_zero_comm_diag]

/-- **The differential with the shifted character commutes with** `T + h₍₋₁₎`. -/
theorem Qt_Tcur {σ : Fin N → ℕ} (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r)
    (v : M) : D.Qt 1 σ (D.Tcur μ v) = D.Tcur μ (D.Qt 1 σ v) := by
  rw [Qt, LinearMap.add_apply, LinearMap.add_apply, map_add, Q_zero_Tcur, Pt_Tcur μ hσ]

end Data

namespace Data.Induced

variable {N : ℕ} {M₀ M : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  {W₀ : SuperVertexAlgebra M₀} {W : SuperVertexAlgebra M} {ℓ : ℂ}
  {D₀ : Data W₀ N ℓ} {D : Data W N ℓ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  (I : D₀.Induced D E)

/-! ## §2  The products -/

/-- **The product of index `m`** of a state `a` of the algebra with a vector `∑_q g_q` of the
module, where `g_q` has the charge `c + q` for the current `h` of the coweight `μ`:

  `∑_{i ≤ L} (−1)^i (T + h₍₋₁₎)^i/i! ∑_q (g_q)^h₍ᵢ₊ₘ₊q₎a`. -/
def prodX (μ : Fin N → ℤ) (s : Finset ℤ) (g : ℤ → M) (a : M₀) (m : ℤ) (L : ℕ) : M :=
  ∑ i ∈ range (L + 1), (-1 : ℂ) ^ i • LiOp.divS D.H (D.hcur μ) i
    (∑ q ∈ s, LiOp.tw W (D.hcur μ) (i + m + q) (g q) (I.ι a))

section Products

variable {I} {μ : Fin N → ℤ} {σ : Fin N → ℕ} (hF : D₀.Free) {S₀ : M₀}
  (hS : D₀.Stress S₀) {e₀ : ℂ} (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
  (heven : ∀ f, I.bot f ∈ W.parity 0)

include hF hS henergy heven

/-- **The products are closed**, if `a` is closed for the character shifted by `σ` and `∑ g_q` for
the principal character. -/
theorem Qt_prodX (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r) {a : M₀}
    (ha : D₀.Qt 1 σ a = 0) {s : Finset ℤ} {g : ℤ → M} {c₂ : ℂ} (hg : ∀ q ∈ s, g q ∈ I.hatX)
    (hgh : ∀ q ∈ s, D.Gh (g q) = 0)
    (hch : ∀ q ∈ s, mode (W.Y (D.hcur μ)) 0 (g q) = (c₂ + q) • g q)
    (hQ : D.Qt 1 (fun _ => 0) (∑ q ∈ s, g q) = 0) (m : ℤ) (L : ℕ) :
    D.Qt 1 σ (I.prodX μ s g a m L) = 0 := by
  rw [prodX, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, comm_divS (Qt_Tcur hσ), Qt_sum_tw hσ hF hS henergy heven ha s hg hgh hch hQ,
    map_zero, smul_zero]

/-- **The products by skew symmetry**: with the coefficients `C_l` of the exponential of the
creation modes of the current and Li's operators `E_k` the product of index `m` is

  `∑_q (−1)^{m+q+1} ∑_l C_l ∑_k (−1)^k a₍ₗ₊ₘ₊q₋ₖ₎(E_k g_q)`,

where the sums run over all sufficiently long ranges. -/
theorem exists_prodX_eq {s : Finset ℤ} {g : ℤ → M} (hg : ∀ q ∈ s, g q ∈ I.hatX)
    (hgh : ∀ q ∈ s, D.Gh (g q) = 0) {a : M₀} (ha : a ∈ W₀.parity 0) :
    ∃ K : ℕ, (∀ q ∈ s, ∀ k : ℕ, K < k → D.liE μ k (g q) = 0) ∧ ∀ m : ℤ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      I.prodX μ s g a m L = ∑ q ∈ s, negOnePow (m + q + 1) • ∑ l ∈ range (L + 1),
        LiOp.cre W (D.hcur μ) l (∑ k ∈ range (K + 1), (-1 : ℂ) ^ k •
          mode (W.Y (I.ι a)) (l + (m + q) - k) (D.liE μ k (g q))) := by
  obtain ⟨c₃, hh⟩ := hcur_isCurrent (D := D) μ
  have h1 : ∀ q : ℤ, ∃ K : ℕ, q ∈ s → ∀ k : ℕ, K ≤ k → D.liE μ k (g q) = 0 := fun q => by
    by_cases hq : q ∈ s
    · obtain ⟨K, hK⟩ := I.exists_liE_hatX μ hF hS henergy (hg q hq)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose K₁ hK₁ using h1
  let K := s.sup K₁
  have hK : ∀ q ∈ s, ∀ k : ℕ, K ≤ k → D.liE μ k (g q) = 0 := fun q hq k hk =>
    hK₁ q hq k ((Finset.le_sup hq).trans hk)
  refine ⟨K, fun q hq k hk => hK q hq k hk.le, fun m => ?_⟩
  have h2 : ∀ p : ℤ × ℕ, ∃ B : ℕ, ∀ n : ℤ, (B : ℤ) ≤ n →
      mode (W.Y (I.ι a)) n (D.liE μ p.2 (g p.1)) = 0 := fun p => by
    obtain ⟨B, hB⟩ := W.regularity (I.ι a) (D.liE μ p.2 (g p.1))
    exact ⟨B.toNat, fun n hn => hB n (by omega)⟩
  choose B hB using h2
  let L₀ := (s ×ˢ range (K + 1)).sup fun p => B p + (m + p.1).natAbs + p.2
  refine ⟨L₀, fun L hL => ?_⟩
  have h3 : ∀ q ∈ s, ∑ i ∈ range (L + 1), (-1 : ℂ) ^ i • LiOp.divS D.H (D.hcur μ) i
      (LiOp.tw W (D.hcur μ) (i + m + q) (g q) (I.ι a)) =
      negOnePow (m + q + 1) • ∑ l ∈ range (L + 1), LiOp.cre W (D.hcur μ) l
        (∑ k ∈ range (K + 1), (-1 : ℂ) ^ k •
          mode (W.Y (I.ι a)) (l + (m + q) - k) (D.liE μ k (g q))) := by
    intro q hq
    have h4 := LiOp.sum_divS_tw D.H hh (I.ι_parity 0 a ha) (I.even_of_Gh heven (hg q hq) (hgh q hq))
      (K := K + 1) (fun k hk => hK q hq k (by omega)) (m + q) (L := L)
        (fun l hl k hk => hB (q, k) _ (by
        have h5 : B (q, k) + (m + q).natAbs + k ≤ L₀ :=
          Finset.le_sup (f := fun p : ℤ × ℕ => B p + (m + p.1).natAbs + p.2)
            (Finset.mem_product.mpr ⟨hq, hk⟩)
        omega))
    rw [← h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]
  rw [prodX, ← Finset.sum_congr rfl h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.smul_sum]

/-- **The products are closed vectors of ghost number zero of the hatted span.** -/
theorem exists_prodX_mem (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r) {a : M₀}
    (ha : a ∈ D₀.hatClosed 1 σ) (hae : a ∈ W₀.parity 0) {s : Finset ℤ} {g : ℤ → M} {c₂ : ℂ}
    (hg : ∀ q ∈ s, g q ∈ I.hatX) (hgh : ∀ q ∈ s, D.Gh (g q) = 0)
    (hch : ∀ q ∈ s, mode (W.Y (D.hcur μ)) 0 (g q) = (c₂ + q) • g q)
    (hQ : D.Qt 1 (fun _ => 0) (∑ q ∈ s, g q) = 0) (m : ℤ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → I.prodX μ s g a m L ∈ I.hatClosedX σ := by
  obtain ⟨K, hK, h1⟩ := exists_prodX_eq (μ := μ) hF hS henergy heven hg hgh hae
  obtain ⟨L₀, hL₀⟩ := h1 m
  refine ⟨L₀, fun L hL => ⟨?_, LinearMap.mem_ker.mpr (Qt_prodX hF hS henergy heven hσ ha.2.1 hg hgh
    hch hQ m L), LinearMap.mem_ker.mpr ?_⟩⟩
  · rw [hL₀ L hL]
    refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ =>
      I.cre_mem_hatX μ hF l (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (I.mode_mem_hatX hF ha.1 _ (I.liE_mem_hatX μ hF k (hg q hq)))))
  · rw [hL₀ L hL, map_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    have h2 : ∀ (l : ℕ) (x : M), D.Gh (LiOp.cre W (D.hcur μ) l x) =
        LiOp.cre W (D.hcur μ) l (D.Gh x) := fun l x => LiOp.cre_comm (fun m x => by
      simp only [hcur_mode, map_sum, map_smul]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h := D.shift_Gh_Jhat t t (-(m : ℤ) - 1) x
      rw [zero_smul, add_zero] at h
      rw [h]) l x
    have h3 : ∀ k, D.Gh (D.liE μ k (g q)) = 0 := fun k => by
      rw [D.liE_comm μ (A := D.Gh) (fun t n x => by
        have h := D.shift_Gh_Jhat t t n x
        rwa [zero_smul, add_zero] at h), hgh q hq, map_zero]
    rw [map_smul, map_sum, Finset.sum_eq_zero fun l _ => ?_, smul_zero]
    rw [h2, map_sum, Finset.sum_eq_zero fun k _ => ?_, map_zero]
    rw [map_smul, D.Gh_mode, h3, ← I.ι_Gh, ha.2.2, map_zero, map_zero, mode_zero,
      LinearMap.zero_apply, map_zero, add_zero, smul_zero]

end Products

/-! ## §3  The parts of highest depth -/

section Depth

variable {I} {c₀ : ℂ}

/-- An operator that preserves the hatted span in ghost number zero and commutes with the depth
preserves the sums of vectors of bounded depths. -/
theorem comm_mem_below {T : End ℂ M} (hT : ∀ y ∈ I.hatX, T y ∈ I.hatX)
    (hG : ∀ y, D.Gh (T y) = T (D.Gh y)) (hA : ∀ y, D.Dρ (T y) = T (D.Dρ y)) {B : ℕ} {y : M}
    (hy : y ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) B) :
    T y ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) B := by
  refine map_below (T := T) (U := I.hatX ⊓ End.eigenspace D.Gh 0) (fun d hd x hx hxA =>
    mem_below (U := I.hatX ⊓ End.eigenspace D.Gh 0) hd
      ⟨hT x hx.1, End.mem_eigenspace_iff.mpr ?_⟩ ?_) hy
  · rw [hG, End.mem_eigenspace_iff.mp hx.2, map_smul]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hxA ⊢
    rw [hA, ← map_smul, ← map_smul, ← hxA, map_sub]

/-- **The depths of the modes.** -/
theorem mode_mem_below (hF : D₀.Free) {d d' B : ℕ} (h : d + d' ≤ B + 1) {a : M₀}
    (ha : a ∈ below D₀.Dρ (D₀.hatSpan ⊓ End.eigenspace D₀.Gh 0) d) {y : M}
    (hy : y ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) d') (n : ℤ) :
    mode (W.Y (I.ι a)) n y ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) B := by
  have h1 : below D₀.Dρ (D₀.hatSpan ⊓ End.eigenspace D₀.Gh 0) d ≤
      (below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) B).comap
        ((LinearMap.applyₗ y).comp (I.modeL n)) := by
    refine iSup₂_le fun i hi x hx => ?_
    have hxA := End.mem_eigenspace_iff.mp hx.2
    refine map_below (T := mode (W.Y (I.ι x)) n) (U := I.hatX ⊓ End.eigenspace D.Gh 0)
      (fun j hj z hz hzA => mem_below (U := I.hatX ⊓ End.eigenspace D.Gh 0) (d := i + j) (by omega)
        ⟨I.mode_mem_hatX hF hx.1.1 n hz.1, End.mem_eigenspace_iff.mpr ?_⟩ ?_) hy
    · rw [D.Gh_mode, ← I.ι_Gh, End.mem_eigenspace_iff.mp hx.1.2, End.mem_eigenspace_iff.mp hz.2,
        zero_smul, zero_smul, zero_smul, map_zero, map_zero, map_zero, mode_zero,
          LinearMap.zero_apply,
        add_zero]
    · rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_iff_eq_add] at hzA
      rw [LinearMap.sub_apply, D.Dρ_mode, ← I.ι_Dρ, hxA, hzA]
      simp only [map_smul, mode_smul, LinearMap.smul_apply, Module.End.one_apply, map_add]
      push_cast
      module
  exact h1 ha

section Leading

variable {μ : Fin N → ℤ} (hF : D₀.Free) {S₀ : M₀}
  (hS : D₀.Stress S₀) {e₀ : ℂ} (henergy : ∀ f, mode (W.Y (I.ι S₀)) 1 (I.bot f) = e₀ • I.bot f)
  (heven : ∀ f, I.bot f ∈ W.parity 0)

include hF hS henergy heven

/-- **The part of highest depth of a product.**  Let `u` be the part of highest depth of the state
`a`, of the depth `d`, and let a bottom vector `f` of the depth `d'` be the part of highest depth of
`∑ g_q`, of the charge `c + q₀`.  Then the product is, up to vectors of depths less than `d + d'`,
the combination `± ∑_l C_l u₍ₗ₊ₘ₊q₀₎f`. -/
theorem exists_prodX_sub_mem {f : E} {d' : ℕ}
    (hf : (D.Dρ - c₀ • 1) (I.bot f) = (d' : ℂ) • I.bot f) {a u : M₀} (hae : a ∈ W₀.parity 0) {d : ℕ}
    (hu : u ∈ D₀.hatSpan) (huG : D₀.Gh u = 0) (hud : D₀.Dρ u = (d : ℂ) • u)
    (hua : u - a ∈ below D₀.Dρ (D₀.hatSpan ⊓ End.eigenspace D₀.Gh 0) d) {s : Finset ℤ} {g : ℤ → M}
    {q₀ : ℤ} (hq₀ : q₀ ∈ s) (hg : ∀ q ∈ s, (if q = q₀ then I.bot f else 0) - g q ∈
      below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) d') (m : ℤ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → I.prodX μ s g a m L -
      negOnePow (m + q₀ + 1) • I.symC μ u f (L + 1) (-(m + q₀) - 1) ∈
        below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) (d + d') := by
  have hbG : D.Gh (I.bot f) = 0 := by rw [bot, I.Gh_R, D₀.Gh_vacuum, map_zero]
  have hbU : I.bot f ∈ I.hatX ⊓ End.eigenspace D.Gh 0 :=
    ⟨I.bot_mem_hatX f, End.mem_eigenspace_iff.mpr (by rw [hbG, zero_smul])⟩
  have hb : I.bot f ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) (d' + 1) :=
    mem_below (Nat.lt_succ_self d') hbU hf
  have hgU : ∀ q ∈ s, g q ∈ I.hatX ⊓ End.eigenspace D.Gh 0 := fun q hq => by
    have h1 : (if q = q₀ then I.bot f else 0) ∈ I.hatX ⊓ End.eigenspace D.Gh 0 := by
      split_ifs
      · exact hbU
      · exact Submodule.zero_mem _
    have h2 := Submodule.sub_mem _ h1 (below_le _ (hg q hq))
    rwa [sub_sub_cancel] at h2
  have ha : a ∈ below D₀.Dρ (D₀.hatSpan ⊓ End.eigenspace D₀.Gh 0) (d + 1) := by
    have h1 : u ∈ below D₀.Dρ (D₀.hatSpan ⊓ End.eigenspace D₀.Gh 0) (d + 1) :=
      mem_below (Nat.lt_succ_self d) ⟨hu, End.mem_eigenspace_iff.mpr (by rw [huG, zero_smul])⟩ hud
    have h2 := Submodule.sub_mem _ h1 (below_mono (Nat.le_succ d) hua)
    rwa [sub_sub_cancel] at h2
  obtain ⟨K, hK, h1⟩ := exists_prodX_eq (μ := μ) hF hS henergy heven (fun q hq => (hgU q hq).1)
    (fun q hq => by rw [End.mem_eigenspace_iff.mp (hgU q hq).2, zero_smul]) hae
  obtain ⟨L₀, hL₀⟩ := h1 m
  refine ⟨L₀, fun L hL => ?_⟩
  -- the terms as a bilinear map
  let 𝒯 : ℤ → M₀ → M → M := fun q x y => ∑ l ∈ range (L + 1), LiOp.cre W (D.hcur μ) l
    (∑ k ∈ range (K + 1), (-1 : ℂ) ^ k • I.modeL (l + (m + q) - k) x (D.liE μ k y))
  have h𝒯l : ∀ q x x' y, 𝒯 q (x - x') y = 𝒯 q x y - 𝒯 q x' y := fun q x x' y => by
    simp only [𝒯, map_sub, LinearMap.sub_apply, smul_sub, Finset.sum_sub_distrib]
  have h𝒯r : ∀ q x y y', 𝒯 q x (y - y') = 𝒯 q x y - 𝒯 q x y' := fun q x y y' => by
    simp only [𝒯, map_sub, smul_sub, Finset.sum_sub_distrib]
  have h𝒯m : ∀ q {i j : ℕ} {x : M₀} {y : M}, i + j ≤ d + d' + 1 →
      x ∈ below D₀.Dρ (D₀.hatSpan ⊓ End.eigenspace D₀.Gh 0) i →
      y ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) j →
      𝒯 q x y ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) (d + d') := by
    intro q i j x y hij hx hy
    have hJ : ∀ (t : Fin N) (n : ℤ) (x : M), D.Gh (mode (W.Y (D.Jhat t t)) n x) =
        mode (W.Y (D.Jhat t t)) n (D.Gh x) := fun t n x => by
      have h := D.shift_Gh_Jhat t t n x
      rwa [zero_smul, add_zero] at h
    refine Submodule.sum_mem _ fun l _ => comm_mem_below (fun y hy => I.cre_mem_hatX μ hF l hy)
      (fun y => LiOp.cre_comm (fun m x => by simp only [hcur_mode, map_sum, map_smul, hJ]) l y)
      (fun y => LiOp.cre_comm (fun m x => by
        simp only [hcur_mode, map_sum, map_smul, Dρ_comm_diag]) l y)
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mode_mem_below hF hij hx
        (comm_mem_below (fun y hy => I.liE_mem_hatX μ hF k hy) (fun y => D.liE_comm μ hJ k y)
          (fun y => D.liE_comm μ (fun t n x => D.Dρ_comm_diag t n x) k y) hy) _))
  have h𝒯b : ∀ x, 𝒯 q₀ x (I.bot f) = I.symC μ x f (L + 1) (-(m + q₀) - 1) := fun x => by
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => ?_, zero_add, pow_zero, one_smul]
    · change mode (W.Y (I.ι x)) _ (LiOp.E W (D.hcur μ) 0 (I.bot f)) = _
      rw [LiOp.E_zero, show (l : ℤ) + (m + q₀) - ((0 : ℕ) : ℤ) = l - (-(m + q₀) - 1) - 1 by
        push_cast; ring]
      rfl
    · rw [D.liE_succ_eq_zero μ (fun j => ?_) k, map_zero, smul_zero]
      have h2 : ∀ t, mode (W.Y (D.Jhat t t)) ((j : ℤ) + 1) (I.bot f) = 0 := fun t => by
        have h := I.Jhat_bot t t (j + 1) f
        rwa [Nat.cast_add, Nat.cast_one, ite_eq_right (Nat.succ_ne_zero j)] at h
      simp only [hcur_mode, h2, smul_zero, Finset.sum_const_zero]
  have h2 : I.prodX μ s g a m L = ∑ q ∈ s, negOnePow (m + q + 1) • 𝒯 q a (g q) := hL₀ L hL
  have h3 : ∀ q ∈ s, negOnePow (m + q + 1) • 𝒯 q a (g q) - (if q = q₀ then
      negOnePow (m + q₀ + 1) • I.symC μ u f (L + 1) (-(m + q₀) - 1) else 0) ∈
        below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) (d + d') := by
    intro q hq
    have h4 : 𝒯 q a (g q) = 𝒯 q a (if q = q₀ then I.bot f else 0) -
        𝒯 q a ((if q = q₀ then I.bot f else 0) - g q) := by
      rw [h𝒯r, sub_sub_cancel]
    have h5 := h𝒯m q (by omega) ha (hg q hq)
    by_cases hqq : q = q₀
    · subst hqq
      rw [ite_eq_left rfl] at h4 h5
      rw [ite_eq_left rfl, ← h𝒯b, h4, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have h6 := h𝒯m q (by omega) hua hb
      rw [show 𝒯 q a (I.bot f) - 𝒯 q a (I.bot f - g q) - 𝒯 q u (I.bot f) =
        -(𝒯 q a (I.bot f - g q)) - 𝒯 q (u - a) (I.bot f) by rw [h𝒯l]; abel]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ h5) h6
    · rw [ite_eq_right hqq] at h4 h5
      have h6 : 𝒯 q a 0 = 0 := by
        have h7 := h𝒯r q a 0 0
        rwa [sub_self, sub_self] at h7
      rw [ite_eq_right hqq, sub_zero, h4, h6]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.zero_mem _) h5)
  have h4 := Submodule.sum_mem _ h3
  rw [Finset.sum_sub_distrib, ← h2, Finset.sum_ite_eq' s q₀, ite_eq_left hq₀] at h4
  exact h4

end Leading

end Depth

/-! ## §4  The charges on the module -/

section Charges

variable (μ : Fin N → ℤ)

/-- The charges of the hatted currents and the ghosts `c`. -/
def _root_.VOA.DSSln.chargeSp : Sp N → ℤ
  | Sp.e _ => 0
  | Sp.b _ => 0
  | Sp.x γ => μ γ.row - μ γ.i
  | Sp.c γ => μ γ.j - μ γ.i
  | Sp.p d => μ ⟨N - 1, by have := d.isLt; omega⟩ - μ ⟨N - 2 - d.val, by have := d.isLt; omega⟩

theorem _root_.VOA.DSSln.Data.charge_op₃ (D : Data W N ℓ) (x : Sp N × ℕ) :
    Shift (mode (W.Y (D.hcur μ)) 0) (op W D.gen₃ x) (chargeSp μ x.1 : ℂ) := by
  have h1 : ∀ {r s : Fin N}, s ≤ r → ∀ n : ℤ, Shift (mode (W.Y (D.hcur μ)) 0)
      (mode (W.Y (D.Jhat r s)) n) ((μ r - μ s : ℤ) : ℂ) := fun {r s} hsr n =>
    (shift_hcur μ fun t => D.shift_wt_Jhat hsr t n).congr (sum_rootWt μ r s)
  obtain ⟨u, n⟩ := x
  cases u with
  | e γ => rw [D.op_e₃]; exact Shift.zero _
  | b γ => rw [D.op_b₃]; exact Shift.zero _
  | x γ => exact h1 γ.i_le_row _
  | c γ => exact charge_c μ γ.i γ.j _
  | p d => exact h1 (by
      rw [Fin.le_def]
      change N - 2 - d.val ≤ N - 1
      omega) _

variable {μ}

/-- The charge of the vectors `R f v`. -/
theorem hcur_R (hF : D₀.Free) {f : E} {c : ℂ}
    (hf : mode (W.Y (D.hcur μ)) 0 (I.bot f) = c • I.bot f) {v : M₀} (hv : v ∈ D₀.hatSpan) :
    mode (W.Y (D.hcur μ)) 0 (I.R f v) =
      I.R f (mode (W₀.Y (D₀.hcur μ)) 0 v) + c • I.R f v :=
  I.shift_R₃ hF (D₀.charge_op₃ μ) (D.charge_op₃ μ) ((W₀.creation _).2 0 le_rfl) hf hv

/-- **The charges on the hatted span of the module** differ by integers from those of the bottom. -/
theorem hatX_le_charge (hF : D₀.Free) {J : Type*} [Finite J] (b : Module.Basis J ℂ E) {c₂ : ℂ}
    {q₀ : J → ℤ} (hb : ∀ j, mode (W.Y (D.hcur μ)) 0 (I.bot (b j)) = (c₂ + q₀ j) • I.bot (b j)) :
    I.hatX ≤ ⨆ q : ℤ, End.eigenspace (mode (W.Y (D.hcur μ)) 0) (c₂ + (q : ℂ)) := by
  cases nonempty_fintype J
  intro y hy
  obtain ⟨v, hv, rfl⟩ := I.exists_components b hy
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : v j ∈ ⨆ q : ℤ, End.eigenspace (mode (W₀.Y (D₀.hcur μ)) 0) (q : ℂ) := by
    rw [iSup_charge μ hF]
    exact Submodule.mem_top
  obtain ⟨s, g, hg, hsum⟩ := GradedCount.exists_sum h1
  have h2 := GradedCount.mem_of_sum_mem (E := mode (W₀.Y (D₀.hcur μ)) 0) (c := fun q : ℤ => (q : ℂ))
    Int.cast_injective (S := D₀.hatSpan) (fun x hx => D₀.mode_mem_hatSpan hF
      (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (D₀.Jhat_mem_hatSpan hF le_rfl)) hx 0)
    s g (fun q _ => End.mem_eigenspace_iff.mp (hg q)) (by rw [hsum]; exact hv j)
  rw [← hsum, map_sum]
  refine Submodule.sum_mem _ fun q hq => Submodule.mem_iSup_of_mem (q₀ j + q)
    (End.mem_eigenspace_iff.mpr ?_)
  rw [I.hcur_R hF (hb j) (h2 q hq), End.mem_eigenspace_iff.mp (hg q), map_smul]
  push_cast
  module

end Charges

/-! ## §5  Lifts of the bottom vectors -/

section Lifts

variable {I} {μ : Fin N → ℤ} {J : Type*} [Finite J] {b : Module.Basis J ℂ E} {S₀ : M₀}
  {e₀ c₀ c₁ c₂ : ℂ} {δ ε : J → ℕ} {q₀ : J → ℤ} (hF : D₀.Free) (hS : D₀.Stress S₀)
  (hb : ∀ j, mode (W.Y (D.hcur μ)) 0 (I.bot (b j)) = (c₂ + q₀ j) • I.bot (b j))

include hF hb

/-- A sum of vectors of bounded depths is a sum of such vectors with definite charges. -/
theorem exists_charge_parts {d : ℕ} {r : M}
    (hr : r ∈ below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) d) :
    ∃ (s : Finset ℤ) (g : ℤ → M), (∀ q ∈ s, g q ∈ below (D.Dρ - c₀ • 1)
      (I.hatX ⊓ End.eigenspace D.Gh 0) d ∧ mode (W.Y (D.hcur μ)) 0 (g q) = (c₂ + q) • g q) ∧
        ∑ q ∈ s, g q = r := by
  obtain ⟨s, g, hg, hsum⟩ := GradedCount.exists_sum (I.hatX_le_charge hF b hb (below_le _ hr).1)
  have h1 := GradedCount.mem_of_sum_mem (E := mode (W.Y (D.hcur μ)) 0)
    (c := fun q : ℤ => c₂ + (q : ℂ)) (fun q q' h => Int.cast_injective (add_left_cancel h))
    (S := below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) d)
    (fun x hx => comm_mem_below (fun y hy => I.hcur_mode_mem_hatX μ hF 0 hy) (fun y => by
        simp only [hcur_mode, map_sum, map_smul]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h := D.shift_Gh_Jhat t t 0 y
        rw [zero_smul, add_zero] at h
        rw [h])
      (fun y => by simp only [hcur_mode, map_sum, map_smul, Dρ_comm_diag]) hx)
    s g (fun q _ => End.mem_eigenspace_iff.mp (hg q)) (by rw [hsum]; exact hr)
  exact ⟨s, g, fun q hq => ⟨h1 q hq, End.mem_eigenspace_iff.mp (hg q)⟩, hsum⟩

include hS

/-- **The bottom vectors are the parts of highest depth of closed vectors** for the principal
character, which are sums of vectors with definite charges for the current of a coweight. -/
theorem exists_principal_lift (H : I.WeightBasis b (fun _ => 0) S₀ e₀ c₀ c₁ δ ε) (j : J) :
    ∃ (s : Finset ℤ) (g : ℤ → M), q₀ j ∈ s ∧
      (∀ q ∈ s, (if q = q₀ j then I.bot (b j) else 0) - g q ∈
        below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) (δ j)) ∧
      (∀ q ∈ s, mode (W.Y (D.hcur μ)) 0 (g q) = (c₂ + q) • g q) ∧
      ∑ q ∈ s, g q ∈ I.hatClosedX (fun _ => 0) ∧
      (D.flowDeg (fun _ => 0) (I.ι S₀) - (e₀ + c₁) • 1) (∑ q ∈ s, g q) =
        (ε j : ℂ) • ∑ q ∈ s, g q := by
  have hvac : W₀.vacuum ∈ D₀.hatSpan := D₀.vacuum_mem_hatSpan
  have h1 : D.Gh (I.bot (b j)) = 0 := by rw [bot, I.Gh_R, D₀.Gh_vacuum, map_zero]
  have h2 : (D.Dρ - c₀ • 1) (I.bot (b j)) = (δ j : ℂ) • I.bot (b j) := by
    have h3 := H.Dρ_R j hvac
    rwa [LinearMap.add_apply, D₀.Dρ_vacuum, zero_add, LinearMap.smul_apply, Module.End.one_apply,
      map_smul] at h3
  have h3 : (D.flowDeg (fun _ => 0) (I.ι S₀) - (e₀ + c₁) • 1) (I.bot (b j)) =
      (ε j : ℂ) • I.bot (b j) := by
    have h4 := H.flowDeg_R hF hS j hvac
    rwa [LinearMap.add_apply, D₀.flowDeg_vacuum, zero_add, LinearMap.smul_apply,
      Module.End.one_apply, map_smul] at h4
  have h4 : D.Pt 1 (fun _ => 0) (I.bot (b j)) = 0 := by
    rw [bot, I.Pt_R]
    have h5 : D₀.Pt 1 (fun _ => 0) W₀.vacuum = 0 := by
      simp only [Pt, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => by
        rw [(W₀.creation _).2 _ (Int.natCast_nonneg _), smul_zero]
    rw [h5, map_zero]
  obtain ⟨z, hz, hzE, hzr⟩ := H.exists_lift hF hS (I.bot_mem_hatX _) h1 h4 h2 h3
  obtain ⟨s', r, hr, hsum⟩ := exists_charge_parts hF hb hzr
  let g : ℤ → M := fun q => (if q = q₀ j then I.bot (b j) else 0) - if q ∈ s' then r q else 0
  have hg : ∑ q ∈ insert (q₀ j) s', g q = z := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_insert_self _ _),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_insert _ _), hsum,
      sub_sub_cancel]
  refine ⟨insert (q₀ j) s', g, Finset.mem_insert_self _ _, fun q _ => ?_, fun q _ => ?_, ?_, ?_⟩
  · rw [sub_sub_cancel]
    split_ifs with hq
    · exact (hr q hq).1
    · exact Submodule.zero_mem _
  · simp only [g, map_sub, smul_sub]
    congr 1
    · split_ifs with hq
      · rw [hq, hb]
      · rw [map_zero, smul_zero]
    · split_ifs with hq
      · exact (hr q hq).2
      · rw [map_zero, smul_zero]
  · rw [hg]
    exact hz
  · rw [hg]
    exact hzE

end Lifts

/-! ## §6  The theorem -/

section Theorem

variable {I} {μ : Fin N → ℤ} {σ : Fin N → ℕ} {J : Type*} [Finite J] {b : Module.Basis J ℂ E}
  {S₀ : M₀} {e₀ c₀ c₁ c₁' c₂ : ℂ} {δ ε ε' : J → ℕ} {q₀ : J → ℤ}

/-- **The reduction with a shifted character is spanned by products.**  Let the character be shifted
by the modes `σ_r = μ_{r+1} − μ_r` for a coweight `μ`.  There are homogeneous states `a_ζ` of the
algebra, closed for the shifted character, and for the vectors `b_j` of a weight basis of the bottom
homogeneous vectors `∑_q g_{j,q}` of the module, closed for the principal character, where `g_{j,q}`
has the charge `c + q` for the current of `μ`, such that the products of index `m` of `a_ζ` with
these vectors (`prodX`) span the closed vectors of ghost number zero for the shifted character.  The
products with `m + q_j < 0` are enough, if `b_j` has the charge `c + q_j`. -/
theorem exists_generators (H : I.WeightBasis b σ S₀ e₀ c₀ c₁ δ ε)
    (H' : I.WeightBasis b (fun _ => 0) S₀ e₀ c₀ c₁' δ ε') (hF : D₀.Free) (hS : D₀.Stress S₀)
    (heven : ∀ f, I.bot f ∈ W.parity 0)
    (hσ : ∀ r s : Fin N, s.val = r.val + 1 → (σ r : ℤ) = μ s - μ r)
    (hb : ∀ j, mode (W.Y (D.hcur μ)) 0 (I.bot (b j)) = (c₂ + q₀ j) • I.bot (b j)) :
    ∃ (a : (KerSlot σ →₀ ℕ) → M₀) (s : J → Finset ℤ) (g : J → ℤ → M),
      (∀ ζ, a ζ ∈ D₀.hatClosed 1 σ ∧ D₀.flowDeg σ S₀ (a ζ) = (kerDeg σ 2 ζ : ℂ) • a ζ) ∧
      (∀ j, ∀ q ∈ s j, g j q ∈ I.hatX ∧ D.Gh (g j q) = 0 ∧
        mode (W.Y (D.hcur μ)) 0 (g j q) = (c₂ + q) • g j q) ∧
      (∀ j, ∑ q ∈ s j, g j q ∈ I.hatClosedX (fun _ => 0) ∧
        (D.flowDeg (fun _ => 0) (I.ι S₀) - (e₀ + c₁') • 1) (∑ q ∈ s j, g j q) =
          (ε' j : ℂ) • ∑ q ∈ s j, g j q) ∧
      ∀ 𝒴 : Submodule ℂ M, (∀ j ζ (m : ℤ), m + q₀ j < 0 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        I.prodX μ (s j) (g j) (a ζ) m L ∈ 𝒴) → I.hatClosedX σ ≤ 𝒴 := by
  obtain ⟨u, hu, hu', hspan⟩ := D₀.exists_kernel_basis σ hF hS
  -- the lifts of the kernel on the algebra
  have h1 : ∀ ζ, ∃ a ∈ D₀.hatClosed 1 σ, D₀.flowDeg σ S₀ a = (kerDeg σ 2 ζ : ℂ) • a ∧
      u ζ - a ∈ below D₀.Dρ (D₀.hatSpan ⊓ End.eigenspace D₀.Gh 0) (kerDeg σ 1 ζ) := by
    intro ζ
    obtain ⟨a1, a2, a3, a4, a5⟩ := hu' ζ
    obtain ⟨a, ha, haE, haB⟩ := (D₀.self_weightBasis σ S₀).exists_lift hF hS (k := u ζ)
      (d := kerDeg σ 1 ζ) (e := (kerDeg σ 2 ζ : ℂ)) (by rwa [D₀.self_hatX]) a3 a2
      (by rw [zero_smul, sub_zero]; exact a4) (by
        rw [zero_add, zero_smul, sub_zero]
        exact a5)
    rw [zero_smul, sub_zero, D₀.self_hatX] at haB
    rw [zero_add, zero_smul, sub_zero] at haE
    refine ⟨a, ?_, haE, haB⟩
    have h2 := ha.1
    rw [D₀.self_hatX] at h2
    exact ⟨h2, ha.2⟩
  choose a ha haE haB using h1
  choose s g hs hg hgq hgc hgE using fun j => exists_principal_lift hF hS hb H' j
  have hgX : ∀ j, ∀ q ∈ s j, g j q ∈ I.hatX ⊓ End.eigenspace D.Gh 0 := fun j q hq => by
    have h2 : (if q = q₀ j then I.bot (b j) else 0) ∈ I.hatX ⊓ End.eigenspace D.Gh 0 := by
      split_ifs
      · exact ⟨I.bot_mem_hatX _, End.mem_eigenspace_iff.mpr (by
          rw [bot, I.Gh_R, D₀.Gh_vacuum, map_zero, zero_smul])⟩
      · exact Submodule.zero_mem _
    have h3 := Submodule.sub_mem _ h2 (below_le _ (hg j q hq))
    rwa [sub_sub_cancel] at h3
  have hgG : ∀ j, ∀ q ∈ s j, D.Gh (g j q) = 0 := fun j q hq => by
    rw [End.mem_eigenspace_iff.mp (hgX j q hq).2, zero_smul]
  refine ⟨a, s, g, fun ζ => ⟨ha ζ, haE ζ⟩, fun j q hq => ⟨(hgX j q hq).1, hgG j q hq, hgq j q hq⟩,
    fun j => ⟨hgc j, hgE j⟩, fun 𝒴 h𝒴 => ?_⟩
  have hae : ∀ ζ, a ζ ∈ W₀.parity 0 := fun ζ => D₀.even_of_Gh (ha ζ).1 (ha ζ).2.2
  have hbD : ∀ j, (D.Dρ - c₀ • 1) (I.bot (b j)) = (δ j : ℂ) • I.bot (b j) := fun j => by
    have h3 := H.Dρ_R j D₀.vacuum_mem_hatSpan
    rwa [LinearMap.add_apply, D₀.Dρ_vacuum, zero_add, LinearMap.smul_apply, Module.End.one_apply,
      map_smul] at h3
  -- the products and their parts of highest depth
  have key : ∀ (j : J) (ζ : KerSlot σ →₀ ℕ) (m : ℤ), ∃ R₀ : ℕ, ∀ R ≥ R₀, ∃ L : ℕ, R = L + 1 ∧
      I.prodX μ (s j) (g j) (a ζ) (-m - 1 - q₀ j) L ∈ I.hatClosedX σ ∧
      I.prodX μ (s j) (g j) (a ζ) (-m - 1 - q₀ j) L - negOnePow (-m) • I.symC μ (u ζ) (b j) R m ∈
        below (D.Dρ - c₀ • 1) (I.hatX ⊓ End.eigenspace D.Gh 0) (δ j + kerDeg σ 1 ζ) := by
    intro j ζ m
    obtain ⟨L₁, hL₁⟩ := exists_prodX_mem hF hS H.energy heven hσ (ha ζ) (hae ζ)
      (fun q hq => (hgX j q hq).1) (hgG j) (hgq j) (hgc j).2.1 (-m - 1 - q₀ j)
    obtain ⟨L₂, hL₂⟩ := exists_prodX_sub_mem (μ := μ) hF hS H.energy heven (hbD j) (hae ζ)
      (hu' ζ).1 (hu' ζ).2.2.1 (hu' ζ).2.2.2.1 (haB ζ) (hs j) (hg j) (-m - 1 - q₀ j)
    refine ⟨L₁ + L₂ + 1, fun R hR => ⟨R - 1, by omega, hL₁ _ (by omega), ?_⟩⟩
    have h2 := hL₂ (R - 1) (by omega)
    rwa [show -m - 1 - q₀ j + q₀ j + 1 = -m by ring, show -(-m - 1 - q₀ j + q₀ j) - 1 = m by ring,
      Nat.sub_add_cancel (by omega), add_comm (kerDeg σ 1 ζ)] at h2
  refine (hatClosedX_le_products H hF hS hσ hu hu' hspan (𝒴 := 𝒴 ⊓ I.hatClosedX σ) inf_le_right
    (fun j ζ m => ?_) (fun j ζ m => ?_)).trans inf_le_left
  · obtain ⟨R₀, hR₀⟩ := key j ζ m
    obtain ⟨L₀, hL₀⟩ := h𝒴 j ζ (-m - 1 - q₀ j) (by omega)
    refine ⟨R₀ + L₀ + 1, fun R hR => ?_⟩
    obtain ⟨L, rfl, h2, h3⟩ := hR₀ R (by omega)
    have h4 := hL₀ L (by omega)
    have h5 : I.symC μ (u ζ) (b j) (L + 1) m = negOnePow (-m) •
        (I.prodX μ (s j) (g j) (a ζ) (-m - 1 - q₀ j) L -
          (I.prodX μ (s j) (g j) (a ζ) (-m - 1 - q₀ j) L -
            negOnePow (-m) • I.symC μ (u ζ) (b j) (L + 1) m)) := by
      rw [sub_sub_cancel, smul_smul, negOnePow_mul_self, one_smul]
    rw [h5]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left ⟨h4, h2⟩)
      (Submodule.mem_sup_right h3))
  · obtain ⟨R₀, hR₀⟩ := key j ζ m
    refine ⟨R₀, fun R hR => ?_⟩
    obtain ⟨L, rfl, h2, h3⟩ := hR₀ R hR
    obtain ⟨-, -, h4, -⟩ := symC_spec (μ := μ) H hF hS (hu' ζ).1 (hu' ζ).2.2.1 (hu' ζ).2.2.2.1
      (hu' ζ).2.2.2.2 j (L + 1) m
    have h5 : (D.Dρ - c₀ • 1) (negOnePow (-m) • I.symC μ (u ζ) (b j) (L + 1) m) =
        ((δ j + kerDeg σ 1 ζ : ℕ) : ℂ) • negOnePow (-m) • I.symC μ (u ζ) (b j) (L + 1) m := by
      rw [map_smul, h4, smul_comm]
      push_cast
      rw [add_comm]
    have h6 := top_killed (Q₀ := D.Q 0) (P := D.Pt 1 σ) WeightBasis.comm_Q_zero
      WeightBasis.comm_Pt (below_le_top _ h3) h5 (by
        rw [sub_add_cancel]
        exact h2.2.1)
    rw [map_smul] at h6
    have h7 := congrArg (fun x => negOnePow (-m) • x) h6
    simp only [smul_smul, negOnePow_mul_self, one_smul, smul_zero] at h7
    exact h7

end Theorem

end Data.Induced

end

end VOA.DSSln
