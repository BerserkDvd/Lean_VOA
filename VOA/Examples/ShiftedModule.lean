/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.LiJacobi
import VOA.Examples.Sl2CosetConcreteSimple
import VOA.Modules.ModeDensity

/-!
# The spectral flow of a module by a current

Let `V` be a vertex operator algebra and `h` a state of weight one with `h₍₀₎h = 0` whose zero mode
is diagonalizable with integral eigenvalues, the charges.  For every weak module `(M, Y)` the fields

  `Y'(u, z) = z^q Y(Δ(z)u, z)`,   `Δ(z) = exp (∑_{m ≥ 1} (−1)^{m−1} h₍ₘ₎ z^{−m} / m)`,

for the states `u` of charge `q`, make `M` into another weak module (`WeakModule.flow`), the
*spectral flow* of `M` by `h`.  In modes `u'₍ₙ₎ = ∑_k (E_k u)₍ₙ₊q₋ₖ₎`, with Li's operators `E_k`.
If `h₍₀₎ = 0`, for example for a current of a Heisenberg algebra, the spectral flow shifts the zero
modes of the currents by scalars; it is called `WeakModule.shift`.  (Li writes `Δ(z)` for the
product of the exponential with `z^{h₍₀₎}`.  Here and in `Examples.LiOperators` `Δ(z)` is the
exponential alone.)

The Jacobi identity of `Y'` is proved in `Examples.LiJacobi`.

## Main declarations

* `LiOp.E_mem_grading`, `LiOp.exists_E_eq_zero` — Li's operators of a state of weight one lower the
  weight, and act locally nilpotently.
* `WeakModule.IntegralCharges`, **`WeakModule.flow`**, **`flow_mode`**, `flow_mode_of_primary`,
  `flow_mode_of_current` — the spectral flow and its modes.
* `IsIrreducible.flow`, `Schur.flow` — it preserves irreducibility and Schur's property.
* `WeakModule.shift`, `shift_mode_of_current` — the spectral flow for `h₍₀₎ = 0`.
* `LiOp.L0_E`, `WeakModule.flowEnergy`, **`flowEnergy_mode`** — the energy `L₀ + h₍₀₎` has the
  commutators of a grading with the modes of the spectral flow.
* `WeakModule.flow_mode_conformal` — the conformal vector on the spectral flow.

## References
* H. Li, *The physics superselection principle in vertex operator algebra theory*, J. Algebra 196
  (1997) 436–457; arXiv:q-alg/9504026, under another title.
-/

namespace VOA

open Module (End)
open Finset (range)

universe u v

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱]

/-! ## §1  Li's operators of a state of weight one -/

namespace LiOp

variable {W : VertexOperatorAlgebra 𝒱} {h : 𝒱}

/-- Li's operator `E_k` of a state of weight one lowers the weight by `k`. -/
theorem E_mem_grading (h1 : h ∈ W.grading 1) (k : ℕ) : ∀ {d : ℤ} {v : 𝒱}, v ∈ W.grading d →
    E W.toPreVertexAlgebra.toSuper h k v ∈ W.grading (d - k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro d v hv
  rcases k with _ | k
  · simpa using hv
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← Submodule.smul_mem_iff _ hne, E_succ]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h2 := ih (k - m) (by omega) (W.grading_mode h h1 v hv ((m : ℤ) + 1))
  rwa [show 1 + d - ((m : ℤ) + 1) - 1 - ((k - m : ℕ) : ℤ) = d - ((k + 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hm']; ring] at h2

/-- `E_1 = h₍₁₎`. -/
theorem E_one : E W.toPreVertexAlgebra.toSuper h 1 = mode (W.Y h) 1 := by
  refine LinearMap.ext fun x => ?_
  have h2 := E_succ W.toPreVertexAlgebra.toSuper h 0 x
  rw [Nat.cast_zero, zero_add, one_smul, Finset.sum_range_one, pow_zero, one_smul, E_zero] at h2
  exact h2

/-- Li's operators of positive index kill the states that are killed by the positive modes. -/
theorem E_succ_eq_zero {v : 𝒱} (hv : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 1) v = 0) (k : ℕ) :
    E W.toPreVertexAlgebra.toSuper h (k + 1) v = 0 := by
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  refine (smul_eq_zero.mp ((E_succ W.toPreVertexAlgebra.toSuper h k v).trans ?_)).resolve_left hne
  refine Finset.sum_eq_zero fun m _ => ?_
  change _ • E W.toPreVertexAlgebra.toSuper h (k - m) (mode (W.Y h) ((m : ℤ) + 1) v) = 0
  rw [hv m, map_zero, smul_zero]

/-- Li's operators of index at least two kill the states `u` with `h₍₁₎u ∈ ℂ𝟙` and `h₍ₘ₎u = 0` for
`m ≥ 2`. -/
theorem E_two_eq_zero {v : 𝒱} {c : ℂ} (hc : mode (W.Y h) 1 v = c • W.vacuum)
    (hv : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 2) v = 0) (k : ℕ) :
    E W.toPreVertexAlgebra.toSuper h (k + 2) v = 0 := by
  have hne : (((k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  refine (smul_eq_zero.mp
    ((E_succ W.toPreVertexAlgebra.toSuper h (k + 1) v).trans ?_)).resolve_left hne
  refine Finset.sum_eq_zero fun m _ => ?_
  change _ • E W.toPreVertexAlgebra.toSuper h (k + 1 - m) (mode (W.Y h) ((m : ℤ) + 1) v) = 0
  rcases m with _ | m
  · rw [Nat.cast_zero, zero_add, hc, map_smul, Nat.sub_zero,
      E_succ_eq_zero (fun m => (W.creation h).2 _ (by positivity)) k, smul_zero, smul_zero]
  · rw [Nat.cast_succ, add_assoc, one_add_one_eq_two, hv m, map_zero, smul_zero]

/-- On every state all but finitely many of Li's operators vanish. -/
theorem exists_E_eq_zero (h1 : h ∈ W.grading 1) (v : 𝒱) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → E W.toPreVertexAlgebra.toSuper h k v = 0 := by
  have hv : v ∈ ⨆ d, W.grading d := by
    rw [W.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem d v hv =>
    refine ⟨(d + 1).toNat, fun k hk => ?_⟩
    have h2 := E_mem_grading h1 k hv
    rwa [W.positivity _ (by omega), Submodule.mem_bot] at h2
  | zero => exact ⟨0, fun k _ => map_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨K, hK⟩ := hu
    obtain ⟨L, hL⟩ := hv
    exact ⟨max K L, fun k hk => by
      rw [map_add, hK k (le_trans (le_max_left _ _) hk), hL k (le_trans (le_max_right _ _) hk),
        add_zero]⟩

/-- A state of weight one with `h₍₀₎h = 0` is a current. -/
theorem exists_isCurrent (h1 : h ∈ W.grading 1) (h0 : mode (W.Y h) 0 h = 0) :
    ∃ c : ℂ, IsCurrent W.toPreVertexAlgebra.toSuper h c := by
  have h2 := W.grading_mode h h1 h h1 1
  rw [show (1 : ℤ) + 1 - 1 - 1 = 0 by ring, W.vacuum_grade, Submodule.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, DSMor.mem_parity_zero_toSuper _ _, hc.symm, fun j hj => ?_⟩
  change mode (W.Y h) j h = 0
  rcases j with _ | j
  · rw [Nat.cast_zero, h0]
  · have h3 := W.grading_mode h h1 h h1 ((j + 1 : ℕ) : ℤ)
    rwa [W.positivity _ (by push_cast; omega), Submodule.mem_bot] at h3

/-- Li's operators commute with the zero mode of `h`. -/
theorem E_mem_eigenspace (h1 : h ∈ W.grading 1) (h0 : mode (W.Y h) 0 h = 0) {c : ℂ} (k : ℕ) :
    ∀ {v : 𝒱}, v ∈ End.eigenspace (mode (W.Y h) 0) c →
      E W.toPreVertexAlgebra.toSuper h k v ∈ End.eigenspace (mode (W.Y h) 0) c := by
  obtain ⟨c₁, hc₁⟩ := exists_isCurrent h1 h0
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hv
  rcases k with _ | k
  · rwa [E_zero]
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← Submodule.smul_mem_iff _ hne, E_succ]
  refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (ih (k - m) (by omega) ?_)
  rw [End.mem_eigenspace_iff] at hv ⊢
  have h2 := hc₁.comm (Sl2CosetConcrete.voaTranslation W) 0 (m + 1) v
  rw [Nat.cast_zero, Nat.cast_succ] at h2
  refine h2.trans ?_
  change mode (W.Y h) ((m : ℤ) + 1) (mode (W.Y h) 0 v) = _
  rw [hv, map_smul]
  rfl

/-- The states of weight less than `d`. -/
def below (W : VertexOperatorAlgebra 𝒱) (d : ℤ) : Submodule ℂ 𝒱 :=
  ⨆ e : ℤ, ⨆ _ : e < d, W.grading e

theorem mem_below {d e : ℤ} (he : e < d) {v : 𝒱} (hv : v ∈ W.grading e) : v ∈ below W d :=
  Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem he hv)

theorem below_mono {d e : ℤ} (hde : d ≤ e) : below W d ≤ below W e :=
  iSup_le fun _ => iSup_le fun h _ hv => mem_below (lt_of_lt_of_le h hde) hv

theorem below_zero : below W 0 = ⊥ :=
  iSup_eq_bot.mpr fun e => iSup_eq_bot.mpr fun he => W.positivity e he

theorem exists_mem_below (v : 𝒱) : ∃ d : ℕ, v ∈ below W d := by
  have hv : v ∈ ⨆ d, W.grading d := by
    rw [W.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem e v hv => exact ⟨(e + 1).toNat, mem_below (by omega) hv⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨max a b, Submodule.add_mem _ (below_mono (by simp) ha) (below_mono (by simp) hb)⟩

theorem E_mem_below (h1 : h ∈ W.grading 1) (k : ℕ) {d : ℤ} {v : 𝒱} (hv : v ∈ below W (d + 1)) :
    E W.toPreVertexAlgebra.toSuper h (k + 1) v ∈ below W d := by
  have h2 : below W (d + 1) ≤ (below W d).comap (E W.toPreVertexAlgebra.toSuper h (k + 1)) := by
    refine iSup_le fun e => iSup_le fun he v hv => ?_
    exact mem_below (by push_cast; omega) (E_mem_grading h1 (k + 1) hv)
  exact h2 hv

end LiOp

/-! ## §2  The spectral flow -/

namespace WeakModule

variable {W : VertexOperatorAlgebra 𝒱} {M : Type v} [AddCommGroup M] [Module ℂ M]
  (A : WeakModule W M) {h : 𝒱}

/-- **A current with integral charges**: a state of weight one with `h₍₀₎h = 0` whose zero mode is
diagonalizable with integral eigenvalues. -/
structure IntegralCharges (W : VertexOperatorAlgebra 𝒱) (h : 𝒱) : Prop where
  weight : h ∈ W.grading 1
  self : mode (W.Y h) 0 h = 0
  span : ⨆ q : ℤ, End.eigenspace (mode (W.Y h) 0) (q : ℂ) = ⊤

variable (hh : IntegralCharges W h)

include hh in
theorem mem_iSup_charges (u : 𝒱) :
    u ∈ ⨆ q : ℤ, End.eigenspace (mode (W.Y h) 0) (q : ℂ) := hh.span ▸ Submodule.mem_top

include hh in
theorem IntegralCharges.span_toSuper :
    ⨆ q : ℤ, End.eigenspace (mode (W.toPreVertexAlgebra.toSuper.Y h) 0) (q : ℂ) = ⊤ := hh.span

/-- The fields of the spectral flow: `Y'(u, z) = z^q Y(Δ(z)u, z)` on the states of charge `q`. -/
noncomputable def flowYM : 𝒱 →ₗ[ℂ] (End ℂ M)⟦z^±⟧ :=
  LiOp.flowY (LiOp.exists_E_eq_zero hh.weight) A.YM hh.span_toSuper

theorem flowYM_mode {q : ℤ} {u : 𝒱} (hu : u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ)) {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → LiOp.E W.toPreVertexAlgebra.toSuper h k u = 0) (n : ℤ) (x : M) :
    mode (A.flowYM hh u) n x =
      ∑ k ∈ range K, mode (A.YM (LiOp.E W.toPreVertexAlgebra.toSuper h k u)) (n + q - k) x :=
  (congrArg (fun F : (End ℂ M)⟦z^±⟧ => mode F n x)
    (LiOp.flowY_of_mem (LiOp.exists_E_eq_zero hh.weight) A.YM hh.span_toSuper hu)).trans
      (LiOp.chargeY_mode _ A.YM q u hK n x)

/-- The fields of the spectral flow on a state that is killed by the positive modes of `h`. -/
theorem flowYM_mode_of_primary {q : ℤ} {u : 𝒱}
    (hu : u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ))
    (hp : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 1) u = 0) (n : ℤ) (x : M) :
    mode (A.flowYM hh u) n x = mode (A.YM u) (n + q) x := by
  rw [A.flowYM_mode hh hu (K := 1) (fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact LiOp.E_succ_eq_zero hp j), Finset.sum_range_one, LiOp.E_zero, Nat.cast_zero, sub_zero]
  rfl

/-- **The spectral flow** of a weak module by a current with integral charges: the same space with
the fields `Y'(u, z) = z^q Y(Δ(z)u, z)` for the states `u` of charge `q`. -/
noncomputable def flow : WeakModule W M :=
  ofJacobiSum (A.flowYM hh)
    (by
      have h0 : W.vacuum ∈ End.eigenspace (mode (W.Y h) 0) ((0 : ℤ) : ℂ) := by
        rw [End.mem_eigenspace_iff, (W.creation h).2 0 le_rfl, Int.cast_zero, zero_smul]
      apply FormalDist.ext
      intro e
      refine LinearMap.ext fun x => ?_
      have h2 := A.flowYM_mode_of_primary hh h0 (fun m => (W.creation h).2 _ (by positivity))
        (-e - 1) x
      rw [A.vacuum_YM, mode_apply, mode_apply, show -(-e - 1) - 1 = e by ring,
        show -(-e - 1 + 0) - 1 = e by ring] at h2
      exact h2)
    (fun u x => LiOp.flowY_truncation _ A.YM hh.span_toSuper (fun u => A.truncation u x) u)
    (fun u v x ℓ m n => by
      obtain ⟨c, hc⟩ := LiOp.exists_isCurrent hh.weight hh.self
      exact LiOp.flowY_jacobi _ A.YM hh.span_toSuper (Sl2CosetConcrete.voaTranslation W) hc (P := ⊤)
        (fun _ _ _ => Submodule.mem_top) (fun u _ => by
          simp only [top_inf_eq]
          exact mem_iSup_charges hh u) (fun u _ v _ ℓ m n => A.jacobi_sum u v x ℓ m n)
        Submodule.mem_top Submodule.mem_top ℓ m n)

/-- **The modes of the spectral flow**: `u'₍ₙ₎ = ∑_k (E_k u)₍ₙ₊q₋ₖ₎` for a state `u` of charge
`q`. -/
theorem flow_mode {q : ℤ} {u : 𝒱} (hu : u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ)) {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → LiOp.E W.toPreVertexAlgebra.toSuper h k u = 0) (n : ℤ) (x : M) :
    mode ((A.flow hh).YM u) n x =
      ∑ k ∈ range K, mode (A.YM (LiOp.E W.toPreVertexAlgebra.toSuper h k u)) (n + q - k) x :=
  A.flowYM_mode hh hu hK n x

/-- **The modes of the spectral flow for a state that is killed by the positive modes of `h`** are
its modes, with the index shifted by the charge. -/
theorem flow_mode_of_primary {q : ℤ} {u : 𝒱} (hu : u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ))
    (hp : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 1) u = 0) (n : ℤ) (x : M) :
    mode ((A.flow hh).YM u) n x = mode (A.YM u) (n + q) x :=
  A.flowYM_mode_of_primary hh hu hp n x

/-- **The modes of the spectral flow for a current of charge zero**: `u'₍ₙ₎ = u₍ₙ₎ + δ_{n,0} c` for
a state `u` with `h₍₀₎u = 0`, `h₍₁₎u = c 𝟙` and `h₍ₘ₎u = 0` for `m ≥ 2`. -/
theorem flow_mode_of_current {u : 𝒱} {c : ℂ}
    (hu : u ∈ End.eigenspace (mode (W.Y h) 0) ((0 : ℤ) : ℂ))
    (hc : mode (W.Y h) 1 u = c • W.vacuum) (h2 : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 2) u = 0)
    (n : ℤ) (x : M) :
    mode ((A.flow hh).YM u) n x = mode (A.YM u) n x + if n = 0 then c • x else 0 := by
  rw [A.flow_mode hh hu (K := 2) (fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact LiOp.E_two_eq_zero hc h2 j), Finset.sum_range_succ, Finset.sum_range_one, LiOp.E_zero,
    LiOp.E_one, Nat.cast_zero, sub_zero, Nat.cast_one, add_zero]
  change _ + mode (A.YM (mode (W.Y h) 1 u)) (n - 1) x = _
  rw [hc, map_smul, mode_smul, LinearMap.smul_apply, A.vacuum_YM, mode_one]
  congr 1
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [ite_eq_right hn, ite_eq_right (by omega), LinearMap.zero_apply, smul_zero]

/-! ## §3  Submodules, and Schur's property -/

/-- **The modes of a module are combinations of the modes of its spectral flow**: a space of
operators that contains the modes of the spectral flow contains the modes of the module. -/
theorem mode_mem_of_flow {S : Submodule ℂ (End ℂ M)}
    (hS : ∀ (u : 𝒱) (n : ℤ), mode ((A.flow hh).YM u) n ∈ S) (u : 𝒱) (n : ℤ) :
    mode (A.YM u) n ∈ S := by
  -- by induction on the weight, for the states of a given charge
  have key : ∀ (d : ℕ) (q : ℤ) (u : 𝒱), u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ) →
      u ∈ LiOp.below W d → ∀ n : ℤ, mode (A.YM u) n ∈ S := by
    intro d
    induction d with
    | zero =>
      intro q u _ hu n
      rw [Nat.cast_zero, LiOp.below_zero, Submodule.mem_bot] at hu
      rw [hu, map_zero, mode_zero]
      exact Submodule.zero_mem _
    | succ d ih =>
      intro q u hq hu n
      obtain ⟨K, hK⟩ := LiOp.exists_E_eq_zero hh.weight u
      -- the states `E_k u`, `k ≥ 1`, have the same charge and a lower weight
      have hE : ∀ k : ℕ, mode (A.YM (LiOp.E W.toPreVertexAlgebra.toSuper h (k + 1) u))
          (n - (k + 1 : ℕ)) ∈ S := fun k =>
        ih q _ (LiOp.E_mem_eigenspace hh.weight hh.self (k + 1) hq)
          (LiOp.E_mem_below hh.weight k (by rwa [Nat.cast_succ] at hu)) _
      have h1 : mode (A.YM u) n = mode ((A.flow hh).YM u) (n - q) -
          ∑ k ∈ range K, mode (A.YM (LiOp.E W.toPreVertexAlgebra.toSuper h (k + 1) u))
            (n - (k + 1 : ℕ)) := by
        refine LinearMap.ext fun x => ?_
        rw [LinearMap.sub_apply, A.flow_mode hh hq (K := K + 1) (fun k hk => hK k (by omega)),
          Finset.sum_range_succ', LiOp.E_zero, LinearMap.sum_apply]
        simp only [sub_add_cancel]
        rw [Nat.cast_zero, sub_zero, add_sub_cancel_left]
        rfl
      rw [h1]
      exact Submodule.sub_mem _ (hS _ _) (Submodule.sum_mem _ fun k _ => hE k)
  have hu := mem_iSup_charges hh u
  induction hu using Submodule.iSup_induction' with
  | mem q u hu =>
    obtain ⟨d, hd⟩ := LiOp.exists_mem_below (W := W) u
    exact key d q u hu hd n
  | zero => rw [map_zero, mode_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add, mode_add]; exact Submodule.add_mem _ hu hv

/-- **The spectral flow of an irreducible module is irreducible.** -/
theorem IsIrreducible.flow {A : WeakModule W M} (hA : A.IsIrreducible) :
    (A.flow hh).IsIrreducible := by
  refine ⟨hA.1, fun P => ?_⟩
  let S : Submodule ℂ (End ℂ M) :=
    { carrier := {T | ∀ x ∈ P.carrier, T x ∈ P.carrier}
      add_mem' := fun ha hb x hx => Submodule.add_mem _ (ha x hx) (hb x hx)
      zero_mem' := fun _ _ => Submodule.zero_mem _
      smul_mem' := fun c _ ha x hx => Submodule.smul_mem _ c (ha x hx) }
  exact hA.2 ⟨P.carrier, fun u n {x} hx =>
    A.mode_mem_of_flow hh (S := S) (fun u n x hx => P.act_mem u n hx) u n x hx⟩

/-- **Schur's property passes to the spectral flow.** -/
theorem Schur.flow {A : WeakModule W M} (hA : A.Schur) : (A.flow hh).Schur := by
  intro f hf
  let S : Submodule ℂ (End ℂ M) :=
    { carrier := {T | ∀ x, f (T x) = T (f x)}
      add_mem' := fun ha hb x => by simp only [LinearMap.add_apply, map_add, ha x, hb x]
      zero_mem' := fun x => by simp only [LinearMap.zero_apply, map_zero]
      smul_mem' := fun c _ ha x => by simp only [LinearMap.smul_apply, map_smul, ha x] }
  exact hA f fun u n x => A.mode_mem_of_flow hh (S := S) (fun u n x => hf u n x) u n x

/-! ## §4  The shift by a current without charges -/

/-- A current of weight one with `h₍₀₎ = 0` has the charge zero on every state. -/
theorem IntegralCharges.of_zero (h1 : h ∈ W.grading 1) (h0 : mode (W.Y h) 0 = 0) :
    IntegralCharges W h where
  weight := h1
  self := by rw [h0, LinearMap.zero_apply]
  span := eq_top_iff.mpr fun x _ => Submodule.mem_iSup_of_mem 0 (by
    rw [End.mem_eigenspace_iff, h0, LinearMap.zero_apply, Int.cast_zero, zero_smul])

variable (h1 : h ∈ W.grading 1) (h0 : mode (W.Y h) 0 = 0)

/-- **The module shifted by a current** `h` of weight one with `h₍₀₎ = 0`: the spectral flow by `h`,
that is the same space with the fields `Y'(u, z) = Y(Δ(z)u, z)`. -/
noncomputable def shift : WeakModule W M := A.flow (IntegralCharges.of_zero h1 h0)

include h0 in
theorem mem_charge_zero (u : 𝒱) : u ∈ End.eigenspace (mode (W.Y h) 0) ((0 : ℤ) : ℂ) := by
  rw [End.mem_eigenspace_iff, h0, LinearMap.zero_apply, Int.cast_zero, zero_smul]

theorem shift_mode {u : 𝒱} {K : ℕ}
    (hK : ∀ k : ℕ, K ≤ k → LiOp.E W.toPreVertexAlgebra.toSuper h k u = 0) (n : ℤ) (x : M) :
    mode ((A.shift h1 h0).YM u) n x =
      ∑ k ∈ range K, mode (A.YM (LiOp.E W.toPreVertexAlgebra.toSuper h k u)) (n - k) x := by
  have h2 := A.flow_mode (IntegralCharges.of_zero h1 h0) (mem_charge_zero h0 u) hK n x
  rwa [add_zero] at h2

theorem shift_mode_of_current {u : 𝒱} {c : ℂ} (hc : mode (W.Y h) 1 u = c • W.vacuum)
    (h2 : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 2) u = 0) (n : ℤ) (x : M) :
    mode ((A.shift h1 h0).YM u) n x = mode (A.YM u) n x + if n = 0 then c • x else 0 :=
  A.flow_mode_of_current _ (mem_charge_zero h0 u) hc h2 n x

end WeakModule

/-! ## §5  The energy of a spectral flow -/

/-- Li's operators lower the weight. -/
theorem LiOp.L0_E {W : VertexOperatorAlgebra 𝒱} {h : 𝒱} (h1 : h ∈ W.grading 1) (k : ℕ) (v : 𝒱) :
    W.L 0 (LiOp.E W.toPreVertexAlgebra.toSuper h k v) =
      LiOp.E W.toPreVertexAlgebra.toSuper h k (W.L 0 v) -
        (k : ℂ) • LiOp.E W.toPreVertexAlgebra.toSuper h k v := by
  have hv : v ∈ ⨆ d, W.grading d := by rw [W.isInternal.submodule_iSup_eq_top]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem d v hv =>
    rw [W.L_zero_grading v hv, W.L_zero_grading _ (LiOp.E_mem_grading h1 k hv),
      map_smul, ← sub_smul]
    push_cast
    rfl
  | zero => simp only [map_zero, smul_zero, sub_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy, smul_add]; abel

namespace WeakModule

variable {W : VertexOperatorAlgebra 𝒱} {M : Type v} [AddCommGroup M] [Module ℂ M]
  (A : WeakModule W M)

/-- The energy of the spectral flow by a current `h`, up to a constant: `L₀ + h₍₀₎`. -/
def flowEnergy (h : 𝒱) : End ℂ M := mode (A.YM W.conformalVector) 1 + mode (A.YM h) 0

variable {h : 𝒱} (hh : IntegralCharges W h)

/-- **The energy of the spectral flow** has the commutators of a grading with its modes:
`[D, u'₍ₙ₎] = (L₀u)'₍ₙ₎ − (n + 1) u'₍ₙ₎`. -/
theorem flowEnergy_mode (u : 𝒱) (n : ℤ) (x : M) :
    A.flowEnergy h (mode ((A.flow hh).YM u) n x) =
      mode ((A.flow hh).YM u) n (A.flowEnergy h x) + mode ((A.flow hh).YM (W.L 0 u)) n x -
        ((n : ℂ) + 1) • mode ((A.flow hh).YM u) n x := by
  have hu := mem_iSup_charges hh u
  induction hu using Submodule.iSup_induction' with
  | zero => simp only [map_zero, mode_zero, LinearMap.zero_apply, smul_zero, add_zero, sub_zero]
  | add u v _ _ hu hv =>
    simp only [map_add, mode_add, LinearMap.add_apply, hu, hv, smul_add]
    abel
  | mem q u hu =>
    -- `L₀` preserves the charge
    have hq : mode (W.Y h) 0 u = (q : ℂ) • u := End.mem_eigenspace_iff.mp hu
    have hL : W.L 0 u ∈ End.eigenspace (mode (W.Y h) 0) (q : ℂ) := by
      rw [End.mem_eigenspace_iff]
      have h1 := (adjointWeakModule W).L0_mode h 0 u
      change W.L 0 (mode (W.Y h) 0 u) = mode (W.Y h) 0 (W.L 0 u) + mode (W.Y (W.L 0 h)) 0 u -
        (((0 : ℤ) : ℂ) + 1) • mode (W.Y h) 0 u at h1
      rw [W.L_zero_grading h hh.weight, Int.cast_one, Int.cast_zero, zero_add, one_smul, one_smul,
        add_sub_cancel_right, hq, map_smul] at h1
      exact h1.symm
    obtain ⟨K₁, h₁⟩ := LiOp.exists_E_eq_zero hh.weight u
    obtain ⟨K₂, h₂⟩ := LiOp.exists_E_eq_zero hh.weight (W.L 0 u)
    set K := max K₁ K₂ with hK
    have hK₁ : ∀ k : ℕ, K ≤ k → LiOp.E W.toPreVertexAlgebra.toSuper h k u = 0 :=
      fun k hk => h₁ k (by omega)
    have hK₂ : ∀ k : ℕ, K ≤ k → LiOp.E W.toPreVertexAlgebra.toSuper h k (W.L 0 u) = 0 :=
      fun k hk => h₂ k (by omega)
    rw [A.flow_mode hh hu hK₁, A.flow_mode hh hu hK₁, A.flow_mode hh hL hK₂, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hE : mode (W.Y h) 0 (LiOp.E W.toPreVertexAlgebra.toSuper h k u) =
        (q : ℂ) • LiOp.E W.toPreVertexAlgebra.toSuper h k u :=
      End.mem_eigenspace_iff.mp (LiOp.E_mem_eigenspace hh.weight hh.self k hu)
    rw [flowEnergy, LinearMap.add_apply, LinearMap.add_apply, A.L0_mode, A.zero_mode_mode, hE,
      LiOp.L0_E hh.weight, map_smul, mode_smul, LinearMap.smul_apply, map_sub, mode_sub,
      LinearMap.sub_apply, map_smul, mode_smul, LinearMap.smul_apply, map_add]
    push_cast
    module

/-- **The conformal vector on the spectral flow**: `ω'₍ₙ₎ = ω₍ₙ₎ + h₍ₙ₋₁₎ + (c/2) δ_{n,1}`, for a
current `h` that is primary of weight one, with `h₍₁₎h = c 𝟙`. -/
theorem flow_mode_conformal {c : ℂ} (h0 : mode (W.Y h) 0 W.conformalVector = 0)
    (h1 : mode (W.Y h) 1 W.conformalVector = h)
    (h2 : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 2) W.conformalVector = 0)
    (hc : mode (W.Y h) 1 h = c • W.vacuum) (hc2 : ∀ m : ℕ, mode (W.Y h) ((m : ℤ) + 2) h = 0) (n : ℤ)
    (x : M) :
    mode ((A.flow hh).YM W.conformalVector) n x = mode (A.YM W.conformalVector) n x +
      mode (A.YM h) (n - 1) x + (if n = 1 then (c / 2) • x else 0) := by
  have hq : W.conformalVector ∈ End.eigenspace (mode (W.Y h) 0) ((0 : ℤ) : ℂ) := by
    rw [End.mem_eigenspace_iff, h0, Int.cast_zero, zero_smul]
  -- Li's operators on the conformal vector
  have hE : ∀ k : ℕ, ((k : ℂ) + 1) • LiOp.E W.toPreVertexAlgebra.toSuper h (k + 1)
    W.conformalVector =
      LiOp.E W.toPreVertexAlgebra.toSuper h k h := by
    intro k
    refine (LiOp.E_succ W.toPreVertexAlgebra.toSuper h k W.conformalVector).trans ?_
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, one_smul, Nat.sub_zero, Nat.cast_zero, zero_add]
      exact congrArg (LiOp.E W.toPreVertexAlgebra.toSuper h k) h1
    · intro m _ hm
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have h3 : mode (W.Y h) (((m' + 1 : ℕ) : ℤ) + 1) W.conformalVector = 0 := by
        rw [show ((m' + 1 : ℕ) : ℤ) + 1 = (m' : ℤ) + 2 by push_cast; ring]
        exact h2 m'
      change _ • LiOp.E W.toPreVertexAlgebra.toSuper h _
        (mode (W.Y h) (((m' + 1 : ℕ) : ℤ) + 1) W.conformalVector) = 0
      rw [h3, map_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  have e1 : LiOp.E W.toPreVertexAlgebra.toSuper h 1 W.conformalVector = h := by
    have h3 := hE 0
    rwa [Nat.cast_zero, zero_add, one_smul, LiOp.E_zero, Module.End.one_apply] at h3
  have e2 : LiOp.E W.toPreVertexAlgebra.toSuper h 2 W.conformalVector = (c / 2) • W.vacuum := by
    have h3 := hE 1
    rw [LiOp.E_one, hc] at h3
    have h4 : (((1 : ℕ) : ℂ) + 1) ≠ 0 := by norm_num
    rw [← smul_right_injective _ h4 |>.eq_iff]
    refine h3.trans ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring
  have e3 : ∀ k : ℕ, 3 ≤ k → LiOp.E W.toPreVertexAlgebra.toSuper h k W.conformalVector = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 + 1 := ⟨k - 3, by omega⟩
    have h3 := hE (j + 2)
    rw [LiOp.E_two_eq_zero hc hc2 j] at h3
    exact (smul_eq_zero.mp h3).resolve_left (Nat.cast_add_one_ne_zero _)
  rw [A.flow_mode hh hq e3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    LiOp.E_zero, Module.End.one_apply, e1, e2, map_smul, mode_smul, LinearMap.smul_apply]
  have h5 := A.act_vacuum (n + 0 - ((2 : ℕ) : ℤ)) x
  rw [act_def] at h5
  rw [h5, Nat.cast_zero, Nat.cast_one, sub_zero, add_zero]
  by_cases hn : n = 1
  · rw [ite_eq_left (by rw [hn]; norm_num), ite_eq_left hn]
  · rw [ite_eq_right (by push_cast; omega), ite_eq_right hn, smul_zero]

end WeakModule

end VOA
