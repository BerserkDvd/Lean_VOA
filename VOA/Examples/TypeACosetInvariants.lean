/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5.2), ChatGPT (Astra 6.3), Gemini (Neon)
-/
import VOA.Examples.TypeACosetComplex
import VOA.Examples.DSSlnTensorInvariants

/-!
# The diagonal invariants in the complex of the coset of `𝔰𝔩_N`

The tensor product `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` embeds in the complex of the coset
(`Examples.TypeACosetComplex`) as the vectors without ghosts (`cosetEmb`), and the embedding
preserves the products (`cosetEmb_mode`).  A vector killed by the nonnegative modes of the
diagonal currents is closed for the differential (`cosetEmb_closed`) and killed by the
nonnegative modes of the diagonal hatted currents (`cosetEmb_Jhat`): this is
`Examples.DSSlnTensorInvariants` for the currents of `V^k(𝔰𝔩_N)` and of `L₁(𝔰𝔩_N)`.

So the Miura map of the complex is defined on the invariants of the diagonal currents, that
is, on the coset, and the image `p` of an invariant satisfies the two equations

* `(θ_t₍ₘ₎ ⊗ 1 + 1 ⊗ (E_tt)₍ₘ₎) p = 0` for `m ≥ 0` (`diagTen_cosetEmb`): `p` commutes with the
  diagonal Cartan currents;
* `∑_m (V₍₋ₘ₋₁₎ ⊗ (E_{i,i+1})₍ₘ₎) p = 0` for every simple root (`scrTen_cosetEmb`): `p` is killed
  by the screening operators with coefficients.

## Main declarations

* `DSSln.cosetEmb`, `cosetEmb_mode`.
* `DSSln.cosetEmb_closed`, `cosetEmb_Jhat` — the invariants in the complex.
* `DSSln.diagTen_cosetEmb`, `scrTen_cosetEmb` — **the two equations satisfied by the Miura
  images of the invariants.**
-/

namespace VOA.DSSln

open AffineGeneral AffineGeneral.VacuumCurrents AffineGeneral.MatrixCurrent Sl2SemiInfinite
open LieAlgebra.SpecialLinear HeisenbergN
open scoped TensorProduct
open Module (End)

noncomputable section

variable (n : ℕ) (k : ℂ) (hk : k + (slD n).h ≠ 0)

/-- The embedding of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` in the complex of the coset: the vectors without
ghosts. -/
def cosetEmb : Vacuum (slD n) k ⊗[ℂ] L1Space n →ₗ[ℂ]
    (Vacuum (slD n) k ⊗[ℂ] (ghM n).V) ⊗[ℂ] L1Space n :=
  insertMid (Vacuum (slD n) k) (L1Space n) (ghM n).W.vacuum

@[simp] theorem cosetEmb_tmul (x : Vacuum (slD n) k) (y : L1Space n) :
    cosetEmb n k (x ⊗ₜ[ℂ] y) = (x ⊗ₜ[ℂ] (ghM n).W.vacuum) ⊗ₜ[ℂ] y := rfl

/-- The modes of the diagonal currents of the traceless parts of the matrix units are the
operators of the diagonal action. -/
theorem diagMode_eq (r s : Fin (n + 2)) (m : ℤ) :
    diagMode (affSVA n k hk) (l1SVA n) (fun r s => cur n k (proj (unit (r, s)))) (l1J n) r s m =
      ((universal (slD n) k).tensor (l1Cur n)).op m (proj (unit (r, s))) :=
  congrArg₂ (fun (f : End ℂ (Vacuum (slD n) k)) (g : End ℂ (L1Space n)) =>
      f.rTensor (L1Space n) + g.lTensor (Vacuum (slD n) k))
    (cur_realized n k hk (proj (unit (r, s))) m) (l1_realized n m (proj (unit (r, s))))

/-- An invariant is killed by the nonnegative modes of the diagonal currents. -/
theorem diagMode_invariant {u : Vacuum (slD n) k ⊗[ℂ] L1Space n}
    (hu : u ∈ ((universal (slD n) k).tensor (l1Cur n)).invariants) (r s : Fin (n + 2)) {m : ℤ}
    (hm : 0 ≤ m) :
    diagMode (affSVA n k hk) (l1SVA n) (fun r s => cur n k (proj (unit (r, s)))) (l1J n) r s m
      u = 0 :=
  (congrArg (fun f : End ℂ (Vacuum (slD n) k ⊗[ℂ] L1Space n) => f u)
    (diagMode_eq n k hk r s m)).trans (hu m hm _)

/-- **An invariant of the diagonal currents is closed** for the differential of the complex of
the coset. -/
theorem cosetEmb_closed {u : Vacuum (slD n) k ⊗[ℂ] L1Space n}
    (hu : u ∈ ((universal (slD n) k).tensor (l1Cur n)).invariants) :
    (cosetData n k hk).Q 0 (cosetEmb n k u) = 0 :=
  Q_insertMid_eq_zero (affSVA n k hk) (ghM n).W (l1SVA n) (affSVA_compatible n k hk)
    (ghM n).compatible (ds_gradingHyp n k hk) (dsSVA_compatible n k hk)
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk)
    (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) k hk)) (ghM n).fields (rootEquiv n) k
    (fun r s => cur n k (proj (unit (r, s)))) (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
    (cur_J_J n k hk) (Sl2CosetConcrete.voaTranslation (l1VOA n)) 1 (l1J n) (l1J_even n)
    (l1J_l1J n) (fun x => DSMor.mem_parity_zero_toSuper _ x)
    (fun r s _ _ hm => diagMode_invariant n k hk hu r s hm)

/-- **An invariant of the diagonal currents is killed by the nonnegative modes of the diagonal
hatted currents** of the complex of the coset. -/
theorem cosetEmb_Jhat {u : Vacuum (slD n) k ⊗[ℂ] L1Space n}
    (hu : u ∈ ((universal (slD n) k).tensor (l1Cur n)).invariants) (r s : Fin (n + 2)) {m : ℤ}
    (hm : 0 ≤ m) :
    mode ((cosetSVA n k hk).Y ((cosetData n k hk).Jhat r s)) m (cosetEmb n k u) = 0 := by
  have h : mode ((cosetSVA n k hk).Y ((cosetData n k hk).Jhat r s)) m (cosetEmb n k u) =
      cosetEmb n k (diagMode (affSVA n k hk) (l1SVA n)
        (fun r s => cur n k (proj (unit (r, s)))) (l1J n) r s m u) :=
    Jhat_mode_insertMid (affSVA n k hk) (ghM n).W (l1SVA n) (affSVA_compatible n k hk)
      (ghM n).compatible (ds_gradingHyp n k hk) (dsSVA_compatible n k hk)
      (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk)
      (Sl2CosetConcrete.voaTranslation (affineVOA (slD n) k hk)) (ghM n).fields (rootEquiv n) k
      (fun r s => cur n k (proj (unit (r, s)))) (fun _ _ => DSMor.mem_parity_zero_toSuper _ _)
      (cur_J_J n k hk) (Sl2CosetConcrete.voaTranslation (l1VOA n)) 1 (l1J n) (l1J_even n)
      (l1J_l1J n) (fun x => DSMor.mem_parity_zero_toSuper _ x) r s hm u
  exact h.trans ((congrArg (cosetEmb n k) (diagMode_invariant n k hk hu r s hm)).trans
    (map_zero _))

/-- **The embedding in the complex of the coset preserves the products.** -/
theorem cosetEmb_mode (a u : Vacuum (slD n) k ⊗[ℂ] L1Space n) (m : ℤ) :
    cosetEmb n k (mode ((ambient (affineVOA (slD n) k hk) (l1VOA n)).Y a) m u) =
      mode ((cosetSVA n k hk).Y (cosetEmb n k a)) m (cosetEmb n k u) :=
  insertMid_mode (affSVA n k hk) (ghM n).W (l1SVA n) (affSVA_compatible n k hk)
    (ghM n).compatible (ds_gradingHyp n k hk) (dsSVA_compatible n k hk)
    (Sl2CosetConcrete.voaParityCompatible (l1VOA n)) (coset_gradingHyp n k hk)
    (Sl2CosetConcrete.voaTensorGradingHyp _ _) (fun x => DSMor.mem_parity_zero_toSuper _ x) a u m

/-- **The Miura image of an invariant commutes with the diagonal Cartan currents**: it is killed
by the nonnegative modes of the bosons plus those of the Cartan currents of `L₁(𝔰𝔩_N)`. -/
theorem diagTen_cosetEmb {u : Vacuum (slD n) k ⊗[ℂ] L1Space n}
    (hu : u ∈ ((universal (slD n) k).tensor (l1Cur n)).invariants) (t : Fin (n + 2)) {m : ℤ}
    (hm : 0 ≤ m) :
    Data.diagTen (l1SVA n) (ℓ := k) (l1J n) t m (cosetMiura n k hk (cosetEmb n k u)) = 0 :=
  diagTen_cosetMiura n k hk t m (cosetEmb_closed n k hk hu) (cosetEmb_Jhat n k hk hu t t hm)

/-- **The Miura image of an invariant is killed by the screening operators with
coefficients.** -/
theorem scrTen_cosetEmb {i i' : Fin (n + 2)} (hi : i'.val = i.val + 1)
    {u : Vacuum (slD n) k ⊗[ℂ] L1Space n}
    (hu : u ∈ ((universal (slD n) k).tensor (l1Cur n)).invariants) :
    scrTen (l1SVA n) (scrCharge i i') (k + ((n + 2 : ℕ) : ℂ))⁻¹ (l1J n i i')
      (cosetMiura n k hk (cosetEmb n k u)) = 0 :=
  scrTen_cosetMiura n k hk hi (cosetEmb_closed n k hk hu)

end

end VOA.DSSln
