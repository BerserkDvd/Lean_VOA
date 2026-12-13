/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Examples.CubicCoset

/-!
# Top product of a symmetric cubic current state

In a nonnegatively graded algebra with a vacuum line, the degree-zero
part of a normal ordered cube against weight three only sees three
first modes. Polarization handles the noncommuting current directions.
-/

namespace VOA.AffineGeneral.VacuumCurrents
open Sl2SemiInfinite Sl2CosetConcrete InvariantCubic
open Module (End)
noncomputable section

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {κ : LinearMap.BilinForm ℂ 𝔤} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module ℂ M]
  {k l : ℂ} (D : LieData κ ι) (t : InvariantCubic 𝔤)

variable {U : SuperVertexAlgebra M}

/-- Conditions on the ambient grading used to compute top products. -/
structure VacuumGrading (U : SuperVertexAlgebra M) : Prop where
  even : ∀ u, u ∈ U.parity 0
  positive : DSMor.NatSupported U.grading
  line : U.grading 0 = ℂ ∙ U.vacuum

/-- Currents with their given mode realization and weight. -/
structure CurrentFields (U : SuperVertexAlgebra M) (A : VacuumCurrents κ k U.vacuum) : Prop where
  real : Realized U A
  one : ∀ a, A.op (-1) a U.vacuum ∈ U.grading 1

variable {A : VacuumCurrents κ k U.vacuum} {B : VacuumCurrents κ l U.vacuum}
  (V : VacuumGrading U) (H : TranslationCovariant U)
  (X : CurrentFields U A) (Y : CurrentFields U B)

namespace VacuumGrading

theorem negative {n : ℤ} (hn : n < 0) {x : M} (hx : x ∈ U.grading n) (V : VacuumGrading U) :
    x = 0 := by
  have h : ¬ ∃ m : ℕ, (m : ℂ) = n := by
    rintro ⟨m, hm⟩
    have he : (m : ℤ) = n := by exact_mod_cast hm
    omega
  rwa [V.positive _ h, Submodule.mem_bot] at hx

end VacuumGrading

namespace CurrentFields

include X in
theorem shift (x : 𝔤) (n d : ℤ) {u : M} (hu : u ∈ U.grading d) :
    A.op n x u ∈ U.grading ((d-n : ℤ) : ℂ) := by
  have e := U.grading_mode _ (X.one x) u hu n
  rw [X.real, show 1 + (d : ℂ) - n - 1 = ↑(d - n) by push_cast; ring] at e
  exact e

include V in
theorem kill (A : VacuumCurrents κ k U.vacuum) (x : 𝔤) (n : ℤ) (hn : n ≤ 0)
    {u : M} (hu : u ∈ U.grading n) :
    A.op n x u = 0 := by
  rcases hn.eq_or_lt with h | h
  · subst n
    rw [Int.cast_zero, V.line, Submodule.mem_span_singleton] at hu
    obtain ⟨r, rfl⟩ := hu
    rw [map_smul, A.vacuum 0 le_rfl, smul_zero]
  · rw [V.negative h hu, map_zero]

include V H X in
private theorem split_top (x : 𝔤) (p d : ℤ) {z u : M}
    (hz : z ∈ U.grading p) (hu : u ∈ U.grading d) (h0 : A.op 0 x z = 0) :
    mode (U.Y (A.op (-1) x z)) (p+d) u =
      ∑ᶠ j : ℤ, if j < -1 then mode (U.Y z) (p+d+j) (A.op (-j-1) x u) else 0 := by
  rw [← X.real (-1), H.normal_product_mode (V.even _) (V.even _)]
  apply finsum_congr
  intro j
  rw [normalOrderedε_apply, koszul_zero_left]
  by_cases hj : 0 ≤ j
  · rw [ite_eq_left hj, ite_eq_right (by omega)]
    have e := U.grading_mode z hz u hu (p+d+j)
    rw [show (p : ℂ) + d - ↑(p+d+j) - 1 = ↑(-j-1 : ℤ) by push_cast; ring] at e
    have hz' : U.Y z (-(p+d)-1-j) u = 0 := by
      rw [show -(p+d)-1-j = -(p+d+j)-1 by omega]
      exact V.negative (by omega) e
    rw [Module.End.mul_apply, hz', map_zero]
  have he : U.Y (A.op (-1) x U.vacuum) j = A.op (-j-1) x := by
    rw [← X.real (-j-1), mode_apply, show -(-j-1)-1 = j by omega]
  rw [ite_eq_right hj, one_smul, Module.End.mul_apply, he,
    show -(p+d)-1-j = -(p+d+j)-1 by omega]
  change mode (U.Y z) (p+d+j) (A.op (-j-1) x u) = _
  split
  · rfl
  · have hj' : j = -1 := by omega
    subst j
    rw [show -(-1 : ℤ)-1 = 0 by decide]
    have hc := H.zero_mode_commutator (V.even (A.op (-1) x U.vacuum)) (V.even z) (p+d+ -1)
    rw [X.real, koszul_zero_left, one_smul, h0, map_zero, mode_zero, sub_eq_zero] at hc
    have e := U.grading_mode z hz u hu (p+d+ -1)
    rw [show (p : ℂ) + d - ↑(p+d+ -1) - 1 = ↑(0 : ℤ) by push_cast; ring] at e
    exact (LinearMap.congr_fun hc u).symm.trans (kill V A x 0 le_rfl e)


include V H X Y in
theorem triple_same (x : 𝔤) (h0 : A.op 0 x (B.op (-1) x U.vacuum) = 0)
    {u : M} (hu : u ∈ U.grading 3) :
    mode (U.Y (A.op (-1) x (A.op (-1) x (B.op (-1) x U.vacuum)))) 5 u =
      B.op 1 x (A.op 1 x (A.op 1 x u)) := by
  let z := B.op (-1) x U.vacuum
  have hz : z ∈ U.grading ((1 : ℤ) : ℂ) := by rw [Int.cast_one]; exact Y.one x
  have hp : A.op (-1) x z ∈ U.grading ((2 : ℤ) : ℂ) := by
    simpa only [show (1 : ℤ)- -1 = 2 by decide] using X.shift x (-1) 1 hz
  have hy : A.op 0 x (A.op (-1) x z) = 0 := by
    rw [zero_create, lie_self, show A.op 0 x z = 0 from h0]
    simp
  have hv : u ∈ U.grading ((3 : ℤ) : ℂ) := by push_cast; exact hu
  have inner (j : ℤ) (hj : j < -1) :
      mode (U.Y (A.op (-1) x z)) (2+3+j) (A.op (-j-1) x u) =
        B.op (2+j+1) x (A.op 1 x (A.op (-j-1) x u)) := by
    rw [show 2+3+j = 1+(3-(-j-1)) by omega,
      X.split_top V H x 1 (3-(-j-1)) hz (X.shift x (-j-1) 3 hv) h0,
      finsum_eq_single _ (-2)]
    · rw [ite_eq_left (by decide), show -(-2 : ℤ)-1 = 1 by decide,
        show 1+(3-(-j-1))+ -2 = 2+j+1 by omega]
      exact LinearMap.congr_fun (Y.real _ _) _
    intro m hm
    split
    · rename_i hm'
      unfold z
      rw [Y.real]
      apply kill V B x _ (by omega)
      rw [show 1+(3-(-j-1))+m = 3-(-j-1)-(-m-1) by omega]
      exact X.shift _ _ _ (X.shift _ _ _ hv)
    · rfl
  change mode (U.Y (A.op (-1) x (A.op (-1) x z))) (2+3) u = _
  rw [X.split_top V H x 2 3 hp hv hy, finsum_eq_single _ (-2)]
  · rw [ite_eq_left (by decide), inner _ (by decide)]
    rfl
  intro j hj
  split
  · rename_i hj'
    rw [inner j hj']
    apply kill V B x _ (by omega)
    rw [show 2+j+1 = 3-(-j-1)-1 by omega]
    exact X.shift _ _ _ (X.shift _ _ _ hv)
  · rfl

end CurrentFields


/-- Polarization inside a symmetric contraction. -/
theorem eval_diagonal_zero (f : 𝔤 → 𝔤 → 𝔤 → M)
    (ha : ∀ x y z u, f (x + y) z u = f x z u + f y z u)
    (hb : ∀ x y z u, f x (y + z) u = f x y u + f x z u)
    (hc : ∀ x y z u, f x y (z + u) = f x y z + f x y u)
    (hd : ∀ x, f x x x = 0) : eval D t f = 0 := by
  have e (x y z : 𝔤) :
      f x y z + f x z y + f y x z + f y z x + f z x y + f z y x = 0 := by
    have h := hd (x+y+z)
    have i := hd (x+y)
    have j := hd (x+z)
    have k := hd (y+z)
    simp only [ha, hb, hc, hd] at h i j k
    linear_combination (norm := module) h - i - j - k
  have r : eval D t (fun x y z => f y z x) = eval D t f :=
    (eval_swap D t (fun x y z => f x z y)).trans (eval_flip D t f)
  have s : eval D t (fun x y z => f z x y) = eval D t f :=
    (eval_flip D t (fun x y z => f y x z)).trans (eval_swap D t f)
  have l : eval D t (fun x y z => f z y x) = eval D t f :=
    (eval_flip D t (fun x y z => f y z x)).trans r
  have h := congrArg (eval D t) (funext fun x => funext fun y => funext fun z => e x y z)
  simp only [eval_add, eval_flip D t f, eval_swap D t f, r, s, l] at h
  rw [show eval D t (fun _ _ _ => (0 : M)) = 0 by simp [eval]] at h
  linear_combination (norm := module) (1/6 : ℂ) • h

include V H X Y in
theorem top_cube (h0 : ∀ x, A.op 0 x (B.op (-1) x U.vacuum) = 0)
    {u : M} (hu : u ∈ U.grading 3) :
    mode (U.Y (cube D t (A.op (-1)) (B.op (-1)) U.vacuum)) 5 u =
      eval D t (fun x y z => B.op 1 z (A.op 1 y (A.op 1 x u))) := by
  let F : M →ₗ[ℂ] M :=
    { toFun v := mode (U.Y v) 5 u
      map_add' := by intros; rw [map_add, mode_add, LinearMap.add_apply]
      map_smul' := by intros; rw [map_smul, mode_smul, LinearMap.smul_apply]; rfl }
  have h := eval_diagonal_zero D t (fun x y z =>
      F (A.op (-1) x (A.op (-1) y (B.op (-1) z U.vacuum))) -
      B.op 1 z (A.op 1 y (A.op 1 x u)))
    (by intros; simp only [map_add, LinearMap.add_apply]; abel)
    (by intros; simp only [map_add, LinearMap.add_apply]; abel)
    (by intros; simp only [map_add, LinearMap.add_apply]; abel)
    (fun x => sub_eq_zero.mpr (X.triple_same V H Y x (h0 x) hu))
  change F (cube D t _ _ _) = _
  rw [cube, map_eval]
  apply sub_eq_zero.mp
  simpa only [eval, smul_sub, Finset.sum_sub_distrib] using h

end
end VOA.AffineGeneral.VacuumCurrents
