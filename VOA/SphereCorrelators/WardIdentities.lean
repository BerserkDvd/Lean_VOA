/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.ModeExpansion

/-!
# Ward identities

Let `u` be a state and `k ≥ 0`.  If the functional `ω` vanishes on the image of the mode `u₍ₖ₎`,
then `z^k u(z)` integrated over a contour around all insertions gives zero:

  `∑_j ± ∑_{m ≤ k} C(k, m) z_j^(k-m) ⟨w₀(z₀) ⋯ (u₍ₘ₎ w_j)(z_j) ⋯⟩ = 0`,

with the Koszul sign of `u` passing `w₀, …, w_{j-1}`.  In the same way, a derivation of the vertex
algebra whose image is annihilated by `ω` gives a linear relation between correlation functions.
Both statements follow from the corresponding statements for vacuum expectation values.

## Main declarations

* `sphereCorr_ward` — **the Ward identity of a nonnegative mode.**
* `sphereCorr_derivation` — **the Ward identity of a derivation.**
* `sphereCorr_zeroMode_ward` — the Ward identity of a zero mode, a special case of both.
* `sphereCorr_charge_conservation` — a correlation function of states with charges `c_j` under the
  zero mode of an even state vanishes unless `∑ c_j = 0`.
* `sphereCorr_eq_zero_of_grading` — the same for a grading of the vertex algebra by an abelian
  group, or by a commutative monoid.
* `exists_int_of_sphereCorr_ne_zero` — the sum of the weights of the insertions is an integer
  unless the correlation function vanishes.
* `sphereCorr_current` — insertion of an even state whose products with the other insertions have
  poles of order at most two, such as a current with primary fields and currents.

## References

* V. Knizhnik, A. Zamolodchikov, *Current algebra and Wess–Zumino model in two dimensions*, Nucl.
  Phys. B247 (1984).
-/

namespace VOA.SphereCorrelators

universe u

variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱} {n : ℕ}

/-! ## Nonnegative modes -/

/-- **The Ward identity of the mode `u₍ₖ₎`, `k ≥ 0`**, for a functional that vanishes on the image
of this mode. -/
theorem sphereCorr_ward (ω : VacuumFunctional V) {p : ZMod 2} {u : 𝒱} (hu : u ∈ V.parity p)
    (k : ℕ) (hω : ∀ x, ω (V.smul u k x) = 0) (w : Fin n → 𝒱) :
    ∑ j : Fin n, ∑ m ∈ Finset.range (k + 1),
      (k.choose m : ℂ) • (zVar n j ^ (k - m) * sphereCorr ω n (modeAt V p u j m w)) = 0 := by
  rw [← infCoeff_sphereCorr_natCast ω hu]
  refine eq_zero_of_radialCoeff fun l => ?_
  have h := radialCoeff_sphereCorr ω (Fin.cons u w) (Fin.cons (k : ℤ) l)
  rwa [radialCoeff_succ, Fin.cons_zero, Fin.tail_cons, modeWord_cons, Fin.cons_zero, hω] at h

/-- **The Ward identity of the zero mode `u₍₀₎`**, for a functional that vanishes on its image. -/
theorem sphereCorr_zeroMode_ward (ω : VacuumFunctional V) {p : ZMod 2} {u : 𝒱}
    (hu : u ∈ V.parity p) (hω : ∀ x, ω (V.smul u 0 x) = 0) (w : Fin n → 𝒱) :
    ∑ j : Fin n, sphereCorr ω n (modeAt V p u j 0 w) = 0 := by
  simpa using sphereCorr_ward ω hu 0 hω w

/-- **Conservation of charge**: if the insertions are eigenvectors of the zero mode `J₍₀₎` of an
even state and `ω` vanishes on the image of `J₍₀₎`, then the correlation function vanishes unless
the sum of the eigenvalues is zero. -/
theorem sphereCorr_charge_conservation (ω : VacuumFunctional V) {J : 𝒱} (hJ : J ∈ V.parity 0)
    (hω : ∀ x, ω (V.smul J 0 x) = 0) {c : Fin n → ℂ} {w : Fin n → 𝒱}
    (hc : ∀ j, V.smul J 0 (w j) = c j • w j) :
    (∑ j, c j) • sphereCorr ω n w = 0 := by
  rw [Finset.sum_smul, ← sphereCorr_zeroMode_ward ω hJ hω w]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [modeAt, ParityGrading.actAt_zero, hc, MultilinearMap.map_update_smul, Function.update_eq_self]

/-- **Insertion of a current**: the recursion for an even first state `J` with `ω(J) = 0` whose
products with the other insertions have poles of order at most two. -/
theorem sphereCorr_current (ω : VacuumFunctional V) {J : 𝒱} (hJ : J ∈ V.parity 0) (hω : ω J = 0)
    {w : Fin n → 𝒱} (hpole : ∀ j, ∀ m : ℕ, 2 ≤ m → V.smul J (m : ℤ) (w j) = 0) :
    sphereCorr ω (n + 1) (Fin.cons J w) =
      ∑ j : Fin n,
        (zPole (n + 1) 0 j.succ 0 *
            shift0 n (sphereCorr ω n (Function.update w j (V.smul J 0 (w j)))) +
          zPole (n + 1) 0 j.succ 1 *
            shift0 n (sphereCorr ω n (Function.update w j (V.smul J 1 (w j))))) := by
  rw [sphereCorr_succ_range ω (v := Fin.cons J w) hJ (N := 2) hpole, Fin.cons_zero, hω, zero_smul,
    zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [modeAt, ParityGrading.actAt_zero, Fin.cons_succ, Nat.cast_zero, Nat.cast_one]

/-! ## Derivations -/

/-- A derivation annihilates the vacuum: `D 𝟙 = D (𝟙₍₋₁₎ 𝟙) = D 𝟙 + D 𝟙`. -/
private theorem map_vacuum_of_derivation {p : ZMod 2} {D : Module.End ℂ 𝒱}
    (hD : ∀ u k x, D (V.smul u k x) = V.smul (D u) k x + V.smul (koszulOp V p u) k (D x)) :
    D V.vacuum = 0 := by
  have h := hD V.vacuum (-1) V.vacuum
  have hleft : ∀ x, V.smul V.vacuum (-1) x = x := fun x => by
    rw [SuperVertexAlgebra.smul_def, V.vacuum_Y, mode_one, ite_eq_left rfl, Module.End.one_apply]
  rw [koszulOp_vacuum, hleft, hleft, SuperVertexAlgebra.smul_def, (V.creation _).1] at h
  exact left_eq_add.mp h

/-- A derivation acts on `w₀₍ₖ₀₎ (w₁₍ₖ₁₎ (⋯ 𝟙))` as a sum over the insertions. -/
theorem map_modeWord_of_derivation {p : ZMod 2} {D : Module.End ℂ 𝒱}
    (hD : ∀ u k x, D (V.smul u k x) = V.smul (D u) k x + V.smul (koszulOp V p u) k (D x))
    (w : Fin n → 𝒱) (k : Fin n → ℤ) :
    D (modeWord V w k) = ∑ j, modeWord V (V.toParityGrading.actAt p D j w) k := by
  induction n with
  | zero => exact map_vacuum_of_derivation hD
  | succ n ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x w', w = Fin.cons x w' :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    rw [modeWord_cons, hD, ih, Fin.sum_univ_succ, ParityGrading.actAt_cons_zero, modeWord_cons]
    refine congrArg _ ((map_sum (mode (V.Y _) (k 0)) _ _).trans ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ParityGrading.actAt_cons_succ, modeWord_cons]
    rfl

/-- **The Ward identity of a derivation** `D` of parity `p` of the vertex algebra, for a functional
that vanishes on the image of `D`. -/
theorem sphereCorr_derivation (ω : VacuumFunctional V) {p : ZMod 2} {D : Module.End ℂ 𝒱}
    (hD : ∀ u k x, D (V.smul u k x) = V.smul (D u) k x + V.smul (koszulOp V p u) k (D x))
    (hω : ∀ x, ω (D x) = 0) (w : Fin n → 𝒱) :
    ∑ j : Fin n, sphereCorr ω n (V.toParityGrading.actAt p D j w) = 0 := by
  refine eq_zero_of_radialCoeff fun k => ?_
  simp only [map_sum, radialCoeff_sphereCorr]
  rw [← map_sum, ← map_modeWord_of_derivation hD, hω]

/-! ## Gradings -/

/-- If the vertex algebra is graded by a commutative monoid, the degree of `v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙))`
is the sum of the degrees of the `v_i`. -/
theorem modeWord_mem_of_grading {A : Type*} [AddCommMonoid A] {G : A → Submodule ℂ 𝒱}
    (hvac : V.vacuum ∈ G 0)
    (hG : ∀ a b, ∀ u ∈ G a, ∀ x ∈ G b, ∀ k : ℤ, V.smul u k x ∈ G (a + b))
    {a : Fin n → A} {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ G (a i)) (k : Fin n → ℤ) :
    modeWord V v k ∈ G (∑ i, a i) := by
  induction n with
  | zero => simpa using hvac
  | succ n ih =>
    rw [modeWord_succ, Fin.sum_univ_succ]
    exact hG _ _ _ (hv 0) _ (ih (fun i => hv i.succ) _) _

/-- **Conservation of a grading**: let the vertex algebra be graded by an abelian group, or by a
commutative monoid, and let `ω` vanish on all components of nonzero degree.  Then a correlation
function vanishes unless the degrees of its insertions add up to zero. -/
theorem sphereCorr_eq_zero_of_grading (ω : VacuumFunctional V) {A : Type*} [AddCommMonoid A]
    {G : A → Submodule ℂ 𝒱} (hvac : V.vacuum ∈ G 0)
    (hG : ∀ a b, ∀ u ∈ G a, ∀ x ∈ G b, ∀ k : ℤ, V.smul u k x ∈ G (a + b))
    (hω : ∀ a ≠ 0, ∀ x ∈ G a, ω x = 0) {a : Fin n → A} {v : Fin n → 𝒱}
    (hv : ∀ i, v i ∈ G (a i)) (ha : ∑ i, a i ≠ 0) : sphereCorr ω n v = 0 :=
  sphereCorr_eq_zero_iff.mpr fun k => hω _ ha _ (modeWord_mem_of_grading hvac hG hv k)

/-- The weight of `v₀₍ₖ₀₎ (v₁₍ₖ₁₎ (⋯ 𝟙))` for states `v_i` of weights `h_i`. -/
theorem modeWord_mem_weight {h : Fin n → ℂ} {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ V.grading (h i))
    (k : Fin n → ℤ) : modeWord V v k ∈ V.grading (∑ i, (h i - k i - 1)) := by
  induction n with
  | zero => simpa using V.vacuum_mem
  | succ n ih =>
    have hx := V.smul_mem_grading (hv 0) (ih (v := Fin.tail v) (fun i => hv i.succ) (Fin.tail k))
      (k 0)
    rw [modeWord_succ, Fin.sum_univ_succ]
    convert hx using 2
    simp only [Fin.tail]
    ring

/-- A correlation function of homogeneous states vanishes unless the sum of their weights is an
integer, for a functional that vanishes on the states of nonzero weight. -/
theorem exists_int_of_sphereCorr_ne_zero (ω : VacuumFunctional V)
    (hω : ∀ h ≠ 0, ∀ u ∈ V.grading h, ω u = 0) {h : Fin n → ℂ} {v : Fin n → 𝒱}
    (hv : ∀ i, v i ∈ V.grading (h i)) (hne : sphereCorr ω n v ≠ 0) :
    ∃ m : ℤ, ∑ i, h i = m := by
  obtain ⟨k, hk⟩ := not_forall.mp (mt sphereCorr_eq_zero_iff.mpr hne)
  have h0 : ∑ i, (h i - k i - 1) = 0 := not_imp_comm.mp (hω _ · _ (modeWord_mem_weight hv k)) hk
  refine ⟨∑ i, (k i + 1), ?_⟩
  push_cast
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h0]
  exact Finset.sum_congr rfl fun i _ => by ring

end VOA.SphereCorrelators
