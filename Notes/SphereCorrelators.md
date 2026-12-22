<!--
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Correlation functions on the sphere

Let $V$ be a vertex superalgebra with a conformal vector, and let $\omega$ be a linear functional on $V$, the expectation value of a single state. The genus-zero correlation function $\langle v_0(z_0)\cdots v_{n-1}(z_{n-1})\rangle$ of states $v_i\in V$ is a rational function of the positions, with poles only where two of them coincide. As a function of $z_0$ it is the sum of its singular terms and its value at infinity,
$$
\langle v_0(z_0)\,v_1(z_1)\cdots\rangle=\omega(v_0)\,\langle v_1(z_1)\cdots\rangle+\sum_{j\ge1}\pm\sum_{m\ge0}\frac{\langle v_1(z_1)\cdots(v_{0\,(m)}v_j)(z_j)\cdots\rangle}{(z_0-z_j)^{m+1}},
$$
with the Koszul sign of $v_0$ passing $v_1,\dots,v_{j-1}$. This recursion in the number of insertions is the definition of `sphereCorr`. The usual definition is by the expansion in the region $|z_0|>|z_1|>\cdots$, and the two agree: by `radialCoeff_sphereCorr` this expansion is
$$
\sum_{k_0,\dots,k_{n-1}\in\mathbb Z}\omega\bigl(v_{0\,(k_0)}\,v_{1\,(k_1)}\cdots v_{n-1\,(k_{n-1})}\mathbf 1\bigr)\,z_0^{-k_0-1}\cdots z_{n-1}^{-k_{n-1}-1}.
$$
By `hasSum_sphereCorr` this series converges absolutely to the value of the correlation function at all points with $|z_0|>|z_1|>\cdots$. A rational function is determined by its expansion, so two correlation functions agree if the corresponding vacuum expectation values do. Most of the identities below are proved in this way.

Declarations are in the namespace `VOA.SphereCorrelators` unless their name or the last section says otherwise.

## The vacuum functional

A `VacuumFunctional` is an even linear functional with $\omega(\mathbf 1)=1$ such that
$$
\omega(u)=0\ \Longrightarrow\ \omega(u_{(k)}x)=0\qquad(k<0,\ x\in V).
$$
So the creation modes of a state without expectation value annihilate the out-vacuum. A `MobiusVacuumFunctional` satisfies $\omega(L_1x)=0$ in addition. Then $\omega\circ L_n=0$ for all $n\le1$, and $\omega$ vanishes on the states of nonzero weight.

* **The coefficient of the vacuum.** Suppose that the states of weight zero are the multiples of the vacuum, and that all other weights have positive real part. Then the coefficient of the vacuum is a vacuum functional, by `VacuumFunctional.ofWeightZero`. It is the only one that vanishes on the states of nonzero weight, by `UniqueVacuum.eq_vacuumFunctional`. For a vertex operator algebra this is `VacuumFunctional.ofVOA`. It is Möbius invariant if and only if $L_1V_1=0$, by `UniqueVacuum.mobius` and `UniqueVacuum.L_one_eq_zero`.
* **Further states of weight zero.** Suppose only that all weights other than zero have positive real part. Then a linear functional that vanishes on the states of nonzero weight is a vacuum functional if it is a character of the algebra of states of weight zero with the product $u_{(-1)}x$. This is `VacuumFunctional.ofCharacter`, and the condition is necessary by `VacuumFunctional.map_smul_neg_one`. A grading by an integer charge provides such a character if the states of weight zero with charge at most zero are the multiples of the vacuum, by `IsolatesVacuum.vacuumFunctional`. The example is the ghost number of ghosts $b_a,c^a$ of weights $1,0$, where the states of weight zero are the polynomials in the zero modes of the $c^a$.
* **Other algebras.** These conditions are not part of the definition. The weights can be complex and unbounded below, the parity need not be related to the weights, and there can be further states of weight zero. The functional then has to be given.

## Properties of correlation functions

* **Characterization.** The correlation functions are the only functions, regular where the points are distinct, with the singular terms and the value at $z_0=\infty$ of the recursion. This is `sphereCorr_unique`.
* **Values.** A correlation function has a value at every configuration of distinct points, `ConfRing.eval`. By `hasSum_radialCoeff` the expansion in the region $|z_0|>|z_1|>\cdots$ of every function with poles only at $z_i=z_j$ converges absolutely to its value. The proof is by partial fractions in $z_0$.
* **Permutations.** A permutation of the insertions, together with their positions, changes a correlation function by the Koszul sign. This is `sphereCorr_perm`.
* **Operator products.** By `sphereCorr_laurentSlot`, the coefficient of $(z_0-z_j)^{-m-1}$ in the expansion at $z_0=z_j$ is the correlation function with $v_{0\,(m)}v_j$ at $z_j$, for all $m\in\mathbb Z$.
* **Homomorphisms.** Homomorphisms that intertwine the vacuum functionals preserve correlation functions, by `sphereCorr_map`. More generally this holds for a relation compatible with the products, by `sphereCorr_eq_of_rel`.
* **Ward identities.** If $\omega$ vanishes on the image of a mode $u_{(k)}$ with $k\ge0$, the contour integral of $z^ku(z)$ around all insertions gives a linear relation, by `sphereCorr_ward`. A derivation whose image is annihilated by $\omega$ gives one too, by `sphereCorr_derivation`. Conservation of charge is `sphereCorr_charge_conservation`.
* **Möbius transformations.** The operator $L_{-1}$ acts on an insertion as the derivative with respect to its position, by `sphereCorr_L_neg_one`. The three Ward identities are `sphereCorr_sum_pderiv`, `sphereCorr_dilation_homog` and `sphereCorr_specialConformal_quasiPrimary`. The first holds for every vacuum functional, the second if $\omega$ vanishes on the states of nonzero weight, and the third if $\omega$ is Möbius invariant. In that case let $v_i$ be quasi-primary of weight $h_i\in\tfrac12\mathbb Z$, and let $w_i=(az_i+b)/(cz_i+d)$ with $ad-bc=1$. Then
$$
\langle v_0(w_0)\cdots v_{n-1}(w_{n-1})\rangle=\prod_i(cz_i+d)^{2h_i}\,\langle v_0(z_0)\cdots v_{n-1}(z_{n-1})\rangle,
$$
by `sphereCorr_mobius`.
* **The conformal vector.** Its insertion among Virasoro primary states is `sphereCorr_conformalVector_primary`, for every $\omega$ that vanishes on the conformal vector.
* **Two and three points.** Quasi-primary states of different weights are orthogonal, by `sphereCorr_two_quasiPrimary_of_ne`. The two- and three-point functions of quasi-primary states have the usual form, by `sphereCorr_two_homog` and `sphereCorr_three_quasiPrimary`, with constants given as vacuum expectation values of products. For a vertex operator algebra the constant of the two-point function is $(-1)^h$ times the invariant bilinear form, by `sphereCorr_two_ofVOA`.
* **Free fields.** Wick's theorem is `sphereCorr_wick`. It holds for all states whose nonnegative products are multiples of the vacuum, whatever their weights and parities.
* **BRST cohomology.** Let $Q$ be a BRST differential with $\omega\circ Q=0$. Then the correlation functions of cohomology classes are those of their representatives, by `sphereCorr_cohomology`. The same holds for relative cohomology, by `sphereCorr_relative`. For gauged systems this gives free-field formulas, see [GaugedBetaGamma](GaugedBetaGamma.md#correlation-functions). If the conformal vector is $Q$-exact, they do not depend on the positions, by `exists_sphereCorr_eq_algebraMap_of_conformalVector_mem_imQ`.

## From correlation functions to the algebra

* **Simplicity.** The states with vanishing correlation functions form the largest ideal annihilated by $\omega$, by `le_correlatorRadical`, and two-point functions suffice to find them, by `mem_correlatorRadical_iff_sphereCorr_two`. A vertex operator algebra is simple if and only if its two-point functions are nondegenerate, by `isSimple_iff_sphereCorr_two`. Unlike the corresponding statement for the invariant bilinear form, this does not require $L_1V_1=0$.
* **Generators.** A simple vertex operator algebra is determined, up to a unique isomorphism, by the correlation functions of a family of generators. This is `existsUnique_linearEquiv_of_sphereCorr_eq`. In general they determine the simple quotient, which has the same correlation functions as the algebra by `sphereCorr_maxQuotient`.
* **Reconstruction.** A `CorrelatorSystem` is a graded vector space with multilinear maps to rational functions that have the regularity, symmetry, vacuum, factorization and operator product properties above. These properties imply that the functions are translation invariant and homogeneous, by `CorrelatorSystem.corr_sum_pderiv` and `CorrelatorSystem.corr_dilation`. On the quotient by the states with vanishing correlation functions, `CorrelatorSystem.toSuperVertexAlgebra` is a vertex superalgebra with translation. If the system contains a stress tensor, `ConformalCorrelatorSystem.toSuperNearVOA` has a conformal vector, and its correlation functions are the given ones, by `ConformalCorrelatorSystem.sphereCorr_toVacuumFunctional`. By `CorrelatorSystem.exists_linearEquiv` the vacuum and the products are unique, up to isomorphism, among the algebras in which no nonzero state has vanishing correlation functions.

## Examples

| Lean name | Algebra | Statement |
| --- | --- | --- |
| `heisenberg_freeFields`, `heisenberg_four` | Free boson of level $k\ne0$ | The four-point function of the current, $k^2$ times a sum over three pairings |
| `bg_freeFields`, `bg_four` | Symplectic bosons, even fields of weight $\tfrac12$ | The four-point functions of $\beta$ and $\gamma$ |
| `sf_freeFields`, `sf_four` | Symplectic fermions, odd fields of weight $1$ | The four-point functions of the two currents |
| `SupercommutativeAlgebra.sphereCorr_eq` | Finite-dimensional supercommutative algebra with constant fields | Correlation functions are products of expectation values |
| `KoszulComplex.sphereCorr_cohomology_eq` | Koszul complex of an element $x$ of a finite-dimensional commutative algebra | The correlation functions on the cohomology, with $Q\ne0$ if $x\ne0$ |

In the first three rows the two-point function of the conformal vector is $\tfrac c2(z_0-z_1)^{-4}$ with $c=1,-1,-2$.

## Hypotheses

* **Conformal vector.** The algebras are super near-VOAs, `SuperNearVOA`. They have a conformal vector and finite-dimensional weight spaces, but no condition on the weights.
* **Normalization.** The condition $\omega(\mathbf 1)=1$ excludes the invariant functional of a system with a background charge, for which the expectation value of the vacuum vanishes. The coefficient of the vacuum is still a vacuum functional for such a system, but it is not Möbius invariant, since $L_1V_1\ne0$.
* **BRST invariance.** The condition $\omega\circ Q=0$ holds if the states of weight zero are the multiples of the vacuum and $\omega$ vanishes on all other weights, by `BRSTInvariant.of_weightZero`. It also holds for the vacuum functional of the ghost number, by `IsolatesVacuum.brstInvariant`. In general it has to be checked.
* **Integral exponents.** In `sphereCorr_three_quasiPrimary` the exponents are integers. If one of them is not an integer, the function vanishes, by `exists_int_of_sphereCorr_three_ne_zero`.
* **Operator products.** The states $u_{(m)}x$ are part of the data of a `CorrelatorSystem`.

## Auxiliary results in the library

* `VOA.SuperNearVOA.superSkew_mode` is the skew-symmetry of the products of a super near-VOA, without further hypotheses. `VOA.SuperNearVOA.superSmul_eq_skew_Lpow` in [`SuperZhuCommutator.lean`](../VOA/Modularity/SuperZhuCommutator.lean) is the same formula in another notation and is now derived from it.
* `VOA.SuperNearVOA.smul_zero_smul` states that zero modes are derivations. It follows that every even primary state of weight one is a screening current in the sense of [`ScreeningKernel.lean`](../VOA/Core/ScreeningKernel.lean), by `VOA.Screening.isSuperScreening_of_primary`.
* `VOA.BRST.ofCurrent` is the BRST complex of an odd state $J$ of weight one for which $J_{(0)}J$ is a derivative.

The examples are in the namespaces `VOA.FreeFieldCorrelators`, `VOA.SupercommutativeAlgebra` and `VOA.KoszulComplex`.

## Dictionary for the Lean statement

| Lean expression | Mathematical meaning |
| --- | --- |
| `MvRat n` | The field $\mathbb C(z_0,\dots,z_{n-1})$. |
| `ConfRing n` | The subring generated by the $z_i$ and the $(z_i-z_j)^{-1}$. |
| `zDiff n i j`, `zPole n i j m` | $z_i-z_j$ and $(z_i-z_j)^{-m-1}$. |
| `pderivRat i`, `permAct σ` | The derivative $\partial/\partial z_i$, and the substitution $z_i\mapsto z_{\sigma(i)}$. |
| `laurentSlot n j F` | The expansion of $F(z_0,\dots,z_n)$ in powers of $z_0-z_{j+1}$. The coefficients are functions of $z_1,\dots,z_n$, which are renamed $z_0,\dots,z_{n-1}$. |
| `radialCoeff n k F` | The coefficient of $\prod_iz_i^{-k_i-1}$ in the expansion in the region $\lvert z_0\rvert>\lvert z_1\rvert>\cdots$. |
| `MvRat.eval z F` | The value of $F$ at the point $z\in\mathbb C^n$, computed from the reduced fraction. It is zero if the denominator vanishes at $z$. |
| `HasSum f a` | The family $f$ is summable with sum $a$. For complex numbers this is absolute convergence. |
| `StrictAnti fun i => ‖z i‖` | $\lvert z_0\rvert>\lvert z_1\rvert>\cdots>\lvert z_{n-1}\rvert$. The last point can be zero. |
| `V.smul u k x` | The product $u_{(k)}x$, with $u(z)=\sum_ku_{(k)}z^{-k-1}$. |
| `modeWord V v k` | The state $v_{0\,(k_0)}(v_{1\,(k_1)}(\cdots\mathbf 1))$. |
| `modeAt V p u j m w` | The row $w$ with $w_j$ replaced by $u_{(m)}w_j$, and with the Koszul signs of $u$, of parity $p$, passing $w_0,\dots,w_{j-1}$. |
| `koszulPerm σ q` | The Koszul sign of the permutation $\sigma$ of states with parities $q_i$. |
| `Fin.cons u v` | The row $(u,v_0,\dots,v_{n-1})$. |
| `V.toParityGrading.actAt p D j w` | The row $w$ with an operator $D$ of parity $p$ acting on $w_j$, with the same signs. |
| `S.mkQ` | The projection to the quotient by the states with vanishing correlation functions. |
| `VacuumMoments.Cyclic W g` | The states $g_{i_1\,(k_1)}\cdots g_{i_r\,(k_r)}\mathbf 1$ span $W$. |

## Lean statement and conventions

Statements verbatim in their local Lean context, with the proofs omitted. Here `V` is a super near-VOA, `W` and `T` are vertex operator algebras, and `S` is a system of correlation functions with a stress tensor.

```lean
structure VacuumFunctional {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] (V : SuperNearVOA 𝒱) where
  /-- The underlying linear functional. -/
  toLinearMap : 𝒱 →ₗ[ℂ] ℂ
  /-- Normalization: `ω(𝟙) = 1`. -/
  map_vacuum : toLinearMap V.vacuum = 1
  /-- `ω` vanishes on odd states. -/
  map_odd : ∀ u : 𝒱, u ∈ V.parity 1 → toLinearMap u = 0
  /-- If `ω(u) = 0` and `k < 0`, then `ω(u₍ₖ₎ x) = 0` for all `x`. -/
  map_smul_neg : ∀ u : 𝒱, toLinearMap u = 0 → ∀ k : ℤ, k < 0 → ∀ x : 𝒱,
    toLinearMap (V.smul u k x) = 0

theorem radialCoeff_sphereCorr (v : Fin n → 𝒱) (k : Fin n → ℤ) :
    radialCoeff n k (sphereCorr ω n v) = ω (modeWord V v k)

theorem hasSum_sphereCorr {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱] {V : SuperNearVOA 𝒱}
    (ω : VacuumFunctional V) (v : Fin n → 𝒱) {z : Fin n → ℂ} (hz : StrictAnti fun i => ‖z i‖) :
    HasSum (fun k : Fin n → ℤ => ω (modeWord V v k) * ∏ i, z i ^ (-k i - 1))
      (MvRat.eval z (sphereCorr ω n v))

theorem sphereCorr_perm (ω : VacuumFunctional V) (σ : Equiv.Perm (Fin n)) {q : Fin n → ZMod 2}
    {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ V.parity (q i)) :
    permAct σ (sphereCorr ω n (v ∘ σ)) = koszulPerm σ q • sphereCorr ω n v

theorem sphereCorr_laurentSlot (ω : VacuumFunctional V) {p : ZMod 2} {u : 𝒱}
    (hu : u ∈ V.parity p) (j : Fin n) (v : Fin n → 𝒱) (m : ℤ) :
    (laurentSlot n j (sphereCorr ω (n + 1) (Fin.cons u v))).coeff (-m - 1) =
      sphereCorr ω n (modeAt V p u j m v)

theorem sphereCorr_mobius (ω : MobiusVacuumFunctional V) {h : Fin n → ℂ} {m : Fin n → ℤ}
    (hm : ∀ i, 2 * h i = m i) {v : Fin n → 𝒱} (hv : ∀ i, v i ∈ V.grading (h i))
    (hqp : ∀ i, V.L 1 (v i) = 0) {a b c d : ℂ} (hdet : a * d - b * c = 1) {z : Fin n → ℂ}
    (hz : Function.Injective z) (hcz : ∀ i, c * z i + d ≠ 0) :
    MvRat.eval (fun i => (a * z i + b) / (c * z i + d)) (sphereCorr ω.toVacuumFunctional n v) =
      (∏ i, (c * z i + d) ^ m i) * MvRat.eval z (sphereCorr ω.toVacuumFunctional n v)

theorem isSimple_iff_sphereCorr_two : W.IsSimple ↔
    ∀ x : 𝒱, (∀ y : 𝒱, sphereCorr (VacuumFunctional.ofVOA W hne) 2 ![x, y] = 0) → x = 0

theorem existsUnique_linearEquiv_of_sphereCorr_eq (hg : VacuumMoments.Cyclic W g)
    (hf : VacuumMoments.Cyclic T f) (hW : W.IsSimple) (hT : T.IsSimple)
    (h : ∀ (n : ℕ) (a : Fin n → ι),
      sphereCorr (VacuumFunctional.ofVOA W hW.vacuum_ne_zero) n (fun i => g (a i)) =
        sphereCorr (VacuumFunctional.ofVOA T hT.vacuum_ne_zero) n fun i => f (a i)) :
    ∃! e : V ≃ₗ[ℂ] U, IsVOAHom W T e.toLinearMap ∧ ∀ i, e (g i) = f i

theorem sphereCorr_toVacuumFunctional (n : ℕ) (v : Fin n → 𝒱) :
    sphereCorr S.toVacuumFunctional n (S.mkQ ∘ v) = S.corr n v
```

Build `VOA.SphereCorrelators`. [Check the declarations and the module audit](../scripts/audit/SphereCorrelatorsAxiomAudit.lean). The [non-vacuity file](../scripts/audit/SphereCorrelatorsNonVacuity.lean) instantiates the hypotheses at concrete algebras.

## References

* I. Frenkel, Y.-Z. Huang and J. Lepowsky, *On axiomatic approaches to vertex operator algebras and modules*, Mem. Amer. Math. Soc. 494 (1993).
* M. R. Gaberdiel and P. Goddard, *Axiomatic conformal field theory*, Commun. Math. Phys. 209 (2000), 549–594, [arXiv:hep-th/9810019](https://arxiv.org/abs/hep-th/9810019).
* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9 (1996), 237–302.
* A. Belavin, A. Polyakov and A. Zamolodchikov, *Infinite conformal symmetry in two-dimensional quantum field theory*, Nucl. Phys. B241 (1984), 333–380.
