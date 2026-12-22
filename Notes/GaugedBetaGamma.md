<!--
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Gauged beta-gamma systems and relative BRST cohomology

Let $\mathfrak g$ be a finite-dimensional complex Lie algebra with basis $e_a$ and structure constants $[e_a,e_b]=f_{ab}{}^{d}e_d$. Let $\rho$ be a representation of $\mathfrak g$ on a finite-dimensional space $E$ that preserves a symplectic form $\omega$. The symplectic bosons $q_u$, $u\in E$, are fields of weight $\tfrac12$ with
$$
q_u(z)\,q_v(w)\sim\frac{\omega(u,v)}{z-w}.
$$
For $E=R\oplus R^*$ they are beta-gamma systems of weight $\tfrac12$ valued in $R$. The representation gives quadratic currents $J_x$ of level $-\tfrac12\operatorname{tr}_E$. Add one ghost pair $b_a,c^a$ of weights $1,0$ for each $a$, and let $T_a$ be the sum of $J_a$ and the adjoint ghost current. If
$$
\operatorname{tr}_E(\rho_x\rho_y)=2\operatorname{tr}_{\mathfrak g}(\operatorname{ad}_x\operatorname{ad}_y)\qquad(x,y\in\mathfrak g),
$$
then the zero mode $Q$ of $c^aJ_a-\tfrac12f_{ab}{}^{d}:\!b_dc^ac^b\!:$ squares to zero. The algebra of the gauged system is the cohomology of $Q$ on the joint kernel of the zero modes $b_{a,(0)}$ and $T_{a,(0)}$, for all $a$. `GaugedBetaGamma.cohomology` constructs it as a vertex superalgebra.

Declarations are in the namespace `VOA.AffineGeneral.Gauging`, with four exceptions. The structure `Gauge` with its lemmas, `Unimodular` and `adjointGhost` are in `VOA.AffineGeneral`. `GhostPower` is in `VOA.RelativeEnergy`, `Family` is in `VOA.ComplexFermion`, and `BRSTComplex` is in `VOA.BRST`.

## Any matter

The construction is not special to symplectic bosons. The matter can be any vertex superalgebra with translation, with parity compatible with the weights, and with weights of nonnegative real part, finitely many below any bound. These data form a `Space`, and `Space.ofNearVOA` supplies them for a super near-VOA whose weights satisfy the last condition.

* **The level.** `Currents W B` is a system of even currents of weight one whose double pole is a bilinear form $B$ on $\mathfrak g$. If $B$ is minus the Killing form, `Currents.gauge` gives the charge and the relative conditions. No Casimir or dual Coxeter number enters, so $\mathfrak g$ can be abelian or not reductive.
* **The level is forced.** Let the currents have no singular products with the ghosts, and let the vacuum be nonzero. By `Currents.level_eq_of_complex`, a BRST complex whose differential maps every $b_a$ to $T_a$ exists only at this level. `Currents.level_eq` has weaker hypotheses on the differential.
* **The cohomology.** `Gauge.cohomology` is a vertex superalgebra. Products are computed on representatives by `Gauge.cls_mode`. A class vanishes exactly when the cycle has a primitive in the relative subspace, by `Gauge.cls_eq_zero`. Ghost number is additive under all products, by `Gauge.mode_mem_cohomologyDegree`. The cohomology is again a `Space`, by `Gauge.cohomologySpace`, so it can be the matter of a further gauging.
* **The vacuum.** If weight zero in the matter algebra consists of the multiples of a nonzero vacuum, the same holds in the cohomology, by `Currents.gauge_weight_zero`.
* **The conformal vector.** Suppose that $\mathfrak g$ is unimodular, and that the currents are primary for a stress tensor of central charge $c$. Then `Currents.nearVOA` makes the cohomology a super near-VOA of central charge $c-2\dim\mathfrak g$.
* **Gauge-invariant states.** The matter states with no singular products with the currents form a vertex subalgebra, `Currents.commutantSubalgebra`. The map `Currents.toCohomology` from it to the cohomology preserves all products, and its image has ghost number zero. Currents of another Lie algebra that commute with the gauge currents descend with the same level, by `Currents.descend`.
* **Injectivity.** The map need not be injective. If $\mathfrak g$ is abelian, the gauge currents belong to their own commutant and their classes vanish, by `Currents.toCohomology_current`. For simple $\mathfrak g$ and matter $V\otimes V^{-k-2h}(\mathfrak g)$, where $V$ carries currents of nonresonant level $k$, the commutant of the currents in $V$ maps isomorphically onto the cohomology. This is the theorem of [SimpleBRST](SimpleBRST.md).

## Symplectic bosons

* `exists_symplecticBosonAlgebra` constructs the algebra of symplectic bosons of every finite-dimensional symplectic vector space. It is a tensor product of beta-gamma systems of rank one.
* `GaugedBetaGamma.half` and `GaugedBetaGamma.weight_zero` show that the weights of the cohomology lie in $\tfrac12\mathbb Z_{\ge0}$, and that weight zero is spanned by a nonzero vacuum.
* `GaugedBetaGamma.nearVOA_centralCharge` gives the central charge $-\tfrac12\dim E-2\dim\mathfrak g$ for unimodular $\mathfrak g$.
* `GaugedBetaGamma.Q_ne_zero` shows that the charge is nonzero unless $\mathfrak g$ acts trivially on $E$.
* `GaugedBetaGamma.flavor` takes a representation $\sigma$ of another Lie algebra on $E$ that preserves $\omega$, commutes with $\rho$ and satisfies $\operatorname{tr}_E(\rho_x\sigma_y)=0$. It gives currents of level $-\tfrac12\operatorname{tr}_E(\sigma_x\sigma_y)$ in the cohomology. If $\mathfrak g$ is perfect, the last condition follows from the second, by `trace_mul_eq_zero_of_perfect`.
* `GaugedBetaGamma.sum` treats matter in a direct sum, where the trace forms add.
* `SymplecticBosonAlgebra.couple` adds further matter with currents of level $B$. The condition becomes $\operatorname{tr}_E(\rho_x\rho_y)=2\operatorname{tr}_{\mathfrak g}(\operatorname{ad}_x\operatorname{ad}_y)+2B(x,y)$.

## Correlation functions

For unimodular $\mathfrak g$ the cohomology has a conformal vector and a unique vacuum. Its correlation functions on the sphere are then defined, with the coefficient of the vacuum as the expectation value of a single state. The general theory is in [SphereCorrelators](SphereCorrelators.md).

* **Free-field formula.** Let $v_0,\dots,v_{m-1}$ be cycles in the relative subspace. By `GaugedBetaGamma.sphereCorr_cls` the correlation function of their classes is the correlation function of the $v_i$ in the algebra of symplectic bosons and ghosts. `Gauge.Conformal.sphereCorr_cls` is the general statement. Its hypotheses hold for matter with a unique vacuum and real weights, by `Currents.isolatesVacuum` and `Currents.uniqueVacuum`.
* **The expectation value on the free fields.** The weight does not single out the vacuum of this algebra, since the $c^a$ have weight zero. The expectation value is the coefficient of the vacuum among the states of weight zero and ghost number zero, by `GaugedBetaGamma.isolatesVacuum`. It vanishes on the image of $Q$. The reason is `Family.weight_zero_of_mem_grading`: the zero modes of the $b_a$ lower the ghost number, so they annihilate every state of weight zero and ghost number at most zero, and such a state is a multiple of the vacuum.
* **Wick's theorem.** By `GaugedBetaGamma.freeFields` the $q_u$, $b_a$ and $c^a$ are free fields for this expectation value. Their two-point functions are $\omega(u,v)/(z_0-z_1)$ for $q_u,q_v$ and $\delta_{ab}/(z_0-z_1)$ for $b_a,c^b$ and for $c^a,b_b$, and all others vanish.
* **Gauge-invariant matter.** If the matter has a unique vacuum and real weights, the matter states with no singular products with the currents have the same correlation functions in the cohomology as in the matter algebra, by `Currents.sphereCorr_toCohomology`.
* **Möbius invariance.** By `GaugedBetaGamma.mobius` the expectation value on the cohomology is Möbius invariant, so the correlation functions of quasi-primary classes are Möbius covariant, by [`sphereCorr_mobius`](SphereCorrelators.md#properties-of-correlation-functions). The condition is that $L_1$ annihilates the states of weight one. The cohomology inherits this property from the matter, by `Currents.mobius`, and symplectic bosons have it, by `FreeFields.stress_weight_one`.
* **Currents.** The two-point function of currents of level $B$ is $B(x,y)/(z_0-z_1)^2$, by `Currents.sphereCorr_two`. If the expectation value is Möbius invariant, their three-point function is
$$
\langle K_x(z_0)K_y(z_1)K_z(z_2)\rangle=\frac{B([x,y],z)}{(z_0-z_1)(z_0-z_2)(z_1-z_2)},
$$
by `Currents.sphereCorr_three`. For the flavour currents $B$ is $-\tfrac12\operatorname{tr}_E(\sigma_x\sigma_y)$.

## Examples

| Lean name | Gauge algebra and matter | Central charge | Flavour currents |
| --- | --- | --- | --- |
| `adjointMatter` | Any $\mathfrak g$, with $E=\mathfrak g\oplus\mathfrak g^*$ | $-3\dim\mathfrak g$ for unimodular $\mathfrak g$ | |
| `adjointPair` | $\mathfrak g$ with nondegenerate Killing form, $E=\mathfrak g\otimes\mathbb C^2$ | $-3\dim\mathfrak g$ | $\mathfrak{sl}_2$ at level $-\tfrac12\dim\mathfrak g\,\operatorname{tr}_{\mathbb C^2}$ |
| `fundamentalMatter` | $\mathfrak{sl}_N$ with $N\ge2$, $E=(\mathbb C^N\otimes S)\oplus(\mathbb C^N\otimes S)^*$ and $\dim S=2N$ | $2-4N^2$ | $\operatorname{End}S$ at level $-N\operatorname{tr}_S$ |
| `halfHypers` | $\mathfrak{sl}_2$, with $E=\mathbb C^2\otimes S$ and $S$ orthogonal of dimension $8$ | $-14$ | Lie algebras that preserve the form on $S$, at level $-\operatorname{tr}_S$ |
| `abelianCurrents` | $\mathfrak g$ abelian, with $N$ beta-gamma systems of charges $q_i\in\mathfrak g^*$ and $N$ free bosons | $-2\dim\mathfrak g$ | |

In the normalization $\tfrac12\operatorname{tr}_S$ the algebra $\mathfrak{so}_8$ has level $-2$ in the fourth row. In the last row the Killing form vanishes, so the total level has to be zero. The free bosons cancel the level $-\sum_iq_iq_i$ of the beta-gamma systems.

For a simple gauge algebra this is the construction that [Beem, Lemos, Liendo, Peelaers, Rastelli and van Rees](BRSTReferences.md), Section 3.4, attach to a four-dimensional superconformal gauge theory. There the condition on the trace form is the vanishing of the one-loop beta function. The central charges and flavour levels in the second, third and fourth rows agree with their Sections 5.3, 5.2 and 5.1. They impose only $b_{a,(0)}\psi=0$. The cohomology is the same, because $\{b_{a,(0)},Q\}=T_{a,(0)}$ by `Gauge.cartan`. A cycle annihilated by $b_{a,(0)}$ is annihilated by $T_{a,(0)}$, and so is a primitive of it that is annihilated by $b_{a,(0)}$.

## Hypotheses

* **Dimensions.** $\mathfrak g$ and $E$ are finite-dimensional. In Lean the trace of an endomorphism of an infinite-dimensional space is zero, so the conditions on traces have no content there.
* **Weights.** A `SuperVertexAlgebra` has finite-dimensional weight spaces. This excludes beta-gamma systems of weights $1,0$, which have infinitely many states of weight zero.
* **Unimodularity.** The charge maps the total stress tensor to $-\sum_a\operatorname{tr}(\operatorname{ad}e_a)\,c^a_{(-3)}\mathbf 1$, by `Gauge.Conformal.Q_stress`. Since the vacuum is nonzero, the stress tensor is closed exactly when $\mathfrak g$ is unimodular, by `Gauge.Conformal.Q_stress_eq_zero_iff`. If $\mathfrak g$ is not unimodular, the cohomology is still a vertex superalgebra with translation. An example is `adjointMatter` for the nonabelian Lie algebra of dimension two.
* **Choices.** The construction takes an algebra of symplectic bosons, a basis of $\mathfrak g$ and a system of ghosts. All three exist, by `exists_symplecticBosonAlgebra`, `Module.finBasis` and `ghostPower`.

## Dictionary for the Lean statement

| Lean expression | Mathematical meaning |
| --- | --- |
| `mode (W.Y u) r v` | The product $u_{(r)}v$, with $u(z)=\sum_ru_{(r)}z^{-r-1}$. |
| `ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E` and `Preserves ρ ω` | A representation with $\omega(\rho_xu,v)=-\omega(u,\rho_xv)$. The Lie bracket of `End ℂ E` is the commutator. |
| `traceForm ρ` | The form $(x,y)\mapsto\operatorname{tr}_E(\rho_x\rho_y)$. |
| `H : GaugedBetaGamma ρ ω` | The form $\omega$ is nondegenerate and alternating, $\rho$ preserves it, and the trace form of $\rho$ is twice the Killing form. |
| `A : SymplecticBosonAlgebra ω` | A vertex superalgebra with nonzero vacuum generated by the fields $q_u$. |
| `e : Module.Basis (Fin n) ℂ 𝔤` and `P : GhostPower n` | A basis of $\mathfrak g$ and $n=\dim\mathfrak g$ ghost pairs. Here $b_a$ is `P.fields.ψ a` and $c^a$ is `P.fields.χ a`. |
| `F : Family ι V` | Ghost pairs in $V$ labelled by $\iota$, with $b_a$ = `F.ψ a` = `F.gen a 0` and $c^a$ = `F.χ a` = `F.gen a 1`. |
| `Currents W B` | States $K_x$, written `X.K x`, with $K_x(z)K_y(w)\sim B(x,y)(z-w)^{-2}+K_{[x,y]}(w)(z-w)^{-1}$. |
| `adjointGhost e F a` | The ghost current $\sum_{i,j}f_{aj}{}^{i}:\!b_ic^j\!:$, whose level is the Killing form. |
| `H.cohomology A e P` | The vertex superalgebra on $\ker(Q\vert_R)/Q(R)$, with $R$ the relative subspace. |
| `hu : Unimodular 𝔤` | The adjoint representation has vanishing trace. This holds for Lie algebras with a nondegenerate invariant form, such as the reductive ones, and for perfect Lie algebras. |
| `σ : 𝔣 →ₗ⁅ℂ⁆ End ℂ E` with `hσ`, `hc`, `ht` | A representation of a second Lie algebra that preserves $\omega$, commutes with $\rho$ and has $\operatorname{tr}_E(\rho_x\sigma_y)=0$. |
| `C : BRST.BRSTComplex V` | An odd derivation $Q$ of all products of $V$ with $Q^2=0$, which preserves the weights and raises a ghost grading by one. |

## Lean statement and conventions

Statements from [`GaugedBetaGamma.lean`](../VOA/Gauging/GaugedBetaGamma.lean), verbatim in their local Lean context, with the proofs omitted. The section variables `H`, `A`, `e`, `P`, `hu` and `σ` are those of the dictionary.

```lean
structure GaugedBetaGamma (ρ : 𝔤 →ₗ⁅ℂ⁆ End ℂ E) (ω : LinearMap.BilinForm ℂ E) : Prop where
  nondegenerate : ω.Nondegenerate
  alternating : ω.IsAlt
  invariant : Preserves ρ ω
  /-- The level of the matter currents is minus the Killing form. -/
  anomaly : traceForm ρ = (2 : ℂ) • killingForm ℂ 𝔤

abbrev cohomology : SuperVertexAlgebra (H.Coh A e P) := (H.gauge A e P).cohomology

theorem weight_zero : (H.cohomology A e P).vacuum ≠ 0 ∧
    (H.cohomology A e P).grading 0 = Submodule.span ℂ {(H.cohomology A e P).vacuum}

theorem nearVOA_centralCharge :
    (H.nearVOA A e P hu).centralCharge = -(finrank ℂ E / 2 : ℂ) - 2 * finrank ℂ 𝔤

def flavor : Currents (H.cohomology A e P) (-(1 / 2 : ℂ) • traceForm σ)
```

A statement from [`Correlators.lean`](../VOA/Gauging/Correlators.lean), in the same way. The elements `v i` are arbitrary cycles in the relative subspace.

```lean
theorem sphereCorr_cls (hu : Unimodular 𝔤) {m : ℕ} (v : Fin m → A.space ⊗[ℂ] P.space)
    (hv : ∀ i, v i ∈ (H.gauge A e P).relative) (hQ : ∀ i, (H.gauge A e P).Q (v i) = 0) :
    sphereCorr (H.uniqueVacuum A e P hu).vacuumFunctional m
        (fun i => (H.gauge A e P).cls (v i) (hv i) (hQ i)) =
      sphereCorr (H.isolatesVacuum A e P).vacuumFunctional m v
```

A statement from [`Currents.lean`](../VOA/Gauging/Currents.lean), in the same way. The Lie algebra, the vertex superalgebra and the level `B` are arbitrary.

```lean
theorem level_eq_of_complex {V : SuperVertexAlgebra M} {B : LinearMap.BilinForm ℂ 𝔤}
    (Z : Currents V B) (e : Module.Basis ι ℂ 𝔤) (F : Family ι V)
    (hfree : ∀ i t x (m : ℤ), 0 ≤ m → mode (V.Y (F.gen i t)) m (Z.K x) = 0)
    (C : BRST.BRSTComplex V) (hC : ∀ a, C.Q (F.ψ a) = Z.K (e a) + adjointGhost e F a)
    (hne : V.vacuum ≠ 0) : B = -killingForm ℂ 𝔤
```

Build `VOA.Gauging`. [Check the declarations and the module audit](../scripts/audit/GaugedBetaGammaAxiomAudit.lean). The [non-vacuity file](../scripts/audit/GaugedBetaGammaNonVacuity.lean) instantiates the hypotheses for $\mathfrak{sl}_2$ and for a one-dimensional Lie algebra. In these examples the charge and the vacuum class are nonzero, and so is a flavour current where the example has any. For adjoint matter of $\mathfrak{sl}_2$ the file computes nonzero two-point functions. It also checks that the stress tensor is not closed for the nonabelian Lie algebra of dimension two.
