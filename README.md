<!-- Modified to list the Drinfeld–Sokolov reduction, the diagonal coset of sl_N, and modules of affine vertex algebras and of W_N. Modifications copyright (c) 2026 Davide Gaiotto. Licensed under Apache 2.0 (see LICENSE). -->
# LeanVOA: Vertex Operator Algebras in Lean
<!-- Modified to list correlation functions on the sphere, gauged beta-gamma systems and relative BRST cohomology. Modifications copyright (c) 2026 Davide Gaiotto. Licensed under Apache 2.0 (see LICENSE). -->

**Fedor K. Popov** and **Leonardo Rastelli** (Simons Center for Geometry and Physics and C. N. Yang Institute for
Theoretical Physics, Stony Brook University)

LeanVOA is a Lean 4 library for the theory of vertex operator algebras (VOAs), together with a companion book that
sets each formalized result next to its textbook statement. The library constructs the Moonshine module V♮, proves
the Conway–Norton moonshine conjecture for every automorphism of V♮ (Borcherds' theorem), and identifies Aut V♮ with
AxiomMath's model of the Monster. With AxiomMath's CFSG library as a dependency, a separate package in this repository
proves monstrous moonshine for that Monster with no hypotheses. It also formalizes Zhu's modular invariance, Huang's tensor categories with the Verlinde formula, the Gannon–Rayhaun
classification of c = 1 VOAs, and classical freeness of the boundary admissible L<sub>k</sub>(sl₂) (Arakawa–Dai) and
of the minimal models M(2,2m+3) (van Ekeren–Heluani). It also contains new results: graded first-order rigidity of
all Virasoro minimal models and of L<sub>k</sub>(sl₂) at every admissible level; classical freeness of
L<sub>−3/2</sub>(sl₃), and of the other members of the Deligne series under stated assumptions; and a proof that
graded unitarity of the boundary admissible L<sub>k</sub>(sl₂) implies that of the minimal models M(2,2n+1). The
library declares no axiom of its own.

- **Release:** v1.1 (tag `v1.1`; previous releases v1.06, v1.05 and v1.0). Lean v4.35.0-rc3, Mathlib `b63f6e8a`
- **Monster package:** [`MoonshineCFSG/`](MoonshineCFSG/), a separate Lake package that depends on this library and on
  AxiomMath's CFSG library, where `GmatEqAutO` is proved (see its [README](MoonshineCFSG/README.md)). The library
  itself depends only on Mathlib.
- **Book:** [`Notes/book.pdf`](Notes/book.pdf), *Vertex Operator Algebras in Lean* (sources in
  [`Notes/Textbook/`](Notes/Textbook/))
- **Brief:** [`Notes/brief.pdf`](Notes/brief.pdf), the book's headline statements with their Lean names and verbatim
  Lean, without proofs
- **Release note:** [`Notes/arxiv.tex`](Notes/arxiv.tex)
- **License:** Apache-2.0

The library formalizes, on top of Mathlib, the algebraic theory of VOAs: formal calculus and locality from first
principles, the VOA axioms and the Borcherds identity, the standard constructions (Heisenberg, Virasoro, affine,
lattice), the module theory, Zhu's algebra and modular invariance, Huang's tensor categories, and several recent
theorems from the literature. The book is the reviewed account of the library: for each definition and theorem it
gives the mathematical statement, the Lean declaration copied verbatim from the source, and a dictionary that decodes
every convention and hypothesis.

VOAs are defined in the general sense of Frenkel–Lepowsky–Meurman and Lepowsky–Li (`GradedVertexOperatorAlgebra`),
and the theory is developed for VOAs of CFT type, V₀ = ℂ𝟙 and V<sub>n</sub> = 0 for n < 0 (`VertexOperatorAlgebra`).

## Scope

The headline results, with what each assumes. Every listed declaration depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); the book gives the precise statements and conventions. The only result
stated with a hypothesis in the library is the Monster identification, whose hypothesis `GmatEqAutO`
(G<sub>mat</sub> = `AutO`) is AxiomMath's theorem `CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess`.
Its proof passes through the Stroth–Leon–Sims recognition of the Baby Monster. The package
[`MoonshineCFSG/`](MoonshineCFSG/) discharges it:
`VOA.Moonshine.ConwayNorton.monstrousMoonshine_unconditional` states monstrous moonshine for AxiomMath's Monster with
no hypotheses, and its axioms are the three standard ones. Since the package imports `gmat_eq_griess` itself, this
also checks that theorem's axiom footprint.

### Foundations and classical theorems

| Result | Lean name(s) |
|---|---|
| **Foundations.** VOAs of CFT type, with the Borcherds identity derived from locality. Constructed examples: the Heisenberg VOA, the universal Virasoro VOA at every central charge, the universal affine VOA V<sup>k</sup>(sl₂), and the lattice VOA of every positive-definite even lattice. | `VOA.VertexOperatorAlgebra.borcherds`, `VOA.heisenbergVOA`, `VOA.VirModule.virasoroVOA`, `VOA.AffineVOA.affineSl2VOA_closed`, `VOA.LatGen.latticeVOAGen` |
| **Correlation functions on the sphere.** For a conformal vertex superalgebra with a vacuum functional (for VOAs of CFT type, the coefficient of the vacuum), the genus-zero n-point functions as rational functions of the positions. They are characterized by their poles. Their expansion for \|z₀\| > \|z₁\| > ⋯ converges absolutely, and its coefficients are the vacuum expectation values of products of modes. Symmetry under permutations, the operator product expansion to all orders, the conformal Ward identities, Möbius covariance, and the two- and three-point functions of quasi-primary states. See [the note](Notes/SphereCorrelators.md). | `VOA.SphereCorrelators.radialCoeff_sphereCorr`, `VOA.SphereCorrelators.hasSum_sphereCorr`, `VOA.SphereCorrelators.sphereCorr_perm`, `VOA.SphereCorrelators.sphereCorr_laurentSlot`, `VOA.SphereCorrelators.sphereCorr_mobius`, `VOA.SphereCorrelators.sphereCorr_three_quasiPrimary` |
| **Reconstruction from correlation functions.** Every system of rational functions with the properties of genus-zero correlation functions and with a stress tensor is the system of correlation functions of a conformal vertex superalgebra, whose vacuum and products are unique up to isomorphism if no nonzero state has vanishing correlation functions. A VOA of CFT type is simple if and only if its two-point functions are nondegenerate, and a simple VOA is determined by the correlation functions of its generators. | `VOA.SphereCorrelators.ConformalCorrelatorSystem.sphereCorr_toVacuumFunctional`, `VOA.SphereCorrelators.CorrelatorSystem.exists_linearEquiv`, `VOA.SphereCorrelators.isSimple_iff_sphereCorr_two`, `VOA.SphereCorrelators.existsUnique_linearEquiv_of_sphereCorr_eq` |
| **Moonshine module.** The Frenkel–Lepowsky–Meurman module V♮, with no hypotheses: a simple VOA with c = 24, V♮₁ = 0 and dim V♮₂ = 196884, whose graded dimensions are the coefficients of j(τ) − 744. | `VOA.Moonshine.moonshine`, `VOA.Moonshine.hasSum_JShift` |
| **Monstrous moonshine (Conway–Norton, Borcherds).** For every automorphism g of V♮, the McKay–Thompson series T<sub>g</sub>(τ) = q<sup>−1</sup> + Σ tr(g \| V♮<sub>n+1</sub>) q<sup>n</sup> is the normalised Hauptmodul of a genus-zero group that contains some Γ₀(N) and is commensurable with SL₂(ℤ). No hypotheses. The proof follows Borcherds: the vertex algebra of the hyperbolic plane II<sub>1,1</sub>, the no-ghost theorem, the Monster Lie algebra as a Borcherds–Kac–Moody algebra, the twisted denominator identities, complete replicability, and a case-free proof that completely replicable series are Hauptmoduln. Aut V♮ is finite and every automorphism has rational traces. | `VOA.Moonshine.ConwayNorton.conwayNorton`, `VOA.Moonshine.ConwayNorton.M8.finite_autVnat`, `VOA.Moonshine.ConwayNorton.rationalTraces` |
| **The Monster acts on V♮.** AxiomMath's Monster is `AutO`, the automorphism group of their rational Griess algebra. Its definition is ported from their CFSG library. The Griess algebra of V♮ is that algebra tensored with ℂ. Every element of AxiomMath's generated group G<sub>mat</sub> = ⟨2<sup>1+24</sup>.Co₁, τ<sub>B</sub>⟩ acts on V♮, and moonshine holds for it, with no hypotheses. Aut V♮ is isomorphic to the subgroup of `AutO` acting on V♮, with no hypotheses and without Tits' theorem. Aut V♮ ≅ `AutO`, compatibly with the Griess algebras, and moonshine holds for every element of the Monster: with no hypotheses in the package `MoonshineCFSG/`, which imports AxiomMath's generation theorem G<sub>mat</sub> = `AutO`; in the library, given that theorem as the named hypothesis `GmatEqAutO`. | `VOA.Moonshine.ConwayNorton.conwayNorton_gmat`, `VOA.Moonshine.ConwayNorton.nonempty_autVnat_mulEquiv_liftable`, `VOA.Moonshine.ConwayNorton.monstrousMoonshine`; in the package `VOA.Moonshine.ConwayNorton.monstrousMoonshine_unconditional` |
| **Zhu's modular invariance.** For a C₂-cofinite rational VOA, the torus one-point functions of the irreducible modules transform according to a representation of SL₂(ℤ). Instances with every hypothesis checked: all rank-one lattice VOAs and their ℤ₂-orbifolds. | `VOA.zhuModularity_canonical_of_C2Cofinite_admissiblyRational`, `VOA.Classification.COne.DLMRat.admissiblyRational_of_dlmRational`, `VOA.Classification.COne.zhuModularity_V2m` |
| **Gauged beta-gamma systems (relative BRST cohomology).** Let 𝔤 be a finite-dimensional complex Lie algebra and E a finite-dimensional symplectic representation whose trace form is twice the Killing form. The BRST cohomology of the symplectic bosons of E, relative to the zero modes of the antighosts and of the total currents, is a vertex superalgebra. Its weights lie in ½ℤ<sub>≥0</sub>, and its weight zero is spanned by a nonzero vacuum. If 𝔤 is unimodular, for example reductive, the cohomology has a conformal vector of central charge −½ dim E − 2 dim 𝔤. Its vacuum functional is Möbius invariant, and its correlation functions on the sphere are the free-field correlation functions of representatives. Symmetries of E that commute with 𝔤 and have vanishing mixed traces give currents of level −½ tr<sub>E</sub>. The same construction applies to any vertex superalgebra with translation, compatible parity and weights of nonnegative real part, finitely many below any bound, that carries currents of level minus the Killing form. The condition on the level is necessary. See [the note](Notes/GaugedBetaGamma.md). | `VOA.AffineGeneral.Gauging.GaugedBetaGamma.cohomology`, `VOA.AffineGeneral.Gauging.GaugedBetaGamma.nearVOA_centralCharge`, `VOA.AffineGeneral.Gauging.GaugedBetaGamma.flavor`, `VOA.AffineGeneral.Gauging.GaugedBetaGamma.sphereCorr_cls`, `VOA.AffineGeneral.Gauging.GaugedBetaGamma.mobius`, `VOA.AffineGeneral.Gauging.Currents.level_eq` |
| **Affine commutants as relative BRST cohomology.** Let 𝔤 be a finite-dimensional complex simple Lie algebra with a nondegenerate invariant form κ, and let 2hκ be the Killing form, so that h is the dual Coxeter number in the standard normalization. Let V be a vertex superalgebra with translation, compatible parity and weights of nonnegative real part, finitely many below any bound, that carries currents of 𝔤 at a level k such that (k + h)/h is not a rational number ≤ 0. Then v ↦ [v ⊗ 𝟙 ⊗ 𝟙] is an isomorphism from the commutant of the currents onto the BRST cohomology of V ⊗ V<sup>−k−2h</sup>(𝔤) ⊗ (ghosts), relative to the zero modes of the antighosts and of the total currents. It preserves the vacuum and all products, and the cohomology is concentrated in ghost number zero. The same holds with the simple quotient L<sub>−k−2h</sub>(𝔤). See [the note](Notes/SimpleBRST.md). | `VOA.AffineGeneral.Gauging.Simple.comparison`, `VOA.AffineGeneral.Gauging.Simple.comparison_simple` |
| **Affine VOAs for every simple Lie algebra.** The universal affine VOA V<sup>k</sup>(𝔤) and its simple quotient L<sub>k</sub>(𝔤) at every non-critical level, with concrete models of sl<sub>n</sub> and of the exceptional Lie algebras. | `VOA.AffineGeneral.universalAffineVOA`, `VOA.AffineGeneral.simpleAffineQuotientVOA_isSimple` |
| **Modules of affine vertex algebras (I. Frenkel–Zhu, Li).** Let 𝔤 be a finite-dimensional complex Lie algebra with an invariant form as in the Sugawara construction, and k a noncritical level. The weak modules of V<sup>k</sup>(𝔤) are the smooth modules of level k of the affine Lie algebra. The Weyl module V<sup>k</sup>(E) of a representation E of 𝔤 has a basis of ordered words and the universal property of an induced module. The spectral flow by a coweight, defined on the currents, agrees with Li's twist of the module by a current. For sl<sub>n</sub> and an irrational level k the Weyl modules of the finite-dimensional irreducible representations are irreducible, and every ℕ-graded module of level k with finite-dimensional pieces and integral weights is the direct sum of Weyl modules tensored with spaces of highest weight vectors. See [the note](Notes/AffineModules.md). | `VOA.AffineGeneral.smoothModuleEquiv`, `VOA.AffineGeneral.weylEquiv`, `VOA.AffineGeneral.weylLift`, `VOA.AffineGeneral.weyl_ext`, `VOA.AffineGeneral.toWeakModule_flow`, `VOA.AffineGeneral.MatrixCurrent.weyl_irreducible`, `VOA.AffineGeneral.MatrixCurrent.weylDecomposition` |
| **Drinfeld–Sokolov reduction of affine sl<sub>N</sub> (Feigin–Frenkel).** For every N ≥ 2 and every level ℓ ≠ −N, the principal Drinfeld–Sokolov reduction of V<sup>ℓ</sup>(sl<sub>N</sub>) is identified with the free-field algebra W<sub>N</sub>: the Miura map is a linear isomorphism from the BRST cohomology onto W<sub>N</sub> that preserves the vacuum and all products. Here W<sub>N</sub> is defined as the commutant of the Heisenberg current in the vertex operator algebra that the quantum Miura transformation (Fateev–Lukyanov) generates in N free bosons; its central charge is computed. The cohomology has a basis of ordered monomials in the coefficients of the Arakawa–Molev column determinant. | `VOA.DSSln.exists_dsCohEquivW`, `VOA.DSSln.dsCohEquiv`, `VOA.Miura.wAlgebra_centralCharge` |
| **The coset of V<sup>k</sup>(sl<sub>N</sub>) ⊗ L<sub>1</sub>(sl<sub>N</sub>) is W<sub>N</sub> (Arakawa–Creutzig–Linshaw).** For every N ≥ 2 and every level k with k + N ≠ 0, k + N ≠ N/d for every integer d ≥ 1, and k + N + 1 not a rational number ≤ 0, outside two finite sets of levels, the commutant of the diagonal currents in V<sup>k</sup>(sl<sub>N</sub>) ⊗ L<sub>1</sub>(sl<sub>N</sub>) is isomorphic to W<sub>N</sub> at α = −1/(k + N + 1), by a linear map that preserves the vacuum, all products, the conformal weights and the conformal vector; hence it is the Drinfeld–Sokolov reduction of V<sup>ℓ</sup>(sl<sub>N</sub>) at (ℓ + N)(k + N + 1) = k + N. The coset is not assumed to be simple. The map goes through the Drinfeld–Sokolov complex of the tensor product and the Miura map. Along the way, W<sub>N</sub> is identified with the joint kernel of the screening operators (Feigin–Frenkel) outside a countable set of parameters, with vertex operators defined on the polynomials in free bosons without completion. | `VOA.DSSln.exists_cosetEquivW_of_nonresonant`, `VOA.DSSln.exists_cosetEquivDS`, `VOA.DSSln.screeningKernel_eq_wSubmodule` |
| **Degenerate modules of W<sub>N</sub> on free fields (Fateev–Lukyanov, Arakawa–Creutzig–Linshaw), and Feigin–Frenkel duality.** Let N ≥ 2, α ≠ −1, and let ν be an integral weight. In the Fock module of momentum (α + 1)ν the polynomials in the differences of the N free bosons that are killed by the screening operators with modes shifted by ν form a module T<sub>ν</sub> of the Miura algebra W<sub>N</sub>. If ν is dominant, T<sub>ν</sub> is irreducible at α = 0 and outside a countable set of parameters, and its character at α = 0 is the product of the character of W<sub>N</sub> and of a principal specialization of the character of the irreducible representation of sl<sub>N</sub> of highest weight ν* = (−ν<sub>N</sub>, …, −ν<sub>1</sub>). The algebras W<sub>N</sub> at the parameters α and −α/(α + 1) are isomorphic, for every α ≠ −1, by a scaling of the bosons that preserves the vacuum, all products and the conformal vector. See [the note](Notes/WNModules.md). | `VOA.Miura.screening_intertwines`, `VOA.Miura.exists_countable_irreducible`, `VOA.Miura.finrank_degenerate_eq_character`, `VOA.Miura.dualEquiv_isVOAHom`, `VOA.Miura.dualEquiv_conformalVector` |
| **Drinfeld–Sokolov reductions of Weyl modules of affine sl<sub>N</sub> (Kac–Wakimoto, Arakawa–E. Frenkel).** Let N ≥ 2, ℓ ≠ −N, let F be an irreducible finite-dimensional representation of sl<sub>N</sub> and ν a dominant weight. The cohomology of the Drinfeld–Sokolov complex of the Weyl module V<sup>ℓ</sup>(F), with the principal character shifted by ν, vanishes outside ghost number zero; there it is a module of W<sub>N</sub>, and its character is an alternating sum over S<sub>N</sub>. At every irrational parameter α the algebra W<sub>N</sub> is the joint kernel of the screening operators on the polynomials in the differences of the N free bosons, and the modules of W<sub>N</sub> that the highest weight vectors of the Fock modules with two dominant labels generate are irreducible. See [the note](Notes/WeylModuleReduction.md). | `VOA.DSSln.weylCx_concentrated`, `VOA.DSSln.weylReduction_character`, `VOA.DSSln.weylReductionModule`, `VOA.Miura.screeningKernel_eq_wSubmodule_of_irrational`, `VOA.Miura.twoLabelModule_irreducible_of_irrational` |
| **The coset construction of the modules of W<sub>N</sub> (Arakawa–Creutzig–Linshaw), and duality (Arakawa–E. Frenkel).** Let N ≥ 2 and let k be an irrational level. For a dominant weight λ and the spectral flow M of L<sub>1</sub>(sl<sub>N</sub>) by a weight w the product V<sup>k</sup>(F<sub>λ</sub>) ⊗ M is the direct sum, over the dominant weights μ with ∑μ<sub>i</sub> = ∑λ<sub>i</sub> + ∑w<sub>i</sub>, of the Weyl modules V<sup>k+1</sup>(F<sub>μ</sub>) tensored with irreducible modules of the coset W<sub>N</sub>. These are the modules with two labels on free fields, and the Drinfeld–Sokolov reductions of V<sup>ℓ</sup>(F<sub>λ</sub>) with the character shifted by μ* = (−μ<sub>N</sub>, …, −μ<sub>1</sub>), for (ℓ + N)(k + N + 1) = k + N. For (ℓ + N)(ℓ′ + N) = 1 and ℓ irrational, Feigin–Frenkel duality takes the reduction of V<sup>ℓ</sup>(F<sub>λ</sub>) shifted by μ* to the reduction of V<sup>ℓ′</sup>(F<sub>μ</sub>) shifted by λ*. At every irrational parameter the modules T<sub>ν</sub> of W<sub>N</sub> for dominant weights ν are irreducible. See [the note](Notes/CosetModules.md). | `VOA.DSSln.exists_cosetWeylDecomposition`, `VOA.DSSln.cosetWeylMultModule_irreducible`, `VOA.DSSln.weylReductionModule_twoLabel`, `VOA.DSSln.exists_multiplicity_equiv_weylReduction`, `VOA.DSSln.exists_weylReduction_duality`, `VOA.Miura.degenerateModule_irreducible_of_irrational` |

### Recent theorems

| Result | Lean name(s) |
|---|---|
| **Classical freeness of L<sub>k</sub>(sl₂) (Arakawa–Dai).** At the boundary admissible levels k = −2 + 2/(2m+1), m ≥ 1, L<sub>k</sub>(sl₂) is classically free, with C₂ algebra ℂ[e,h,f]/(eQ<sup>m</sup>, hQ<sup>m</sup>, fQ<sup>m</sup>), Q the Casimir; also its vacuum character, in product and fermionic form. | `VOA.AffineSl2BoundaryClassicalFreeness.arakawaDai_theorem_1_1`, `VOA.AffineSl2BoundaryCharacter.character_eq_fermionic_chain` |
| **Classical freeness of the minimal models M(2,2m+3)**, for every m ≥ 0, with C₂ algebra ℂ[T]/(T<sup>m+1</sup>). | `VOA.VirasoroClassicalFreeness.classicallyFree` |
| **Huang's tensor categories.** For strongly rational VOAs, the braided tensor category of modules; for C₂-cofinite VOAs, that of logarithmic modules. For pseudo-unitary ones: rigidity, the Verlinde formula and the congruence property of the modular representation. | `VOA.Huang.TensorCat.HexagonClose.braidedCategory_stronglyRational_pbw`, `VOA.Huang.HuangRigid.rigid_ordinary`, `VOA.Classification.COne.huangVerlindeFusionInput_holds`, `VOA.Huang.CongruenceNamed.dlnCongruenceInput_holds` |
| **Classification at c = 1 (Gannon–Rayhaun).** The strongly rational, pseudo-unitary VOAs of central charge one are exactly the lattice VOAs V<sub>2m</sub>, their orbifolds V<sub>2m</sub><sup>+</sup>, and the three exceptional orbifolds V₂<sup>A₄</sup>, V₂<sup>S₄</sup>, V₂<sup>A₅</sup>, each occurring once. | `VOA.Classification.COne.gannonRayhaun_classification` |
| **Modular differential equations beyond C₂-cofiniteness.** L<sub>−4/3</sub>(sl₂) is not C₂-cofinite, yet its characters converge, its torus conformal blocks form a finite-dimensional space, and its vacuum one-point functions satisfy a modular linear differential equation. The Arakawa–Kawasetsu theorem is proved for every VOA with finite-dimensional zeroth Poisson homology. | `VOA.Sl2NonLisse.not_C2Cofinite_simpleSl2QL`, `VOA.IsSqPrimary.exists_monicMLDEOn_all_analyticBlocks_of_etingofFinite_uncond` |

### New results: rigidity

| Result | Lean name(s) |
|---|---|
| **Virasoro minimal models.** Every graded first-order deformation of every minimal model L(c<sub>p,q</sub>, 0), p, q ≥ 2 coprime, is trivial. For the series M(2,2n+1), rigidity was also proved by Butson and Nair by other methods. The universal Virasoro VOA is not rigid. | `VOA.VirModule.minimal_graded_rigidity`, `VOA.VirPoly.not_isRigidGraded_virasoroVOA` |
| **Affine sl₂ at admissible levels.** Every graded first-order deformation of L<sub>k</sub>(sl₂) is trivial, at every admissible level. This contains Linshaw and Qi's results for sl₂, at the positive integral levels and at k = −4/3. | `VOA.AffineSl2GeneralRigidity.admissible_graded_rigidity` |

### New results: classical freeness for the Deligne series

| Result | Lean name(s) |
|---|---|
| **A₂.** L<sub>−3/2</sub>(sl₃) is classically free: its C₂ algebra is the quotient by eight explicit quadrics, and the arc algebra of that quotient is isomorphic to the associated graded of the VOA. | `VOA.DeligneAudit.DeligneSeries.A2_classicallyFree_final` |
| **D₄.** The same for L<sub>−2</sub>(so₈), with 105 quadrics, given a published dimension bound for fusion products of current-algebra modules (Kus–Littelmann). | `VOA.DeligneAudit.DeligneSeries.D4_classicallyFree_of_inputT` |
| **G₂, F₄, E₆, E₇, E₈.** The same at the other levels of the series, given the same bound, a published result on Demazure modules, and a character identity. | `VOA.DeligneAudit.DeligneSeries.G2_classicallyFree_final` and its F₄, E₆, E₇, E₈ analogues |

### New results: graded unitarity

| Result | Lean name(s) |
|---|---|
| **Universal affine sl₂.** For every real k < −2, V<sup>k</sup>(sl₂) is graded unitary in the sense of Arabi Ardehali–Beem–Lemos–Rastelli. | `VOA.AffineSl2BelowCritical.universal_gradedUnitary_belowCritical_unconditional` |
| **Transfer through the BRST coset.** If L<sub>k</sub>(sl₂) at the boundary admissible level is graded unitary, then so is the minimal model M(2,2n+1), for every n ≥ 2. The proof formalizes the argument of Beem and Garner on the BRST complex. | `VOA.TwoSeries.JetPoincareTwo.twoSeries_gradedUnitary_of_affine_final` |

**Also in the library.** Vertex operator superalgebras, with symplectic fermions and the βγ system as examples, and
the triplet algebra W(2), proved simple, C₂-cofinite and not rational.

## Trust model

**Base.** The library is built with Lean v4.35.0-rc3 and Mathlib `b63f6e8a` and declares no axiom of its own. Production code
contains no `sorry`, `admit`, `native_decide`, `stop` or `implemented_by`. The repository checker
`scripts/check_repository.py` rejects any of these, as well as any `axiom` declaration, and requires every library
file to be reachable from the umbrella module `VOA.lean`. Large finite verifications are done by kernel reduction
(`decide`, `decide +kernel`), never by the compiler, and `#print axioms` is run on every headline declaration
(`scripts/audit/run_axiom_audits.py`).

**Definitions and theorems.** The book connects each declaration to the corresponding statement in the literature.
For every theorem it prints the Lean declaration verbatim, decodes every convention and hypothesis in a dictionary
box, and explains why the statement is about the intended object. Each chapter has two referees, one for clarity and
one for fidelity, and each headline area received an independent release audit that compared the Lean statement
with the source paper, traced every definition it depends on, listed every explicit hypothesis and re-printed the
axioms. Against vacuous hypotheses, `scripts/audit/vacuous_hypotheses.py` keeps a registry of the types the library
proves empty and lists every declaration whose hypotheses mention one (each carries a "VACUOUS — do not cite" flag in
its docstring; none is a headline), and `scripts/audit/HeadlineNonVacuity.lean` instantiates the headline theorems on
C₂-cofinite VOAs at a concrete VOA with every hypothesis discharged.

**The Monster package.** The library's copies of AxiomMath's Monster definitions are textually theirs, but a Lean
structure is a nominal type, so redeclared copies are different types and AxiomMath's theorem cannot prove the
library's `GmatEqAutO`. The package `MoonshineCFSG/` contains the bridge and copies of the 85 library modules it needs;
in nine of them the Monster is built on AxiomMath's own structures (`Code.F4`, `Spin.SpinCoord`, `Code.Parker`), Golay
code and lattice map, so that the package's `Generated.Gmat` and `AutO` are definitionally theirs (the other 76 copies
differ from the library only in their imports; `MoonshineCFSG/check_mirror.py` checks this). The kernel accepts
`gmat_eq_griess : GmatEqAutO`; the elaborator times out unfolding the Griess product, so `gmatEqAutO` is added by a
command that hands that one declaration to the kernel directly. Nothing beyond the kernel is trusted. The library
keeps its own copies so that it does not depend on AxiomMath's library: its `AutO` and the package's are different,
though textually identical, Lean objects, and the unconditional theorem is about the package's, AxiomMath's own model.

## Building and checking

With [`elan`](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build VOA
python3 scripts/check_repository.py
python3 scripts/audit/run_axiom_audits.py
```

To print the axioms of a single declaration, use `lake build` or `lake env lean -DmaxSynthPendingDepth=3`, which
keeps the synthesis depth the library is built with.

The book and the Brief are built with LuaLaTeX from `Notes/Textbook/`: `lualatex book.tex` (three passes) and
`lualatex brief.tex` (two passes).

The Monster package is a separate Lake package; see [`MoonshineCFSG/README.md`](MoonshineCFSG/README.md). Building
it (`cd MoonshineCFSG && lake build`) compiles about 20,000 modules of AxiomMath's library from source, since AxiomMath
publishes no build cache: this takes many hours and a lot of memory and disk. Nothing else in the repository needs it.

## Size and structure

The library has 12,057 Lean files and 3,848,643 lines under `VOA/`. The package `MoonshineCFSG/` has 86 further
files: the bridge and the copies of the 85 library modules it needs.

| Directory | Files | Lines | Content |
|---|---:|---:|---|
| `Foundations` | 29 | 9,676 | formal calculus, PBW, Lie-theoretic input |
| `Core` | 128 | 46,404 | VOA axioms, Borcherds identity, quotients |
| `Modules` | 469 | 133,613 | weak/admissible/ordinary modules, Zhu algebra |
| `Modularity` | 234 | 67,061 | modular forms, Zhu's theorem, q-traces |
| `Examples` | 1,183 | 307,891 | constructions; rigidity; Arakawa–Dai; graded unitarity |
| `AffineGeneral` | 354 | 21,656 | affine VOAs for every simple 𝔤 |
| `LatticesAndCodes` | 26 | 8,551 | lattices, Golay code, Leech lattice |
| `Moonshine` | 561 | 148,251 | V♮; monstrous moonshine; the Monster's action |
| `Huang` | 931 | 184,162 | tensor categories, rigidity, Verlinde, congruence |
| `Classification` | 1,756 | 1,628,058 | Gannon–Rayhaun c = 1 classification |
| `DeligneAudit` | 6,173 | 1,242,219 | Deligne series |
| `Commutative`, `Filtered`, `Geometric` | 201 | 45,649 | commutative algebra, Li filtration |
| umbrella files | 12 | 5,452 | |

A large part of the line count is certificate data: the 167 files larger than 200 KB contain 1,518,787 lines, mostly
exact rational data for the c = 1 orbifold computations, checked by kernel reduction. The book has 2,807 pages and
the Brief 258; the 1,579 Lean excerpts quoted in the Brief are checked verbatim against the source.

## Method

The formalization was human-directed and carried out with the assistance of AI coding agents (Anthropic's Claude
Opus and Claude Fable, OpenAI's Codex, and Google's Gemini), while Python scripts generated the certificate data that
the Lean kernel re-checks and Python and Mathematica supplied independent numerical cross-checks. The authors chose
the targets, the definitions and conventions, and the release scope; agents wrote the Lean code and the first drafts
of the book chapters. Every chapter and every headline result was reviewed independently by several AI models, and a
result counts only when the aggregate build is green.

## In preparation

- **Deligne series beyond A₂:** removing the assumptions of the conditional theorems.
- **Graded unitarity in the other direction**, from the minimal models to the affine algebra, through Adamović's
  free-field realization (inverse Drinfeld–Sokolov reduction).
- **Affine sl₃**, towards its rigidity.
- **Rigidity, the Verlinde formula and the congruence property for every strongly rational VOA**, without
  pseudo-unitarity.

## Acknowledgements

We thank Brandon Rayhaun, Avia Raviv-Moshe and Chris Beem for useful discussions, and the Lean and Mathlib
communities. The work of LR is supported in part by NSF grant PHY-2513893 and by the Simons Foundation grant 681267
(Simons Investigator Award).

## License

Apache 2.0. See [`LICENSE`](LICENSE).

---

> "That is a Landau-Lifshitz of VOAs."
>
> — Justin Kulp, PhD
