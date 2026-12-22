/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gemini (Neon), Claude
-/
import VOA.SphereCorrelators.RationalFunctions
import VOA.SphereCorrelators.ConfigurationRing
import VOA.SphereCorrelators.Evaluation
import VOA.SphereCorrelators.LaurentExpansion
import VOA.SphereCorrelators.ExpansionAtInfinity
import VOA.SphereCorrelators.RadialExpansion
import VOA.SphereCorrelators.PolarSum
import VOA.SphereCorrelators.IteratedExpansion
import VOA.SphereCorrelators.VacuumFunctional
import VOA.SphereCorrelators.SphereCorrelator
import VOA.SphereCorrelators.Uniqueness
import VOA.SphereCorrelators.ModeExpansion
import VOA.SphereCorrelators.Convergence
import VOA.SphereCorrelators.KoszulSymmetry
import VOA.SphereCorrelators.CrossingIdentity
import VOA.SphereCorrelators.Crossing
import VOA.SphereCorrelators.Permutation
import VOA.SphereCorrelators.OperatorProduct
import VOA.SphereCorrelators.Functoriality
import VOA.SphereCorrelators.Wick
import VOA.SphereCorrelators.WardIdentities
import VOA.SphereCorrelators.ConformalWard
import VOA.SphereCorrelators.MobiusCovariance
import VOA.SphereCorrelators.TwoThreePoint
import VOA.SphereCorrelators.BRST
import VOA.SphereCorrelators.ChargeGrading
import VOA.SphereCorrelators.Radical
import VOA.SphereCorrelators.Generators
import VOA.SphereCorrelators.CorrelatorSystem
import VOA.SphereCorrelators.CorrelatorReconstruction
import VOA.SphereCorrelators.ConformalReconstruction

/-!
# Correlation functions on the sphere

The genus-zero correlation functions of a conformal vertex superalgebra as rational functions of
the positions of the insertions, their properties, and the reconstruction of the algebra from them.

The algebra is a `SuperNearVOA`. Its weights are complex and may be unbounded below, its parity need
not be related to the weights, and the states of weight zero need not be multiples of the vacuum.
The only further datum is a `VacuumFunctional`, the expectation value of a single state. For a
vertex operator algebra this is the coefficient of the vacuum. See `Notes/SphereCorrelators.md`.

**Rational functions of several points**

* `RationalFunctions`, `ConfigurationRing`, `Evaluation`: the field of rational functions of `n`
  points, the subring of functions that are regular except where two points collide, and the values
  of these functions.
* `LaurentExpansion`, `ExpansionAtInfinity`, `RadialExpansion`: expansions where the first point
  meets another point, at infinity, and in the region `|z₀| > |z₁| > ⋯`.
* `PolarSum`, `IteratedExpansion`: partial fractions, and the commutator formula for iterated
  expansions.

**Correlation functions**

* `VacuumFunctional`: the expectation value of a single state.
* `SphereCorrelator`: **the correlation functions**, defined by their poles.
* `Uniqueness`, `ModeExpansion`: they are characterized by their singularities, and they are the
  generating functions of the vacuum expectation values of products of modes.
* `Convergence`: for `|z₀| > |z₁| > ⋯` these series converge absolutely to the values of the
  correlation functions.
* `KoszulSymmetry`, `CrossingIdentity`, `Crossing`, `Permutation`: symmetry under permutations.
* `OperatorProduct`: the operator product expansion to all orders.
* `Functoriality`: homomorphisms and vertex subalgebras.
* `Wick`: free fields.

**Ward identities**

* `WardIdentities`: modes, derivations and gradings.
* `ConformalWard`: infinitesimal Möbius transformations and the insertion of the conformal vector.
* `MobiusCovariance`: Möbius transformations.
* `TwoThreePoint`: two- and three-point functions of quasi-primary states.
* `BRST`: correlation functions of BRST cohomology classes.
* `ChargeGrading`: the vacuum functional when the states of weight zero are graded by a charge, for
  instance by the ghost number.

**From correlation functions to the algebra**

* `Radical`: the states with vanishing correlation functions, and a criterion for simplicity.
* `Generators`: a simple vertex operator algebra is determined by the correlation functions of its
  generators.
* `CorrelatorSystem`, `CorrelatorReconstruction`, `ConformalReconstruction`: **the conformal vertex
  superalgebra of a system of correlation functions.**

Examples are in `Examples.FreeFieldCorrelators` and `Examples.ConstantFields`.
-/
