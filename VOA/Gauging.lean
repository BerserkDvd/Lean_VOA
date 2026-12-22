/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Gauging.PositiveEnergy
import VOA.Gauging.Closure
import VOA.Gauging.Space
import VOA.Gauging.Ghosts
import VOA.Gauging.RelativeCohomology
import VOA.Gauging.Currents
import VOA.Gauging.Flavor
import VOA.Gauging.StressTensor
import VOA.Gauging.ConformalRelative
import VOA.Gauging.NearVOA
import VOA.Gauging.DualPair
import VOA.Gauging.Representation
import VOA.Gauging.FreeFields
import VOA.Gauging.FreeFieldWeights
import VOA.Gauging.FreeFieldStress
import VOA.Gauging.SymplecticBosons
import VOA.Gauging.GaugedBetaGamma
import VOA.Gauging.GaugedExamples
import VOA.Gauging.AbelianExamples
import VOA.Gauging.Correlators

/-!
# Gauging by relative BRST cohomology

Matter with weight-one currents for a finite-dimensional Lie algebra, tensored with one ghost pair
for each basis vector, carries a BRST charge of square zero if the level is minus the Killing form.
The cohomology relative to the zero modes of the antighosts and of the total currents is a vertex
superalgebra. The main examples are gauged beta-gamma systems, where the matter consists of the
symplectic bosons of a symplectic representation. See `Notes/GaugedBetaGamma.md`.

**Any matter**

* `PositiveEnergy`, `Closure`, `Space`: the data carried by each algebra, namely translation,
  parity and nonnegative weights, and their stability under tensor products, subalgebras and
  cohomology.
* `Ghosts`: the ghosts of any rank.
* `RelativeCohomology`: relative BRST cohomology as a vertex superalgebra graded by ghost number.
* `Currents`: currents of any level, and the condition on the level, sufficient and necessary.
* `Flavor`: gauge-invariant states and flavour currents in relative cohomology.
* `StressTensor`, `ConformalRelative`: stress tensors, and the conformal vector of relative
  cohomology for a unimodular Lie algebra.
* `NearVOA`: matter from a super near-VOA.

**Symplectic bosons as matter**

* `DualPair`, `Representation`: contractions with a bilinear form, and trace forms of
  representations.
* `FreeFields`, `FreeFieldWeights`, `FreeFieldStress`: free fields of weight one half, their
  quadratic currents, the weights of the algebra they generate, and its stress tensor.
* `SymplecticBosons`: the algebra of symplectic bosons of every symplectic vector space.
* `GaugedBetaGamma`: **gauged beta-gamma systems**.
* `GaugedExamples`, `AbelianExamples`: worked examples.

**Correlation functions**

* `Correlators`: correlation functions of BRST classes on the sphere are free-field correlation
  functions of representatives. The general theory is in `VOA.SphereCorrelators`.
-/
