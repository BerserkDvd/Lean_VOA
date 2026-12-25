/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.AffineGeneral.WeylTensor
import VOA.Examples.SpectralFlowSln
import VOA.Examples.WeylDecomposition

/-!
# Modules of affine vertex algebras

At a noncritical level `k` the weak modules of the universal affine vertex algebra `V^k(𝔤)` are the
smooth modules of level `k` of the affine Lie algebra.  This part of the library constructs the
Weyl modules, for every Lie algebra with an invariant form, and the spectral flow of modules, and
decomposes graded modules of the affine Lie algebra of `𝔰𝔩_n` at irrational level into Weyl modules.
See `Notes/AffineModules.md`.

**Modules from fields**

* `Core.FieldCommutator`: the commutator formula for the products of fields.
* `Modules.ModuleOfFields`: weak modules from mutually local fields.
* `Modules.ModuleMaps`, `Modules.SquareZero`: maps, submodules and pullbacks of weak modules, and
  the vertex algebra `V × M` in which a module `M` is an ideal.
* `Modules.ModeDensity`, `Modules.IsotypicSum`: density of the modes on an irreducible module, and
  sums of irreducible modules with multiplicity spaces.

**Affine Lie algebras**

* `AffineGeneral.Representation`: the universal property of the vacuum module.
* `AffineGeneral.SmoothModule`: **smooth modules are the modules of `V^k(𝔤)`**.
* `Foundations.PBWTheorem.InducedBasis`, `AffineGeneral.WeylModule`: induced modules and Weyl
  modules, with their bases and universal properties.
* `AffineGeneral.SmoothEnergy`: the energy, and a criterion for irreducible Weyl modules.
* `AffineGeneral.CreationModes`, `AffineGeneral.WeylTensor`: Weyl modules are free over the
  creation modes.
* `AffineGeneral.SpectralFlow`: the spectral flow by a coweight.

**Spectral flow by a current of a vertex operator algebra**

* `Examples.LiOperators`, `Examples.LiJacobi`, `Examples.ShiftedModule`: Li's operator `Δ(z)`, and
  the modules twisted by it.

**Type A**

* `Representation.MatrixLowest`, `Representation.InvariantModes`, `Examples.MatrixIrreducible`,
  `Examples.MatrixHighest`, `Examples.MatrixHighestVectors`, `Examples.MatrixEnergyOperator`:
  highest weight vectors of matrix units and of the currents of `𝔰𝔩_n`, and their energy.
* `Examples.WeylModuleSln`: **the Weyl modules of finite-dimensional irreducible representations are
  irreducible at irrational level**, and their homomorphisms are highest weight vectors.
* `Core.GradedCount`, `Examples.MatrixWeightClasses`, `Examples.WeylDecomposition`: **complete
  reducibility at irrational level**.
* `Examples.LevelOneFlow`, `Examples.LevelOneModules`, `Examples.SpectralFlowSln`: the spectral
  flows of `L₁(𝔰𝔩_n)` and of the vacuum module.
-/
