/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNTwoLabelCount
import VOA.Examples.WNTwoLabelIrreducible
import VOA.Examples.DSSlnInducedInjective
import VOA.Examples.DSSlnWeylCharacter
import VOA.Examples.WNTwoLabelProducts
import VOA.Examples.DSSlnDegenerate
import VOA.Examples.DSSlnWeylDuality
import VOA.Examples.TypeACosetTwoLabelReduction
import VOA.Examples.TypeACosetWNModules
import VOA.Examples.WNDualCharacter

/-!
# Modules of `W_N`

`W_N` is the Miura algebra of `Examples.MiuraWAlgebra`: the commutant of the Heisenberg current in
the algebra that the quantum Miura transformation generates in `N` free bosons.  This part of the
library treats its degenerate modules, which are labelled by one or two dominant weights of `𝔰𝔩_N`.

**Free fields** (`Notes/WNModules.md`)

* `Examples.MiuraFock`: Fock modules, and the screening operators that commute with `W_N`.
* `Examples.WNDegenerate`, `Examples.WNConformalWeight`, `Examples.WNHighestWeight`: the modules
  defined by shifted screening operators, and highest weights.
* `Examples.WNLevelOne`, `Examples.FockFamilies`, `Core.KernelSpecialization`,
  `Examples.WNGeneric`: the parameter `α = 0`, and generic parameters.
* `Representation.MatrixWeylSymmetry`, `Representation.MatrixWeylMultiplicity`,
  `Representation.MatrixCharacter`: Weyl's formulas for representations of `𝔤𝔩_n`.
* `Examples.LevelOneExtremal`, `Examples.LevelOneHighest`, `Examples.WNCharacter`,
  `Examples.WNTwoLabelCount`: characters.
* `Modules.Transport`, `Examples.MiuraDuality`: **Feigin–Frenkel duality for `W_N`**, and the second
  family of modules.
* `Examples.WNTwoLabels`: the modules with two labels.
* `Modules.WeakIntertwiner`, `Examples.EvenJacobi`, `Examples.LiProducts`, `Examples.FockShift`,
  `Examples.FockIntertwiner`: intertwining operators between Fock modules.
* `Modules.ThreePoint`, `Examples.WNFusion`: three-point functions with a fundamental module.
* `Examples.WNTwoLabelGeneration`, `Examples.WNTwoLabelIrreducible`: submodules of the Fock modules
  at an irrational parameter.

**Drinfeld–Sokolov reductions of Weyl modules** (`Notes/WeylModuleReduction.md`)

* `Examples.DSSlnTwisted`, `Examples.DSSlnGhostNumber`, `Examples.DSSlnHom`,
  `Examples.DSSlnTwistedAction`, `Examples.DSSlnTwistedMiura`: the complex with a shifted
  character, and the action of the reduction on it by twisted modes.
* `Examples.DSSlnStress`, `Examples.DSSlnReductionModule`: the reduction of `V^ℓ(𝔰𝔩_N)` as `W_N`,
  and the cohomology with a shifted character as a module of `W_N`.
* `Examples.DSSlnEnergy`, `Examples.DSSlnGhostOne`, `Examples.DSSlnScreeningLift`,
  `Examples.DSSlnShiftedCount`: **the joint kernels of the shifted screening operators at
  irrational level**, and `W_N` as the joint kernel of the screening operators.
* `Core.KoszulSlotsShift`, `Core.KoszulSlotsFiltered`, `Core.GradedFamilies`,
  `Core.LetterMonomials`, `Core.DepthFiltration`, `Examples.DSSlnShiftedLetters`,
  `Examples.DSSlnShiftedMonomials`, `Examples.DSSlnShiftedKernel`: the cohomology of the part of
  the differential that comes from the character.
* `Core.TensorHom`, `Examples.ModeActions`, `Examples.DSSlnInduced` and the files
  `Examples.DSSlnInduced*`: the complex of an induced module, its Miura map and its character.
* `Representation.MatrixWeightBasis`, `Examples.DSSlnWeylComplex`, `Examples.DSSlnWeylReduction`,
  `Examples.DSSlnWeylCharacter`: **the reductions of the Weyl modules as modules of `W_N`, their
  concentration and characters at every noncritical level**.
* `Examples.DSSlnReductionProducts`, `Examples.DSSlnReductionSpan`,
  `Examples.DSSlnReductionGeneration`, `Examples.DSSlnReductionImage`: generators of the
  reductions.
* `Examples.WNFundamental`, `Examples.WNTwoLabelProducts`: **irreducibility at every irrational
  parameter**, and products of the two families.

**The coset construction** (`Notes/CosetModules.md`)

* `Examples.TypeACosetIrrational`: the coset of `V^k(𝔰𝔩_N) ⊗ L₁(𝔰𝔩_N)` at irrational level.
* `Examples.DSSlnTensorNatural`, `Examples.TypeACosetCoefficients`, `Examples.TypeACosetModules`,
  `Examples.TypeACosetEnergy`: the complex with a level-one module in the second factor, and the
  conformal vector of the coset.
* `Examples.DSSlnInducedCoefficients`, `Examples.DSSlnInducedCoefficientsMiura`,
  `Examples.GhostAugmentation`, `Examples.LevelOneModuleAction`, `Examples.LevelOneFockAction`,
  `Examples.GradedTensorModules`, `Examples.EmbeddedModule` and the files
  `Examples.TypeACosetWeyl*`: `V^k(F) ⊗ M`, for a Weyl module `V^k(F)`, as a module of the coset,
  and the multiplicity spaces.
* `Representation.MatrixTensor`, `Examples.MatrixSingularVectors`, `Examples.WNTwoLabelHighest`,
  `Core.GradedComparison`, `Examples.TypeACosetTwoLabelPieces`: their dimensions.
* `Modules.ContravariantPairing`, `Modules.ContravariantTensor`, `Modules.PairingDuality`,
  `AffineGeneral.CurrentTwist`, `AffineGeneral.WeylPairing`, `Examples.ChevalleyInvolution`,
  `Examples.ChevalleyDual`, `Examples.LevelOneFlowPairing`, `Examples.TensorCurrentPairing`,
  `Examples.MatrixHighestForm`: contravariant pairings.
* `Examples.TypeACosetTwoLabelDimension`, `Examples.TypeACosetTwoLabelImage`: **the characters of
  the modules with two labels**.
* `Examples.WNJointKernel`, `Examples.WNDualCharacter`: **irreducibility and characters of the
  joint kernels of the shifted screening operators at every irrational parameter**.
* `Examples.TypeACosetTwoLabels`: **the coset construction of the modules, and the decomposition of
  `V^k(F) ⊗ M`**; `Examples.TypeACosetWNModules`: the same for `V^k(𝔰𝔩_N) ⊗ M`.

**Comparison and duality** (`Notes/CosetModules.md`)

* `Examples.DSSlnTwoLabels`, `Examples.DSSlnDegenerate`: **the reductions of the Weyl modules at
  irrational level**.
* `Examples.TypeACosetTwoLabelReduction`: the coset construction and the reduction give the same
  modules.
* `Examples.DSSlnDuality`, `Examples.DSSlnWeylDuality`: **Feigin–Frenkel duality for the
  reductions, which exchanges the two labels**.
-/
