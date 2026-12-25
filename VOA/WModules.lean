/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import VOA.Examples.WNTwoLabelCount
import VOA.Examples.WNTwoLabelIrreducible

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
-/
