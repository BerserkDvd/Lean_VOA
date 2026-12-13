/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Core.GradedVARestriction
import VOA.Modularity.Twisted

/-!
# Restricting the ambient conformal vector

The subalgebra construction of `VOA.Modularity.Twisted` agrees definitionally
with restriction to the same graded subspace and choice of the ambient tensor.
-/

namespace VOA

universe u
variable {𝒱 : Type u} [AddCommGroup 𝒱] [Module ℂ 𝒱] {W : VertexOperatorAlgebra 𝒱}

/-- Forget that an upstream `VOASubalgebra` contains `ω`. -/
def VOASubalgebra.toRestriction (S : VOASubalgebra W) : GradedVARestriction W :=
  ⟨S.carrier, S.vacuum_mem, S.smul_mem, S.graded⟩

/-- Both constructions produce the same VOA on the same carrier. -/
theorem VOASubalgebra.toVOA_eq_restriction (S : VOASubalgebra W) :
    S.toVOA = S.toRestriction.toVOA W.conformalVector W.centralCharge S.conformal_mem
      W.virasoro (fun _ _ => rfl) (fun _ _ => rfl) := rfl

end VOA
