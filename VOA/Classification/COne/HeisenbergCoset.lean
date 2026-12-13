/-
Copyright (c) 2026 Davide Gaiotto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Astra 6.3, Fable 5.2, Davide Gaiotto
-/
import VOA.Classification.COne.DongMasonCOne
import VOA.Core.CosetVOA
import VOA.Core.HeisenbergVector

/-!
# The Heisenberg commutant in the Dong–Mason setting

The charge-one Virasoro relation uses only the normalized current products.
Strong rationality is used to place the difference of conformal vectors in
the commutant, via the primary-current lemma of `DongMasonCOne`.
-/

namespace VOA

open ModeCommutant VertexOperatorAlgebra Classification.COne

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}

/-- The two descriptions of the one-state commutant coincide. -/
theorem ModeCommutant.commutant_singleton_eq (h : V) :
    commutant W {h} = DMCOne.commutant W h := by
  ext x
  rw [mem_iff, DMCOne.mem_commutant]
  exact ⟨fun hx n hn => hx h rfl n hn,
    fun hx a ha n hn => by rw [Set.mem_singleton_iff.mp ha]; exact hx n hn⟩

namespace Classification.COne.DMCOne

/-- The normalized Heisenberg stress tensor acts with central charge one. -/
theorem IsHeisVector.virasoro {h : V} (hh : IsHeisVector W h) :
    IsVirasoroVector W (omegaH W h) 1 := by
  have hv := heisenbergTensor_virasoro (W := W) (h := h) (k := 1) one_ne_zero
    (fun i hi => by rw [hh.smul_self hi, one_smul])
  simpa only [heisenbergTensor, mul_one, omegaH] using hv

/-- The commutant of a unit current carries the difference stress tensor. -/
theorem IsHeisVector.denominator {h : V} (hh : IsHeisVector W h) (hW : StronglyRational W) :
    Denominator W {h} (omegaH W h) 1 where
  commutes := mem_bicommutant_of_mem_iterProdSpan
    ((iterProdSpan W {h}).smul_mem _ (smul_mem_iterProdSpan W {h} (Set.mem_singleton h) le_rfl
      (subset_iterProdSpan W {h} (Set.mem_singleton h))))
  virasoro := hh.virasoro
  difference_mem := by
    rw [ModeCommutant.commutant_singleton_eq]
    exact conformal_sub_omegaH_mem_commutant hW hh

theorem IsHeisVector.coset_charge {h : V} (hh : IsHeisVector W h) (hW : StronglyRational W) :
    (hh.denominator hW).coset.centralCharge = W.centralCharge - 1 := rfl

end Classification.COne.DMCOne
end VOA
