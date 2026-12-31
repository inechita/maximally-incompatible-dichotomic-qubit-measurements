import QubitMeasurements.Seven.TenJoint1529AltLeftMaps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem ready : Ready source Finset.univ :=
  reduced remainder_1 remainder_4

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a multiway merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 874257) ≠
      unpack 565148979971412 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector31 node31) ![134,34,35,37,38,39,40,41,42,43,57,10,12,13,14] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector31) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![47,116,49,50,51,52,59,54,65,121,57,84,12,13,77] {5,3} 127 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
