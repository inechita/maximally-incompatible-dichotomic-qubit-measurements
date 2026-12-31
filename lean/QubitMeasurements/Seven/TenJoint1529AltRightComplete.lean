import QubitMeasurements.Seven.TenJoint1529AltRightMaps

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem ready : Ready source Finset.univ :=
  reduced remainder_2 remainder_3

/-! Negative controls for the native key, a sealed selector, an empty
cut, and a proper subset of a binary merge. -/
theorem wrong_key :
    Transport.mask key.σ key.d (Interpolation.retained 1 874257) ≠
      unpack 565148979971412 := by decide +kernel

theorem shifted_rejected :
    PaidTree.run (.proved selector41 node41) ![414,413,415,416,417,418,419,420,421,422,10,411,12,13,14] =
      false := by decide +kernel

theorem empty_cut_rejected :
    ¬ Thirteen.Loss.Test (select ledger selector41) [] := by decide +kernel

theorem incomplete_merge_rejected :
    ¬ Merge ledger ![0,1,2,3,4,5,6,7,8,9,20,18,12,15,14] {8} 17 := by decide +kernel


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
