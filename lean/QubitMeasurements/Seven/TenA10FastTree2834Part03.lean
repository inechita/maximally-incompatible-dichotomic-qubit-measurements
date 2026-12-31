import QubitMeasurements.Seven.TenA10FastTree2834Part02

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem face2834B : Bounded source2834 ((Finset.univ : Finset (Fin 12)).erase 4) :=
  from_selector (![0,1,2,3,0,4,5,6,7,8,9,10] : Fin 12 → Fin 11)
    (by decide +kernel) (by decide +kernel) payable2834 node2834B_374

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
