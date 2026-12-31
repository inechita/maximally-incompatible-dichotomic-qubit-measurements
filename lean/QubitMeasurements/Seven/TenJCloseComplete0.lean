import QubitMeasurements.Seven.TenJCloseOps32
import QubitMeasurements.Seven.TenJoint3011Residual

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem placement :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 7
      (select ledger selector71) ![0,1,2,0,3,4,5,0,6,7,8]
      ![9,0,10,0,0,0,11,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem lastBranch : Last :=
  use_cone placement allPaid node71

theorem strict3011 : Nine.Canonical (· < benchmark) 1157442696424723229 :=
  strict3011_of_last lastBranch

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed3011 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1157442696424723229))) :
    normSum x < benchmark :=
  signed3011_of_last lastBranch σ d hc he

theorem ratio3011 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 1157442696424723229))) :
    normSum x / maxSignedSum x < benchmark :=
  ratio3011_of_last lastBranch σ d hx he

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
