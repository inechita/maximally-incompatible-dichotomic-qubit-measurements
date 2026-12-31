import QubitMeasurements.Seven.TenEnd837Ops4
import QubitMeasurements.Seven.TenJoint837Residual
import QubitMeasurements.Seven.TenJoint837Case1n2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem placement :
    MapOK source core (hot.erase 3) (Finset.univ.erase 3) 2
      (select ledger selector118) ![0,1,0,0,2,3,4,5,6,7,8]
      ![0,9,0,0,10,0,11,0,0,12,0] 60 60 := by
  constructor <;> decide +kernel

theorem closed_3_2 : Last 3 :=
  use_cone placement allPaid node118

theorem strict837 : Nine.Canonical (· < benchmark) 5570710799361 :=
  strict837_of_last Case1_2.closed_1_2 closed_3_2

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed837 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5570710799361))) :
    normSum x < benchmark :=
  signed837_of_last Case1_2.closed_1_2 closed_3_2 σ d hc he

theorem ratio837 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 5570710799361))) :
    normSum x / maxSignedSum x < benchmark :=
  ratio837_of_last Case1_2.closed_1_2 closed_3_2 σ d hx he

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
