import QubitMeasurements.Seven.TenJoint1529AltRightBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness1320 : List (Row 7) := [(1,![-1280,-4363,64,-2534,-1986,7420,-6578]), (1,![-3749,-6960,3717,1119,-2652,-5802,-404]), (1,![-1227,5689,-7820,9588,-2947,-974,5191]), (1,![9098,-376,5001,-607,-8962,3210,5440])]

theorem check1320_0 :
    Thirteen.Loss.Test (select ledger ![12,14,44,45,47,48,49,56,58,69,118,126,411,452,453]) witness1320 := by
  decide +kernel

def rows1320_0 : PaidTree.Certified ledger witness1320 :=
  PaidTree.certify check1320_0

def face1320 : Ticket ledger :=
  PaidTree.finishCover rows1320_0 34888258766194419194117864767415832971439047481309894130975243810424963019805295565987060925027252746003017488560402695232600955924008960 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
