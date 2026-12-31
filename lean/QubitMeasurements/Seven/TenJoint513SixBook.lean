import QubitMeasurements.Seven.TenJoint513SixPage00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 16 page0 page1)

def ledger : Data 28 := bank.data 28

theorem allPaid : Payable ledger := bank.payable 28

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
