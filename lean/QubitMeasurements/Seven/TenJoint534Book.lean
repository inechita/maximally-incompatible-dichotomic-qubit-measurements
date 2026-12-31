import QubitMeasurements.Seven.TenJoint534Page00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint534
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 16 page0 page1)

def ledger : Data 30 := bank.data 30

theorem allPaid : Payable ledger := bank.payable 30

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint534
