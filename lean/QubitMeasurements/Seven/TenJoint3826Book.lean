import QubitMeasurements.Seven.TenJoint3826Page00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3826
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 16 page0 (PaidTree.Bank.join 32 page1 page2))

def ledger : Data 35 := bank.data 35

theorem allPaid : Payable ledger := bank.payable 35

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3826
