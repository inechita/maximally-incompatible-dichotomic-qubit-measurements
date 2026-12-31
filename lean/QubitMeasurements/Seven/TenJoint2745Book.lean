import QubitMeasurements.Seven.TenJoint2745Page00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 48 (PaidTree.Bank.join 16 page0 (PaidTree.Bank.join 32 page1 page2)) (PaidTree.Bank.join 64 page3 (PaidTree.Bank.join 80 page4 page5)))

def ledger : Data 81 := bank.data 81

theorem allPaid : Payable ledger := bank.payable 81

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
