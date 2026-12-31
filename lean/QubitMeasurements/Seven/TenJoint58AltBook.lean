import QubitMeasurements.Seven.TenJoint58AltPage00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 64 (PaidTree.Bank.join 32 (PaidTree.Bank.join 16 page0 page1) (PaidTree.Bank.join 48 page2 page3)) (PaidTree.Bank.join 96 (PaidTree.Bank.join 80 page4 page5) (PaidTree.Bank.join 112 page6 page7)))

def ledger : Data 121 := bank.data 121

theorem allPaid : Payable ledger := bank.payable 121

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
