import QubitMeasurements.Seven.TenJoint153Page00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 48 (PaidTree.Bank.join 16 page0 (PaidTree.Bank.join 32 page1 page2)) (PaidTree.Bank.join 80 (PaidTree.Bank.join 64 page3 page4) (PaidTree.Bank.join 96 page5 page6)))

def ledger : Data 108 := bank.data 108

theorem allPaid : Payable ledger := bank.payable 108

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153
