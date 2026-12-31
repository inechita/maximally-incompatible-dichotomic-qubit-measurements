import QubitMeasurements.Seven.TenJoint1529AltLeftPage00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 80 (PaidTree.Bank.join 32 (PaidTree.Bank.join 16 page0 page1) (PaidTree.Bank.join 48 page2 (PaidTree.Bank.join 64 page3 page4))) (PaidTree.Bank.join 128 (PaidTree.Bank.join 96 page5 (PaidTree.Bank.join 112 page6 page7)) (PaidTree.Bank.join 144 page8 (PaidTree.Bank.join 160 page9 page10))))

def ledger : Data 167 := bank.data 167

theorem allPaid : Payable ledger := bank.payable 167

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
