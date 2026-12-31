import QubitMeasurements.Seven.TenJoint720Page00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 96 (PaidTree.Bank.join 48 (PaidTree.Bank.join 16 page0 (PaidTree.Bank.join 32 page1 page2)) (PaidTree.Bank.join 64 page3 (PaidTree.Bank.join 80 page4 page5))) (PaidTree.Bank.join 144 (PaidTree.Bank.join 112 page6 (PaidTree.Bank.join 128 page7 page8)) (PaidTree.Bank.join 160 page9 (PaidTree.Bank.join 176 page10 page11))))

def ledger : Data 191 := bank.data 191

theorem allPaid : Payable ledger := bank.payable 191

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
