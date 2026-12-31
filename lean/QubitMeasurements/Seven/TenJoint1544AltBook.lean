import QubitMeasurements.Seven.TenJoint1544AltPage00
import QubitMeasurements.Seven.TenJoint1544AltPage01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 112 (PaidTree.Bank.join 48 (PaidTree.Bank.join 16 page0 (PaidTree.Bank.join 32 page1 page2)) (PaidTree.Bank.join 80 (PaidTree.Bank.join 64 page3 page4) (PaidTree.Bank.join 96 page5 page6))) (PaidTree.Bank.join 176 (PaidTree.Bank.join 144 (PaidTree.Bank.join 128 page7 page8) (PaidTree.Bank.join 160 page9 page10)) (PaidTree.Bank.join 208 (PaidTree.Bank.join 192 page11 page12) (PaidTree.Bank.join 224 page13 page14))))

def ledger : Data 227 := bank.data 227

theorem allPaid : Payable ledger := bank.payable 227

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
