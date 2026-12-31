import QubitMeasurements.Seven.TenJoint1947AltPage00
import QubitMeasurements.Seven.TenJoint1947AltPage01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 112 (PaidTree.Bank.join 48 (PaidTree.Bank.join 16 page0 (PaidTree.Bank.join 32 page1 page2)) (PaidTree.Bank.join 80 (PaidTree.Bank.join 64 page3 page4) (PaidTree.Bank.join 96 page5 page6))) (PaidTree.Bank.join 160 (PaidTree.Bank.join 128 page7 (PaidTree.Bank.join 144 page8 page9)) (PaidTree.Bank.join 192 (PaidTree.Bank.join 176 page10 page11) (PaidTree.Bank.join 208 page12 page13))))

def ledger : Data 217 := bank.data 217

theorem allPaid : Payable ledger := bank.payable 217

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
