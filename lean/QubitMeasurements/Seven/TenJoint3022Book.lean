import QubitMeasurements.Seven.TenJoint3022Page00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 32 (PaidTree.Bank.join 16 page0 page1) (PaidTree.Bank.join 48 page2 (PaidTree.Bank.join 64 page3 page4)))

def ledger : Data 73 := bank.data 73

theorem allPaid : Payable ledger := bank.payable 73

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
