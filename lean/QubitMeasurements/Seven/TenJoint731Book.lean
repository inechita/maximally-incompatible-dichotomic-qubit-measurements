import QubitMeasurements.Seven.TenJoint731Page00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint731
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 32 (PaidTree.Bank.join 16 page0 page1) (PaidTree.Bank.join 48 page2 page3))

def ledger : Data 52 := bank.data 52

theorem allPaid : Payable ledger := bank.payable 52

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint731
