import QubitMeasurements.Seven.TenEnd837Page0

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 80 (PaidTree.Bank.join 32 (PaidTree.Bank.join 16 page0 page1) (PaidTree.Bank.join 48 page2 (PaidTree.Bank.join 64 page3 page4))) (PaidTree.Bank.join 112 (PaidTree.Bank.join 96 page5 page6) (PaidTree.Bank.join 128 page7 (PaidTree.Bank.join 144 page8 page9))))

def ledger : Data 150 := bank.data 150

theorem allPaid : Payable ledger := bank.payable 150

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
