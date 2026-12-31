import QubitMeasurements.Seven.TenJoint1529AltRightPage00
import QubitMeasurements.Seven.TenJoint1529AltRightPage01
import QubitMeasurements.Seven.TenJoint1529AltRightPage02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 224 (PaidTree.Bank.join 112 (PaidTree.Bank.join 48 (PaidTree.Bank.join 16 page0 (PaidTree.Bank.join 32 page1 page2)) (PaidTree.Bank.join 80 (PaidTree.Bank.join 64 page3 page4) (PaidTree.Bank.join 96 page5 page6))) (PaidTree.Bank.join 160 (PaidTree.Bank.join 128 page7 (PaidTree.Bank.join 144 page8 page9)) (PaidTree.Bank.join 192 (PaidTree.Bank.join 176 page10 page11) (PaidTree.Bank.join 208 page12 page13)))) (PaidTree.Bank.join 336 (PaidTree.Bank.join 272 (PaidTree.Bank.join 240 page14 (PaidTree.Bank.join 256 page15 page16)) (PaidTree.Bank.join 304 (PaidTree.Bank.join 288 page17 page18) (PaidTree.Bank.join 320 page19 page20))) (PaidTree.Bank.join 400 (PaidTree.Bank.join 368 (PaidTree.Bank.join 352 page21 page22) (PaidTree.Bank.join 384 page23 page24)) (PaidTree.Bank.join 432 (PaidTree.Bank.join 416 page25 page26) (PaidTree.Bank.join 448 page27 page28)))))

def ledger : Data 454 := bank.data 454

theorem allPaid : Payable ledger := bank.payable 454

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
