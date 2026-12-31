import QubitMeasurements.Seven.TenJLastPage00
import QubitMeasurements.Seven.TenJLastPage01
import QubitMeasurements.Seven.TenJLastPage02
import QubitMeasurements.Seven.TenJLastPage03
import QubitMeasurements.Seven.TenJLastPage04
import QubitMeasurements.Seven.TenJLastPage05
import QubitMeasurements.Seven.TenJLastPage06
import QubitMeasurements.Seven.TenJLastPage07
import QubitMeasurements.Seven.TenJLastPage08
import QubitMeasurements.Seven.TenJLastPage09
import QubitMeasurements.Seven.TenJLastPage10
import QubitMeasurements.Seven.TenJLastPage11
import QubitMeasurements.Seven.TenJLastPage12

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def bank : PaidTree.Bank :=
  (PaidTree.Bank.join 288 (PaidTree.Bank.join 144 (PaidTree.Bank.join 64 (PaidTree.Bank.join 32 (PaidTree.Bank.join 16 page0 page1) (PaidTree.Bank.join 48 page2 page3)) (PaidTree.Bank.join 96 (PaidTree.Bank.join 80 page4 page5) (PaidTree.Bank.join 112 page6 (PaidTree.Bank.join 128 page7 page8)))) (PaidTree.Bank.join 208 (PaidTree.Bank.join 176 (PaidTree.Bank.join 160 page9 page10) (PaidTree.Bank.join 192 page11 page12)) (PaidTree.Bank.join 240 (PaidTree.Bank.join 224 page13 page14) (PaidTree.Bank.join 256 page15 (PaidTree.Bank.join 272 page16 page17))))) (PaidTree.Bank.join 432 (PaidTree.Bank.join 352 (PaidTree.Bank.join 320 (PaidTree.Bank.join 304 page18 page19) (PaidTree.Bank.join 336 page20 page21)) (PaidTree.Bank.join 384 (PaidTree.Bank.join 368 page22 page23) (PaidTree.Bank.join 400 page24 (PaidTree.Bank.join 416 page25 page26)))) (PaidTree.Bank.join 512 (PaidTree.Bank.join 464 (PaidTree.Bank.join 448 page27 page28) (PaidTree.Bank.join 480 page29 (PaidTree.Bank.join 496 page30 page31))) (PaidTree.Bank.join 544 (PaidTree.Bank.join 528 page32 page33) (PaidTree.Bank.join 560 page34 (PaidTree.Bank.join 576 page35 page36))))))

def ledger : Data 579 := bank.data 579

theorem allPaid : Payable ledger := bank.payable 579

end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
