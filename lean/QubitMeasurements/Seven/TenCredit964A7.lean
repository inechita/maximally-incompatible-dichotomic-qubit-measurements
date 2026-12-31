import QubitMeasurements.Seven.TenCredit964Data

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def selectA7 : Fin 14 → Fin 16 :=
  ![0,1,2,3,4,5,6,14,8,9,10,11,15,13]

theorem commonA7 :
    Common (pivot sourceA window 7) coreA hotA (select bookA selectA7)
      singleA mixedA := by
  constructor <;> decide +kernel

def cutsA7 : Fin 10 → List (Row 7) :=
  ![
    [(1,![1,0,-6,-6,1,0,7]), (1,![-27,1,4,-20,-26,-2,-6]), (1,![-29,-80,-33,12,18,4,-19]), (1,![-929,-1157,4738,-5505,6379,-5817,-639]), (1,![5697,-33,-1477,-8076,1503,8089,-8234]), (1,![-8163,9931,-8679,2104,7551,-832,-5635])],
    [(1,![3,-3,-1,3,2,0,1]), (1,![-3,-6,0,4,-7,0,-1]), (1,![-2202,-3683,6313,-1887,2869,-6700,1687]), (1,![-7862,4924,-5871,8646,3986,-6237,578]), (1,![-5770,-7883,-5063,-4652,8709,4021,-9838])],
    [(1,![3,-2,5,6,4,4,-2]), (1,![-6,-7,-8,12,-16,5,-8]), (1,![-4547,5416,-4545,8361,5773,-5416,1269]), (1,![-7186,-7700,7187,-1,-1,-7700,0]), (1,![-5260,-3372,-5260,-5485,8164,3371,-9918])],
    [],
    [(1,![2,-4,-2,1,1,0,2]), (1,![-1,1,0,-8,7,0,1]), (1,![-5433,-5803,5533,81,76,-5470,166]), (1,![-6380,-5384,-6220,-149,1625,5478,-9860]), (1,![-5453,6107,-5536,9997,9865,-6327,1646])],
    [(1,![-5,7,-7,-11,-13,0,-2]), (1,![-9,3,-14,13,2,31,0]), (1,![-4619,-6541,1459,4641,-5941,-1661,-53]), (1,![-6084,-5608,-678,-5681,6247,506,-9982]), (1,![-6451,5072,-9868,6793,5063,-9846,556])],
    [],
    [],
    [(1,![1,-3,5,4,8,1,3]), (1,![-2,5,4,-10,7,-12,-2]), (1,![-6314,-6700,2202,1887,-2869,-3683,-1687]), (1,![-5871,6237,-7863,8646,3986,-4924,578]), (1,![-5063,-4021,-5770,-4652,8709,7883,-9838])],
    []]

theorem testsA7 :
    ∀ i ∈ coreA, Test (select (select bookA selectA7) (redirect singleA i 7)) (cutsA7 i) := by
  intro i hi
  simp only [coreA, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem faceA7 : Face sourceA coreA hotA window 7 :=
  face_of_common commonA7 (payable_select payableA selectA7) 7 cutsA7 testsA7

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
