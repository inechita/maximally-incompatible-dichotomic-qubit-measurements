import QubitMeasurements.Seven.TenCredit964Data

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def selectA3 : Fin 14 → Fin 16 :=
  ![0,1,2,14,4,5,6,7,8,9,15,11,12,13]

theorem commonA3 :
    Common (pivot sourceA window 3) coreA hotA (select bookA selectA3)
      singleA mixedA := by
  constructor <;> decide +kernel

def cutsA3 : Fin 10 → List (Row 7) :=
  ![
    [(1,![-14,-1,-19,-30,-40,-29,-12]), (1,![39,94,14,0,-39,11,26]), (1,![-916,-1138,-6366,5831,-4743,5501,-609]), (1,![5588,-27,-1622,-8064,1599,8051,-8325]), (1,![-8240,9933,-7537,964,8655,-2208,-5503])],
    [(1,![-2,-9,5,-1,1,-7,2]), (1,![2202,3683,2869,-6700,6313,-1887,-1688]), (1,![-7862,4924,-3986,6237,5871,-8646,578]), (1,![-5770,-7883,-8709,-4021,5063,4652,-9838])],
    [(1,![0,0,-2,-1,-2,-1,1]), (1,![0,0,-5,5,-1,4,2]), (1,![-6313,-6699,2869,3684,-2202,-1886,-1688]), (1,![-5871,6238,-3986,4924,7862,-8646,578]), (1,![-5063,-4021,-8709,-7883,5771,4653,-9837])],
    [],
    [(1,![-3,2,5,3,1,6,1]), (1,![5,-3,-1,7,-2,1,-1]), (1,![-4646,-6516,5917,1605,-1409,-4674,-53]), (1,![-6101,-5594,-6260,-509,704,5665,-9981]), (1,![-6414,5119,-5075,9855,9873,-6784,578])],
    [(1,![3,-1,-7,0,-2,4,-1]), (1,![-5433,-5803,-76,5470,-5533,-81,166]), (1,![-6380,-5384,-1625,-5478,6220,149,-9860]), (1,![-5453,6107,-9865,6327,5536,-9997,1646])],
    [],
    [],
    [(1,![5,-2,-3,1,-1,-2,-2]), (1,![1,4,-4,3,-2,6,3]), (1,![-4546,5416,-5774,5415,4548,-8360,1269]), (1,![-7187,-7699,-1,7700,-7186,-1,0]), (1,![-5260,-3372,-8163,-3372,5259,5485,-9918])],
    []]

theorem testsA3 :
    ∀ i ∈ coreA, Test (select (select bookA selectA3) (redirect singleA i 3)) (cutsA3 i) := by
  intro i hi
  simp only [coreA, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem faceA3 : Face sourceA coreA hotA window 3 :=
  face_of_common commonA3 (payable_select payableA selectA3) 3 cutsA3 testsA3

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
