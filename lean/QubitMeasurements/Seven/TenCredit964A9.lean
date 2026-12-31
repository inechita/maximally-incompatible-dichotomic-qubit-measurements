import QubitMeasurements.Seven.TenCredit964Data

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def selectA9 : Fin 14 → Fin 16 :=
  ![0,1,2,3,4,5,6,7,8,14,10,11,12,15]

theorem commonA9 :
    Common (pivot sourceA window 9) coreA hotA (select bookA selectA9)
      singleA mixedA := by
  constructor <;> decide +kernel

def cutsA9 : Fin 10 → List (Row 7) :=
  ![
    [(1,![-1,0,-2,-3,-3,-2,0]), (1,![9,0,-5,3,2,-5,-1]), (1,![-19,-49,-14,11,14,-12,2]), (1,![0,0,5556,-5851,5555,-5851,0]), (1,![814,-818,-4911,-6538,4911,6539,-9911]), (1,![-9965,9964,-6707,4793,6707,-4793,-1317])],
    [(1,![2,-2,-1,2,2,0,1]), (1,![-4,-4,2,2,-2,-2,2]), (1,![0,0,-6998,6310,-6998,6310,0]), (1,![9082,-4528,6540,-4115,-6540,4115,1931]), (1,![-4183,-8915,-2870,-6575,2870,6575,-9811])],
    [(1,![-1,-2,-1,2,-1,-1,-1]), (1,![-4,1,-1,-1,-2,1,4]), (1,![-2869,-1887,6313,-3683,2202,-6700,1688]), (1,![-3986,8646,-5871,4924,7862,-6238,578]), (1,![-8709,-4652,-5063,-7883,5770,4021,-9838])],
    [],
    [(1,![7,-9,6,3,16,10,3]), (1,![3,-9,5,38,-22,10,0]), (1,![-5264,-5738,5290,10,111,-5536,120]), (1,![-6678,-5135,-6567,-195,1507,5216,-9852]), (1,![-5258,6377,-5372,9996,9883,-6490,1700])],
    [(1,![5,-4,-9,-2,-3,1,-1]), (1,![6,-7,7,-3,-2,-18,-1]), (1,![-5263,-5739,-112,5535,-5290,-11,119]), (1,![-6679,-5135,-1506,-5216,6566,196,-9852]), (1,![-5259,6377,-9883,6489,5372,-9996,1699])],
    [],
    [],
    [(1,![0,0,-2,-2,-1,0,2]), (1,![11,4,-4,1,2,10,-1]), (1,![2868,1888,2203,-6699,6312,-3683,-1688]), (1,![-3987,8646,-7863,6238,5872,-4923,577]), (1,![-8709,-4653,-5769,-4022,5063,7884,-9837])],
    []]

theorem testsA9 :
    ∀ i ∈ coreA, Test (select (select bookA selectA9) (redirect singleA i 9)) (cutsA9 i) := by
  intro i hi
  simp only [coreA, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem faceA9 : Face sourceA coreA hotA window 9 :=
  face_of_common commonA9 (payable_select payableA selectA9) 9 cutsA9 testsA9

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
