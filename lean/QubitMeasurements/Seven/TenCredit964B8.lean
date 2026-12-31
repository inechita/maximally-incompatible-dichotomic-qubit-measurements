import QubitMeasurements.Seven.TenCredit964Data

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def selectB8 : Fin 13 → Fin 15 :=
  ![0,1,2,3,4,5,6,7,13,9,10,11,14]

theorem commonB8 :
    Common (pivot sourceB window 8) coreB hotB (select bookB selectB8)
      singleB mixedB := by
  constructor <;> decide +kernel

def cutsB8 : Fin 10 → List (Row 7) :=
  ![
    [(1,![4,-1,-8,-4,0,-4,5]), (1,![-16,5,0,-18,-36,-20,-20]), (1,![-45,-127,-52,22,16,0,-47]), (1,![-1045,-1335,4607,-5522,6535,-5815,-802]), (1,![6110,-28,-1185,-8110,1208,8121,-7929]), (1,![-7845,9908,-8794,1924,7470,-431,-6037])],
    [],
    [],
    [(1,![-1,1,-1,-3,1,0,3]), (1,![-6,2,-2,0,-6,2,-1]), (1,![-4546,5416,-4546,8361,5773,-5416,1269]), (1,![-7186,-7700,7186,0,0,-7700,0]), (1,![-5260,-3371,-5260,-5484,8164,3371,-9918])],
    [(1,![2,-1,-1,1,0,0,-1]), (1,![-1089,-309,-665,781,37,2205,-328]), (1,![-3770,-6338,2526,4454,-7042,-3274,1179]), (1,![-1867,-7704,4498,-8245,2509,1041,-8002]), (1,![-9004,587,-8539,3397,6638,-9127,-5867])],
    [(1,![6,-2,9,2,10,5,-4]), (1,![4,-5,4,23,-13,5,0]), (1,![-5868,-6790,5804,-12,-13,-6826,43]), (1,![-3461,-6641,-3456,-2808,-1988,6595,-9137]), (1,![-7317,3122,-7371,9595,9798,-3143,-4059])],
    [],
    [(1,![0,-2,3,3,3,2,2]), (1,![1,2,5,-5,9,-10,-2]), (1,![-6313,-6700,2202,1887,-2869,-3683,-1688]), (1,![-5871,6237,-7862,8646,3986,-4924,578]), (1,![-5063,-4021,-5770,-4652,8709,7883,-9838])],
    [],
    [(1,![-4,4,0,-6,-5,-3,-4]), (1,![-11,-23,-2,13,-24,1,-1]), (1,![-2201,-3684,6314,-1885,2870,-6700,1687]), (1,![-7863,4923,-5871,8646,3987,-6237,577]), (1,![-5770,-7884,-5062,-4654,8708,4021,-9838])]]

theorem testsB8 :
    ∀ i ∈ coreB, Test (select (select bookB selectB8) (redirect singleB i 8)) (cutsB8 i) := by
  intro i hi
  simp only [coreB, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem faceB8 : Face sourceB coreB hotB window 8 :=
  face_of_common commonB8 (payable_select payableB selectB8) 8 cutsB8 testsB8

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
