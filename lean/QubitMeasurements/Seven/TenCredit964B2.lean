import QubitMeasurements.Seven.TenCredit964Data

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def selectB2 : Fin 13 → Fin 15 :=
  ![0,1,13,3,4,5,6,7,8,9,10,14,12]

theorem commonB2 :
    Common (pivot sourceB window 2) coreB hotB (select bookB selectB2)
      singleB mixedB := by
  constructor <;> decide +kernel

def cutsB2 : Fin 10 → List (Row 7) :=
  ![
    [(1,![-1,0,-5,-6,-7,-6,-2]), (1,![-17,1,29,13,-17,-2,-35]), (1,![48,134,28,12,-55,22,36]), (1,![-1043,-1346,-6535,5814,-4592,5541,-816]), (1,![6194,-37,-1111,-8127,1087,8119,-7848]), (1,![-7778,9906,-7485,329,8814,-1830,-6140])],
    [],
    [],
    [(1,![1,-3,1,-4,2,-4,3]), (1,![-2,5,10,-3,3,1,-5]), (1,![-6313,-6700,2869,3683,-2202,-1887,-1688]), (1,![-5871,6237,-3987,4924,7863,-8646,578]), (1,![-5063,-4021,-8708,-7883,5770,4653,-9838])],
    [(1,![-1,-4,-8,-6,-1,2,7]), (1,![-4,8,-8,8,4,21,-3]), (1,![-5869,-6785,14,6826,-5802,12,44]), (1,![-3442,-6654,2014,-6603,3438,2792,-9127]), (1,![-7326,3107,-9793,3126,7381,-9600,-4081])],
    [(1,![4,-3,-1,0,1,-3,-1]), (1,![-943,-252,-39,-1916,590,-686,-277]), (1,![-3799,-6384,7023,3202,-2538,-4418,1125]), (1,![-1976,-7658,-2646,-1081,-4359,8220,-8093]), (1,![-8985,700,-6606,9212,8612,-3522,-5755])],
    [],
    [(1,![2,1,0,1,-2,-1,-3]), (1,![-4,-4,8,-3,4,-6,-3]), (1,![-4547,5416,-5774,5416,4547,-8360,1269]), (1,![-7186,-7700,0,7700,-7186,0,0]), (1,![-5260,-3372,-8164,-3372,5260,5485,-9918])],
    [],
    [(1,![-4,4,5,3,1,6,-3]), (1,![11,18,-18,2,-3,8,-3]), (1,![2202,3683,2869,-6700,6313,-1886,-1687]), (1,![-7862,4924,-3986,6237,5871,-8646,577]), (1,![-5770,-7883,-8709,-4021,5063,4652,-9838])]]

theorem testsB2 :
    ∀ i ∈ coreB, Test (select (select bookB selectB2) (redirect singleB i 2)) (cutsB2 i) := by
  intro i hi
  simp only [coreB, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem faceB2 : Face sourceB coreB hotB window 2 :=
  face_of_common commonB2 (payable_select payableB selectB2) 2 cutsB2 testsB2

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
