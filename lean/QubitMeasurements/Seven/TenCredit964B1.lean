import QubitMeasurements.Seven.TenCredit964Data

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def selectB1 : Fin 13 → Fin 15 :=
  ![0,13,2,3,4,5,6,7,8,9,14,11,12]

theorem commonB1 :
    Common (pivot sourceB window 1) coreB hotB (select bookB selectB1)
      singleB mixedB := by
  constructor <;> decide +kernel

def cutsB1 : Fin 10 → List (Row 7) :=
  ![
    [(1,![-4,1,3,-1,-2,2,-1]), (1,![6,10,1,-3,-2,2,1]), (1,![0,0,-5769,6654,-5769,6654,0]), (1,![1862,-2374,-3737,-6630,3737,6630,-9379]), (1,![-9823,9712,-7260,3424,7260,-3424,-3464])],
    [],
    [],
    [(1,![3,-3,-4,-1,0,-3,1]), (1,![-6,-5,-1,5,-3,-1,2]), (1,![-2869,-1887,6313,-3683,2202,-6700,1688]), (1,![-3986,8646,-5871,4924,7862,-6237,578]), (1,![-8709,-4652,-5063,-7883,5770,4021,-9838])],
    [(1,![-26,27,11,-16,-18,0,-3]), (1,![-98,111,-192,-1,217,540,-126]), (1,![-6412,-5279,-842,5890,-4508,1364,-346]), (1,![-1836,-8213,5016,-7988,1650,685,-7660]), (1,![-7448,2153,-8605,1211,8768,-9866,-6415])],
    [(1,![-18,8,2,0,-5,12,12]), (1,![-187,147,-339,-856,295,-12,-197]), (1,![-6275,-5361,4716,-1067,601,-5806,-267]), (1,![-1639,-8226,-1527,-610,-5158,8051,-7546]), (1,![-7607,1880,-8676,9885,8539,-1194,-6550])],
    [],
    [(1,![-1,-1,1,0,-1,-3,-2]), (1,![6,3,-4,0,-4,0,-6]), (1,![2869,1887,2202,-6700,6313,-3683,-1687]), (1,![-3986,8646,-7862,6237,5871,-4924,578]), (1,![-8709,-4652,-5770,-4021,5063,7883,-9838])],
    [],
    [(1,![3,-6,-2,4,1,-5,-1]), (1,![10,4,-6,-3,3,1,-3]), (1,![0,0,6396,-7506,6395,-7506,0]), (1,![3366,-9506,3481,-6274,-3481,6273,-2481]), (1,![-9415,-3098,-6851,-2064,6851,2064,-9685])]]

theorem testsB1 :
    ∀ i ∈ coreB, Test (select (select bookB selectB1) (redirect singleB i 1)) (cutsB1 i) := by
  intro i hi
  simp only [coreB, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem faceB1 : Face sourceB coreB hotB window 1 :=
  face_of_common commonB1 (payable_select payableB selectB1) 1 cutsB1 testsB1

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
