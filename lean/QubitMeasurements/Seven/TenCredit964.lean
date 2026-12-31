import QubitMeasurements.Seven.TenCredit964A3
import QubitMeasurements.Seven.TenCredit964A7
import QubitMeasurements.Seven.TenCredit964A9
import QubitMeasurements.Seven.TenCredit964B1
import QubitMeasurements.Seven.TenCredit964B2
import QubitMeasurements.Seven.TenCredit964B8

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def shared0 : Fin 10 → Fin 16 := ![14,1,2,3,4,5,6,7,8,9]

theorem sharedMap0 : Start (pivot sourceA window 0) bookA shared0 := by
  decide +kernel

theorem sharedTest0 : Proves bookA shared0 :=
  Thirteen.Loss.terminal (l := [(1,![0,0,0,-1,2,2,3]), (1,![0,-2,3,4,3,2,-1]), (1,![-29,-13,7,-7,-7,8,-1]), (1,![0,0,5906,-5905,5906,-5905,0]), (1,![1,817,-5932,-5467,5932,5468,-9965]), (1,![-9998,9965,-5467,5932,5467,-5932,815])]) (by decide +kernel)

def shared4 : Fin 10 → Fin 16 := ![0,1,2,3,14,5,6,7,8,9]

theorem sharedMap4 : Start (pivot sourceA window 4) bookA shared4 := by
  decide +kernel

theorem sharedTest4 : Proves bookA shared4 :=
  Thirteen.Loss.terminal (l := [(1,![3,-1,-2,-1,0,-4,-2]), (1,![-57,47,-55,89,-213,-51,5]), (1,![-5550,-5759,5666,90,86,-5374,196]), (1,![-6875,-4734,-6701,1243,1655,4807,-9554]), (1,![-4679,6662,-4792,9920,9857,-6925,2940])]) (by decide +kernel)

def shared5 : Fin 10 → Fin 16 := ![0,1,2,3,4,14,6,7,8,9]

theorem sharedMap5 : Start (pivot sourceA window 5) bookA shared5 := by
  decide +kernel

theorem sharedTest5 : Proves bookA shared5 :=
  Thirteen.Loss.terminal (l := [(1,![1,1,0,1,-1,0,-2]), (1,![-76,62,284,68,74,-119,6]), (1,![-5549,-5759,-87,5374,-5666,-90,197]), (1,![-6853,-4766,-1663,-4840,6678,-1196,-9568]), (1,![-4711,6639,-9854,6903,4823,-9925,2895])]) (by decide +kernel)

theorem strict964 : Nine.Canonical (· < benchmark) 18833434608647 := by
  intro x hc he
  rw [← binding] at he
  have h := Transport.switch_related key.σ key.d x
  have hy := (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained 1 890389)).mpr he
  obtain ⟨w,hw,hA⟩ := marked signsA (h.cap.trans_le hc) hy
  rw [← h.length, ← (Transport.switch_related orientationA.σ orientationA.d
    (Transport.switch key.σ key.d x)).length]
  let y := Transport.switch orientationA.σ orientationA.d (Transport.switch key.σ key.d x)
  change normSum y < benchmark
  have hB := reframe orientationB.σ same_mass same_frame hA
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image window w (by decide +kernel)
  simp only [window, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sharedTest0 payableA
      (start sharedMap0 (expanded hA (by decide +kernel) hm))
  · rw [← score_reframe orientationB.σ y]
    exact CreditPivot.bound hB hw bodyB paidB
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hm faceB1
  · rw [← score_reframe orientationB.σ y]
    exact CreditPivot.bound hB hw bodyB paidB
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hm faceB2
  · exact CreditPivot.bound hA hw bodyA paidA
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hm faceA3
  · exact sharedTest4 payableA
      (start sharedMap4 (expanded hA (by decide +kernel) hm))
  · exact sharedTest5 payableA
      (start sharedMap5 (expanded hA (by decide +kernel) hm))
  · exact CreditPivot.bound hA hw bodyA paidA
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hm faceA7
  · rw [← score_reframe orientationB.σ y]
    exact CreditPivot.bound hB hw bodyB paidB
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hm faceB8
  · exact CreditPivot.bound hA hw bodyA paidA
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hm faceA9

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
