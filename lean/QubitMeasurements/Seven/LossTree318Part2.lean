import QubitMeasurements.Seven.LossTree318Part1

/-! Coefficient subdivision for 318, part 2. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor318_40 : List (Row 7) :=
  [(1,![-1,1,0,2,0,-1,1]),
    (1,![-6824,-9523,3813,1422,-2561,-3168,-2244]),
    (1,![2181,1406,7907,-6190,696,-7795,7119]),
    (1,![-6974,2699,-4785,-7721,9639,-5401,-6652])]

theorem node318_75 : Proves bank318 ![0,18,2,14,15,5,6,8,9,10,11,12,13] :=
  terminal (l := factor318_40) (by decide +kernel)

def factor318_41 : List (Row 7) :=
  [(1,![0,-1,0,-1,-1,1,-1]),
    (1,![-6348,-8757,-366,6195,-3204,622,-4268]),
    (1,![2673,4609,-8305,5109,211,9040,-4147]),
    (1,![-7247,1423,-5554,-5956,9468,-4226,-8034])]

theorem node318_76 : Proves bank318 ![0,1,2,14,15,5,6,8,9,10,18,12,13] :=
  terminal (l := factor318_41) (by decide +kernel)

theorem node318_77 : Proves bank318 ![0,1,2,14,15,5,6,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,14,15,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![0,18,2,14,15,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_75
  · have he : Function.update (![0,1,2,14,15,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![0,1,2,14,15,5,6,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_76

theorem node318_78 : Proves bank318 ![0,1,2,3,15,5,6,8,9,10,11,12,13] := by
  refine divide (g := {1,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,15,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![0,14,2,3,15,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_74
  · have he : Function.update (![0,1,2,3,15,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![0,1,2,14,15,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_77

def factor318_42 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-7431,-7666,4909,-1223,-983,-6675,-1203]),
    (1,![-5570,-4126,-6987,6319,-1164,6143,-7374]),
    (1,![-3703,4916,-5200,-7651,9881,-4203,-6644])]

theorem node318_79 : Proves bank318 ![15,18,2,14,16,5,6,8,9,10,11,12,13] :=
  terminal (l := factor318_42) (by decide +kernel)

def factor318_43 : List (Row 7) :=
  [(1,![-1,0,0,0,0,0,0]),
    (1,![0,1,0,2,1,-1,1]),
    (1,![-6403,-6311,5652,-3458,763,-9270,-267]),
    (1,![-6636,-6582,-4264,7887,-3023,3428,-5357]),
    (1,![-3863,4101,-7059,-5080,9499,-1507,-8438])]

theorem node318_80 : Proves bank318 ![15,1,2,14,16,5,6,8,9,10,18,12,13] :=
  terminal (l := factor318_43) (by decide +kernel)

theorem node318_81 : Proves bank318 ![15,1,2,14,16,5,6,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,16,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![15,18,2,14,16,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_79
  · have he : Function.update (![15,1,2,14,16,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![15,1,2,14,16,5,6,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_80

def factor318_44 : List (Row 7) :=
  [(1,![-6328,-4655,4735,-4238,2154,-9591,-1361]),
    (1,![-7419,-3813,-7416,4762,1049,2446,-8668]),
    (1,![-2205,-7985,4748,7702,-9707,1411,4793])]

theorem node318_82 : Proves bank318 ![15,1,2,14,4,5,6,8,9,10,16,12,13] :=
  terminal (l := factor318_44) (by decide +kernel)

theorem node318_83 : Proves bank318 ![15,1,2,14,4,5,6,8,9,10,11,12,13] := by
  refine divide (g := {4,10}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 16 = ![15,1,2,14,16,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_81
  · have he : Function.update (![15,1,2,14,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 16 = ![15,1,2,14,4,5,6,8,9,10,16,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_82

def factor318_45 : List (Row 7) :=
  [(1,![-7431,-7666,4909,-1223,-983,-6675,-1203]),
    (1,![-5570,-4126,-6987,6319,-1164,6143,-7374]),
    (1,![-3703,4916,-5200,-7651,9881,-4203,-6644])]

theorem node318_84 : Proves bank318 ![15,14,2,21,20,5,6,8,9,10,11,12,13] :=
  terminal (l := factor318_45) (by decide +kernel)

def factor318_46 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-6013,-6161,4742,-1363,-559,-6585,-377]),
    (1,![-7674,-4164,-7838,4973,599,4672,-8611]),
    (1,![-2216,6682,-4004,-8566,9964,-5897,-5066])]

theorem node318_85 : Proves bank318 ![15,14,2,3,20,5,6,8,9,21,11,12,13] :=
  terminal (l := factor318_46) (by decide +kernel)

theorem node318_86 : Proves bank318 ![15,14,2,3,20,5,6,8,9,10,11,12,13] := by
  refine divide (g := {3,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,2,3,20,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 21 = ![15,14,2,21,20,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_84
  · have he : Function.update (![15,14,2,3,20,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 21 = ![15,14,2,3,20,5,6,8,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_85

def factor318_47 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![-6387,-5267,4549,-1863,126,-7585,-710]),
    (1,![-7208,-1357,-8819,1869,3568,2240,-9794]),
    (1,![-2684,-8389,1218,9644,-9339,6116,1877])]

theorem node318_87 : Proves bank318 ![15,14,2,3,4,5,6,8,9,20,11,12,13] :=
  terminal (l := factor318_47) (by decide +kernel)

theorem node318_88 : Proves bank318 ![15,14,2,3,4,5,6,8,9,10,11,12,13] := by
  refine divide (g := {4,9}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,2,3,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 20 = ![15,14,2,3,20,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_86
  · have he : Function.update (![15,14,2,3,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 20 = ![15,14,2,3,4,5,6,8,9,20,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_87

theorem node318_89 : Proves bank318 ![15,1,2,3,4,5,6,8,9,10,11,12,13] := by
  refine divide (g := {3,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,3,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![15,1,2,14,4,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_83
  · have he : Function.update (![15,1,2,3,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![15,14,2,3,4,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_88

theorem node318_90 : Proves bank318 ![0,1,2,3,4,5,6,8,9,10,11,12,13] := by
  refine divide (g := {4,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 15 = ![0,1,2,3,15,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_78
  · have he : Function.update (![0,1,2,3,4,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 0 15 = ![15,1,2,3,4,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_89

def factor318_48 : List (Row 7) :=
  [(1,![0,0,0,-1,0,1,-1]),
    (1,![-3733,-9908,2950,492,-3345,-835,-2393]),
    (1,![-3360,-221,-7733,9614,-1419,5548,-1352]),
    (1,![-8646,1328,-5611,-2705,9316,-8277,-9614])]

theorem node318_91 : Proves bank318 ![0,14,2,3,15,5,6,7,8,10,11,12,13] :=
  terminal (l := factor318_48) (by decide +kernel)

def factor318_49 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,-1]),
    (1,![-4034,-8078,-169,4869,-4014,818,-962]),
    (1,![1312,-5827,8750,-8458,-1260,-4988,96]),
    (1,![-9055,-884,-4837,-2175,9071,-8627,-9952])]

theorem node318_92 : Proves bank318 ![0,1,2,14,15,5,6,7,8,10,11,12,13] :=
  terminal (l := factor318_49) (by decide +kernel)

theorem node318_93 : Proves bank318 ![0,1,2,3,15,5,6,7,8,10,11,12,13] := by
  refine divide (g := {1,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,15,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![0,14,2,3,15,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_91
  · have he : Function.update (![0,1,2,3,15,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![0,1,2,14,15,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_92

def factor318_50 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![4931,8013,161,-4219,4100,-1628,1962]),
    (1,![-3339,5906,-9358,8233,2420,3894,919]),
    (1,![-8031,-933,-3516,-3791,8792,-9063,-9760])]

theorem node318_94 : Proves bank318 ![15,18,2,14,16,5,6,7,8,10,11,12,13] :=
  terminal (l := factor318_50) (by decide +kernel)

def factor318_51 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,-1]),
    (1,![-5269,-9260,1058,4770,-5010,-854,-385]),
    (1,![1968,-3746,8608,-8557,-464,-6095,359]),
    (1,![-8266,-425,-4975,-1995,8640,-7879,-9984])]

theorem node318_95 : Proves bank318 ![15,1,2,14,16,5,6,7,8,10,18,12,13] :=
  terminal (l := factor318_51) (by decide +kernel)

theorem node318_96 : Proves bank318 ![15,1,2,14,16,5,6,7,8,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,16,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![15,18,2,14,16,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_94
  · have he : Function.update (![15,1,2,14,16,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![15,1,2,14,16,5,6,7,8,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_95

def factor318_52 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-3142,-5106,6281,-3984,-270,-9176,-129]),
    (1,![-8403,-7994,-3867,8767,-4414,1046,-3070]),
    (1,![-4414,3159,-6750,-2688,8967,-3830,-9514])]

theorem node318_97 : Proves bank318 ![15,1,2,14,4,5,6,7,8,10,16,12,13] :=
  terminal (l := factor318_52) (by decide +kernel)

theorem node318_98 : Proves bank318 ![15,1,2,14,4,5,6,7,8,10,11,12,13] := by
  refine divide (g := {4,10}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 4 16 = ![15,1,2,14,16,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_96
  · have he : Function.update (![15,1,2,14,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 10 16 = ![15,1,2,14,4,5,6,7,8,10,16,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_97

def factor318_53 : List (Row 7) :=
  [(1,![0,0,0,1,0,-1,1]),
    (1,![-3733,-9908,2949,492,-3345,-834,-2394]),
    (1,![-3360,-220,-7733,9614,-1419,5548,-1352]),
    (1,![-8646,1328,-5611,-2705,9315,-8277,-9614])]

theorem node318_99 : Proves bank318 ![15,14,2,3,20,5,6,7,8,10,11,12,13] :=
  terminal (l := factor318_53) (by decide +kernel)

def factor318_54 : List (Row 7) :=
  [(1,![0,-1,1,-2,0,2,-2]),
    (1,![-3901,-5509,5126,-2047,-988,-7651,-483]),
    (1,![-8944,-2821,-8436,4257,2952,-6,-9085]),
    (1,![-2179,-7852,1589,8812,-9501,6436,4145])]

theorem node318_100 : Proves bank318 ![15,14,2,3,4,5,6,7,8,20,11,12,13] :=
  terminal (l := factor318_54) (by decide +kernel)

theorem node318_101 : Proves bank318 ![15,14,2,3,4,5,6,7,8,10,11,12,13] := by
  refine divide (g := {4,9}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,2,3,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 4 20 = ![15,14,2,3,20,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_99
  · have he : Function.update (![15,14,2,3,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 9 20 = ![15,14,2,3,4,5,6,7,8,20,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_100

theorem node318_102 : Proves bank318 ![15,1,2,3,4,5,6,7,8,10,11,12,13] := by
  refine divide (g := {3,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,3,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![15,1,2,14,4,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_98
  · have he : Function.update (![15,1,2,3,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![15,14,2,3,4,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_101

theorem node318_103 : Proves bank318 ![0,1,2,3,4,5,6,7,8,10,11,12,13] := by
  refine divide (g := {4,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 4 15 = ![0,1,2,3,15,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_93
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13] : Fin 13 → Fin 23) 0 15 = ![15,1,2,3,4,5,6,7,8,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_102

end

end QubitSettings.Seven.Census.Thirteen.Loss
