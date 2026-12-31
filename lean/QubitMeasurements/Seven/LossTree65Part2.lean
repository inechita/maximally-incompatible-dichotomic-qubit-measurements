import QubitMeasurements.Seven.LossTree65Part1

/-! Coefficient subdivision for 65, part 2. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node65_73 : Proves bank65 ![0,1,2,17,4,5,6,7,9,10,11,12,13,14,15] := by
  refine divide (g := {4,1}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,2,17,18,5,6,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_69
  · have he : Function.update (![0,1,2,17,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,2,17,4,5,6,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_72

theorem node65_74 : Proves bank65 ![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] := by
  refine divide (g := {2,3}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 17 = ![0,1,17,3,4,5,6,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_64
  · have he : Function.update (![0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 17 = ![0,1,2,17,4,5,6,7,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_73

def factor65_40 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-2245,1448,3020,-1342,4333,-9319,3912]),
    (1,![-1747,-8499,6299,7243,-7898,-1766,4306]),
    (1,![-9586,-5065,-7154,6761,4339,-3166,-8132])]

theorem node65_75 : Proves bank65 ![0,18,17,3,4,5,6,7,8,10,11,12,13,14,15] :=
  terminal (l := factor65_40) (by decide +kernel)

def factor65_41 : List (Row 7) :=
  [(1,![-2075,3139,3126,2752,3918,-9539,5777]),
    (1,![1937,8431,-5534,-7475,8187,-108,-3061]),
    (1,![-9588,-4364,-7719,6044,4195,-2995,-7565])]

theorem node65_76 : Proves bank65 ![0,1,17,3,18,5,6,7,8,10,11,12,13,14,15] :=
  terminal (l := factor65_41) (by decide +kernel)

theorem node65_77 : Proves bank65 ![0,1,17,3,4,5,6,7,8,10,11,12,13,14,15] := by
  refine divide (g := {1,4}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,17,3,4,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_75
  · have he : Function.update (![0,1,17,3,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,17,3,18,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_76

def factor65_42 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-2209,1226,2751,-1266,4165,-9432,3383]),
    (1,![1433,8136,-6563,-7055,8486,1675,-5092]),
    (1,![-9645,-5680,-7022,6970,3256,-2863,-7911])]

theorem node65_78 : Proves bank65 ![0,18,23,17,4,5,6,7,8,10,11,12,13,14,15] :=
  terminal (l := factor65_42) (by decide +kernel)

def factor65_43 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![2300,-1393,-1183,809,-4877,9245,-2383]),
    (1,![-1802,4358,-9459,-1847,8221,2262,-8267]),
    (1,![-9561,-8890,-3015,9793,-2931,-3062,-5092])]

theorem node65_79 : Proves bank65 ![0,18,2,17,4,5,6,7,8,10,23,12,13,14,15] :=
  terminal (l := factor65_43) (by decide +kernel)

theorem node65_80 : Proves bank65 ![0,18,2,17,4,5,6,7,8,10,11,12,13,14,15] := by
  refine divide (g := {2,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,17,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 23 = ![0,18,23,17,4,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_78
  · have he : Function.update (![0,18,2,17,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 23 = ![0,18,2,17,4,5,6,7,8,10,23,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_79

def factor65_44 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-3045,1173,2648,2609,3083,-9809,4495]),
    (1,![534,8087,-6091,-7039,9295,-1649,-4047]),
    (1,![-9508,-5761,-7473,6603,2016,-1012,-7961])]

theorem node65_81 : Proves bank65 ![0,1,20,17,18,5,6,7,8,10,11,12,13,14,15] :=
  terminal (l := factor65_44) (by decide +kernel)

def factor65_45 : List (Row 7) :=
  [(1,![-3555,1297,1506,3726,3547,-9941,4264]),
    (1,![-2271,4770,-9161,-2218,8477,-602,-6624]),
    (1,![-9064,-8691,-3711,9009,-3940,876,-6156])]

theorem node65_82 : Proves bank65 ![0,1,2,17,18,5,6,7,8,10,11,12,20,14,15] :=
  terminal (l := factor65_45) (by decide +kernel)

theorem node65_83 : Proves bank65 ![0,1,2,17,18,5,6,7,8,10,11,12,13,14,15] := by
  refine divide (g := {2,12}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,18,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 20 = ![0,1,20,17,18,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_81
  · have he : Function.update (![0,1,2,17,18,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 20 = ![0,1,2,17,18,5,6,7,8,10,11,12,20,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_82

theorem node65_84 : Proves bank65 ![0,1,2,17,4,5,6,7,8,10,11,12,13,14,15] := by
  refine divide (g := {1,4}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,17,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,2,17,4,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_80
  · have he : Function.update (![0,1,2,17,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,2,17,18,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_83

theorem node65_85 : Proves bank65 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15] := by
  refine divide (g := {2,3}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 17 = ![0,1,17,3,4,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_77
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 17 = ![0,1,2,17,4,5,6,7,8,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_84

end

end QubitSettings.Seven.Census.Thirteen.Loss
