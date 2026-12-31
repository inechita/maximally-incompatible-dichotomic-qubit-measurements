import QubitMeasurements.Seven.LossTree59BPart2

/-! Coefficient subdivision for 59B, part 3. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node59B_124 : Proves bank59B ![0,1,2,3,4,6,7,8,10,11,29] := by
  refine divide (g := {2,8}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,10,11,29] : Fin 11 → Fin 34) 2 30 = ![0,1,30,3,4,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_120
  · have he : Function.update (![0,1,2,3,4,6,7,8,10,11,29] : Fin 11 → Fin 34) 8 30 = ![0,1,2,3,4,6,7,8,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_123

theorem node59B_125 : Proves bank59B ![0,1,2,3,4,6,7,8,10,11,12] := by
  refine divide (g := {2,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,10,11,12] : Fin 11 → Fin 34) 2 29 = ![0,1,29,3,4,6,7,8,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_119
  · have he : Function.update (![0,1,2,3,4,6,7,8,10,11,12] : Fin 11 → Fin 34) 10 29 = ![0,1,2,3,4,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_124

def factor59B_65 : List (Row 7) :=
  [(1,![1257,1162,-1248,-1692,1429,4519,-2267]),
    (1,![-6913,-6728,-2036,4064,-3873,4245,-3171]),
    (1,![1165,-7228,8082,-8611,-800,-1320,-4218]),
    (1,![-7019,1062,-5382,-2540,9072,-7734,-8185])]

theorem node59B_126 : Proves bank59B ![0,1,29,3,4,5,7,8,10,11,12] :=
  terminal (l := factor59B_65) (by decide +kernel)

def factor59B_66 : List (Row 7) :=
  [(1,![1257,1162,-1248,-1692,1429,4519,-2267]),
    (1,![-6913,-6728,-2036,4064,-3873,4245,-3171]),
    (1,![1165,-7228,8082,-8611,-800,-1320,-4219]),
    (1,![-7019,1062,-5382,-2540,9072,-7734,-8185])]

theorem node59B_127 : Proves bank59B ![0,1,30,3,4,5,7,8,10,11,29] :=
  terminal (l := factor59B_66) (by decide +kernel)

def factor59B_67 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![1044,915,-1375,-1518,1279,4576,-2558]),
    (1,![-7220,-6810,-2049,4290,-4173,3369,-2886]),
    (1,![1165,-7208,8365,-8468,-1130,-1053,-4024]),
    (1,![-6738,894,-4892,-2752,8925,-8159,-8301])]

theorem node59B_128 : Proves bank59B ![0,1,13,3,4,5,7,8,30,11,29] :=
  terminal (l := factor59B_67) (by decide +kernel)

def factor59B_68 : List (Row 7) :=
  [(1,![-1414,-648,1526,1648,-1186,-6270,3755]),
    (1,![-8613,-1158,-6841,3641,2320,-2424,-5577]),
    (1,![4464,9825,-6395,3458,5422,-1305,3991]),
    (1,![-1968,-1304,-3156,8489,-7987,7287,6233])]

theorem node59B_129 : Proves bank59B ![0,1,2,3,4,5,7,13,30,11,29] :=
  terminal (l := factor59B_68) (by decide +kernel)

theorem node59B_130 : Proves bank59B ![0,1,2,3,4,5,7,8,30,11,29] := by
  refine divide (g := {2,7}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,7,8,30,11,29] : Fin 11 → Fin 34) 2 13 = ![0,1,13,3,4,5,7,8,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_128
  · have he : Function.update (![0,1,2,3,4,5,7,8,30,11,29] : Fin 11 → Fin 34) 7 13 = ![0,1,2,3,4,5,7,13,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_129

theorem node59B_131 : Proves bank59B ![0,1,2,3,4,5,7,8,10,11,29] := by
  refine divide (g := {2,8}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,7,8,10,11,29] : Fin 11 → Fin 34) 2 30 = ![0,1,30,3,4,5,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_127
  · have he : Function.update (![0,1,2,3,4,5,7,8,10,11,29] : Fin 11 → Fin 34) 8 30 = ![0,1,2,3,4,5,7,8,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_130

theorem node59B_132 : Proves bank59B ![0,1,2,3,4,5,7,8,10,11,12] := by
  refine divide (g := {2,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,7,8,10,11,12] : Fin 11 → Fin 34) 2 29 = ![0,1,29,3,4,5,7,8,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_126
  · have he : Function.update (![0,1,2,3,4,5,7,8,10,11,12] : Fin 11 → Fin 34) 10 29 = ![0,1,2,3,4,5,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_131

def factor59B_69 : List (Row 7) :=
  [(1,![1,0,0,0,0,1,0]),
    (1,![-1439,-401,-2408,8788,-7354,4355,4177]),
    (1,![-508,9624,-6743,4763,5716,-4251,1338]),
    (1,![-9882,-2683,-6980,-271,3636,7934,-8986])]

theorem node59B_133 : Proves bank59B ![0,1,29,3,4,5,6,7,10,11,12] :=
  terminal (l := factor59B_69) (by decide +kernel)

def factor59B_70 : List (Row 7) :=
  [(1,![1379,2622,-2036,-6585,9360,171,-6996]),
    (1,![-1874,7458,-9027,7473,2492,241,1357]),
    (1,![-9725,-6123,-3789,876,-2485,9995,-7014])]

theorem node59B_134 : Proves bank59B ![0,1,2,3,4,5,6,7,30,11,29] :=
  terminal (l := factor59B_70) (by decide +kernel)

def factor59B_71 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-1439,-401,-2408,8788,-7354,4355,4177]),
    (1,![-508,9624,-6743,4763,5717,-4251,1338]),
    (1,![-9882,-2683,-6980,-271,3636,7934,-8986])]

theorem node59B_135 : Proves bank59B ![0,1,30,3,4,5,6,7,10,11,29] :=
  terminal (l := factor59B_71) (by decide +kernel)

theorem node59B_136 : Proves bank59B ![0,1,2,3,4,5,6,7,10,11,29] := by
  refine divide (g := {8,2}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,29] : Fin 11 → Fin 34) 8 30 = ![0,1,2,3,4,5,6,7,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_134
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,29] : Fin 11 → Fin 34) 2 30 = ![0,1,30,3,4,5,6,7,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_135

theorem node59B_137 : Proves bank59B ![0,1,2,3,4,5,6,7,10,11,12] := by
  refine divide (g := {2,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,12] : Fin 11 → Fin 34) 2 29 = ![0,1,29,3,4,5,6,7,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_133
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,12] : Fin 11 → Fin 34) 10 29 = ![0,1,2,3,4,5,6,7,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_136

end

end QubitSettings.Seven.Census.Thirteen.Loss
