import QubitMeasurements.Seven.LossTree59BPart1

/-! Coefficient subdivision for 59B, part 2. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node59B_69 : Proves bank59B ![24,13,3,15,5,6,7,14,33,28,29] := by
  refine divide (g := {5,3}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![24,13,3,15,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 5 16 = ![24,13,3,15,5,16,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_65
  · have he : Function.update (![24,13,3,15,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 3 16 = ![24,13,3,16,5,6,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_68

theorem node59B_70 : Proves bank59B ![24,13,3,4,5,6,7,14,33,28,29] := by
  refine divide (g := {7,3}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![24,13,3,4,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 7 15 = ![24,13,3,4,5,6,7,15,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_64
  · have he : Function.update (![24,13,3,4,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 3 15 = ![24,13,3,15,5,6,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_69

theorem node59B_71 : Proves bank59B ![23,13,3,4,5,6,7,14,33,28,29] := by
  refine divide (g := {3,0}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![23,13,3,4,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 3 24 = ![23,13,3,24,5,6,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_61
  · have he : Function.update (![23,13,3,4,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 0 24 = ![24,13,3,4,5,6,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_70

theorem node59B_72 : Proves bank59B ![23,13,3,4,5,6,7,14,32,28,29] := by
  refine divide (g := {3,8}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![23,13,3,4,5,6,7,14,32,28,29] : Fin 11 → Fin 34) 3 33 = ![23,13,3,33,5,6,7,14,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_58
  · have he : Function.update (![23,13,3,4,5,6,7,14,32,28,29] : Fin 11 → Fin 34) 8 33 = ![23,13,3,4,5,6,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_71

theorem node59B_73 : Proves bank59B ![21,13,3,4,5,6,7,14,32,28,29] := by
  refine divide (g := {2,0}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,13,3,4,5,6,7,14,32,28,29] : Fin 11 → Fin 34) 2 23 = ![21,13,23,4,5,6,7,14,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_57
  · have he : Function.update (![21,13,3,4,5,6,7,14,32,28,29] : Fin 11 → Fin 34) 0 23 = ![23,13,3,4,5,6,7,14,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_72

theorem node59B_74 : Proves bank59B ![21,13,3,4,5,6,7,8,32,28,29] := by
  refine divide (g := {1,7}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,13,3,4,5,6,7,8,32,28,29] : Fin 11 → Fin 34) 1 14 = ![21,14,3,4,5,6,7,8,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_56
  · have he : Function.update (![21,13,3,4,5,6,7,8,32,28,29] : Fin 11 → Fin 34) 7 14 = ![21,13,3,4,5,6,7,14,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_73

theorem node59B_75 : Proves bank59B ![20,13,3,4,5,6,7,8,32,28,29] := by
  refine divide (g := {5,0}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![20,13,3,4,5,6,7,8,32,28,29] : Fin 11 → Fin 34) 5 21 = ![20,13,3,4,5,21,7,8,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_55
  · have he : Function.update (![20,13,3,4,5,6,7,8,32,28,29] : Fin 11 → Fin 34) 0 21 = ![21,13,3,4,5,6,7,8,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_74

theorem node59B_76 : Proves bank59B ![20,13,3,4,5,6,7,8,31,28,29] := by
  refine divide (g := {6,8}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![20,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 6 32 = ![20,13,3,4,5,6,32,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_54
  · have he : Function.update (![20,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 8 32 = ![20,13,3,4,5,6,7,8,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_75

theorem node59B_77 : Proves bank59B ![18,13,3,4,5,6,7,8,31,28,29] := by
  refine divide (g := {3,0}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 3 20 = ![18,13,3,20,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_53
  · have he : Function.update (![18,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 0 20 = ![20,13,3,4,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_76

theorem node59B_78 : Proves bank59B ![17,13,3,4,5,6,7,8,31,28,29] := by
  refine divide (g := {7,0}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 7 18 = ![17,13,3,4,5,6,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_44
  · have he : Function.update (![17,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 0 18 = ![18,13,3,4,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_77

theorem node59B_79 : Proves bank59B ![1,13,3,4,5,6,7,8,31,28,29] := by
  refine divide (g := {1,0}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 1 17 = ![1,17,3,4,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_15
  · have he : Function.update (![1,13,3,4,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 0 17 = ![17,13,3,4,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_78

theorem node59B_80 : Proves bank59B ![1,13,3,4,5,6,7,8,31,11,29] := by
  refine divide (g := {6,9}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,13,3,4,5,6,7,8,31,11,29] : Fin 11 → Fin 34) 6 28 = ![1,13,3,4,5,6,28,8,31,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_6
  · have he : Function.update (![1,13,3,4,5,6,7,8,31,11,29] : Fin 11 → Fin 34) 9 28 = ![1,13,3,4,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_79

theorem node59B_81 : Proves bank59B ![1,13,3,4,5,6,7,8,10,11,29] := by
  refine divide (g := {1,8}) (t := 31) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,13,3,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 1 31 = ![1,31,3,4,5,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_5
  · have he : Function.update (![1,13,3,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 8 31 = ![1,13,3,4,5,6,7,8,31,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_80

def factor59B_42 : List (Row 7) :=
  [(1,![1694,-60,15,-1082,-221,1782,-876]),
    (1,![1916,5337,-4138,3447,819,1031,904]),
    (1,![-5726,1633,-5486,-4765,6977,-1139,-9469]),
    (1,![-7788,-8296,-7264,8014,-7112,9719,-2955])]

theorem node59B_82 : Proves bank59B ![1,2,3,4,5,6,32,31,30,11,29] :=
  terminal (l := factor59B_42) (by decide +kernel)

def factor59B_43 : List (Row 7) :=
  [(1,![-3097,125,-179,1143,503,-2826,1031]),
    (1,![56,-6887,6060,-391,-7065,-121,5607]),
    (1,![-5464,-6667,2477,-6999,2807,379,-7754]),
    (1,![-7780,-2846,-7556,7039,-6476,9583,-2714])]

theorem node59B_83 : Proves bank59B ![1,2,3,4,5,6,7,32,30,11,29] :=
  terminal (l := factor59B_43) (by decide +kernel)

theorem node59B_84 : Proves bank59B ![1,2,3,4,5,6,7,31,30,11,29] := by
  refine divide (g := {6,7}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,31,30,11,29] : Fin 11 → Fin 34) 6 32 = ![1,2,3,4,5,6,32,31,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_82
  · have he : Function.update (![1,2,3,4,5,6,7,31,30,11,29] : Fin 11 → Fin 34) 7 32 = ![1,2,3,4,5,6,7,32,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_83

def factor59B_44 : List (Row 7) :=
  [(1,![-1090,-450,186,559,-237,-912,512]),
    (1,![-779,-9966,4016,-4318,-4026,3780,-2289]),
    (1,![-2350,-50,2635,-8652,8739,-6882,-4771]),
    (1,![-9627,-686,-8768,2486,2713,6124,-8469])]

theorem node59B_85 : Proves bank59B ![1,30,3,4,5,6,7,31,10,11,29] :=
  terminal (l := factor59B_44) (by decide +kernel)

theorem node59B_86 : Proves bank59B ![1,2,3,4,5,6,7,31,10,11,29] := by
  refine divide (g := {8,1}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,31,10,11,29] : Fin 11 → Fin 34) 8 30 = ![1,2,3,4,5,6,7,31,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_84
  · have he : Function.update (![1,2,3,4,5,6,7,31,10,11,29] : Fin 11 → Fin 34) 1 30 = ![1,30,3,4,5,6,7,31,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_85

def factor59B_45 : List (Row 7) :=
  [(1,![-399,568,-421,766,216,-581,478]),
    (1,![-4487,-4870,3757,-655,-488,-4262,1431]),
    (1,![-6244,292,-5421,-3612,6088,-1921,-9651]),
    (1,![-6381,-8710,-7504,9270,-7915,8820,-2138])]

theorem node59B_87 : Proves bank59B ![1,2,3,4,5,6,32,13,31,11,29] :=
  terminal (l := factor59B_45) (by decide +kernel)

def factor59B_46 : List (Row 7) :=
  [(1,![-20,22,-18,32,11,-31,22]),
    (1,![-5100,-6730,4725,-1306,-1191,-5143,1272]),
    (1,![-5579,-173,-4826,-3107,5936,-1675,-9761]),
    (1,![-6547,-7393,-7374,9414,-7958,8410,-1761])]

theorem node59B_88 : Proves bank59B ![1,2,3,4,5,6,28,13,32,11,29] :=
  terminal (l := factor59B_46) (by decide +kernel)

def factor59B_47 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-5116,557,-330,1246,1320,-3451,1090]),
    (1,![37,4853,-5302,-126,5234,1029,-6844]),
    (1,![-4772,-7767,3722,-7421,1545,1191,-6919]),
    (1,![-7145,-3976,-7610,6584,-8274,9252,-2020])]

theorem node59B_89 : Proves bank59B ![1,2,3,4,5,6,7,17,32,28,29] :=
  terminal (l := factor59B_47) (by decide +kernel)

def factor59B_48 : List (Row 7) :=
  [(1,![-4992,3144,-2353,3704,3137,-5640,2202]),
    (1,![6022,4101,1795,2363,-2216,-376,7936]),
    (1,![-5344,-8541,5045,9,-5434,-2939,5668]),
    (1,![-3199,-574,-8111,8982,-7463,7707,164])]

theorem node59B_90 : Proves bank59B ![17,2,3,33,5,6,7,13,32,28,29] :=
  terminal (l := factor59B_48) (by decide +kernel)

def factor59B_49 : List (Row 7) :=
  [(1,![6846,2290,-1259,682,-1872,5005,106]),
    (1,![-2926,5185,-9222,9966,2750,-975,-1981]),
    (1,![-6675,-8238,-3656,438,-9430,8602,-9801])]

theorem node59B_91 : Proves bank59B ![19,2,22,4,5,6,7,13,33,28,29] :=
  terminal (l := factor59B_49) (by decide +kernel)

def factor59B_50 : List (Row 7) :=
  [(1,![-1726,1549,-1373,1649,1717,-2269,673]),
    (1,![-524,1180,-2891,-1548,4152,2121,-9612]),
    (1,![-9590,-9692,488,-168,-2953,-2763,-2672]),
    (1,![-2181,1504,-9461,9739,-8431,9094,-55])]

theorem node59B_92 : Proves bank59B ![22,2,3,4,5,6,7,13,33,28,29] :=
  terminal (l := factor59B_50) (by decide +kernel)

theorem node59B_93 : Proves bank59B ![19,2,3,4,5,6,7,13,33,28,29] := by
  refine divide (g := {2,0}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![19,2,3,4,5,6,7,13,33,28,29] : Fin 11 → Fin 34) 2 22 = ![19,2,22,4,5,6,7,13,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_91
  · have he : Function.update (![19,2,3,4,5,6,7,13,33,28,29] : Fin 11 → Fin 34) 0 22 = ![22,2,3,4,5,6,7,13,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_92

def factor59B_51 : List (Row 7) :=
  [(1,![6846,2290,-1259,682,-1872,5005,106]),
    (1,![-2926,5185,-9222,9966,2750,-975,-1981]),
    (1,![-6675,-8238,-3656,438,-9430,8602,-9801])]

theorem node59B_94 : Proves bank59B ![17,2,22,19,5,6,7,13,33,28,29] :=
  terminal (l := factor59B_51) (by decide +kernel)

def factor59B_52 : List (Row 7) :=
  [(1,![-5217,2460,-2665,2939,3356,-4864,452]),
    (1,![-3728,-3353,-1803,-3145,2249,2077,-9304]),
    (1,![-6763,-9050,4498,-829,-4447,-3018,3630]),
    (1,![-3624,-896,-8331,8987,-7993,7931,190])]

theorem node59B_95 : Proves bank59B ![17,2,3,22,5,6,7,13,33,28,29] :=
  terminal (l := factor59B_52) (by decide +kernel)

theorem node59B_96 : Proves bank59B ![17,2,3,19,5,6,7,13,33,28,29] := by
  refine divide (g := {2,3}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,2,3,19,5,6,7,13,33,28,29] : Fin 11 → Fin 34) 2 22 = ![17,2,22,19,5,6,7,13,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_94
  · have he : Function.update (![17,2,3,19,5,6,7,13,33,28,29] : Fin 11 → Fin 34) 3 22 = ![17,2,3,22,5,6,7,13,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_95

theorem node59B_97 : Proves bank59B ![17,2,3,4,5,6,7,13,33,28,29] := by
  refine divide (g := {0,3}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,2,3,4,5,6,7,13,33,28,29] : Fin 11 → Fin 34) 0 19 = ![19,2,3,4,5,6,7,13,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_93
  · have he : Function.update (![17,2,3,4,5,6,7,13,33,28,29] : Fin 11 → Fin 34) 3 19 = ![17,2,3,19,5,6,7,13,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_96

theorem node59B_98 : Proves bank59B ![17,2,3,4,5,6,7,13,32,28,29] := by
  refine divide (g := {3,8}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,2,3,4,5,6,7,13,32,28,29] : Fin 11 → Fin 34) 3 33 = ![17,2,3,33,5,6,7,13,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_90
  · have he : Function.update (![17,2,3,4,5,6,7,13,32,28,29] : Fin 11 → Fin 34) 8 33 = ![17,2,3,4,5,6,7,13,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_97

theorem node59B_99 : Proves bank59B ![1,2,3,4,5,6,7,13,32,28,29] := by
  refine divide (g := {7,0}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,13,32,28,29] : Fin 11 → Fin 34) 7 17 = ![1,2,3,4,5,6,7,17,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_89
  · have he : Function.update (![1,2,3,4,5,6,7,13,32,28,29] : Fin 11 → Fin 34) 0 17 = ![17,2,3,4,5,6,7,13,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_98

theorem node59B_100 : Proves bank59B ![1,2,3,4,5,6,7,13,32,11,29] := by
  refine divide (g := {6,9}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,13,32,11,29] : Fin 11 → Fin 34) 6 28 = ![1,2,3,4,5,6,28,13,32,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_88
  · have he : Function.update (![1,2,3,4,5,6,7,13,32,11,29] : Fin 11 → Fin 34) 9 28 = ![1,2,3,4,5,6,7,13,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_99

theorem node59B_101 : Proves bank59B ![1,2,3,4,5,6,7,13,31,11,29] := by
  refine divide (g := {6,8}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,13,31,11,29] : Fin 11 → Fin 34) 6 32 = ![1,2,3,4,5,6,32,13,31,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_87
  · have he : Function.update (![1,2,3,4,5,6,7,13,31,11,29] : Fin 11 → Fin 34) 8 32 = ![1,2,3,4,5,6,7,13,32,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_100

theorem node59B_102 : Proves bank59B ![1,2,3,4,5,6,7,13,10,11,29] := by
  refine divide (g := {7,8}) (t := 31) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,13,10,11,29] : Fin 11 → Fin 34) 7 31 = ![1,2,3,4,5,6,7,31,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_86
  · have he : Function.update (![1,2,3,4,5,6,7,13,10,11,29] : Fin 11 → Fin 34) 8 31 = ![1,2,3,4,5,6,7,13,31,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_101

theorem node59B_103 : Proves bank59B ![1,2,3,4,5,6,7,8,10,11,29] := by
  refine divide (g := {1,7}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 1 13 = ![1,13,3,4,5,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_81
  · have he : Function.update (![1,2,3,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 7 13 = ![1,2,3,4,5,6,7,13,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_102

theorem node59B_104 : Proves bank59B ![1,2,3,4,5,6,7,8,10,11,12] := by
  refine divide (g := {1,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 1 29 = ![1,29,3,4,5,6,7,8,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_2
  · have he : Function.update (![1,2,3,4,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 10 29 = ![1,2,3,4,5,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_103

def factor59B_53 : List (Row 7) :=
  [(1,![-4962,-4914,2942,-2104,887,-5046,-729]),
    (1,![-921,-8592,-829,-141,-7103,8628,-7112]),
    (1,![-8632,1418,-9521,9774,6982,-281,-6991])]

theorem node59B_105 : Proves bank59B ![0,1,29,4,5,6,7,8,10,11,12] :=
  terminal (l := factor59B_53) (by decide +kernel)

def factor59B_54 : List (Row 7) :=
  [(1,![-5570,-2848,2524,189,-337,-4328,1710]),
    (1,![-5708,4648,-9250,9874,5799,-2468,-3395]),
    (1,![-6032,-8383,-2839,1566,-8139,8670,-9249])]

theorem node59B_106 : Proves bank59B ![0,1,2,4,5,6,7,13,10,11,29] :=
  terminal (l := factor59B_54) (by decide +kernel)

def factor59B_55 : List (Row 7) :=
  [(1,![0,0,0,-1,1,0,-1]),
    (1,![-5510,-5181,3191,-1705,529,-5296,-307]),
    (1,![1016,8436,864,118,7841,-8461,7168]),
    (1,![-8282,1403,-9437,9852,6182,-593,-6965])]

theorem node59B_107 : Proves bank59B ![0,1,13,4,5,6,7,8,10,11,29] :=
  terminal (l := factor59B_55) (by decide +kernel)

theorem node59B_108 : Proves bank59B ![0,1,2,4,5,6,7,8,10,11,29] := by
  refine divide (g := {7,2}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 7 13 = ![0,1,2,4,5,6,7,13,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_106
  · have he : Function.update (![0,1,2,4,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 2 13 = ![0,1,13,4,5,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_107

theorem node59B_109 : Proves bank59B ![0,1,2,4,5,6,7,8,10,11,12] := by
  refine divide (g := {2,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 2 29 = ![0,1,29,4,5,6,7,8,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_105
  · have he : Function.update (![0,1,2,4,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 10 29 = ![0,1,2,4,5,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_108

def factor59B_56 : List (Row 7) :=
  [(1,![5520,5287,90,123,820,-124,2260]),
    (1,![-319,-234,3612,-5378,3530,-5300,-95]),
    (1,![4488,-1179,-1771,-8132,1812,8175,-7897]),
    (1,![-7020,8402,-9154,2217,9142,-2246,-5702])]

theorem node59B_110 : Proves bank59B ![0,1,29,3,5,6,7,8,10,11,12] :=
  terminal (l := factor59B_56) (by decide +kernel)

def factor59B_57 : List (Row 7) :=
  [(1,![5520,5287,90,123,820,-124,2261]),
    (1,![-319,-234,3612,-5378,3530,-5300,-95]),
    (1,![4488,-1179,-1771,-8132,1812,8175,-7897]),
    (1,![-7020,8402,-9154,2217,9142,-2246,-5702])]

theorem node59B_111 : Proves bank59B ![0,1,30,3,5,6,7,8,10,11,29] :=
  terminal (l := factor59B_57) (by decide +kernel)

def factor59B_58 : List (Row 7) :=
  [(1,![3123,1374,-98,1535,-1158,1048,2359]),
    (1,![2588,1890,4763,-3661,3722,-7249,3101]),
    (1,![-5236,6404,-6799,7894,3917,-5687,2231]),
    (1,![-7491,-7315,5574,4681,-8334,-3741,8935])]

theorem node59B_112 : Proves bank59B ![0,1,2,3,5,6,7,13,30,11,29] :=
  terminal (l := factor59B_58) (by decide +kernel)

def factor59B_59 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,-1]),
    (1,![1149,2016,5562,-5113,3568,-5778,2248]),
    (1,![-9931,1324,-3235,7515,3429,-8039,2882]),
    (1,![207,-9704,7654,4167,-8689,-1409,9307])]

theorem node59B_113 : Proves bank59B ![0,1,13,3,5,6,28,8,30,11,29] :=
  terminal (l := factor59B_59) (by decide +kernel)

def factor59B_60 : List (Row 7) :=
  [(1,![-1,-1,0,0,0,0,-1]),
    (1,![193,-220,-5275,6364,-5000,5966,-29]),
    (1,![-9811,3807,-3287,7439,3171,-7707,3813]),
    (1,![1922,9244,-7833,-2037,8058,2236,-9244])]

theorem node59B_114 : Proves bank59B ![0,1,13,3,5,6,7,8,30,28,29] :=
  terminal (l := factor59B_60) (by decide +kernel)

theorem node59B_115 : Proves bank59B ![0,1,13,3,5,6,7,8,30,11,29] := by
  refine divide (g := {6,9}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,13,3,5,6,7,8,30,11,29] : Fin 11 → Fin 34) 6 28 = ![0,1,13,3,5,6,28,8,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_113
  · have he : Function.update (![0,1,13,3,5,6,7,8,30,11,29] : Fin 11 → Fin 34) 9 28 = ![0,1,13,3,5,6,7,8,30,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_114

theorem node59B_116 : Proves bank59B ![0,1,2,3,5,6,7,8,30,11,29] := by
  refine divide (g := {7,2}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,30,11,29] : Fin 11 → Fin 34) 7 13 = ![0,1,2,3,5,6,7,13,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_112
  · have he : Function.update (![0,1,2,3,5,6,7,8,30,11,29] : Fin 11 → Fin 34) 2 13 = ![0,1,13,3,5,6,7,8,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_115

theorem node59B_117 : Proves bank59B ![0,1,2,3,5,6,7,8,10,11,29] := by
  refine divide (g := {2,8}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 2 30 = ![0,1,30,3,5,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_111
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,29] : Fin 11 → Fin 34) 8 30 = ![0,1,2,3,5,6,7,8,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_116

theorem node59B_118 : Proves bank59B ![0,1,2,3,5,6,7,8,10,11,12] := by
  refine divide (g := {2,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 2 29 = ![0,1,29,3,5,6,7,8,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_110
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12] : Fin 11 → Fin 34) 10 29 = ![0,1,2,3,5,6,7,8,10,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_117

def factor59B_61 : List (Row 7) :=
  [(1,![-2009,-681,88,1840,-444,-1198,804]),
    (1,![-2525,-9174,1159,-1885,-5336,6120,-3716]),
    (1,![131,-3915,8767,-7694,702,-7404,3012]),
    (1,![-9464,186,-4666,-5817,8416,-2506,-8744])]

theorem node59B_119 : Proves bank59B ![0,1,29,3,4,6,7,8,10,11,12] :=
  terminal (l := factor59B_61) (by decide +kernel)

def factor59B_62 : List (Row 7) :=
  [(1,![-2009,-681,88,1840,-444,-1198,804]),
    (1,![-2525,-9174,1159,-1885,-5336,6120,-3716]),
    (1,![131,-3915,8767,-7694,702,-7404,3012]),
    (1,![-9464,186,-4666,-5817,8416,-2506,-8744])]

theorem node59B_120 : Proves bank59B ![0,1,30,3,4,6,7,8,10,11,29] :=
  terminal (l := factor59B_62) (by decide +kernel)

def factor59B_63 : List (Row 7) :=
  [(1,![-7,2,-3,6,1,-5,2]),
    (1,![3687,-1332,6575,2243,-4717,-3396,9609]),
    (1,![-5024,-6524,-1430,4947,-8817,8262,-561]),
    (1,![-7820,-7460,7397,-8395,27,-4493,-2709])]

theorem node59B_121 : Proves bank59B ![0,1,2,3,4,6,7,13,30,11,29] :=
  terminal (l := factor59B_63) (by decide +kernel)

def factor59B_64 : List (Row 7) :=
  [(1,![-2888,-319,-329,2898,-277,-1730,1291]),
    (1,![-4322,-8489,-161,-378,-5513,5926,-4196]),
    (1,![-1401,5067,-9980,4096,3388,4869,-6371]),
    (1,![-8427,-1464,509,-8641,7618,-6178,-6335])]

theorem node59B_122 : Proves bank59B ![0,1,13,3,4,6,7,8,30,11,29] :=
  terminal (l := factor59B_64) (by decide +kernel)

theorem node59B_123 : Proves bank59B ![0,1,2,3,4,6,7,8,30,11,29] := by
  refine divide (g := {7,2}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,30,11,29] : Fin 11 → Fin 34) 7 13 = ![0,1,2,3,4,6,7,13,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_121
  · have he : Function.update (![0,1,2,3,4,6,7,8,30,11,29] : Fin 11 → Fin 34) 2 13 = ![0,1,13,3,4,6,7,8,30,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_122

end

end QubitSettings.Seven.Census.Thirteen.Loss
