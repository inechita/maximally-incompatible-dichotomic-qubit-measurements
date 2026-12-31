import QubitMeasurements.Seven.LossTree570Part2

/-! Coefficient subdivision for 570, part 3. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node570_70 : Proves book570 ![29,1,15,3,4,5,6,7,20,11,12] := by
  refine divide (g := {3,4,9}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,11,12] : Fin 11 → Fin 39) 3 19 = ![29,1,15,19,4,5,6,7,20,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_61
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,11,12] : Fin 11 → Fin 39) 4 19 = ![29,1,15,3,19,5,6,7,20,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_62
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,11,12] : Fin 11 → Fin 39) 9 19 = ![29,1,15,3,4,5,6,7,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_69

theorem node570_71 : Proves book570 ![29,1,15,3,4,5,6,7,20,11,10] := by
  refine divide (g := {9,10}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,11,10] : Fin 11 → Fin 39) 9 12 = ![29,1,15,3,4,5,6,7,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_60
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,11,10] : Fin 11 → Fin 39) 10 12 = ![29,1,15,3,4,5,6,7,20,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_70

def factor570_43 : List (Row 7) :=
  [(1,![0,0,0,1,0,-1,1]),
    (1,![4305,9243,-3855,-818,3542,-1900,3935]),
    (1,![-4682,3298,-8968,-923,-3631,-1744,-9174]),
    (1,![-7714,-1910,2163,-9922,8615,-9660,560])]

theorem node570_72 : Proves book570 ![28,1,15,19,4,5,6,7,20,11,29] :=
  terminal (l := factor570_43) (by decide +kernel)

def factor570_44 : List (Row 7) :=
  [(1,![-6106,-9043,3520,303,-3304,-404,-4543]),
    (1,![1904,-3845,9057,-251,4589,-1113,8856]),
    (1,![-7684,1842,-2353,-9990,8245,-9928,-945])]

theorem node570_73 : Proves book570 ![28,1,15,3,19,5,6,7,20,11,29] :=
  terminal (l := factor570_44) (by decide +kernel)

def factor570_45 : List (Row 7) :=
  [(1,![0,-1,-1,2,0,-2,1]),
    (1,![4305,9243,-3855,-818,3542,-1900,3935]),
    (1,![-4682,3298,-8968,-923,-3631,-1744,-9174]),
    (1,![-7714,-1910,2163,-9922,8615,-9660,560])]

theorem node570_74 : Proves book570 ![28,1,15,34,4,5,6,7,20,19,29] :=
  terminal (l := factor570_45) (by decide +kernel)

def factor570_46 : List (Row 7) :=
  [(1,![-6106,-9043,3520,303,-3304,-404,-4543]),
    (1,![1904,-3845,9057,-251,4589,-1113,8856]),
    (1,![-7684,1842,-2353,-9990,8245,-9928,-945])]

theorem node570_75 : Proves book570 ![28,1,15,3,34,5,6,7,20,19,29] :=
  terminal (l := factor570_46) (by decide +kernel)

def factor570_47 : List (Row 7) :=
  [(1,![-3388,-9608,4818,1254,-603,-6403,3202]),
    (1,![1652,1950,7446,-7406,9395,981,3027]),
    (1,![-9260,1963,-4616,-6598,3365,-7616,-8975])]

theorem node570_76 : Proves book570 ![34,1,15,3,4,33,6,7,20,19,29] :=
  terminal (l := factor570_47) (by decide +kernel)

def factor570_48 : List (Row 7) :=
  [(1,![0,0,1,-1,0,1,-1]),
    (1,![5560,8707,-3421,360,2230,-477,3730]),
    (1,![-4584,4202,-9160,-1059,-3414,-214,-9261]),
    (1,![-6931,2547,2086,-9935,9128,-9984,524])]

theorem node570_77 : Proves book570 ![34,1,15,3,4,5,6,7,20,19,33] :=
  terminal (l := factor570_48) (by decide +kernel)

def factor570_49 : List (Row 7) :=
  [(1,![-1159,-751,-4025,1185,-467,-2860,835]),
    (1,![4944,4506,-203,226,4820,-1367,7634]),
    (1,![-1132,8017,-5592,-7057,3844,861,-6211]),
    (1,![-8537,-3850,7242,-6979,7857,-9443,1549])]

theorem node570_78 : Proves book570 ![34,1,15,3,4,5,6,33,20,19,29] :=
  terminal (l := factor570_49) (by decide +kernel)

theorem node570_79 : Proves book570 ![34,1,15,3,4,5,6,7,20,19,29] := by
  refine divide (g := {5,10,7}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![34,1,15,3,4,5,6,7,20,19,29] : Fin 11 → Fin 39) 5 33 = ![34,1,15,3,4,33,6,7,20,19,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_76
  · have he : Function.update (![34,1,15,3,4,5,6,7,20,19,29] : Fin 11 → Fin 39) 10 33 = ![34,1,15,3,4,5,6,7,20,19,33] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_77
  · have he : Function.update (![34,1,15,3,4,5,6,7,20,19,29] : Fin 11 → Fin 39) 7 33 = ![34,1,15,3,4,5,6,33,20,19,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_78

theorem node570_80 : Proves book570 ![28,1,15,3,4,5,6,7,20,19,29] := by
  refine divide (g := {3,4,0}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,19,29] : Fin 11 → Fin 39) 3 34 = ![28,1,15,34,4,5,6,7,20,19,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_74
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,19,29] : Fin 11 → Fin 39) 4 34 = ![28,1,15,3,34,5,6,7,20,19,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_75
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,19,29] : Fin 11 → Fin 39) 0 34 = ![34,1,15,3,4,5,6,7,20,19,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_79

theorem node570_81 : Proves book570 ![28,1,15,3,4,5,6,7,20,11,29] := by
  refine divide (g := {3,4,9}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,11,29] : Fin 11 → Fin 39) 3 19 = ![28,1,15,19,4,5,6,7,20,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_72
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,11,29] : Fin 11 → Fin 39) 4 19 = ![28,1,15,3,19,5,6,7,20,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_73
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,11,29] : Fin 11 → Fin 39) 9 19 = ![28,1,15,3,4,5,6,7,20,19,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_80

theorem node570_82 : Proves book570 ![28,1,15,3,4,5,6,7,20,11,10] := by
  refine divide (g := {0,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,11,10] : Fin 11 → Fin 39) 0 29 = ![29,1,15,3,4,5,6,7,20,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_71
  · have he : Function.update (![28,1,15,3,4,5,6,7,20,11,10] : Fin 11 → Fin 39) 10 29 = ![28,1,15,3,4,5,6,7,20,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_81

theorem node570_83 : Proves book570 ![28,1,15,3,4,5,6,7,8,11,10] := by
  refine divide (g := {1,8}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,15,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 1 20 = ![28,20,15,3,4,5,6,7,8,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_53
  · have he : Function.update (![28,1,15,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 8 20 = ![28,1,15,3,4,5,6,7,20,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_82

theorem node570_84 : Proves book570 ![28,1,2,3,4,5,6,7,8,11,10] := by
  refine divide (g := {7,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 7 15 = ![28,1,2,3,4,5,6,15,8,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_42
  · have he : Function.update (![28,1,2,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 2 15 = ![28,1,15,3,4,5,6,7,8,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_83

def factor570_50 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![-35,-1748,166,1666,91,-1579,1621]),
    (1,![-774,-4189,7523,-2033,102,2361,-922]),
    (1,![-5903,2,-299,-9634,7376,-9567,73]),
    (1,![-8032,-8908,-6576,486,-6748,-608,-9822])]

theorem node570_85 : Proves book570 ![30,20,14,3,4,5,6,7,8,9,10] :=
  terminal (l := factor570_50) (by decide +kernel)

def factor570_51 : List (Row 7) :=
  [(1,![-119,-2228,334,2236,-7,-2109,2270]),
    (1,![-230,-3512,9241,-1675,196,2953,-427]),
    (1,![-6558,-894,567,-9542,7149,-9316,-542]),
    (1,![-7542,-9048,-3760,1052,-6986,75,-9712])]

theorem node570_86 : Proves book570 ![30,20,12,3,4,5,6,7,8,14,10] :=
  terminal (l := factor570_51) (by decide +kernel)

theorem node570_87 : Proves book570 ![30,20,12,3,4,5,6,7,8,9,10] := by
  refine divide (g := {2,9}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![30,20,12,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 2 14 = ![30,20,14,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_85
  · have he : Function.update (![30,20,12,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 9 14 = ![30,20,12,3,4,5,6,7,8,14,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_86

def factor570_52 : List (Row 7) :=
  [(1,![-119,-2228,334,2236,-7,-2109,2270]),
    (1,![-230,-3512,9241,-1675,196,2953,-427]),
    (1,![-6558,-894,567,-9542,7149,-9316,-542]),
    (1,![-7542,-9048,-3760,1052,-6986,75,-9712])]

theorem node570_88 : Proves book570 ![29,20,12,3,4,5,6,7,8,30,10] :=
  terminal (l := factor570_52) (by decide +kernel)

theorem node570_89 : Proves book570 ![29,20,12,3,4,5,6,7,8,9,10] := by
  refine divide (g := {0,9}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,20,12,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 0 30 = ![30,20,12,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_87
  · have he : Function.update (![29,20,12,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 9 30 = ![29,20,12,3,4,5,6,7,8,30,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_88

def factor570_53 : List (Row 7) :=
  [(1,![0,-1,0,1,0,-1,1]),
    (1,![-593,-4016,8407,-3108,651,3151,-1028]),
    (1,![-6424,-305,-1153,-9424,6786,-9476,-785]),
    (1,![-7638,-9151,-5288,1220,-7313,486,-9914])]

theorem node570_90 : Proves book570 ![30,20,16,3,4,5,6,7,8,9,14] :=
  terminal (l := factor570_53) (by decide +kernel)

def factor570_54 : List (Row 7) :=
  [(1,![-87,-1440,311,1373,13,-1298,1419]),
    (1,![-178,-3331,9365,-2135,429,3156,-494]),
    (1,![-6609,-892,175,-9600,7020,-9392,-710]),
    (1,![-7499,-9274,-3483,1166,-7106,335,-9859])]

theorem node570_91 : Proves book570 ![30,20,16,3,4,5,6,7,8,14,12] :=
  terminal (l := factor570_54) (by decide +kernel)

theorem node570_92 : Proves book570 ![30,20,16,3,4,5,6,7,8,9,12] := by
  refine divide (g := {10,9}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![30,20,16,3,4,5,6,7,8,9,12] : Fin 11 → Fin 39) 10 14 = ![30,20,16,3,4,5,6,7,8,9,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_90
  · have he : Function.update (![30,20,16,3,4,5,6,7,8,9,12] : Fin 11 → Fin 39) 9 14 = ![30,20,16,3,4,5,6,7,8,14,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_91

def factor570_55 : List (Row 7) :=
  [(1,![-87,-1440,311,1373,13,-1298,1419]),
    (1,![-178,-3331,9365,-2135,429,3156,-494]),
    (1,![-6609,-892,175,-9600,7020,-9392,-710]),
    (1,![-7499,-9274,-3483,1166,-7106,335,-9859])]

theorem node570_93 : Proves book570 ![29,20,16,3,4,5,6,7,8,30,12] :=
  terminal (l := factor570_55) (by decide +kernel)

theorem node570_94 : Proves book570 ![29,20,16,3,4,5,6,7,8,9,12] := by
  refine divide (g := {0,9}) (t := 30) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,20,16,3,4,5,6,7,8,9,12] : Fin 11 → Fin 39) 0 30 = ![30,20,16,3,4,5,6,7,8,9,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_92
  · have he : Function.update (![29,20,16,3,4,5,6,7,8,9,12] : Fin 11 → Fin 39) 9 30 = ![29,20,16,3,4,5,6,7,8,30,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_93

def factor570_56 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,-1]),
    (1,![430,-1835,9737,-5229,2006,4739,-1461]),
    (1,![-6749,-614,-1597,-8462,6380,-8690,-1001]),
    (1,![-7364,-9809,-1615,1004,-7432,1409,-9840])]

theorem node570_95 : Proves book570 ![29,21,11,3,4,5,6,16,8,9,12] :=
  terminal (l := factor570_56) (by decide +kernel)

def factor570_57 : List (Row 7) :=
  [(1,![623,-2653,9939,-3298,1549,4190,130]),
    (1,![-7380,-1725,-272,-9204,6082,-8778,-2116]),
    (1,![-6716,-9484,-1051,2091,-7782,2314,-9771])]

theorem node570_96 : Proves book570 ![29,20,11,3,4,5,6,16,8,21,12] :=
  terminal (l := factor570_57) (by decide +kernel)

theorem node570_97 : Proves book570 ![29,20,11,3,4,5,6,16,8,9,12] := by
  refine divide (g := {1,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,20,11,3,4,5,6,16,8,9,12] : Fin 11 → Fin 39) 1 21 = ![29,21,11,3,4,5,6,16,8,9,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_95
  · have he : Function.update (![29,20,11,3,4,5,6,16,8,9,12] : Fin 11 → Fin 39) 9 21 = ![29,20,11,3,4,5,6,16,8,21,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_96

theorem node570_98 : Proves book570 ![29,20,11,3,4,5,6,7,8,9,12] := by
  refine divide (g := {2,7}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,20,11,3,4,5,6,7,8,9,12] : Fin 11 → Fin 39) 2 16 = ![29,20,16,3,4,5,6,7,8,9,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_94
  · have he : Function.update (![29,20,11,3,4,5,6,7,8,9,12] : Fin 11 → Fin 39) 7 16 = ![29,20,11,3,4,5,6,16,8,9,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_97

theorem node570_99 : Proves book570 ![29,20,11,3,4,5,6,7,8,9,10] := by
  refine divide (g := {2,10}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,20,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 2 12 = ![29,20,12,3,4,5,6,7,8,9,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_89
  · have he : Function.update (![29,20,11,3,4,5,6,7,8,9,10] : Fin 11 → Fin 39) 10 12 = ![29,20,11,3,4,5,6,7,8,9,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_98

def factor570_58 : List (Row 7) :=
  [(1,![0,-1,1,1,0,0,1]),
    (1,![-588,-1739,8812,-5282,791,4447,-3033]),
    (1,![-5672,169,-1411,-8477,7172,-8925,450]),
    (1,![-8213,-9844,-4508,452,-6920,-725,-9516])]

theorem node570_100 : Proves book570 ![31,21,16,3,4,5,6,7,8,9,29] :=
  terminal (l := factor570_58) (by decide +kernel)

def factor570_59 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![430,-1835,9737,-5228,2006,4739,-1461]),
    (1,![-6749,-614,-1597,-8463,6380,-8690,-1001]),
    (1,![-7364,-9809,-1615,1004,-7432,1409,-9840])]

theorem node570_101 : Proves book570 ![31,21,11,3,4,5,6,16,8,9,29] :=
  terminal (l := factor570_59) (by decide +kernel)

theorem node570_102 : Proves book570 ![31,21,11,3,4,5,6,7,8,9,29] := by
  refine divide (g := {2,7}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![31,21,11,3,4,5,6,7,8,9,29] : Fin 11 → Fin 39) 2 16 = ![31,21,16,3,4,5,6,7,8,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_100
  · have he : Function.update (![31,21,11,3,4,5,6,7,8,9,29] : Fin 11 → Fin 39) 7 16 = ![31,21,11,3,4,5,6,16,8,9,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_101

def factor570_60 : List (Row 7) :=
  [(1,![-87,-1440,311,1373,13,-1298,1419]),
    (1,![-178,-3331,9365,-2135,429,3156,-494]),
    (1,![-6609,-892,175,-9600,7020,-9392,-710]),
    (1,![-7499,-9274,-3483,1166,-7106,335,-9859])]

theorem node570_103 : Proves book570 ![31,20,16,3,4,5,6,7,8,21,29] :=
  terminal (l := factor570_60) (by decide +kernel)

def factor570_61 : List (Row 7) :=
  [(1,![623,-2653,9939,-3298,1549,4190,130]),
    (1,![-7380,-1725,-272,-9204,6082,-8778,-2116]),
    (1,![-6716,-9484,-1051,2091,-7782,2314,-9771])]

theorem node570_104 : Proves book570 ![31,20,11,3,4,5,6,16,8,21,29] :=
  terminal (l := factor570_61) (by decide +kernel)

theorem node570_105 : Proves book570 ![31,20,11,3,4,5,6,7,8,21,29] := by
  refine divide (g := {2,7}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![31,20,11,3,4,5,6,7,8,21,29] : Fin 11 → Fin 39) 2 16 = ![31,20,16,3,4,5,6,7,8,21,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_103
  · have he : Function.update (![31,20,11,3,4,5,6,7,8,21,29] : Fin 11 → Fin 39) 7 16 = ![31,20,11,3,4,5,6,16,8,21,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_104

end

end QubitSettings.Seven.Census.Thirteen.Loss
