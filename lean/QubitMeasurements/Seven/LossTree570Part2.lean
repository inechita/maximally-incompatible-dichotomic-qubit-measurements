import QubitMeasurements.Seven.LossTree570Part1

/-! Coefficient subdivision for 570, part 2. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node570_40 : Proves book570 ![28,1,2,3,4,5,6,15,20,11,12] := by
  refine divide (g := {3,4,9}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,11,12] : Fin 11 → Fin 39) 3 19 = ![28,1,2,19,4,5,6,15,20,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_34
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,11,12] : Fin 11 → Fin 39) 4 19 = ![28,1,2,3,19,5,6,15,20,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_35
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,11,12] : Fin 11 → Fin 39) 9 19 = ![28,1,2,3,4,5,6,15,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_39

theorem node570_41 : Proves book570 ![28,1,2,3,4,5,6,15,20,11,10] := by
  refine divide (g := {9,10}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,11,10] : Fin 11 → Fin 39) 9 12 = ![28,1,2,3,4,5,6,15,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_33
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,11,10] : Fin 11 → Fin 39) 10 12 = ![28,1,2,3,4,5,6,15,20,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_40

theorem node570_42 : Proves book570 ![28,1,2,3,4,5,6,15,8,11,10] := by
  refine divide (g := {1,8}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,15,8,11,10] : Fin 11 → Fin 39) 1 20 = ![28,20,2,3,4,5,6,15,8,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_27
  · have he : Function.update (![28,1,2,3,4,5,6,15,8,11,10] : Fin 11 → Fin 39) 8 20 = ![28,1,2,3,4,5,6,15,20,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_41

def factor570_25 : List (Row 7) :=
  [(1,![-151,1515,3755,-3642,-224,4213,-3743]),
    (1,![-364,-5706,7410,2735,-993,-344,2150]),
    (1,![-7056,-1930,2072,-8820,7002,-9059,-453]),
    (1,![-7072,-7835,-5162,1196,-7063,-177,-9007])]

theorem node570_43 : Proves book570 ![29,20,15,3,4,5,6,7,8,12,10] :=
  terminal (l := factor570_25) (by decide +kernel)

def factor570_26 : List (Row 7) :=
  [(1,![-87,-1439,311,1373,13,-1298,1419]),
    (1,![-178,-3331,9365,-2135,429,3156,-494]),
    (1,![-6609,-892,175,-9600,7020,-9392,-710]),
    (1,![-7499,-9274,-3483,1166,-7106,335,-9859])]

theorem node570_44 : Proves book570 ![29,20,15,3,4,5,6,7,8,16,12] :=
  terminal (l := factor570_26) (by decide +kernel)

def factor570_27 : List (Row 7) :=
  [(1,![623,-2653,9939,-3298,1549,4190,130]),
    (1,![-7380,-1725,-272,-9204,6082,-8778,-2116]),
    (1,![-6716,-9484,-1051,2091,-7782,2314,-9771])]

theorem node570_45 : Proves book570 ![29,20,15,3,4,5,6,16,8,11,12] :=
  terminal (l := factor570_27) (by decide +kernel)

theorem node570_46 : Proves book570 ![29,20,15,3,4,5,6,7,8,11,12] := by
  refine divide (g := {9,7}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,20,15,3,4,5,6,7,8,11,12] : Fin 11 → Fin 39) 9 16 = ![29,20,15,3,4,5,6,7,8,16,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_44
  · have he : Function.update (![29,20,15,3,4,5,6,7,8,11,12] : Fin 11 → Fin 39) 7 16 = ![29,20,15,3,4,5,6,16,8,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_45

theorem node570_47 : Proves book570 ![29,20,15,3,4,5,6,7,8,11,10] := by
  refine divide (g := {9,10}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,20,15,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 9 12 = ![29,20,15,3,4,5,6,7,8,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_43
  · have he : Function.update (![29,20,15,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 10 12 = ![29,20,15,3,4,5,6,7,8,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_46

def factor570_28 : List (Row 7) :=
  [(1,![-87,-1440,311,1373,13,-1298,1419]),
    (1,![-178,-3331,9365,-2135,429,3156,-494]),
    (1,![-6609,-892,175,-9600,7020,-9392,-710]),
    (1,![-7499,-9274,-3483,1166,-7106,335,-9859])]

theorem node570_48 : Proves book570 ![31,20,15,3,4,5,6,7,8,16,29] :=
  terminal (l := factor570_28) (by decide +kernel)

def factor570_29 : List (Row 7) :=
  [(1,![623,-2653,9939,-3298,1549,4190,130]),
    (1,![-7380,-1725,-272,-9204,6082,-8778,-2116]),
    (1,![-6716,-9484,-1051,2091,-7782,2314,-9771])]

theorem node570_49 : Proves book570 ![28,20,15,3,4,5,6,31,8,16,29] :=
  terminal (l := factor570_29) (by decide +kernel)

theorem node570_50 : Proves book570 ![28,20,15,3,4,5,6,7,8,16,29] := by
  refine divide (g := {0,7}) (t := 31) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,20,15,3,4,5,6,7,8,16,29] : Fin 11 → Fin 39) 0 31 = ![31,20,15,3,4,5,6,7,8,16,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_48
  · have he : Function.update (![28,20,15,3,4,5,6,7,8,16,29] : Fin 11 → Fin 39) 7 31 = ![28,20,15,3,4,5,6,31,8,16,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_49

def factor570_30 : List (Row 7) :=
  [(1,![623,-2653,9939,-3298,1549,4190,130]),
    (1,![-7380,-1725,-272,-9204,6082,-8778,-2116]),
    (1,![-6716,-9484,-1051,2091,-7782,2314,-9771])]

theorem node570_51 : Proves book570 ![28,20,15,3,4,5,6,16,8,11,29] :=
  terminal (l := factor570_30) (by decide +kernel)

theorem node570_52 : Proves book570 ![28,20,15,3,4,5,6,7,8,11,29] := by
  refine divide (g := {9,7}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,20,15,3,4,5,6,7,8,11,29] : Fin 11 → Fin 39) 9 16 = ![28,20,15,3,4,5,6,7,8,16,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_50
  · have he : Function.update (![28,20,15,3,4,5,6,7,8,11,29] : Fin 11 → Fin 39) 7 16 = ![28,20,15,3,4,5,6,16,8,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_51

theorem node570_53 : Proves book570 ![28,20,15,3,4,5,6,7,8,11,10] := by
  refine divide (g := {0,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,20,15,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 0 29 = ![29,20,15,3,4,5,6,7,8,11,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_47
  · have he : Function.update (![28,20,15,3,4,5,6,7,8,11,10] : Fin 11 → Fin 39) 10 29 = ![28,20,15,3,4,5,6,7,8,11,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_52

def factor570_31 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3406,-9648,4805,1399,-743,-6584,3272]),
    (1,![1764,1805,7596,-7237,9309,996,3217]),
    (1,![-9233,1901,-4379,-6755,3571,-7457,-8883])]

theorem node570_54 : Proves book570 ![29,1,15,3,4,33,6,7,20,12,10] :=
  terminal (l := factor570_31) (by decide +kernel)

def factor570_32 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3407,-9648,4804,1400,-743,-6584,3272]),
    (1,![1764,1804,7596,-7236,9309,996,3218]),
    (1,![-9233,1901,-4379,-6755,3571,-7457,-8883])]

theorem node570_55 : Proves book570 ![33,1,15,3,4,18,6,7,20,12,10] :=
  terminal (l := factor570_32) (by decide +kernel)

def factor570_33 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![7629,7781,2282,-1226,4110,3820,3253]),
    (1,![-6381,4455,-425,-9904,5919,-1228,-5162]),
    (1,![-1020,-4423,9725,-601,6931,-9158,7921])]

theorem node570_56 : Proves book570 ![33,1,15,3,4,5,6,7,20,18,10] :=
  terminal (l := factor570_33) (by decide +kernel)

def factor570_34 : List (Row 7) :=
  [(1,![-1023,-632,-3816,960,-246,-2595,821]),
    (1,![5038,4644,17,138,5053,-1181,7553]),
    (1,![-1477,7719,-5049,-7574,4150,960,-6237]),
    (1,![-8447,-4291,7740,-6454,7559,-9535,1825])]

theorem node570_57 : Proves book570 ![33,1,15,3,4,5,6,18,20,12,10] :=
  terminal (l := factor570_34) (by decide +kernel)

theorem node570_58 : Proves book570 ![33,1,15,3,4,5,6,7,20,12,10] := by
  refine divide (g := {5,9,7}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![33,1,15,3,4,5,6,7,20,12,10] : Fin 11 → Fin 39) 5 18 = ![33,1,15,3,4,18,6,7,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_55
  · have he : Function.update (![33,1,15,3,4,5,6,7,20,12,10] : Fin 11 → Fin 39) 9 18 = ![33,1,15,3,4,5,6,7,20,18,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_56
  · have he : Function.update (![33,1,15,3,4,5,6,7,20,12,10] : Fin 11 → Fin 39) 7 18 = ![33,1,15,3,4,5,6,18,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_57

def factor570_35 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,-1]),
    (1,![-1023,-631,-3816,960,-246,-2595,821]),
    (1,![5038,4644,18,138,5053,-1181,7553]),
    (1,![-1477,7719,-5049,-7574,4150,960,-6237]),
    (1,![-8447,-4291,7740,-6454,7559,-9535,1825])]

theorem node570_59 : Proves book570 ![29,1,15,3,4,5,6,33,20,12,10] :=
  terminal (l := factor570_35) (by decide +kernel)

theorem node570_60 : Proves book570 ![29,1,15,3,4,5,6,7,20,12,10] := by
  refine divide (g := {5,0,7}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,12,10] : Fin 11 → Fin 39) 5 33 = ![29,1,15,3,4,33,6,7,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_54
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,12,10] : Fin 11 → Fin 39) 0 33 = ![33,1,15,3,4,5,6,7,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_58
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,12,10] : Fin 11 → Fin 39) 7 33 = ![29,1,15,3,4,5,6,33,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_59

def factor570_36 : List (Row 7) :=
  [(1,![0,1,1,-1,0,1,-1]),
    (1,![4305,9243,-3855,-818,3542,-1900,3935]),
    (1,![-4682,3298,-8968,-923,-3631,-1744,-9174]),
    (1,![-7714,-1910,2163,-9922,8615,-9660,560])]

theorem node570_61 : Proves book570 ![29,1,15,19,4,5,6,7,20,11,12] :=
  terminal (l := factor570_36) (by decide +kernel)

def factor570_37 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![0,0,1,-1,0,1,-1]),
    (1,![-6106,-9043,3520,303,-3304,-404,-4543]),
    (1,![1904,-3845,9057,-251,4589,-1113,8856]),
    (1,![-7684,1842,-2353,-9990,8245,-9928,-945])]

theorem node570_62 : Proves book570 ![29,1,15,3,19,5,6,7,20,11,12] :=
  terminal (l := factor570_37) (by decide +kernel)

def factor570_38 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3388,-9608,4818,1254,-602,-6403,3202]),
    (1,![1652,1950,7445,-7406,9395,981,3027]),
    (1,![-9260,1962,-4616,-6598,3365,-7616,-8975])]

theorem node570_63 : Proves book570 ![29,1,15,3,4,33,6,7,20,19,12] :=
  terminal (l := factor570_38) (by decide +kernel)

def factor570_39 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3388,-9608,4818,1255,-603,-6403,3202]),
    (1,![1652,1950,7446,-7406,9395,981,3027]),
    (1,![-9260,1962,-4616,-6599,3365,-7616,-8975])]

theorem node570_64 : Proves book570 ![33,1,15,3,4,18,6,7,20,19,12] :=
  terminal (l := factor570_39) (by decide +kernel)

def factor570_40 : List (Row 7) :=
  [(1,![0,0,1,-1,0,1,-1]),
    (1,![5560,8707,-3421,360,2230,-477,3730]),
    (1,![-4584,4201,-9160,-1059,-3414,-214,-9261]),
    (1,![-6931,2547,2086,-9935,9128,-9984,524])]

theorem node570_65 : Proves book570 ![33,1,15,3,4,5,6,7,20,19,18] :=
  terminal (l := factor570_40) (by decide +kernel)

def factor570_41 : List (Row 7) :=
  [(1,![-1159,-751,-4025,1185,-467,-2860,835]),
    (1,![4944,4506,-203,226,4820,-1367,7634]),
    (1,![-1132,8017,-5592,-7057,3844,861,-6211]),
    (1,![-8537,-3850,7242,-6979,7857,-9443,1549])]

theorem node570_66 : Proves book570 ![33,1,15,3,4,5,6,18,20,19,12] :=
  terminal (l := factor570_41) (by decide +kernel)

theorem node570_67 : Proves book570 ![33,1,15,3,4,5,6,7,20,19,12] := by
  refine divide (g := {5,10,7}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![33,1,15,3,4,5,6,7,20,19,12] : Fin 11 → Fin 39) 5 18 = ![33,1,15,3,4,18,6,7,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_64
  · have he : Function.update (![33,1,15,3,4,5,6,7,20,19,12] : Fin 11 → Fin 39) 10 18 = ![33,1,15,3,4,5,6,7,20,19,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_65
  · have he : Function.update (![33,1,15,3,4,5,6,7,20,19,12] : Fin 11 → Fin 39) 7 18 = ![33,1,15,3,4,5,6,18,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_66

def factor570_42 : List (Row 7) :=
  [(1,![-1159,-751,-4025,1185,-467,-2860,835]),
    (1,![4944,4506,-203,226,4820,-1367,7634]),
    (1,![-1132,8017,-5592,-7057,3844,861,-6211]),
    (1,![-8537,-3850,7242,-6979,7857,-9443,1549])]

theorem node570_68 : Proves book570 ![29,1,15,3,4,5,6,33,20,19,12] :=
  terminal (l := factor570_42) (by decide +kernel)

theorem node570_69 : Proves book570 ![29,1,15,3,4,5,6,7,20,19,12] := by
  refine divide (g := {5,0,7}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,19,12] : Fin 11 → Fin 39) 5 33 = ![29,1,15,3,4,33,6,7,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_63
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,19,12] : Fin 11 → Fin 39) 0 33 = ![33,1,15,3,4,5,6,7,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_67
  · have he : Function.update (![29,1,15,3,4,5,6,7,20,19,12] : Fin 11 → Fin 39) 7 33 = ![29,1,15,3,4,5,6,33,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_68

end

end QubitSettings.Seven.Census.Thirteen.Loss
