import QubitMeasurements.Seven.LossTree67Part0

/-! Coefficient subdivision for 67, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor67_5 : List (Row 7) :=
  [(1,![-1,0,-1,0,0,0,0]),
    (1,![3988,3299,-2785,6607,-300,-4794,3733]),
    (1,![-3149,-8069,-1326,7363,-8146,4770,1944]),
    (1,![-8610,-4896,9510,1446,5788,-7364,9069])]

theorem node67_7 : Proves book67 ![0,1,2,3,4,5,6,7,19,22] :=
  terminal (l := factor67_5) (by decide +kernel)

def factor67_6 : List (Row 7) :=
  [(1,![-7261,-3644,657,-4971,1909,2424,-7131]),
    (1,![-3681,-8418,-582,8638,-6617,1291,642]),
    (1,![-5804,-3976,9959,793,7248,-9613,6979])]

theorem node67_8 : Proves book67 ![22,1,2,3,4,5,6,17,19,15] :=
  terminal (l := factor67_6) (by decide +kernel)

def factor67_7 : List (Row 7) :=
  [(1,![-1,0,-1,0,0,0,-1]),
    (1,![4103,3275,-2732,6603,-342,-4699,3824]),
    (1,![-3270,-8142,-1227,7380,-8053,4719,1939]),
    (1,![-8511,-4791,9539,1380,5916,-7457,9032])]

theorem node67_9 : Proves book67 ![22,1,2,3,4,5,6,7,19,17] :=
  terminal (l := factor67_7) (by decide +kernel)

def factor67_8 : List (Row 7) :=
  [(1,![-1,0,-1,0,0,-1,0]),
    (1,![5142,1219,-2341,8237,-3258,-2301,5107]),
    (1,![-8299,-9923,2951,5634,-4135,1782,1155]),
    (1,![-2154,-57,9261,-606,8500,-9565,8517])]

theorem node67_10 : Proves book67 ![22,1,2,3,4,17,6,7,19,15] :=
  terminal (l := factor67_8) (by decide +kernel)

theorem node67_11 : Proves book67 ![22,1,2,3,4,5,6,7,19,15] := by
  refine divide (g := {7,9,5}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,1,2,3,4,5,6,7,19,15] : Fin 10 → Fin 25) 7 17 = ![22,1,2,3,4,5,6,17,19,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_8
  · have he : Function.update (![22,1,2,3,4,5,6,7,19,15] : Fin 10 → Fin 25) 9 17 = ![22,1,2,3,4,5,6,7,19,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_9
  · have he : Function.update (![22,1,2,3,4,5,6,7,19,15] : Fin 10 → Fin 25) 5 17 = ![22,1,2,3,4,17,6,7,19,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_10

theorem node67_12 : Proves book67 ![0,1,2,3,4,5,6,7,19,15] := by
  refine divide (g := {9,0}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,19,15] : Fin 10 → Fin 25) 9 22 = ![0,1,2,3,4,5,6,7,19,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_7
  · have he : Function.update (![0,1,2,3,4,5,6,7,19,15] : Fin 10 → Fin 25) 0 22 = ![22,1,2,3,4,5,6,7,19,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_11

def factor67_9 : List (Row 7) :=
  [(1,![0,0,-1,0,0,-1,0]),
    (1,![-7261,-3644,657,-4971,1909,2424,-7131]),
    (1,![-3681,-8418,-582,8638,-6617,1291,642]),
    (1,![-5804,-3976,9959,793,7248,-9613,6979])]

theorem node67_13 : Proves book67 ![19,1,2,3,4,5,6,13,11,15] :=
  terminal (l := factor67_9) (by decide +kernel)

def factor67_10 : List (Row 7) :=
  [(1,![-7261,-3644,657,-4971,1909,2424,-7131]),
    (1,![-3681,-8418,-582,8638,-6617,1291,642]),
    (1,![-5804,-3976,9959,793,7248,-9613,6979])]

theorem node67_14 : Proves book67 ![19,1,2,3,4,5,6,17,13,15] :=
  terminal (l := factor67_10) (by decide +kernel)

def factor67_11 : List (Row 7) :=
  [(1,![-1,0,-1,0,0,0,-1]),
    (1,![4103,3275,-2732,6603,-342,-4699,3824]),
    (1,![-3270,-8142,-1227,7380,-8053,4719,1939]),
    (1,![-8511,-4791,9539,1380,5916,-7457,9032])]

theorem node67_15 : Proves book67 ![19,1,2,3,4,5,6,7,13,17] :=
  terminal (l := factor67_11) (by decide +kernel)

def factor67_12 : List (Row 7) :=
  [(1,![5142,1219,-2341,8237,-3258,-2301,5107]),
    (1,![-8299,-9923,2951,5634,-4135,1782,1155]),
    (1,![-2154,-57,9261,-606,8500,-9565,8517])]

theorem node67_16 : Proves book67 ![19,1,2,3,4,17,6,7,13,15] :=
  terminal (l := factor67_12) (by decide +kernel)

theorem node67_17 : Proves book67 ![19,1,2,3,4,5,6,7,13,15] := by
  refine divide (g := {7,9,5}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![19,1,2,3,4,5,6,7,13,15] : Fin 10 → Fin 25) 7 17 = ![19,1,2,3,4,5,6,17,13,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_14
  · have he : Function.update (![19,1,2,3,4,5,6,7,13,15] : Fin 10 → Fin 25) 9 17 = ![19,1,2,3,4,5,6,7,13,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_15
  · have he : Function.update (![19,1,2,3,4,5,6,7,13,15] : Fin 10 → Fin 25) 5 17 = ![19,1,2,3,4,17,6,7,13,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_16

def factor67_13 : List (Row 7) :=
  [(1,![5142,1219,-2341,8237,-3258,-2301,5107]),
    (1,![-8299,-9923,2951,5634,-4135,1782,1155]),
    (1,![-2154,-57,9261,-606,8500,-9565,8517])]

theorem node67_18 : Proves book67 ![19,1,2,3,4,13,6,7,11,15] :=
  terminal (l := factor67_13) (by decide +kernel)

theorem node67_19 : Proves book67 ![19,1,2,3,4,5,6,7,11,15] := by
  refine divide (g := {7,8,5}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![19,1,2,3,4,5,6,7,11,15] : Fin 10 → Fin 25) 7 13 = ![19,1,2,3,4,5,6,13,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_13
  · have he : Function.update (![19,1,2,3,4,5,6,7,11,15] : Fin 10 → Fin 25) 8 13 = ![19,1,2,3,4,5,6,7,13,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_17
  · have he : Function.update (![19,1,2,3,4,5,6,7,11,15] : Fin 10 → Fin 25) 5 13 = ![19,1,2,3,4,13,6,7,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_18

theorem node67_20 : Proves book67 ![0,1,2,3,4,5,6,7,11,15] := by
  refine divide (g := {8,0}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,11,15] : Fin 10 → Fin 25) 8 19 = ![0,1,2,3,4,5,6,7,19,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_12
  · have he : Function.update (![0,1,2,3,4,5,6,7,11,15] : Fin 10 → Fin 25) 0 19 = ![19,1,2,3,4,5,6,7,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_19

theorem node67_21 : Proves book67 ![0,1,2,3,4,5,6,7,11,9] := by
  refine divide (g := {0,9}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 0 15 = ![15,1,2,3,4,5,6,7,11,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_6
  · have he : Function.update (![0,1,2,3,4,5,6,7,11,9] : Fin 10 → Fin 25) 9 15 = ![0,1,2,3,4,5,6,7,11,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_20

def factor67_14 : List (Row 7) :=
  [(1,![317,-2769,2002,-875,-9,687,486]),
    (1,![-5424,895,220,-7421,5586,-123,-5358]),
    (1,![-7163,-4916,-634,6262,3851,-8001,1928]),
    (1,![-4375,-8205,-9772,2215,-7343,5955,-8204])]

theorem node67_22 : Proves book67 ![16,12,2,3,4,5,6,7,8,9] :=
  terminal (l := factor67_14) (by decide +kernel)

def factor67_15 : List (Row 7) :=
  [(1,![-1,0,-1,0,0,-1,0]),
    (1,![-4361,-716,3006,-8415,4127,1025,-3957]),
    (1,![-7409,-7102,5136,5245,556,-3250,1935]),
    (1,![-5103,-7001,-8034,1278,-9090,9399,-8975])]

theorem node67_23 : Proves book67 ![16,11,2,3,4,13,6,7,12,9] :=
  terminal (l := factor67_15) (by decide +kernel)

def factor67_16 : List (Row 7) :=
  [(1,![460,-3200,2662,-1291,-290,1243,502]),
    (1,![-5817,649,62,-7232,5358,-404,-5376]),
    (1,![-7478,-6515,-240,6582,2521,-6659,1460]),
    (1,![-3161,-6845,-9634,1632,-8051,7343,-8287])]

theorem node67_24 : Proves book67 ![16,13,2,3,4,5,6,7,12,9] :=
  terminal (l := factor67_16) (by decide +kernel)

def factor67_17 : List (Row 7) :=
  [(1,![0,1,-1,0,0,-1,0]),
    (1,![6584,349,28,7704,-5260,-104,6186]),
    (1,![-7438,-9974,-228,6369,-1877,-2318,-1088]),
    (1,![-1134,590,9995,190,8293,-9725,7779])]

theorem node67_25 : Proves book67 ![16,11,2,3,4,5,6,13,12,9] :=
  terminal (l := factor67_17) (by decide +kernel)

theorem node67_26 : Proves book67 ![16,11,2,3,4,5,6,7,12,9] := by
  refine divide (g := {5,1,7}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![16,11,2,3,4,5,6,7,12,9] : Fin 10 → Fin 25) 5 13 = ![16,11,2,3,4,13,6,7,12,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_23
  · have he : Function.update (![16,11,2,3,4,5,6,7,12,9] : Fin 10 → Fin 25) 1 13 = ![16,13,2,3,4,5,6,7,12,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_24
  · have he : Function.update (![16,11,2,3,4,5,6,7,12,9] : Fin 10 → Fin 25) 7 13 = ![16,11,2,3,4,5,6,13,12,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_25

theorem node67_27 : Proves book67 ![16,11,2,3,4,5,6,7,8,9] := by
  refine divide (g := {1,8}) (t := 12) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![16,11,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 1 12 = ![16,12,2,3,4,5,6,7,8,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_22
  · have he : Function.update (![16,11,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 8 12 = ![16,11,2,3,4,5,6,7,12,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_26

def factor67_18 : List (Row 7) :=
  [(1,![0,0,1,0,0,1,0]),
    (1,![-4361,-716,3006,-8415,4127,1025,-3957]),
    (1,![-7409,-7102,5136,5245,556,-3250,1935]),
    (1,![-5103,-7001,-8034,1278,-9090,9399,-8975])]

theorem node67_28 : Proves book67 ![15,11,2,3,4,17,6,7,16,9] :=
  terminal (l := factor67_18) (by decide +kernel)

def factor67_19 : List (Row 7) :=
  [(1,![-1,1,-1,0,1,-1,-1]),
    (1,![-4361,-716,3006,-8415,4127,1025,-3957]),
    (1,![-7409,-7102,5136,5245,556,-3250,1935]),
    (1,![-5103,-7001,-8034,1278,-9090,9399,-8975])]

theorem node67_29 : Proves book67 ![17,11,2,3,4,13,6,7,16,9] :=
  terminal (l := factor67_19) (by decide +kernel)

def factor67_20 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![460,-3200,2662,-1291,-290,1243,502]),
    (1,![-5817,649,62,-7232,5358,-404,-5376]),
    (1,![-7478,-6515,-240,6582,2521,-6659,1460]),
    (1,![-3161,-6845,-9634,1632,-8051,7343,-8287])]

theorem node67_30 : Proves book67 ![17,13,2,3,4,5,6,7,16,9] :=
  terminal (l := factor67_20) (by decide +kernel)

def factor67_21 : List (Row 7) :=
  [(1,![0,-1,1,0,0,1,0]),
    (1,![6584,349,28,7704,-5260,-104,6186]),
    (1,![-7438,-9974,-228,6369,-1877,-2318,-1088]),
    (1,![-1134,590,9995,190,8293,-9725,7779])]

theorem node67_31 : Proves book67 ![17,11,2,3,4,5,6,13,16,9] :=
  terminal (l := factor67_21) (by decide +kernel)

theorem node67_32 : Proves book67 ![17,11,2,3,4,5,6,7,16,9] := by
  refine divide (g := {5,1,7}) (t := 13) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![17,11,2,3,4,5,6,7,16,9] : Fin 10 → Fin 25) 5 13 = ![17,11,2,3,4,13,6,7,16,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_29
  · have he : Function.update (![17,11,2,3,4,5,6,7,16,9] : Fin 10 → Fin 25) 1 13 = ![17,13,2,3,4,5,6,7,16,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_30
  · have he : Function.update (![17,11,2,3,4,5,6,7,16,9] : Fin 10 → Fin 25) 7 13 = ![17,11,2,3,4,5,6,13,16,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_31

def factor67_22 : List (Row 7) :=
  [(1,![0,-1,1,0,0,1,0]),
    (1,![6584,349,28,7704,-5260,-104,6186]),
    (1,![-7438,-9974,-228,6369,-1877,-2318,-1088]),
    (1,![-1134,590,9995,190,8293,-9725,7779])]

theorem node67_33 : Proves book67 ![15,11,2,3,4,5,6,17,16,9] :=
  terminal (l := factor67_22) (by decide +kernel)

theorem node67_34 : Proves book67 ![15,11,2,3,4,5,6,7,16,9] := by
  refine divide (g := {5,0,7}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![15,11,2,3,4,5,6,7,16,9] : Fin 10 → Fin 25) 5 17 = ![15,11,2,3,4,17,6,7,16,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_28
  · have he : Function.update (![15,11,2,3,4,5,6,7,16,9] : Fin 10 → Fin 25) 0 17 = ![17,11,2,3,4,5,6,7,16,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_32
  · have he : Function.update (![15,11,2,3,4,5,6,7,16,9] : Fin 10 → Fin 25) 7 17 = ![15,11,2,3,4,5,6,17,16,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_33

end

end QubitSettings.Seven.Census.Thirteen.Loss
