import QubitMeasurements.Seven.LossData59A

/-! Coefficient subdivision for 59A, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor59A_0 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![1033,-2307,265,-1794,-1096,2792,-1973]),
    (1,![-3886,-6468,-159,5076,-4236,-970,1873]),
    (1,![-3471,5050,-9778,7500,710,7731,-5307]),
    (1,![-8470,-5224,-2064,-3838,8962,-5609,-8024])]

theorem node59A_0 : Proves bank59A ![25,3,4,5,6,7,8,9,10,11,12] :=
  terminal (l := factor59A_0) (by decide +kernel)

def factor59A_1 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![27,-67,12,-47,-28,56,-46]),
    (1,![-3456,-7720,941,5386,-4922,-2055,4464]),
    (1,![-5609,227,-9928,6970,580,5443,-7120]),
    (1,![-7520,-6349,717,-4729,8683,-8131,-5416])]

theorem node59A_1 : Proves bank59A ![14,3,4,5,6,35,8,9,10,25,12] :=
  terminal (l := factor59A_1) (by decide +kernel)

def factor59A_2 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,1,-1]),
    (1,![3360,7223,-694,-5549,4828,2010,-4705]),
    (1,![-6151,-143,-9833,6507,1271,4713,-7516]),
    (1,![-7130,-6912,1668,-5179,8662,-8585,-4618])]

theorem node59A_2 : Proves bank59A ![14,3,4,5,6,36,8,9,35,25,12] :=
  terminal (l := factor59A_2) (by decide +kernel)

def factor59A_3 : List (Row 7) :=
  [(1,![1,-3,1,-2,-2,3,-2]),
    (1,![3823,6372,-263,-4533,5074,1681,-4628]),
    (1,![-8110,-1996,-7903,4200,3623,1134,-8728]),
    (1,![-4425,-7441,6118,-7859,7816,-9790,-1537])]

theorem node59A_3 : Proves bank59A ![14,3,4,5,6,7,8,9,36,25,12] :=
  terminal (l := factor59A_3) (by decide +kernel)

theorem node59A_4 : Proves bank59A ![14,3,4,5,6,7,8,9,35,25,12] := by
  refine divide (g := {5,8}) (t := 36) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![14,3,4,5,6,7,8,9,35,25,12] : Fin 11 → Fin 38) 5 36 = ![14,3,4,5,6,36,8,9,35,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_2
  · have he : Function.update (![14,3,4,5,6,7,8,9,35,25,12] : Fin 11 → Fin 38) 8 36 = ![14,3,4,5,6,7,8,9,36,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_3

theorem node59A_5 : Proves bank59A ![14,3,4,5,6,7,8,9,10,25,12] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![14,3,4,5,6,7,8,9,10,25,12] : Fin 11 → Fin 38) 5 35 = ![14,3,4,5,6,35,8,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_1
  · have he : Function.update (![14,3,4,5,6,7,8,9,10,25,12] : Fin 11 → Fin 38) 8 35 = ![14,3,4,5,6,7,8,9,35,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_4

def factor59A_4 : List (Row 7) :=
  [(1,![26,-65,12,-46,-28,54,-45]),
    (1,![-3456,-7720,941,5386,-4922,-2055,4464]),
    (1,![-5609,227,-9928,6970,580,5443,-7120]),
    (1,![-7520,-6349,717,-4729,8683,-8131,-5416])]

theorem node59A_6 : Proves bank59A ![29,3,4,5,6,35,14,9,10,25,12] :=
  terminal (l := factor59A_4) (by decide +kernel)

def factor59A_5 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![3360,7223,-694,-5549,4828,2010,-4705]),
    (1,![-6152,-143,-9833,6507,1271,4713,-7516]),
    (1,![-7130,-6912,1668,-5180,8662,-8585,-4618])]

theorem node59A_7 : Proves bank59A ![29,3,4,5,6,36,14,9,35,25,12] :=
  terminal (l := factor59A_5) (by decide +kernel)

def factor59A_6 : List (Row 7) :=
  [(1,![1,-2,0,-1,-1,2,-1]),
    (1,![3823,6372,-263,-4533,5074,1681,-4628]),
    (1,![-8110,-1996,-7903,4200,3623,1134,-8728]),
    (1,![-4425,-7441,6118,-7859,7816,-9790,-1537])]

theorem node59A_8 : Proves bank59A ![29,3,4,5,6,7,14,9,36,25,12] :=
  terminal (l := factor59A_6) (by decide +kernel)

theorem node59A_9 : Proves bank59A ![29,3,4,5,6,7,14,9,35,25,12] := by
  refine divide (g := {5,8}) (t := 36) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,3,4,5,6,7,14,9,35,25,12] : Fin 11 → Fin 38) 5 36 = ![29,3,4,5,6,36,14,9,35,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_7
  · have he : Function.update (![29,3,4,5,6,7,14,9,35,25,12] : Fin 11 → Fin 38) 8 36 = ![29,3,4,5,6,7,14,9,36,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_8

theorem node59A_10 : Proves bank59A ![29,3,4,5,6,7,14,9,10,25,12] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![29,3,4,5,6,7,14,9,10,25,12] : Fin 11 → Fin 38) 5 35 = ![29,3,4,5,6,35,14,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_6
  · have he : Function.update (![29,3,4,5,6,7,14,9,10,25,12] : Fin 11 → Fin 38) 8 35 = ![29,3,4,5,6,7,14,9,35,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_9

def factor59A_7 : List (Row 7) :=
  [(1,![1,-1,0,-1,-1,1,-1]),
    (1,![-4078,-8986,3734,2779,-5306,-3697,4636]),
    (1,![-8779,-4317,-4001,-819,6462,-4434,-8517]),
    (1,![-2503,-758,-8368,9569,-5482,8163,-2434])]

theorem node59A_11 : Proves bank59A ![13,3,4,5,6,35,14,9,10,29,12] :=
  terminal (l := factor59A_7) (by decide +kernel)

def factor59A_8 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-4,10,-2,7,4,-8,6]),
    (1,![-3147,-7775,1746,4879,-4958,-2652,5305]),
    (1,![-6208,-1491,-9779,7195,-32,4983,-6805]),
    (1,![-7177,-6107,1136,-4938,8682,-8252,-5051])]

theorem node59A_12 : Proves bank59A ![33,3,4,5,6,36,14,9,35,29,12] :=
  terminal (l := factor59A_8) (by decide +kernel)

def factor59A_9 : List (Row 7) :=
  [(1,![0,1,0,0,0,-1,0]),
    (1,![3823,6372,-263,-4533,5074,1681,-4628]),
    (1,![-8110,-1996,-7903,4200,3623,1134,-8728]),
    (1,![-4425,-7441,6118,-7859,7816,-9790,-1537])]

theorem node59A_13 : Proves bank59A ![33,3,4,5,6,7,14,9,36,29,12] :=
  terminal (l := factor59A_9) (by decide +kernel)

theorem node59A_14 : Proves bank59A ![33,3,4,5,6,7,14,9,35,29,12] := by
  refine divide (g := {5,8}) (t := 36) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![33,3,4,5,6,7,14,9,35,29,12] : Fin 11 → Fin 38) 5 36 = ![33,3,4,5,6,36,14,9,35,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_12
  · have he : Function.update (![33,3,4,5,6,7,14,9,35,29,12] : Fin 11 → Fin 38) 8 36 = ![33,3,4,5,6,7,14,9,36,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_13

def factor59A_10 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,1]),
    (1,![3360,7492,-286,-2102,5421,-2064,683]),
    (1,![-5211,3619,-9972,8747,1108,-12,-140]),
    (1,![-7843,-5544,-663,-4362,8327,-9783,-9974])]

theorem node59A_15 : Proves bank59A ![13,3,16,5,18,7,14,9,35,33,12] :=
  terminal (l := factor59A_10) (by decide +kernel)

def factor59A_11 : List (Row 7) :=
  [(1,![1,-2,0,-1,-1,2,-2]),
    (1,![-9378,-6689,-3997,5670,-2261,-2334,-1597]),
    (1,![-2173,3286,-3667,-2035,8553,-1020,-9670]),
    (1,![-2704,-6666,8400,-7981,4659,-9669,1978])]

theorem node59A_16 : Proves bank59A ![13,3,18,5,6,7,14,9,35,33,12] :=
  terminal (l := factor59A_11) (by decide +kernel)

theorem node59A_17 : Proves bank59A ![13,3,16,5,6,7,14,9,35,33,12] := by
  refine divide (g := {4,2}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,16,5,6,7,14,9,35,33,12] : Fin 11 → Fin 38) 4 18 = ![13,3,16,5,18,7,14,9,35,33,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_15
  · have he : Function.update (![13,3,16,5,6,7,14,9,35,33,12] : Fin 11 → Fin 38) 2 18 = ![13,3,18,5,6,7,14,9,35,33,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_16

def factor59A_12 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-1,1,-1,2,1,-2,1]),
    (1,![-3785,-8470,4952,1614,-4721,-4883,5050]),
    (1,![-7948,-4042,-2694,-2329,6755,-5275,-8136]),
    (1,![-4739,-3447,-8257,9588,-5661,6949,-2873])]

theorem node59A_18 : Proves bank59A ![13,3,4,5,6,20,16,9,35,33,12] :=
  terminal (l := factor59A_12) (by decide +kernel)

def factor59A_13 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,-1]),
    (1,![3360,7492,-286,-2102,5421,-2064,683]),
    (1,![-5211,3619,-9972,8747,1108,-12,-140]),
    (1,![-7843,-5544,-663,-4362,8327,-9783,-9974])]

theorem node59A_19 : Proves bank59A ![13,3,4,5,18,7,16,9,35,33,20] :=
  terminal (l := factor59A_13) (by decide +kernel)

def factor59A_14 : List (Row 7) :=
  [(1,![-2708,-3914,1898,2045,-5793,-3522,4036]),
    (1,![-9617,-7160,-5007,1570,1248,1167,-9028]),
    (1,![-373,-5777,8443,-9660,8053,-9284,-1471])]

theorem node59A_20 : Proves bank59A ![15,3,4,5,6,7,18,9,35,33,20] :=
  terminal (l := factor59A_14) (by decide +kernel)

def factor59A_15 : List (Row 7) :=
  [(1,![1,0,0,0,0,1,-1]),
    (1,![662,-5167,4037,-2292,-5416,2870,347]),
    (1,![-8743,-5415,-7205,5719,-3333,1353,-5585]),
    (1,![-4804,-6629,5635,-7874,7715,-9481,-8285])]

theorem node59A_21 : Proves bank59A ![13,3,15,5,17,7,18,9,35,33,20] :=
  terminal (l := factor59A_15) (by decide +kernel)

def factor59A_16 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-4,8,-3,7,6,-9,8]),
    (1,![3738,-1508,4394,426,-6819,729,9937]),
    (1,![-9142,-8310,-2082,4410,-4248,-2503,178]),
    (1,![-1551,-5351,8736,-8963,5951,-9652,1084])]

theorem node59A_22 : Proves bank59A ![13,3,17,5,6,7,18,9,35,33,20] :=
  terminal (l := factor59A_16) (by decide +kernel)

theorem node59A_23 : Proves bank59A ![13,3,15,5,6,7,18,9,35,33,20] := by
  refine divide (g := {4,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,15,5,6,7,18,9,35,33,20] : Fin 11 → Fin 38) 4 17 = ![13,3,15,5,17,7,18,9,35,33,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_21
  · have he : Function.update (![13,3,15,5,6,7,18,9,35,33,20] : Fin 11 → Fin 38) 2 17 = ![13,3,17,5,6,7,18,9,35,33,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_22

theorem node59A_24 : Proves bank59A ![13,3,4,5,6,7,18,9,35,33,20] := by
  refine divide (g := {0,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,18,9,35,33,20] : Fin 11 → Fin 38) 0 15 = ![15,3,4,5,6,7,18,9,35,33,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_20
  · have he : Function.update (![13,3,4,5,6,7,18,9,35,33,20] : Fin 11 → Fin 38) 2 15 = ![13,3,15,5,6,7,18,9,35,33,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_23

theorem node59A_25 : Proves bank59A ![13,3,4,5,6,7,16,9,35,33,20] := by
  refine divide (g := {4,6}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,16,9,35,33,20] : Fin 11 → Fin 38) 4 18 = ![13,3,4,5,18,7,16,9,35,33,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_19
  · have he : Function.update (![13,3,4,5,6,7,16,9,35,33,20] : Fin 11 → Fin 38) 6 18 = ![13,3,4,5,6,7,18,9,35,33,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_24

theorem node59A_26 : Proves bank59A ![13,3,4,5,6,7,16,9,35,33,12] := by
  refine divide (g := {5,10}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,16,9,35,33,12] : Fin 11 → Fin 38) 5 20 = ![13,3,4,5,6,20,16,9,35,33,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_18
  · have he : Function.update (![13,3,4,5,6,7,16,9,35,33,12] : Fin 11 → Fin 38) 10 20 = ![13,3,4,5,6,7,16,9,35,33,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_25

theorem node59A_27 : Proves bank59A ![13,3,4,5,6,7,14,9,35,33,12] := by
  refine divide (g := {2,6}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,14,9,35,33,12] : Fin 11 → Fin 38) 2 16 = ![13,3,16,5,6,7,14,9,35,33,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_17
  · have he : Function.update (![13,3,4,5,6,7,14,9,35,33,12] : Fin 11 → Fin 38) 6 16 = ![13,3,4,5,6,7,16,9,35,33,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_26

theorem node59A_28 : Proves bank59A ![13,3,4,5,6,7,14,9,35,29,12] := by
  refine divide (g := {0,9}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,14,9,35,29,12] : Fin 11 → Fin 38) 0 33 = ![33,3,4,5,6,7,14,9,35,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_14
  · have he : Function.update (![13,3,4,5,6,7,14,9,35,29,12] : Fin 11 → Fin 38) 9 33 = ![13,3,4,5,6,7,14,9,35,33,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_27

theorem node59A_29 : Proves bank59A ![13,3,4,5,6,7,14,9,10,29,12] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,14,9,10,29,12] : Fin 11 → Fin 38) 5 35 = ![13,3,4,5,6,35,14,9,10,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_11
  · have he : Function.update (![13,3,4,5,6,7,14,9,10,29,12] : Fin 11 → Fin 38) 8 35 = ![13,3,4,5,6,7,14,9,35,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_28

theorem node59A_30 : Proves bank59A ![13,3,4,5,6,7,14,9,10,25,12] := by
  refine divide (g := {0,9}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,14,9,10,25,12] : Fin 11 → Fin 38) 0 29 = ![29,3,4,5,6,7,14,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_10
  · have he : Function.update (![13,3,4,5,6,7,14,9,10,25,12] : Fin 11 → Fin 38) 9 29 = ![13,3,4,5,6,7,14,9,10,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_29

theorem node59A_31 : Proves bank59A ![13,3,4,5,6,7,8,9,10,25,12] := by
  refine divide (g := {0,6}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,8,9,10,25,12] : Fin 11 → Fin 38) 0 14 = ![14,3,4,5,6,7,8,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_5
  · have he : Function.update (![13,3,4,5,6,7,8,9,10,25,12] : Fin 11 → Fin 38) 6 14 = ![13,3,4,5,6,7,14,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_30

theorem node59A_32 : Proves bank59A ![13,3,4,5,6,7,8,9,10,11,12] := by
  refine divide (g := {0,9}) (t := 25) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![13,3,4,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 0 25 = ![25,3,4,5,6,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_0
  · have he : Function.update (![13,3,4,5,6,7,8,9,10,11,12] : Fin 11 → Fin 38) 9 25 = ![13,3,4,5,6,7,8,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_31

def factor59A_17 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-6829,-4821,-1684,6041,-6923,-3190,1639]),
    (1,![-7047,-5984,-1974,-3026,7118,-843,-9415]),
    (1,![-1915,6395,-9655,7370,1169,9438,-2937])]

theorem node59A_33 : Proves bank59A ![24,3,4,5,6,7,25,9,10,11,12] :=
  terminal (l := factor59A_17) (by decide +kernel)

def factor59A_18 : List (Row 7) :=
  [(1,![0,0,0,0,1,-1,0]),
    (1,![-6829,-4821,-1683,6040,-6923,-3190,1639]),
    (1,![-7047,-5984,-1975,-3026,7118,-843,-9415]),
    (1,![-1915,6395,-9655,7370,1169,9438,-2937])]

theorem node59A_34 : Proves bank59A ![24,3,4,5,6,7,29,9,10,25,12] :=
  terminal (l := factor59A_18) (by decide +kernel)

def factor59A_19 : List (Row 7) :=
  [(1,![-6829,-4821,-1684,6041,-6923,-3190,1639]),
    (1,![-7047,-5984,-1974,-3026,7118,-843,-9415]),
    (1,![-1915,6395,-9655,7370,1169,9438,-2937])]

theorem node59A_35 : Proves bank59A ![24,3,4,5,6,7,28,9,10,29,12] :=
  terminal (l := factor59A_19) (by decide +kernel)

def factor59A_20 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-6897,-4859,-1697,6028,-7022,-3210,1624]),
    (1,![-7008,-5907,-2035,-2959,7040,-665,-9457]),
    (1,![-1811,6438,-9640,7407,1044,9445,-2810])]

theorem node59A_36 : Proves bank59A ![28,3,4,5,6,7,33,9,10,29,37] :=
  terminal (l := factor59A_20) (by decide +kernel)

def factor59A_21 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![-6897,-4859,-1697,6028,-7022,-3210,1624]),
    (1,![-7008,-5908,-2035,-2959,7040,-665,-9457]),
    (1,![-1811,6438,-9640,7407,1044,9445,-2810])]

theorem node59A_37 : Proves bank59A ![28,3,4,5,6,7,32,9,10,33,37] :=
  terminal (l := factor59A_21) (by decide +kernel)

def factor59A_22 : List (Row 7) :=
  [(1,![0,1,0,1,0,-1,1]),
    (1,![-3785,-8470,4952,1614,-4721,-4883,5050]),
    (1,![-7948,-4042,-2694,-2329,6755,-5275,-8136]),
    (1,![-4739,-3447,-8257,9588,-5661,6949,-2873])]

theorem node59A_38 : Proves bank59A ![32,3,4,5,6,35,13,9,10,33,37] :=
  terminal (l := factor59A_22) (by decide +kernel)

def factor59A_23 : List (Row 7) :=
  [(1,![-2693,-3825,1974,2056,-5848,-3686,4316]),
    (1,![-9628,-7412,-4633,1306,1039,866,-8932]),
    (1,![-36,-5512,8637,-9697,8042,-9253,-1246])]

theorem node59A_39 : Proves bank59A ![32,3,4,5,6,7,15,9,35,33,37] :=
  terminal (l := factor59A_23) (by decide +kernel)

def factor59A_24 : List (Row 7) :=
  [(1,![872,-4918,4203,-2374,-5320,2841,602]),
    (1,![-8990,-5944,-6700,5261,-3604,1264,-5826]),
    (1,![-4287,-6359,6116,-8164,7660,-9502,-8103])]

theorem node59A_40 : Proves bank59A ![32,3,15,5,17,7,13,9,35,33,37] :=
  terminal (l := factor59A_24) (by decide +kernel)

def factor59A_25 : List (Row 7) :=
  [(1,![-513,5239,-3018,2074,8282,-2661,-1092]),
    (1,![-9312,-8508,464,-1665,2537,-6267,-6368]),
    (1,![-3604,367,-9520,9638,-4992,7322,-7630])]

theorem node59A_41 : Proves bank59A ![32,19,17,5,6,7,13,9,35,33,37] :=
  terminal (l := factor59A_25) (by decide +kernel)

def factor59A_26 : List (Row 7) :=
  [(1,![0,-1,0,0,0,1,-1]),
    (1,![-8168,-2752,-4386,2194,3993,-3388,-7079]),
    (1,![5142,6068,1367,-6624,8947,-416,-5945]),
    (1,![-2610,-7454,8880,-7160,1991,-9397,3808])]

theorem node59A_42 : Proves bank59A ![32,3,19,5,6,7,13,9,35,33,37] :=
  terminal (l := factor59A_26) (by decide +kernel)

theorem node59A_43 : Proves bank59A ![32,3,17,5,6,7,13,9,35,33,37] := by
  refine divide (g := {1,2}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![32,3,17,5,6,7,13,9,35,33,37] : Fin 11 → Fin 38) 1 19 = ![32,19,17,5,6,7,13,9,35,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_41
  · have he : Function.update (![32,3,17,5,6,7,13,9,35,33,37] : Fin 11 → Fin 38) 2 19 = ![32,3,19,5,6,7,13,9,35,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_42

end

end QubitSettings.Seven.Census.Thirteen.Loss
