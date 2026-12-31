import QubitMeasurements.Seven.LossData65

/-! Coefficient subdivision for 65, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor65_0 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![3520,-224,-2423,-2101,-2544,9731,-3223]),
    (1,![1516,-5915,6502,6785,-9629,2229,7087]),
    (1,![9235,8059,7200,-7038,892,-571,6275])]

theorem node65_0 : Proves bank65 ![1,17,16,18,5,19,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_0) (by decide +kernel)

def factor65_1 : List (Row 7) :=
  [(1,![-4100,3450,410,3717,4381,-9976,2661]),
    (1,![1733,5799,-3973,-8460,8934,292,-6037]),
    (1,![-8952,-7377,-9165,3818,969,596,-7512])]

theorem node65_1 : Proves bank65 ![1,17,16,18,5,6,7,8,9,10,11,12,19,14,15] :=
  terminal (l := factor65_1) (by decide +kernel)

theorem node65_2 : Proves bank65 ![1,17,16,18,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {5,12}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,16,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 5 19 = ![1,17,16,18,5,19,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_0
  · have he : Function.update (![1,17,16,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 19 = ![1,17,16,18,5,6,7,8,9,10,11,12,19,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_1

def factor65_2 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![-4059,-951,3300,2990,1862,-9043,4016]),
    (1,![562,-7443,2406,8359,-9491,4265,4608]),
    (1,![-9120,-6607,-9126,4599,2531,-14,-7912])]

theorem node65_3 : Proves bank65 ![1,17,3,18,5,19,7,8,9,16,11,12,13,14,15] :=
  terminal (l := factor65_2) (by decide +kernel)

def factor65_3 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-4966,2441,1819,5351,3101,-9719,4073]),
    (1,![1039,6974,-973,-8109,8788,-2346,-4113]),
    (1,![-8615,-6735,-9783,2361,3622,-81,-8152])]

theorem node65_4 : Proves bank65 ![1,17,3,18,5,6,7,8,9,16,11,12,19,14,15] :=
  terminal (l := factor65_3) (by decide +kernel)

theorem node65_5 : Proves bank65 ![1,17,3,18,5,6,7,8,9,16,11,12,13,14,15] := by
  refine divide (g := {5,12}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,3,18,5,6,7,8,9,16,11,12,13,14,15] : Fin 15 → Fin 24) 5 19 = ![1,17,3,18,5,19,7,8,9,16,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_3
  · have he : Function.update (![1,17,3,18,5,6,7,8,9,16,11,12,13,14,15] : Fin 15 → Fin 24) 12 19 = ![1,17,3,18,5,6,7,8,9,16,11,12,19,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_4

theorem node65_6 : Proves bank65 ![1,17,3,18,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,9}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,17,3,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 16 = ![1,17,16,18,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_2
  · have he : Function.update (![1,17,3,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 9 16 = ![1,17,3,18,5,6,7,8,9,16,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_5

def factor65_4 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![3520,-224,-2423,-2101,-2544,9731,-3223]),
    (1,![1515,-5915,6501,6785,-9629,2229,7086]),
    (1,![9236,8059,7200,-7037,891,-571,6275])]

theorem node65_7 : Proves bank65 ![1,20,17,18,5,19,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_4) (by decide +kernel)

def factor65_5 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![-3921,1008,1067,2923,2966,-9797,2518]),
    (1,![-2463,3261,-7634,-5632,8730,-742,-8540]),
    (1,![-8861,-9397,-6368,7726,-3865,1852,-4549])]

theorem node65_8 : Proves bank65 ![1,2,17,18,5,19,7,8,9,10,11,12,20,14,15] :=
  terminal (l := factor65_5) (by decide +kernel)

theorem node65_9 : Proves bank65 ![1,2,17,18,5,19,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {1,12}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,17,18,5,19,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 20 = ![1,20,17,18,5,19,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_7
  · have he : Function.update (![1,2,17,18,5,19,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 20 = ![1,2,17,18,5,19,7,8,9,10,11,12,20,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_8

def factor65_6 : List (Row 7) :=
  [(1,![-3885,2842,516,3221,4364,-9979,2419]),
    (1,![-750,3462,-6961,-6728,8569,500,-8229]),
    (1,![-9182,-8938,-7158,6657,-2735,366,-5137])]

theorem node65_10 : Proves bank65 ![1,2,17,18,5,6,7,8,9,10,11,12,19,14,15] :=
  terminal (l := factor65_6) (by decide +kernel)

theorem node65_11 : Proves bank65 ![1,2,17,18,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {5,12}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,17,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 5 19 = ![1,2,17,18,5,19,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_9
  · have he : Function.update (![1,2,17,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 19 = ![1,2,17,18,5,6,7,8,9,10,11,12,19,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_10

theorem node65_12 : Proves bank65 ![1,2,3,18,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {1,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 17 = ![1,17,3,18,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_6
  · have he : Function.update (![1,2,3,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 17 = ![1,2,17,18,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_11

def factor65_7 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,0,0]),
    (1,![-2433,3876,2661,262,4816,-9323,3019]),
    (1,![-2799,-7104,2720,9417,-6689,-2882,5420]),
    (1,![-9285,-5871,-9246,3347,5659,-2178,-7840])]

theorem node65_13 : Proves bank65 ![18,17,3,22,5,6,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_7) (by decide +kernel)

def factor65_8 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-2455,2734,3478,-882,5097,-9171,2632]),
    (1,![-1794,-6279,3556,8815,-7141,-2939,6693]),
    (1,![-9525,-7284,-8673,4634,4796,-2687,-6945])]

theorem node65_14 : Proves bank65 ![18,17,3,4,5,6,7,8,9,10,22,12,13,14,15] :=
  terminal (l := factor65_8) (by decide +kernel)

theorem node65_15 : Proves bank65 ![18,17,3,4,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {3,10}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,17,3,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 22 = ![18,17,3,22,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_13
  · have he : Function.update (![18,17,3,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 22 = ![18,17,3,4,5,6,7,8,9,10,22,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_14

def factor65_9 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![2270,-1494,-3159,514,-4045,9563,-2907]),
    (1,![1680,7510,-4671,-8515,8474,1441,-6029]),
    (1,![9592,6430,8257,-5216,-3436,2540,7429])]

theorem node65_16 : Proves bank65 ![18,23,17,4,5,6,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_9) (by decide +kernel)

def factor65_10 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,0]),
    (1,![2396,-1322,-1952,474,-4626,9444,-1412]),
    (1,![-2445,2031,-8466,-4398,8111,1939,-9428]),
    (1,![-9394,-9700,-4947,8966,-3573,-2647,-3012])]

theorem node65_17 : Proves bank65 ![18,2,17,4,5,6,7,8,9,10,23,12,13,14,15] :=
  terminal (l := factor65_10) (by decide +kernel)

theorem node65_18 : Proves bank65 ![18,2,17,4,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {1,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,2,17,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 23 = ![18,23,17,4,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_16
  · have he : Function.update (![18,2,17,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 23 = ![18,2,17,4,5,6,7,8,9,10,23,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_17

theorem node65_19 : Proves bank65 ![18,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {1,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 17 = ![18,17,3,4,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_15
  · have he : Function.update (![18,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 17 = ![18,2,17,4,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_18

theorem node65_20 : Proves bank65 ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {3,0}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 18 = ![1,2,3,18,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_12
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 0 18 = ![18,2,3,4,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_19

def factor65_11 : List (Row 7) :=
  [(1,![0,0,-1,1,0,0,0]),
    (1,![1719,-2372,-8,-1365,-3157,9814,-2434]),
    (1,![-6629,-861,-9985,99,6100,522,-9669]),
    (1,![-7285,-9674,513,9904,-7266,-1837,744])]

theorem node65_21 : Proves bank65 ![0,18,23,22,5,6,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_11) (by decide +kernel)

def factor65_12 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![1385,-1080,-1433,1082,-3158,9448,-1406]),
    (1,![-6614,-449,-9875,455,6643,119,-9879]),
    (1,![-7369,-9929,626,9929,-6772,-3268,623])]

theorem node65_22 : Proves bank65 ![0,18,23,4,5,6,7,8,9,10,22,12,13,14,15] :=
  terminal (l := factor65_12) (by decide +kernel)

theorem node65_23 : Proves bank65 ![0,18,23,4,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {3,10}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,23,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 22 = ![0,18,23,22,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_21
  · have he : Function.update (![0,18,23,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 22 = ![0,18,23,4,5,6,7,8,9,10,22,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_22

def factor65_13 : List (Row 7) :=
  [(1,![0,-2,2,-3,0,0,-2]),
    (1,![1349,-1004,-1144,1006,-3069,9456,-1117]),
    (1,![-6369,-538,-9911,543,6188,432,-9914]),
    (1,![-7588,-9933,654,9932,-7228,-3219,651])]

theorem node65_24 : Proves bank65 ![0,18,2,4,5,6,7,8,9,10,23,12,13,14,15] :=
  terminal (l := factor65_13) (by decide +kernel)

theorem node65_25 : Proves bank65 ![0,18,2,4,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,18,2,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 23 = ![0,18,23,4,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_23
  · have he : Function.update (![0,18,2,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 10 23 = ![0,18,2,4,5,6,7,8,9,10,23,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_24

def factor65_14 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![2280,-9,-1222,-6,-2286,9986,-1230]),
    (1,![-6384,-3,-9923,0,6382,482,-9922]),
    (1,![-7349,-9998,2,9998,-7349,-7,2])]

theorem node65_26 : Proves bank65 ![0,21,20,18,5,19,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_14) (by decide +kernel)

def factor65_15 : List (Row 7) :=
  [(1,![2836,-744,-463,-2347,-2012,9802,-2423]),
    (1,![-6663,6,-9982,-594,6564,266,-9691]),
    (1,![-6894,-9970,-312,9700,-7268,1953,-409])]

theorem node65_27 : Proves bank65 ![0,1,20,18,5,19,7,8,9,10,11,12,21,14,15] :=
  terminal (l := factor65_15) (by decide +kernel)

theorem node65_28 : Proves bank65 ![0,1,20,18,5,19,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {1,12}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,20,18,5,19,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 21 = ![0,21,20,18,5,19,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_26
  · have he : Function.update (![0,1,20,18,5,19,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 21 = ![0,1,20,18,5,19,7,8,9,10,11,12,21,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_27

def factor65_16 : List (Row 7) :=
  [(1,![0,1,-2,2,0,1,1]),
    (1,![2836,-744,-463,-2347,-2012,9802,-2422]),
    (1,![-6663,6,-9982,-594,6564,266,-9691]),
    (1,![-6894,-9970,-312,9700,-7268,1953,-409])]

theorem node65_29 : Proves bank65 ![0,1,2,18,5,19,7,8,9,10,11,12,20,14,15] :=
  terminal (l := factor65_16) (by decide +kernel)

theorem node65_30 : Proves bank65 ![0,1,2,18,5,19,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {2,12}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,18,5,19,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 2 20 = ![0,1,20,18,5,19,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_28
  · have he : Function.update (![0,1,2,18,5,19,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 20 = ![0,1,2,18,5,19,7,8,9,10,11,12,20,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_29

def factor65_17 : List (Row 7) :=
  [(1,![2590,-3453,912,-3683,-3242,9957,-3216]),
    (1,![-6687,-1242,-9949,-495,5844,888,-9447]),
    (1,![6968,9301,-401,-9283,7438,238,-623])]

theorem node65_31 : Proves bank65 ![0,1,2,18,5,6,7,8,9,10,11,12,19,14,15] :=
  terminal (l := factor65_17) (by decide +kernel)

theorem node65_32 : Proves bank65 ![0,1,2,18,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {5,12}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 5 19 = ![0,1,2,18,5,19,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_30
  · have he : Function.update (![0,1,2,18,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 12 19 = ![0,1,2,18,5,6,7,8,9,10,11,12,19,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_31

theorem node65_33 : Proves bank65 ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {1,3}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,2,4,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_25
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 3 18 = ![0,1,2,18,5,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_32

def factor65_18 : List (Row 7) :=
  [(1,![-2392,2520,3546,486,3466,-9575,4821]),
    (1,![-8982,-7529,-4875,8845,-729,-2413,-2097]),
    (1,![-3683,6077,-7977,-4636,9350,-1567,-8504])]

theorem node65_34 : Proves bank65 ![0,1,17,3,18,6,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_18) (by decide +kernel)

def factor65_19 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![-1165,2642,3658,-2310,4090,-8364,3479]),
    (1,![-9773,-6791,-5036,8119,1847,-5371,-2514]),
    (1,![-1758,6846,-7824,-5359,8934,1079,-9030])]

theorem node65_35 : Proves bank65 ![0,18,17,3,4,6,7,8,9,10,11,12,13,14,15] :=
  terminal (l := factor65_19) (by decide +kernel)

theorem node65_36 : Proves bank65 ![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15] := by
  refine divide (g := {4,1}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 4 18 = ![0,1,17,3,18,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_34
  · have he : Function.update (![0,1,17,3,4,6,7,8,9,10,11,12,13,14,15] : Fin 15 → Fin 24) 1 18 = ![0,18,17,3,4,6,7,8,9,10,11,12,13,14,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node65_35

end

end QubitSettings.Seven.Census.Thirteen.Loss
