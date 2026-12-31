import QubitMeasurements.Seven.LossTree570Part0

/-! Coefficient subdivision for 570, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node570_8 : Proves book570 ![0,1,11,3,4,5,6,7,8,9,28] := by
  refine divide (g := {1,8}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,11,3,4,5,6,7,8,9,28] : Fin 11 → Fin 39) 1 20 = ![0,20,11,3,4,5,6,7,8,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_0
  · have he : Function.update (![0,1,11,3,4,5,6,7,8,9,28] : Fin 11 → Fin 39) 8 20 = ![0,1,11,3,4,5,6,7,20,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_7

def factor570_6 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![3974,-2,5231,-739,1719,5482,4132]),
    (1,![-4308,440,4328,-9970,8518,-4211,-1077]),
    (1,![-8100,-9988,7340,-54,-4945,7223,-9040])]

theorem node570_9 : Proves book570 ![0,20,2,3,4,5,6,15,8,11,28] :=
  terminal (l := factor570_6) (by decide +kernel)

def factor570_7 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-4516,-819,-1472,-1072,-2855,1553,-9832]),
    (1,![-4021,-9717,9752,-556,-51,3427,1813]),
    (1,![-7962,2207,1643,-9925,9581,-9263,64])]

theorem node570_10 : Proves book570 ![0,1,2,3,4,5,6,15,20,11,28] :=
  terminal (l := factor570_7) (by decide +kernel)

theorem node570_11 : Proves book570 ![0,1,2,3,4,5,6,15,8,11,28] := by
  refine divide (g := {1,8}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,15,8,11,28] : Fin 11 → Fin 39) 1 20 = ![0,20,2,3,4,5,6,15,8,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_9
  · have he : Function.update (![0,1,2,3,4,5,6,15,8,11,28] : Fin 11 → Fin 39) 8 20 = ![0,1,2,3,4,5,6,15,20,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_10

def factor570_8 : List (Row 7) :=
  [(1,![405,3798,-8985,7070,-4604,-3122,-172]),
    (1,![-8787,-462,-4331,-6375,2644,-7298,-4981]),
    (1,![-4752,-9237,681,3056,-8472,6079,-8667])]

theorem node570_12 : Proves book570 ![0,20,15,3,4,5,6,7,8,11,28] :=
  terminal (l := factor570_8) (by decide +kernel)

def factor570_9 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![0,0,0,0,0,1,0]),
    (1,![-3901,-6245,3308,-4630,1129,1669,-2518]),
    (1,![6544,-205,8610,-3328,8372,-3546,9201]),
    (1,![-6474,7805,-3857,-8213,5347,-9198,-2992])]

theorem node570_13 : Proves book570 ![0,1,15,3,4,5,6,7,20,16,31] :=
  terminal (l := factor570_9) (by decide +kernel)

def factor570_10 : List (Row 7) :=
  [(1,![4074,8059,-2872,1571,-401,616,1308]),
    (1,![-30,-3802,-4370,9347,-9966,179,-441]),
    (1,![-9130,4534,-8522,-3183,-693,-9977,-9902])]

theorem node570_14 : Proves book570 ![0,1,15,3,4,17,6,31,20,16,28] :=
  terminal (l := factor570_10) (by decide +kernel)

def factor570_11 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,1]),
    (1,![4074,8059,-2872,1571,-401,616,1308]),
    (1,![-30,-3802,-4370,9347,-9966,179,-441]),
    (1,![-9130,4534,-8522,-3183,-693,-9977,-9902])]

theorem node570_15 : Proves book570 ![0,1,15,3,4,32,6,31,20,17,28] :=
  terminal (l := factor570_11) (by decide +kernel)

def factor570_12 : List (Row 7) :=
  [(1,![-4516,-819,-1472,-1072,-2855,1553,-9832]),
    (1,![-4021,-9717,9752,-556,-51,3427,1813]),
    (1,![-7962,2207,1643,-9925,9581,-9263,64])]

theorem node570_16 : Proves book570 ![0,1,15,3,4,5,6,32,20,17,28] :=
  terminal (l := factor570_12) (by decide +kernel)

theorem node570_17 : Proves book570 ![0,1,15,3,4,5,6,31,20,17,28] := by
  refine divide (g := {5,7}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,15,3,4,5,6,31,20,17,28] : Fin 11 → Fin 39) 5 32 = ![0,1,15,3,4,32,6,31,20,17,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_15
  · have he : Function.update (![0,1,15,3,4,5,6,31,20,17,28] : Fin 11 → Fin 39) 7 32 = ![0,1,15,3,4,5,6,32,20,17,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_16

theorem node570_18 : Proves book570 ![0,1,15,3,4,5,6,31,20,16,28] := by
  refine divide (g := {5,9}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,15,3,4,5,6,31,20,16,28] : Fin 11 → Fin 39) 5 17 = ![0,1,15,3,4,17,6,31,20,16,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_14
  · have he : Function.update (![0,1,15,3,4,5,6,31,20,16,28] : Fin 11 → Fin 39) 9 17 = ![0,1,15,3,4,5,6,31,20,17,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_17

theorem node570_19 : Proves book570 ![0,1,15,3,4,5,6,7,20,16,28] := by
  refine divide (g := {10,7}) (t := 31) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,15,3,4,5,6,7,20,16,28] : Fin 11 → Fin 39) 10 31 = ![0,1,15,3,4,5,6,7,20,16,31] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_13
  · have he : Function.update (![0,1,15,3,4,5,6,7,20,16,28] : Fin 11 → Fin 39) 7 31 = ![0,1,15,3,4,5,6,31,20,16,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_18

def factor570_13 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![4074,8059,-2872,1571,-401,616,1308]),
    (1,![-30,-3802,-4370,9347,-9966,179,-441]),
    (1,![-9130,4534,-8522,-3183,-693,-9977,-9902])]

theorem node570_20 : Proves book570 ![0,1,15,3,4,17,6,16,20,11,28] :=
  terminal (l := factor570_13) (by decide +kernel)

def factor570_14 : List (Row 7) :=
  [(1,![-4516,-819,-1472,-1072,-2855,1553,-9832]),
    (1,![-4021,-9717,9752,-556,-51,3427,1813]),
    (1,![-7962,2207,1643,-9925,9581,-9263,64])]

theorem node570_21 : Proves book570 ![0,1,15,3,4,5,6,17,20,11,28] :=
  terminal (l := factor570_14) (by decide +kernel)

theorem node570_22 : Proves book570 ![0,1,15,3,4,5,6,16,20,11,28] := by
  refine divide (g := {5,7}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,15,3,4,5,6,16,20,11,28] : Fin 11 → Fin 39) 5 17 = ![0,1,15,3,4,17,6,16,20,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_20
  · have he : Function.update (![0,1,15,3,4,5,6,16,20,11,28] : Fin 11 → Fin 39) 7 17 = ![0,1,15,3,4,5,6,17,20,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_21

theorem node570_23 : Proves book570 ![0,1,15,3,4,5,6,7,20,11,28] := by
  refine divide (g := {9,7}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,15,3,4,5,6,7,20,11,28] : Fin 11 → Fin 39) 9 16 = ![0,1,15,3,4,5,6,7,20,16,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_19
  · have he : Function.update (![0,1,15,3,4,5,6,7,20,11,28] : Fin 11 → Fin 39) 7 16 = ![0,1,15,3,4,5,6,16,20,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_22

theorem node570_24 : Proves book570 ![0,1,15,3,4,5,6,7,8,11,28] := by
  refine divide (g := {1,8}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,15,3,4,5,6,7,8,11,28] : Fin 11 → Fin 39) 1 20 = ![0,20,15,3,4,5,6,7,8,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_12
  · have he : Function.update (![0,1,15,3,4,5,6,7,8,11,28] : Fin 11 → Fin 39) 8 20 = ![0,1,15,3,4,5,6,7,20,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_23

theorem node570_25 : Proves book570 ![0,1,2,3,4,5,6,7,8,11,28] := by
  refine divide (g := {7,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,11,28] : Fin 11 → Fin 39) 7 15 = ![0,1,2,3,4,5,6,15,8,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_11
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,11,28] : Fin 11 → Fin 39) 2 15 = ![0,1,15,3,4,5,6,7,8,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_24

theorem node570_26 : Proves book570 ![0,1,2,3,4,5,6,7,8,9,28] := by
  refine divide (g := {2,9}) (t := 11) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,28] : Fin 11 → Fin 39) 2 11 = ![0,1,11,3,4,5,6,7,8,9,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_8
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,28] : Fin 11 → Fin 39) 9 11 = ![0,1,2,3,4,5,6,7,8,11,28] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_25

def factor570_15 : List (Row 7) :=
  [(1,![213,950,86,-1176,299,1345,-1231]),
    (1,![1717,-608,5958,60,968,2461,3113]),
    (1,![-768,-6251,1233,7640,-9801,7591,-6258]),
    (1,![-9817,-7721,7933,-6341,1697,-5872,-7042])]

theorem node570_27 : Proves book570 ![28,20,2,3,4,5,6,15,8,11,10] :=
  terminal (l := factor570_15) (by decide +kernel)

def factor570_16 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![1,1,2,-1,0,1,0]),
    (1,![-4093,-3318,1497,-752,-4636,2915,-8125]),
    (1,![-913,8014,-4441,-7828,5343,803,-5668]),
    (1,![-9076,-4972,8832,-6174,7065,-9530,1350])]

theorem node570_28 : Proves book570 ![29,1,2,3,4,5,6,15,20,12,10] :=
  terminal (l := factor570_16) (by decide +kernel)

def factor570_17 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3242,-1055,519,-2302,-2669,3659,-9421]),
    (1,![64,8645,-7488,-3263,2943,-4723,-3273]),
    (1,![-9458,-4909,6605,-9166,9175,-8016,696])]

theorem node570_29 : Proves book570 ![28,1,2,34,4,5,6,15,20,12,29] :=
  terminal (l := factor570_17) (by decide +kernel)

def factor570_18 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-2,-1,-3,2,-2,-2,0]),
    (1,![-3459,-846,-142,-2181,-2940,2832,-9692]),
    (1,![-4200,-9947,9933,2086,-1988,118,2390]),
    (1,![-8387,553,1128,-9532,9347,-9588,-563])]

theorem node570_30 : Proves book570 ![28,1,2,3,34,5,6,15,20,12,29] :=
  terminal (l := factor570_18) (by decide +kernel)

def factor570_19 : List (Row 7) :=
  [(1,![0,0,-1,0,0,-1,0]),
    (1,![-4033,-3093,1480,-918,-4294,3063,-8323]),
    (1,![-498,8293,-4999,-7428,5260,538,-5426]),
    (1,![-9135,-4649,8531,-6629,7339,-9502,1120])]

theorem node570_31 : Proves book570 ![34,1,2,3,4,5,6,15,20,12,29] :=
  terminal (l := factor570_19) (by decide +kernel)

theorem node570_32 : Proves book570 ![28,1,2,3,4,5,6,15,20,12,29] := by
  refine divide (g := {3,4,0}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,12,29] : Fin 11 → Fin 39) 3 34 = ![28,1,2,34,4,5,6,15,20,12,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_29
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,12,29] : Fin 11 → Fin 39) 4 34 = ![28,1,2,3,34,5,6,15,20,12,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_30
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,12,29] : Fin 11 → Fin 39) 0 34 = ![34,1,2,3,4,5,6,15,20,12,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_31

theorem node570_33 : Proves book570 ![28,1,2,3,4,5,6,15,20,12,10] := by
  refine divide (g := {0,10}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,12,10] : Fin 11 → Fin 39) 0 29 = ![29,1,2,3,4,5,6,15,20,12,10] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_28
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,12,10] : Fin 11 → Fin 39) 10 29 = ![28,1,2,3,4,5,6,15,20,12,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_32

def factor570_20 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3242,-1055,519,-2302,-2669,3659,-9421]),
    (1,![64,8645,-7488,-3264,2943,-4723,-3273]),
    (1,![-9458,-4909,6605,-9166,9175,-8016,696])]

theorem node570_34 : Proves book570 ![28,1,2,19,4,5,6,15,20,11,12] :=
  terminal (l := factor570_20) (by decide +kernel)

def factor570_21 : List (Row 7) :=
  [(1,![-1,-1,-1,1,-1,-1,0]),
    (1,![-3459,-846,-142,-2181,-2940,2832,-9692]),
    (1,![-4200,-9947,9933,2086,-1988,118,2390]),
    (1,![-8387,553,1128,-9532,9347,-9588,-563])]

theorem node570_35 : Proves book570 ![28,1,2,3,19,5,6,15,20,11,12] :=
  terminal (l := factor570_21) (by decide +kernel)

def factor570_22 : List (Row 7) :=
  [(1,![-1,0,0,1,-1,-1,0]),
    (1,![-3242,-1055,519,-2302,-2669,3659,-9421]),
    (1,![64,8645,-7488,-3263,2943,-4723,-3273]),
    (1,![-9458,-4909,6605,-9166,9175,-8016,696])]

theorem node570_36 : Proves book570 ![28,1,2,34,4,5,6,15,20,19,12] :=
  terminal (l := factor570_22) (by decide +kernel)

def factor570_23 : List (Row 7) :=
  [(1,![0,0,-1,0,0,-1,0]),
    (1,![-3459,-846,-142,-2181,-2940,2832,-9692]),
    (1,![-4201,-9947,9933,2086,-1987,118,2390]),
    (1,![-8387,553,1128,-9532,9347,-9588,-563])]

theorem node570_37 : Proves book570 ![28,1,2,3,34,5,6,15,20,19,12] :=
  terminal (l := factor570_23) (by decide +kernel)

def factor570_24 : List (Row 7) :=
  [(1,![0,0,-1,0,0,-1,0]),
    (1,![-4033,-3093,1480,-918,-4294,3063,-8323]),
    (1,![-498,8293,-4999,-7428,5260,538,-5426]),
    (1,![-9135,-4649,8531,-6629,7339,-9502,1120])]

theorem node570_38 : Proves book570 ![34,1,2,3,4,5,6,15,20,19,12] :=
  terminal (l := factor570_24) (by decide +kernel)

theorem node570_39 : Proves book570 ![28,1,2,3,4,5,6,15,20,19,12] := by
  refine divide (g := {3,4,0}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,19,12] : Fin 11 → Fin 39) 3 34 = ![28,1,2,34,4,5,6,15,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_36
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,19,12] : Fin 11 → Fin 39) 4 34 = ![28,1,2,3,34,5,6,15,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_37
  · have he : Function.update (![28,1,2,3,4,5,6,15,20,19,12] : Fin 11 → Fin 39) 0 34 = ![34,1,2,3,4,5,6,15,20,19,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node570_38

end

end QubitSettings.Seven.Census.Thirteen.Loss
