import QubitMeasurements.Seven.LossData611B

/-! Coefficient subdivision for 611B, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor611B_0 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![834,6155,-1760,1589,1680,-2229,5342]),
    (1,![-5484,-983,-9501,5798,4299,825,-3873]),
    (1,![-8318,-7817,2568,7988,-8869,-9711,7511])]

theorem node611B_0 : Proves bank611B ![1,2,14,5,6,7,9,10,11,12,13] :=
  terminal (l := factor611B_0) (by decide +kernel)

def factor611B_1 : List (Row 7) :=
  [(1,![197,5991,-5629,4444,1866,-2009,4424]),
    (1,![-8989,-4686,-7449,3980,2860,1116,-7431]),
    (1,![-4373,-6489,3576,8023,-9397,-9730,5017])]

theorem node611B_1 : Proves bank611B ![1,14,3,5,6,7,9,10,11,12,13] :=
  terminal (l := factor611B_1) (by decide +kernel)

theorem node611B_2 : Proves bank611B ![1,2,3,5,6,7,9,10,11,12,13] := by
  refine divide (g := {2,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,5,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 2 14 = ![1,2,14,5,6,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_0
  · have he : Function.update (![1,2,3,5,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 1 14 = ![1,14,3,5,6,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_1

def factor611B_2 : List (Row 7) :=
  [(1,![834,-2229,-1760,1589,-5342,6155,-1680]),
    (1,![-5484,825,-9501,5798,3873,-983,-4299]),
    (1,![-8318,-9711,2568,7988,-7511,-7817,8869])]

theorem node611B_3 : Proves bank611B ![15,1,2,5,6,7,9,10,11,12,13] :=
  terminal (l := factor611B_2) (by decide +kernel)

def factor611B_3 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![197,-2009,-5629,4444,-4424,5991,-1866]),
    (1,![-8989,1116,-7449,3980,7431,-4686,-2860]),
    (1,![-4373,-9730,3576,8023,-5017,-6489,9397])]

theorem node611B_4 : Proves bank611B ![0,1,2,5,6,7,15,10,11,12,13] :=
  terminal (l := factor611B_3) (by decide +kernel)

theorem node611B_5 : Proves bank611B ![0,1,2,5,6,7,9,10,11,12,13] := by
  refine divide (g := {0,6}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,5,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 0 15 = ![15,1,2,5,6,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_3
  · have he : Function.update (![0,1,2,5,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 6 15 = ![0,1,2,5,6,7,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_4

def factor611B_4 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-3873,-8509,4573,3390,-7074,-1934,-390]),
    (1,![-3058,-5247,494,-7097,5086,1341,-9952]),
    (1,![-8696,-184,-8877,6172,4905,-9717,-877])]

theorem node611B_6 : Proves bank611B ![0,1,14,3,6,7,15,10,11,12,13] :=
  terminal (l := factor611B_4) (by decide +kernel)

def factor611B_5 : List (Row 7) :=
  [(1,![0,0,1,0,0,-1,0]),
    (1,![-3667,-9147,973,-1330,-1053,455,-5684]),
    (1,![673,-3660,7105,5573,-9386,-491,7067]),
    (1,![-9277,-1702,-6967,8194,3279,-9976,4208])]

theorem node611B_7 : Proves bank611B ![0,1,2,14,6,7,15,10,11,12,13] :=
  terminal (l := factor611B_5) (by decide +kernel)

theorem node611B_8 : Proves bank611B ![0,1,2,3,6,7,15,10,11,12,13] := by
  refine divide (g := {2,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,6,7,15,10,11,12,13] : Fin 11 → Fin 16) 2 14 = ![0,1,14,3,6,7,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_6
  · have he : Function.update (![0,1,2,3,6,7,15,10,11,12,13] : Fin 11 → Fin 16) 3 14 = ![0,1,2,14,6,7,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_7

def factor611B_6 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![2603,5640,-199,1647,188,-499,6963]),
    (1,![-2860,3006,-9867,1368,8747,-2721,-2402]),
    (1,![-9220,-7689,-1602,9766,-4838,-9608,6761])]

theorem node611B_9 : Proves bank611B ![15,1,2,14,6,7,9,10,11,12,13] :=
  terminal (l := factor611B_6) (by decide +kernel)

def factor611B_7 : List (Row 7) :=
  [(1,![0,0,0,-1,0,-1,0]),
    (1,![2033,6785,-2610,2489,2705,-5149,6412]),
    (1,![-3565,1476,-9086,-2553,8843,-990,-7664]),
    (1,![-9117,-7193,-3256,9341,-3800,-8513,318])]

theorem node611B_10 : Proves bank611B ![15,1,14,3,6,7,9,10,11,12,13] :=
  terminal (l := factor611B_7) (by decide +kernel)

theorem node611B_11 : Proves bank611B ![15,1,2,3,6,7,9,10,11,12,13] := by
  refine divide (g := {3,2}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,3,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 3 14 = ![15,1,2,14,6,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_9
  · have he : Function.update (![15,1,2,3,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 2 14 = ![15,1,14,3,6,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_10

theorem node611B_12 : Proves bank611B ![0,1,2,3,6,7,9,10,11,12,13] := by
  refine divide (g := {6,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 6 15 = ![0,1,2,3,6,7,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_8
  · have he : Function.update (![0,1,2,3,6,7,9,10,11,12,13] : Fin 11 → Fin 16) 0 15 = ![15,1,2,3,6,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_11

def factor611B_8 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-3873,-1934,4573,3390,390,-8509,7074]),
    (1,![-3058,1341,494,-7098,9952,-5247,-5086]),
    (1,![-8696,-9717,-8877,6172,877,-184,-4905])]

theorem node611B_13 : Proves bank611B ![0,1,14,3,5,7,15,10,11,12,13] :=
  terminal (l := factor611B_8) (by decide +kernel)

def factor611B_9 : List (Row 7) :=
  [(1,![0,0,0,-1,-1,0,0]),
    (1,![-3667,455,973,-1330,5684,-9147,1053]),
    (1,![673,-491,7105,5573,-7067,-3660,9386]),
    (1,![-9277,-9976,-6967,8194,-4208,-1702,-3279])]

theorem node611B_14 : Proves bank611B ![15,1,14,3,5,7,9,10,11,12,13] :=
  terminal (l := factor611B_9) (by decide +kernel)

theorem node611B_15 : Proves bank611B ![0,1,14,3,5,7,9,10,11,12,13] := by
  refine divide (g := {6,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,14,3,5,7,9,10,11,12,13] : Fin 11 → Fin 16) 6 15 = ![0,1,14,3,5,7,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_13
  · have he : Function.update (![0,1,14,3,5,7,9,10,11,12,13] : Fin 11 → Fin 16) 0 15 = ![15,1,14,3,5,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_14

def factor611B_10 : List (Row 7) :=
  [(1,![2603,-499,-199,1647,-6963,5640,-188]),
    (1,![-2860,-2721,-9867,1368,2402,3006,-8747]),
    (1,![-9220,-9608,-1602,9766,-6761,-7689,4838])]

theorem node611B_16 : Proves bank611B ![15,1,2,14,5,7,9,10,11,12,13] :=
  terminal (l := factor611B_10) (by decide +kernel)

def factor611B_11 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,0]),
    (1,![2033,-5149,-2610,2489,-6413,6785,-2705]),
    (1,![-3565,-990,-9086,-2553,7664,1476,-8843]),
    (1,![-9117,-8513,-3256,9341,-318,-7193,3800])]

theorem node611B_17 : Proves bank611B ![0,1,2,14,5,7,15,10,11,12,13] :=
  terminal (l := factor611B_11) (by decide +kernel)

theorem node611B_18 : Proves bank611B ![0,1,2,14,5,7,9,10,11,12,13] := by
  refine divide (g := {0,6}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,14,5,7,9,10,11,12,13] : Fin 11 → Fin 16) 0 15 = ![15,1,2,14,5,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_16
  · have he : Function.update (![0,1,2,14,5,7,9,10,11,12,13] : Fin 11 → Fin 16) 6 15 = ![0,1,2,14,5,7,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_17

theorem node611B_19 : Proves bank611B ![0,1,2,3,5,7,9,10,11,12,13] := by
  refine divide (g := {2,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,7,9,10,11,12,13] : Fin 11 → Fin 16) 2 14 = ![0,1,14,3,5,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_15
  · have he : Function.update (![0,1,2,3,5,7,9,10,11,12,13] : Fin 11 → Fin 16) 3 14 = ![0,1,2,14,5,7,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_18

def factor611B_12 : List (Row 7) :=
  [(1,![0,-4908,0,0,-6393,4908,-6393]),
    (1,![-3929,698,-9857,5792,6379,698,-6379]),
    (1,![-9193,-8682,1672,8149,-4289,-8682,4289])]

theorem node611B_20 : Proves bank611B ![15,1,2,14,5,6,9,10,11,12,13] :=
  terminal (l := factor611B_12) (by decide +kernel)

def factor611B_13 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![-2056,-7838,-1094,1547,-4435,3359,-6612]),
    (1,![-711,4642,-9709,302,7482,3272,-6962]),
    (1,![-9759,-4120,-2123,9873,4929,-8830,2787])]

theorem node611B_21 : Proves bank611B ![0,1,2,14,5,6,15,10,11,12,13] :=
  terminal (l := factor611B_13) (by decide +kernel)

theorem node611B_22 : Proves bank611B ![0,1,2,14,5,6,9,10,11,12,13] := by
  refine divide (g := {0,6}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,14,5,6,9,10,11,12,13] : Fin 11 → Fin 16) 0 15 = ![15,1,2,14,5,6,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_20
  · have he : Function.update (![0,1,2,14,5,6,9,10,11,12,13] : Fin 11 → Fin 16) 6 15 = ![0,1,2,14,5,6,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_21

def factor611B_14 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-2056,3359,-1094,1547,6612,-7838,4435]),
    (1,![-711,3272,-9709,302,6962,4642,-7482]),
    (1,![-9759,-8830,-2123,9873,-2787,-4120,-4930])]

theorem node611B_23 : Proves bank611B ![15,1,14,3,5,6,9,10,11,12,13] :=
  terminal (l := factor611B_14) (by decide +kernel)

def factor611B_15 : List (Row 7) :=
  [(1,![-1,-1,0,-2,1,-1,-1]),
    (1,![0,-6050,0,0,-6184,6050,-6184]),
    (1,![-1703,-6029,9170,1889,-5291,-6029,5291]),
    (1,![-9852,-5197,-3984,9818,5808,-5197,-5808])]

theorem node611B_24 : Proves bank611B ![0,1,14,3,5,6,15,10,11,12,13] :=
  terminal (l := factor611B_15) (by decide +kernel)

theorem node611B_25 : Proves bank611B ![0,1,14,3,5,6,9,10,11,12,13] := by
  refine divide (g := {0,6}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,14,3,5,6,9,10,11,12,13] : Fin 11 → Fin 16) 0 15 = ![15,1,14,3,5,6,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_23
  · have he : Function.update (![0,1,14,3,5,6,9,10,11,12,13] : Fin 11 → Fin 16) 6 15 = ![0,1,14,3,5,6,15,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_24

theorem node611B_26 : Proves bank611B ![0,1,2,3,5,6,9,10,11,12,13] := by
  refine divide (g := {3,2}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,9,10,11,12,13] : Fin 11 → Fin 16) 3 14 = ![0,1,2,14,5,6,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_22
  · have he : Function.update (![0,1,2,3,5,6,9,10,11,12,13] : Fin 11 → Fin 16) 2 14 = ![0,1,14,3,5,6,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_25

def factor611B_16 : List (Row 7) :=
  [(1,![-1,19,-42,74,10,19,-11]),
    (1,![0,6231,-1,1,5805,-6230,5804]),
    (1,![-9947,-5882,-1164,671,5376,-5882,-5376]),
    (1,![-1004,-5151,9930,9975,-6112,-5153,6113])]

theorem node611B_27 : Proves bank611B ![0,1,14,3,5,6,7,15,11,12,13] :=
  terminal (l := factor611B_16) (by decide +kernel)

def factor611B_17 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![1932,-2293,-836,1495,-5406,7992,-2981]),
    (1,![-7891,-5942,-5895,131,2831,-1783,-8737]),
    (1,![-5827,-7707,8032,9885,-7920,-5737,3839])]

theorem node611B_28 : Proves bank611B ![15,1,14,3,5,6,7,9,11,12,13] :=
  terminal (l := factor611B_17) (by decide +kernel)

theorem node611B_29 : Proves bank611B ![0,1,14,3,5,6,7,9,11,12,13] := by
  refine divide (g := {7,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,14,3,5,6,7,9,11,12,13] : Fin 11 → Fin 16) 7 15 = ![0,1,14,3,5,6,7,15,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_27
  · have he : Function.update (![0,1,14,3,5,6,7,9,11,12,13] : Fin 11 → Fin 16) 0 15 = ![15,1,14,3,5,6,7,9,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_28

def factor611B_18 : List (Row 7) :=
  [(1,![822,4386,3512,-1776,5082,-3713,6789]),
    (1,![-6345,-1730,-6219,-285,7094,-7179,-4207]),
    (1,![-7684,-8818,6998,9836,-4882,-5887,6016])]

theorem node611B_30 : Proves bank611B ![0,1,2,14,5,6,7,9,11,12,13] :=
  terminal (l := factor611B_18) (by decide +kernel)

theorem node611B_31 : Proves bank611B ![0,1,2,3,5,6,7,9,11,12,13] := by
  refine divide (g := {2,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,9,11,12,13] : Fin 11 → Fin 16) 2 14 = ![0,1,14,3,5,6,7,9,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_29
  · have he : Function.update (![0,1,2,3,5,6,7,9,11,12,13] : Fin 11 → Fin 16) 3 14 = ![0,1,2,14,5,6,7,9,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node611B_30

end

end QubitSettings.Seven.Census.Thirteen.Loss
