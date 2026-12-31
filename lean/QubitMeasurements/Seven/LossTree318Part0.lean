import QubitMeasurements.Seven.LossData318

/-! Coefficient subdivision for 318, part 0. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def factor318_0 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,-1]),
    (1,![4666,4441,-3595,2232,-1053,9232,1253]),
    (1,![5108,-2647,8885,926,-7725,-279,9771]),
    (1,![7219,8559,2848,-9703,6261,-3830,1716])]

theorem node318_0 : Proves bank318 ![14,2,21,20,5,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_0) (by decide +kernel)

def factor318_1 : List (Row 7) :=
  [(1,![0,1,-1,1,0,0,1]),
    (1,![-3803,-2856,2572,-181,844,-8899,306]),
    (1,![-6539,1033,-9576,-404,6802,5,-9958]),
    (1,![-6538,-9526,-1283,9988,-7279,4558,-836])]

theorem node318_1 : Proves bank318 ![14,2,3,20,5,6,7,22,9,21,11,12,13] :=
  terminal (l := factor318_1) (by decide +kernel)

def factor318_2 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![-4679,-4392,3354,-1294,345,-8183,-901]),
    (1,![-5959,1889,-9128,-524,6975,119,-9897]),
    (1,![-6525,-8782,-2327,9901,-7156,5745,-1100])]

theorem node318_2 : Proves bank318 ![14,2,3,20,5,6,7,8,9,22,11,12,13] :=
  terminal (l := factor318_2) (by decide +kernel)

theorem node318_3 : Proves bank318 ![14,2,3,20,5,6,7,8,9,21,11,12,13] := by
  refine divide (g := {7,9}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![14,2,3,20,5,6,7,8,9,21,11,12,13] : Fin 13 → Fin 23) 7 22 = ![14,2,3,20,5,6,7,22,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_1
  · have he : Function.update (![14,2,3,20,5,6,7,8,9,21,11,12,13] : Fin 13 → Fin 23) 9 22 = ![14,2,3,20,5,6,7,8,9,22,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_2

theorem node318_4 : Proves bank318 ![14,2,3,20,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {2,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![14,2,3,20,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 2 21 = ![14,2,21,20,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_0
  · have he : Function.update (![14,2,3,20,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 21 = ![14,2,3,20,5,6,7,8,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_3

def factor318_3 : List (Row 7) :=
  [(1,![0,1,0,1,0,-1,1]),
    (1,![-4679,-4392,3354,-1294,345,-8183,-901]),
    (1,![-5959,1889,-9128,-524,6975,119,-9897]),
    (1,![-6525,-8782,-2327,9901,-7156,5745,-1100])]

theorem node318_5 : Proves bank318 ![14,2,3,4,5,6,7,8,9,20,11,12,13] :=
  terminal (l := factor318_3) (by decide +kernel)

theorem node318_6 : Proves bank318 ![14,2,3,4,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {3,9}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![14,2,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 20 = ![14,2,3,20,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_4
  · have he : Function.update (![14,2,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 20 = ![14,2,3,4,5,6,7,8,9,20,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_5

def factor318_4 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,-1]),
    (1,![4666,4441,-3595,2232,-1053,9232,1253]),
    (1,![5108,-2647,8885,926,-7725,-279,9771]),
    (1,![7219,8559,2848,-9703,6261,-3830,1716])]

theorem node318_7 : Proves bank318 ![18,2,14,16,5,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_4) (by decide +kernel)

def factor318_5 : List (Row 7) :=
  [(1,![0,-1,1,-1,0,1,-1]),
    (1,![2901,2176,-3347,3330,-2609,9950,595]),
    (1,![6210,-700,9420,-669,-6869,-662,9981]),
    (1,![7280,9734,175,-9404,6781,728,73])]

theorem node318_8 : Proves bank318 ![1,2,14,16,5,6,7,19,9,10,18,12,13] :=
  terminal (l := factor318_5) (by decide +kernel)

def factor318_6 : List (Row 7) :=
  [(1,![-3144,-2422,3251,-3497,2597,-9911,-1278]),
    (1,![-5966,649,-9454,1053,6389,1215,-9915]),
    (1,![-7381,-9679,-72,9307,-7239,-515,136])]

theorem node318_9 : Proves bank318 ![1,2,14,16,5,6,7,17,9,10,19,12,13] :=
  terminal (l := factor318_6) (by decide +kernel)

def factor318_7 : List (Row 7) :=
  [(1,![-4118,-3247,3056,-3929,2684,-9644,-2965]),
    (1,![5021,-1394,9503,-1594,-5961,-2608,9548]),
    (1,![-7602,-9353,-567,9054,-7565,393,92])]

theorem node318_10 : Proves bank318 ![1,2,14,17,5,6,7,8,9,10,19,12,13] :=
  terminal (l := factor318_7) (by decide +kernel)

theorem node318_11 : Proves bank318 ![1,2,14,16,5,6,7,8,9,10,19,12,13] := by
  refine divide (g := {7,3}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,14,16,5,6,7,8,9,10,19,12,13] : Fin 13 → Fin 23) 7 17 = ![1,2,14,16,5,6,7,17,9,10,19,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_9
  · have he : Function.update (![1,2,14,16,5,6,7,8,9,10,19,12,13] : Fin 13 → Fin 23) 3 17 = ![1,2,14,17,5,6,7,8,9,10,19,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_10

theorem node318_12 : Proves bank318 ![1,2,14,16,5,6,7,8,9,10,18,12,13] := by
  refine divide (g := {7,10}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,14,16,5,6,7,8,9,10,18,12,13] : Fin 13 → Fin 23) 7 19 = ![1,2,14,16,5,6,7,19,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_8
  · have he : Function.update (![1,2,14,16,5,6,7,8,9,10,18,12,13] : Fin 13 → Fin 23) 10 19 = ![1,2,14,16,5,6,7,8,9,10,19,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_11

theorem node318_13 : Proves bank318 ![1,2,14,16,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {0,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,14,16,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 0 18 = ![18,2,14,16,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_7
  · have he : Function.update (![1,2,14,16,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![1,2,14,16,5,6,7,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_12

def factor318_8 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,1]),
    (1,![-3144,-2422,3251,-3497,2597,-9911,-1278]),
    (1,![-5966,649,-9454,1053,6389,1215,-9915]),
    (1,![-7381,-9679,-72,9307,-7239,-515,136])]

theorem node318_14 : Proves bank318 ![1,2,14,4,5,6,7,17,9,10,16,12,13] :=
  terminal (l := factor318_8) (by decide +kernel)

def factor318_9 : List (Row 7) :=
  [(1,![4054,2983,-2567,3849,-2779,9399,3754]),
    (1,![-4556,1363,-9655,1902,5368,3404,-9264]),
    (1,![-7923,-9445,-388,9029,-7963,171,213])]

theorem node318_15 : Proves bank318 ![1,2,14,4,5,6,7,8,9,10,17,12,13] :=
  terminal (l := factor318_9) (by decide +kernel)

theorem node318_16 : Proves bank318 ![1,2,14,4,5,6,7,8,9,10,16,12,13] := by
  refine divide (g := {7,10}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,14,4,5,6,7,8,9,10,16,12,13] : Fin 13 → Fin 23) 7 17 = ![1,2,14,4,5,6,7,17,9,10,16,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_14
  · have he : Function.update (![1,2,14,4,5,6,7,8,9,10,16,12,13] : Fin 13 → Fin 23) 10 17 = ![1,2,14,4,5,6,7,8,9,10,17,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_15

theorem node318_17 : Proves bank318 ![1,2,14,4,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {3,10}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,14,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 16 = ![1,2,14,16,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_13
  · have he : Function.update (![1,2,14,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 16 = ![1,2,14,4,5,6,7,8,9,10,16,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_16

theorem node318_18 : Proves bank318 ![1,2,3,4,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {0,2}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 0 14 = ![14,2,3,4,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_6
  · have he : Function.update (![1,2,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 2 14 = ![1,2,14,4,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_17

def factor318_10 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![-7019,-5847,2455,242,2022,-8603,1115]),
    (1,![-4935,-5066,-6266,9755,-3381,4900,-2009]),
    (1,![-5132,6333,-7394,-2178,9189,-1390,-9730])]

theorem node318_19 : Proves bank318 ![0,18,14,15,5,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_10) (by decide +kernel)

def factor318_11 : List (Row 7) :=
  [(1,![-5570,-4883,3995,-3235,3385,-9927,484]),
    (1,![-6383,-7012,-4015,9443,-3320,1183,-441]),
    (1,![-5312,5193,-8240,-586,8803,-184,-9978])]

theorem node318_20 : Proves bank318 ![0,1,14,15,5,6,7,8,9,10,18,12,13] :=
  terminal (l := factor318_11) (by decide +kernel)

theorem node318_21 : Proves bank318 ![0,1,14,15,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,14,15,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![0,18,14,15,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_19
  · have he : Function.update (![0,1,14,15,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![0,1,14,15,5,6,7,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_20

def factor318_12 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,1]),
    (1,![-7019,-5847,2455,242,2022,-8603,1115]),
    (1,![-4935,-5066,-6266,9755,-3381,4900,-2009]),
    (1,![-5132,6333,-7393,-2178,9189,-1390,-9730])]

theorem node318_22 : Proves bank318 ![0,14,21,15,5,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_12) (by decide +kernel)

def factor318_13 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,1]),
    (1,![-6227,-5359,2612,738,1139,-7695,1575]),
    (1,![-5552,-5318,-6986,9271,-2649,5542,-3806]),
    (1,![-5509,6555,-6658,-3669,9573,-3166,-9110])]

theorem node318_23 : Proves bank318 ![0,14,3,15,5,6,7,8,9,21,11,12,13] :=
  terminal (l := factor318_13) (by decide +kernel)

theorem node318_24 : Proves bank318 ![0,14,3,15,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {2,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,3,15,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 2 21 = ![0,14,21,15,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_22
  · have he : Function.update (![0,14,3,15,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 21 = ![0,14,3,15,5,6,7,8,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_23

theorem node318_25 : Proves bank318 ![0,1,3,15,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {2,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,3,15,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 2 14 = ![0,1,14,15,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_21
  · have he : Function.update (![0,1,3,15,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![0,14,3,15,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_24

def factor318_14 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,1]),
    (1,![-6420,-4622,2731,-1265,2069,-9085,-188]),
    (1,![-7187,-5485,-6624,9273,-2595,4071,-3621]),
    (1,![-2663,6965,-6973,-3518,9431,-927,-9317])]

theorem node318_26 : Proves bank318 ![15,18,14,16,5,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_14) (by decide +kernel)

def factor318_15 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-5093,-4050,3721,-3722,3176,-9923,-732]),
    (1,![-7600,-7600,-3933,9231,-3730,988,-1570]),
    (1,![-4032,5079,-8405,-949,8715,716,-9847])]

theorem node318_27 : Proves bank318 ![15,1,14,16,5,6,7,8,9,10,18,12,13] :=
  terminal (l := factor318_15) (by decide +kernel)

theorem node318_28 : Proves bank318 ![15,1,14,16,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,14,16,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![15,18,14,16,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_26
  · have he : Function.update (![15,1,14,16,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![15,1,14,16,5,6,7,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_27

def factor318_16 : List (Row 7) :=
  [(1,![-5261,-3566,3259,-3386,3009,-9822,-1461]),
    (1,![-8425,-4713,-7462,7888,-380,1829,-6164]),
    (1,![-1138,-8064,5801,5126,-9527,-374,7735])]

theorem node318_29 : Proves bank318 ![15,1,14,4,5,6,7,8,9,10,16,12,13] :=
  terminal (l := factor318_16) (by decide +kernel)

theorem node318_30 : Proves bank318 ![15,1,14,4,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {3,10}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,14,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 16 = ![15,1,14,16,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_28
  · have he : Function.update (![15,1,14,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 16 = ![15,1,14,4,5,6,7,8,9,10,16,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_29

def factor318_17 : List (Row 7) :=
  [(1,![-6420,-4622,2731,-1265,2069,-9085,-188]),
    (1,![-7187,-5485,-6624,9273,-2595,4071,-3621]),
    (1,![-2663,6965,-6973,-3518,9431,-927,-9317])]

theorem node318_31 : Proves bank318 ![15,14,21,20,5,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_17) (by decide +kernel)

def factor318_18 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![-5945,-4693,2863,-285,927,-7978,561]),
    (1,![-7603,-4721,-7816,8202,-1122,4800,-5897]),
    (1,![-2611,7460,-5538,-5710,9891,-3642,-8054])]

theorem node318_32 : Proves bank318 ![15,14,3,20,5,6,7,8,9,21,11,12,13] :=
  terminal (l := factor318_18) (by decide +kernel)

theorem node318_33 : Proves bank318 ![15,14,3,20,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {2,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,3,20,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 2 21 = ![15,14,21,20,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_31
  · have he : Function.update (![15,14,3,20,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 21 = ![15,14,3,20,5,6,7,8,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_32

def factor318_19 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,-1]),
    (1,![-5782,-4177,2946,-961,989,-8345,-252]),
    (1,![-7341,-357,-9520,3702,3874,2221,-9414]),
    (1,![-3557,-9077,801,9238,-9164,5038,3357])]

theorem node318_34 : Proves bank318 ![15,14,3,4,5,6,7,8,9,20,11,12,13] :=
  terminal (l := factor318_19) (by decide +kernel)

theorem node318_35 : Proves bank318 ![15,14,3,4,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {3,9}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 20 = ![15,14,3,20,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_33
  · have he : Function.update (![15,14,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 20 = ![15,14,3,4,5,6,7,8,9,20,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_34

end

end QubitSettings.Seven.Census.Thirteen.Loss
