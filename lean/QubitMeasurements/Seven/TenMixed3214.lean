import QubitMeasurements.Seven.TenMixedData3214

/-! All six minima for (12,3214). Each further pivot compares the full closed pair of cones, allowing equal coefficients. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Mixed

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def factor3214_0 : List (Row 7) := [(1,![10,-4,2,7,8,-2,-6]), (1,![-11,-13,1,17,-10,3,-3]), (1,![-3984,444,2390,1846,3235,-9566,3481]), (1,![-2568,8982,-9008,8170,4440,2747,1191]), (1,![-8803,-4368,-3620,-5459,8354,948,-9297])]

theorem node3214_0 : Proves book3214 ![0,2,3,4,17,15,16,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_0) (by decide +kernel)

def factor3214_1 : List (Row 7) := [(1,![-1,2,0,-1,-2,-1,-1]), (1,![-4,-4,0,4,-4,1,0]), (1,![3359,-201,-2826,-1436,-2452,9801,-3682]), (1,![-8120,3916,-8491,2642,9096,1684,-3710]), (1,![-4769,-9197,4459,-9535,3348,-1031,-8523])]

theorem node3214_1 : Proves book3214 ![0,2,3,4,5,15,16,8,9,10,11,12,13,17] :=
  Thirteen.Loss.terminal (l := factor3214_1) (by decide +kernel)

theorem node3214_2 : Proves book3214 ![0,2,3,4,5,15,16,8,9,10,11,12,13,14] := by
  refine divide (g := {4,13}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,15,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 17 = ![0,2,3,4,17,15,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_0
  · have he : Function.update (![0,2,3,4,5,15,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 13 17 = ![0,2,3,4,5,15,16,8,9,10,11,12,13,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_1

def factor3214_3 : List (Row 7) := [(1,![-3,1,-2,-2,-4,0,1]), (1,![-5,-5,1,8,-4,0,-2]), (1,![-3482,-1128,4033,-1202,2936,-9467,2245]), (1,![-4789,8378,-8392,7474,6153,-1446,1716]), (1,![-8056,-5338,-3642,-6531,7313,2871,-9590])]

theorem node3214_3 : Proves book3214 ![0,2,16,4,20,15,7,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_3) (by decide +kernel)

def factor3214_4 : List (Row 7) := [(1,![0,0,0,0,-1,0,0]), (1,![-1,-1,0,2,-1,0,0]), (1,![-2922,-899,4191,-743,2299,-9670,2545]), (1,![-8512,4100,-8528,2691,9226,-212,-2633]), (1,![-4356,-9074,3110,-9600,3091,2532,-9303])]

theorem node3214_4 : Proves book3214 ![0,2,16,4,5,15,7,8,9,10,11,20,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_4) (by decide +kernel)

theorem node3214_5 : Proves book3214 ![0,2,16,4,5,15,7,8,9,10,11,12,13,14] := by
  refine divide (g := {4,11}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,16,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 20 = ![0,2,16,4,20,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_3
  · have he : Function.update (![0,2,16,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 11 20 = ![0,2,16,4,5,15,7,8,9,10,11,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_4

theorem node3214_6 : Proves book3214 ![0,2,3,4,5,15,7,8,9,10,11,12,13,14] := by
  refine divide (g := {6,2}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 16 = ![0,2,3,4,5,15,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_2
  · have he : Function.update (![0,2,3,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 2 16 = ![0,2,16,4,5,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_5

def factor3214_7 : List (Row 7) := [(1,![-5,0,-2,-3,-4,1,4]), (1,![-12,-17,2,23,-11,4,-5]), (1,![-4262,530,2356,1986,3539,-9483,3487]), (1,![1893,-9138,8766,-8191,-4153,-2891,-1205]), (1,![-8844,-4023,-4191,-5379,8378,1291,-9292])]

theorem node3214_7 : Proves book3214 ![0,2,3,4,15,6,16,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_7) (by decide +kernel)

def factor3214_8 : List (Row 7) := [(1,![-2,1,-1,-2,-3,-1,0]), (1,![-5,-6,0,7,-4,0,-1]), (1,![-3876,-1323,4199,-1274,3103,-9366,2262]), (1,![-4251,8585,-7948,7497,6057,-1580,1864]), (1,![-8177,-4951,-4377,-6491,7324,3121,-9559])]

theorem node3214_8 : Proves book3214 ![0,2,16,4,15,6,7,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_8) (by decide +kernel)

theorem node3214_9 : Proves book3214 ![0,2,3,4,15,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {6,2}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,15,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 16 = ![0,2,3,4,15,6,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_7
  · have he : Function.update (![0,2,3,4,15,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 2 16 = ![0,2,16,4,15,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_8

theorem node3214_10 : Proves book3214 ![0,2,3,4,5,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {5,4}) (t := 15) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 5 15 = ![0,2,3,4,5,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_6
  · have he : Function.update (![0,2,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 15 = ![0,2,3,4,15,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_9

theorem map3214_1 :
    MapOK source3214 core3214 hot3214 Finset.univ 1 (select book3214 ![0,2,3,4,5,6,7,8,9,10,11,12,13,14])
      ![0,0,1,2,3,4,5,6,7,8,9,10] ![0,0,0,11,0,12,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3214_1 : Scarce source3214 core3214 hot3214 Finset.univ 1 :=
  use_cone map3214_1 payable3214 node3214_10

def factor3214_12 : List (Row 7) := [(1,![-1,1,0,-1,-2,0,0]), (1,![-2,-3,1,3,-2,-1,0]), (1,![3013,-977,-3100,928,-4177,9794,-3012]), (1,![-5087,8101,-8749,8773,3341,686,1590]), (1,![-8062,-5778,-3714,-4704,8447,1887,-9400])]

theorem node3214_12 : Proves book3214 ![0,1,16,4,20,15,7,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_12) (by decide +kernel)

def factor3214_13 : List (Row 7) := [(1,![1,-1,1,1,1,0,0]), (1,![-2,-2,1,2,-2,0,0]), (1,![2206,-808,-3399,889,-3463,9933,-3273]), (1,![-9135,2933,-8545,4031,8134,767,-3190]), (1,![-3412,-9524,3923,-9106,4670,839,-8892])]

theorem node3214_13 : Proves book3214 ![0,1,16,4,5,15,7,8,9,10,11,20,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_13) (by decide +kernel)

theorem node3214_14 : Proves book3214 ![0,1,16,4,5,15,7,8,9,10,11,12,13,14] := by
  refine divide (g := {4,11}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,16,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 20 = ![0,1,16,4,20,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_12
  · have he : Function.update (![0,1,16,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 11 20 = ![0,1,16,4,5,15,7,8,9,10,11,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_13

def factor3214_15 : List (Row 7) := [(1,![1,0,1,1,1,0,-1]), (1,![-5,-8,2,8,-6,0,0]), (1,![3306,-2112,-1529,-1765,-3422,8911,-3994]), (1,![-4841,7540,-9664,8401,3108,4503,-622]), (1,![-8099,-6217,-2057,-5126,8865,-531,-9144])]

theorem node3214_15 : Proves book3214 ![0,1,3,4,17,15,16,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_15) (by decide +kernel)

def factor3214_16 : List (Row 7) := [(1,![2,-1,1,3,2,0,-1]), (1,![-3,-4,1,4,-4,0,0]), (1,![2604,-1699,-1977,-1136,-3039,9345,-4193]), (1,![-9099,2226,-8153,3572,8246,2236,-4671]), (1,![-3224,-9598,5438,-9269,4767,-2764,-7782])]

theorem node3214_16 : Proves book3214 ![0,1,3,4,5,15,16,8,9,10,11,12,13,17] :=
  Thirteen.Loss.terminal (l := factor3214_16) (by decide +kernel)

theorem node3214_17 : Proves book3214 ![0,1,3,4,5,15,16,8,9,10,11,12,13,14] := by
  refine divide (g := {4,13}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,15,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 17 = ![0,1,3,4,17,15,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_15
  · have he : Function.update (![0,1,3,4,5,15,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 13 17 = ![0,1,3,4,5,15,16,8,9,10,11,12,13,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_16

theorem node3214_18 : Proves book3214 ![0,1,3,4,5,15,7,8,9,10,11,12,13,14] := by
  refine divide (g := {2,6}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 2 16 = ![0,1,16,4,5,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_14
  · have he : Function.update (![0,1,3,4,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 16 = ![0,1,3,4,5,15,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_17

def factor3214_19 : List (Row 7) := [(1,![1,-1,1,1,3,2,2]), (1,![-5,-10,2,10,-5,0,1]), (1,![3577,-2400,-1361,-2037,-3574,8646,-4035]), (1,![-4291,7654,-9520,8624,2132,5015,-643]), (1,![-8291,-5967,-2733,-4629,9091,-248,-9125])]

theorem node3214_19 : Proves book3214 ![0,1,3,4,15,6,16,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_19) (by decide +kernel)

def factor3214_20 : List (Row 7) := [(1,![2,-1,1,1,2,0,0]), (1,![-2,-3,1,3,-2,0,0]), (1,![3378,-1389,-2891,655,-4522,9714,-3168]), (1,![-4698,8137,-8575,9004,2489,1286,1499]), (1,![-8153,-5641,-4250,-4296,8562,1986,-9364])]

theorem node3214_20 : Proves book3214 ![0,1,16,4,15,6,7,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_20) (by decide +kernel)

theorem node3214_21 : Proves book3214 ![0,1,3,4,15,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {6,2}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,15,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 16 = ![0,1,3,4,15,6,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_19
  · have he : Function.update (![0,1,3,4,15,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 2 16 = ![0,1,16,4,15,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_20

theorem node3214_22 : Proves book3214 ![0,1,3,4,5,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {5,4}) (t := 15) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 5 15 = ![0,1,3,4,5,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_18
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 15 = ![0,1,3,4,15,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_21

theorem map3214_2 :
    MapOK source3214 core3214 hot3214 Finset.univ 2 (select book3214 ![0,1,3,4,5,6,7,8,9,10,11,12,13,14])
      ![0,1,0,2,3,4,5,6,7,8,9,10] ![0,0,0,11,0,12,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3214_2 : Scarce source3214 core3214 hot3214 Finset.univ 2 :=
  use_cone map3214_2 payable3214 node3214_22

def factor3214_24 : List (Row 7) := [(1,![3,-3,1,3,4,1,1]), (1,![5,8,0,-9,7,-1,3]), (1,![-4180,-978,3013,927,3014,-9794,3100]), (1,![3342,8098,-1586,8771,-5090,-690,8751]), (1,![-8445,5782,-9400,4708,8060,1886,-3710])]

theorem node3214_24 : Proves book3214 ![0,1,2,3,17,15,16,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_24) (by decide +kernel)

def factor3214_25 : List (Row 7) := [(1,![-2,0,0,-1,-1,0,1]), (1,![1,2,0,-2,2,0,1]), (1,![-3463,-808,3273,889,2206,-9933,3399]), (1,![8133,2933,3190,4031,-9135,-767,8545]), (1,![-4670,9524,-8892,9106,3412,838,3923])]

theorem node3214_25 : Proves book3214 ![0,1,2,3,5,15,16,8,9,10,11,12,13,17] :=
  Thirteen.Loss.terminal (l := factor3214_25) (by decide +kernel)

theorem node3214_26 : Proves book3214 ![0,1,2,3,5,15,16,8,9,10,11,12,13,14] := by
  refine divide (g := {4,13}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,15,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 17 = ![0,1,2,3,17,15,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_24
  · have he : Function.update (![0,1,2,3,5,15,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 13 17 = ![0,1,2,3,5,15,16,8,9,10,11,12,13,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_25

def factor3214_27 : List (Row 7) := [(1,![1,0,0,1,1,0,0]), (1,![5,7,-1,-8,4,-1,1]), (1,![-3421,-2112,3994,-1765,3307,-8911,1530]), (1,![3107,7540,621,8401,-4841,-4503,9664]), (1,![-8866,6217,-9145,5125,8099,-531,-2058])]

theorem node3214_27 : Proves book3214 ![0,1,2,16,20,15,7,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_27) (by decide +kernel)

def factor3214_28 : List (Row 7) := [(1,![3,-1,1,3,3,0,-1]), (1,![4,4,-1,-5,3,-1,1]), (1,![-3039,-1699,4193,-1136,2604,-9345,1977]), (1,![8246,2226,4671,3572,-9099,-2236,8153]), (1,![-4767,9598,-7782,9269,3224,-2764,5438])]

theorem node3214_28 : Proves book3214 ![0,1,2,16,5,15,7,8,9,10,11,20,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_28) (by decide +kernel)

theorem node3214_29 : Proves book3214 ![0,1,2,16,5,15,7,8,9,10,11,12,13,14] := by
  refine divide (g := {4,11}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,16,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 20 = ![0,1,2,16,20,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_27
  · have he : Function.update (![0,1,2,16,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 11 20 = ![0,1,2,16,5,15,7,8,9,10,11,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_28

theorem node3214_30 : Proves book3214 ![0,1,2,3,5,15,7,8,9,10,11,12,13,14] := by
  refine divide (g := {6,3}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 16 = ![0,1,2,3,5,15,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_26
  · have he : Function.update (![0,1,2,3,5,15,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 3 16 = ![0,1,2,16,5,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_29

def factor3214_31 : List (Row 7) := [(1,![-2,1,0,-1,-2,0,1]), (1,![-2,-3,0,3,-2,0,-1]), (1,![-4522,-1389,3168,655,3378,-9714,2891]), (1,![2489,8137,-1499,9004,-4698,-1286,8575]), (1,![-8562,5641,-9364,4296,8153,1986,-4250])]

theorem node3214_31 : Proves book3214 ![0,1,2,3,15,6,16,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_31) (by decide +kernel)

def factor3214_32 : List (Row 7) := [(1,![-2,1,0,-2,-3,0,0]), (1,![4,7,0,-6,3,0,1]), (1,![-3574,-2401,4035,-2036,3577,-8646,1361]), (1,![2132,7654,643,8624,-4291,-5015,9520]), (1,![-9091,5967,-9125,4630,8291,-248,-2733])]

theorem node3214_32 : Proves book3214 ![0,1,2,16,15,6,7,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_32) (by decide +kernel)

theorem node3214_33 : Proves book3214 ![0,1,2,3,15,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {6,3}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,15,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 16 = ![0,1,2,3,15,6,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_31
  · have he : Function.update (![0,1,2,3,15,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 3 16 = ![0,1,2,16,15,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_32

theorem node3214_34 : Proves book3214 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14] := by
  refine divide (g := {5,4}) (t := 15) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 5 15 = ![0,1,2,3,5,15,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_30
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 4 15 = ![0,1,2,3,15,6,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_33

theorem map3214_4 :
    MapOK source3214 core3214 hot3214 Finset.univ 4 (select book3214 ![0,1,2,3,5,6,7,8,9,10,11,12,13,14])
      ![0,1,2,3,0,4,5,6,7,8,9,10] ![0,0,0,11,0,12,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3214_4 : Scarce source3214 core3214 hot3214 Finset.univ 4 :=
  use_cone map3214_4 payable3214 node3214_34

def factor3214_36 : List (Row 7) := [(1,![1,0,0,1,1,0,0]), (1,![-3,-4,0,4,-3,0,0]), (1,![-1658,1,2379,-1,1660,-9998,2379]), (1,![9860,0,6798,0,-9859,-37,6798]), (1,![0,-9998,6934,-9998,0,-1,-6934])]

theorem node3214_36 : Proves book3214 ![0,1,2,18,4,17,16,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_36) (by decide +kernel)

def factor3214_37 : List (Row 7) := [(1,![-5,3,0,-6,-3,1,3]), (1,![-20,-18,1,17,-19,3,1]), (1,![-2008,589,1603,1507,1427,-9578,3098]), (1,![-9794,-261,-6448,-96,9896,46,-7334]), (1,![-53,-9977,7471,-9883,-12,-2866,-6048])]

theorem node3214_37 : Proves book3214 ![0,1,2,3,4,17,16,8,9,10,11,12,13,18] :=
  Thirteen.Loss.terminal (l := factor3214_37) (by decide +kernel)

theorem node3214_38 : Proves book3214 ![0,1,2,3,4,17,16,8,9,10,11,12,13,14] := by
  refine divide (g := {3,13}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,17,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 3 18 = ![0,1,2,18,4,17,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_36
  · have he : Function.update (![0,1,2,3,4,17,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 13 18 = ![0,1,2,3,4,17,16,8,9,10,11,12,13,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_37

def factor3214_39 : List (Row 7) := [(1,![-4,2,-1,-3,-3,0,1]), (1,![-5,-6,1,8,-6,1,-1]), (1,![-1865,607,1594,1429,1333,-9581,3091]), (1,![-9814,135,-6581,285,9902,11,-6923]), (1,![-407,-9979,7356,-9891,352,-2859,-6517])]

theorem node3214_39 : Proves book3214 ![0,1,2,3,4,5,16,8,9,10,11,12,13,17] :=
  Thirteen.Loss.terminal (l := factor3214_39) (by decide +kernel)

theorem node3214_40 : Proves book3214 ![0,1,2,3,4,5,16,8,9,10,11,12,13,14] := by
  refine divide (g := {5,13}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 5 17 = ![0,1,2,3,4,17,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_38
  · have he : Function.update (![0,1,2,3,4,5,16,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 13 17 = ![0,1,2,3,4,5,16,8,9,10,11,12,13,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_39

def factor3214_41 : List (Row 7) := [(1,![1,-2,-2,0,1,0,1]), (1,![-2,-3,0,4,-3,0,-1]), (1,![-1659,-1,2379,0,1659,-9998,2379]), (1,![-9859,0,-6798,0,9859,37,-6798]), (1,![0,-9998,6934,-9998,0,1,-6934])]

theorem node3214_41 : Proves book3214 ![0,1,2,16,4,20,19,8,9,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_41) (by decide +kernel)

def factor3214_42 : List (Row 7) := [(1,![-7,6,-1,-9,-5,1,4]), (1,![-16,-13,0,12,-15,-1,2]), (1,![1436,603,-3102,1497,-1999,9575,-1597]), (1,![-9894,254,-7331,94,9796,47,-6452]), (1,![-6,-9977,6049,-9885,-58,2876,-7469])]

theorem node3214_42 : Proves book3214 ![0,1,2,16,4,20,7,8,9,10,11,19,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_42) (by decide +kernel)

theorem node3214_43 : Proves book3214 ![0,1,2,16,4,20,7,8,9,10,11,12,13,14] := by
  refine divide (g := {6,11}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,16,4,20,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 19 = ![0,1,2,16,4,20,19,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_41
  · have he : Function.update (![0,1,2,16,4,20,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 11 19 = ![0,1,2,16,4,20,7,8,9,10,11,19,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_42

def factor3214_44 : List (Row 7) := [(1,![3,-1,2,3,4,0,-1]), (1,![5,6,-2,-8,4,0,1]), (1,![-1333,-607,3091,-1429,1865,-9580,1593]), (1,![9902,135,6923,285,-9814,-11,6581]), (1,![-353,9979,-6517,9891,407,-2859,7356])]

theorem node3214_44 : Proves book3214 ![0,1,2,16,4,5,7,8,9,10,11,20,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_44) (by decide +kernel)

theorem node3214_45 : Proves book3214 ![0,1,2,16,4,5,7,8,9,10,11,12,13,14] := by
  refine divide (g := {5,11}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,16,4,5,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 5 20 = ![0,1,2,16,4,20,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_43
  · have he : Function.update (![0,1,2,16,4,5,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 11 20 = ![0,1,2,16,4,5,7,8,9,10,11,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_44

theorem node3214_46 : Proves book3214 ![0,1,2,3,4,5,7,8,9,10,11,12,13,14] := by
  refine divide (g := {6,3}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 6 16 = ![0,1,2,3,4,5,16,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_40
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12,13,14] : Fin 14 → Fin 21) 3 16 = ![0,1,2,16,4,5,7,8,9,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_45

theorem map3214_6 :
    MapOK source3214 core3214 hot3214 Finset.univ 6 (select book3214 ![0,1,2,3,4,5,7,8,9,10,11,12,13,14])
      ![0,1,2,3,4,5,0,6,7,8,9,10] ![0,0,0,11,0,12,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3214_6 : Scarce source3214 core3214 hot3214 Finset.univ 6 :=
  use_cone map3214_6 payable3214 node3214_46

def factor3214_48 : List (Row 7) := [(1,![9,-4,3,6,8,0,-3]), (1,![-10,-13,3,16,-10,-2,0]), (1,![-3235,-446,3482,-1845,3982,-9566,2389]), (1,![-4438,-8983,1191,-8171,2567,2749,-9008]), (1,![-8354,4367,-9296,5458,8804,947,-3620])]

theorem node3214_48 : Proves book3214 ![0,1,2,16,4,20,15,7,8,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_48) (by decide +kernel)

def factor3214_49 : List (Row 7) := [(1,![-2,2,1,-1,-1,1,1]), (1,![4,4,0,-4,4,1,0]), (1,![-2452,-201,3682,-1436,3359,-9801,2826]), (1,![-9096,-3916,-3710,-2641,8120,1684,-8491]), (1,![-3348,9197,-8523,9535,4769,-1031,4459])]

theorem node3214_49 : Proves book3214 ![0,1,2,16,4,5,15,7,8,10,11,20,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_49) (by decide +kernel)

theorem node3214_50 : Proves book3214 ![0,1,2,16,4,5,15,7,8,10,11,12,13,14] := by
  refine divide (g := {5,11}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,16,4,5,15,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 5 20 = ![0,1,2,16,4,20,15,7,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_48
  · have he : Function.update (![0,1,2,16,4,5,15,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 11 20 = ![0,1,2,16,4,5,15,7,8,10,11,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_49

def factor3214_51 : List (Row 7) := [(1,![-4,1,-1,-2,-3,0,2]), (1,![4,5,-2,-8,4,0,1]), (1,![-2936,1128,2245,1202,3482,-9467,4033]), (1,![-6153,-8378,1716,-7474,4789,-1446,-8392]), (1,![-7313,5338,-9590,6531,8056,2871,-3642])]

theorem node3214_51 : Proves book3214 ![0,1,2,3,4,17,15,16,8,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_51) (by decide +kernel)

def factor3214_52 : List (Row 7) := [(1,![-1,0,0,0,0,0,0]), (1,![1,1,0,-2,1,0,0]), (1,![-2299,899,2545,743,2922,-9670,4191]), (1,![-9226,-4100,-2633,-2691,8512,-212,-8528]), (1,![-3091,9074,-9303,9600,4356,2532,3110])]

theorem node3214_52 : Proves book3214 ![0,1,2,3,4,5,15,16,8,10,11,12,13,17] :=
  Thirteen.Loss.terminal (l := factor3214_52) (by decide +kernel)

theorem node3214_53 : Proves book3214 ![0,1,2,3,4,5,15,16,8,10,11,12,13,14] := by
  refine divide (g := {5,13}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,15,16,8,10,11,12,13,14] : Fin 14 → Fin 21) 5 17 = ![0,1,2,3,4,17,15,16,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_51
  · have he : Function.update (![0,1,2,3,4,5,15,16,8,10,11,12,13,14] : Fin 14 → Fin 21) 13 17 = ![0,1,2,3,4,5,15,16,8,10,11,12,13,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_52

theorem node3214_54 : Proves book3214 ![0,1,2,3,4,5,15,7,8,10,11,12,13,14] := by
  refine divide (g := {3,7}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,15,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 3 16 = ![0,1,2,16,4,5,15,7,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_50
  · have he : Function.update (![0,1,2,3,4,5,15,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 7 16 = ![0,1,2,3,4,5,15,16,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_53

def factor3214_55 : List (Row 7) := [(1,![-6,1,-7,-6,-7,-2,4]), (1,![11,15,-3,-19,12,3,0]), (1,![-3540,-532,3488,-1985,4261,-9483,2356]), (1,![-4154,-9137,1202,-8190,1894,2892,-8768]), (1,![-8377,4025,-9292,5381,8844,1291,-4188])]

theorem node3214_55 : Proves book3214 ![0,1,2,16,4,15,6,7,8,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_55) (by decide +kernel)

def factor3214_56 : List (Row 7) := [(1,![-3,1,0,-2,-2,1,1]), (1,![4,6,-1,-7,5,0,0]), (1,![-3103,1323,2263,1274,3876,-9366,4199]), (1,![-6057,-8585,1864,-7497,4251,-1580,-7948]), (1,![-7324,4951,-9559,6491,8177,3121,-4377])]

theorem node3214_56 : Proves book3214 ![0,1,2,3,4,15,6,16,8,10,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_56) (by decide +kernel)

theorem node3214_57 : Proves book3214 ![0,1,2,3,4,15,6,7,8,10,11,12,13,14] := by
  refine divide (g := {3,7}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,15,6,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 3 16 = ![0,1,2,16,4,15,6,7,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_55
  · have he : Function.update (![0,1,2,3,4,15,6,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 7 16 = ![0,1,2,3,4,15,6,16,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_56

theorem node3214_58 : Proves book3214 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14] := by
  refine divide (g := {6,5}) (t := 15) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 6 15 = ![0,1,2,3,4,5,15,7,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_54
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,11,12,13,14] : Fin 14 → Fin 21) 5 15 = ![0,1,2,3,4,15,6,7,8,10,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_57

theorem map3214_9 :
    MapOK source3214 core3214 hot3214 Finset.univ 9 (select book3214 ![0,1,2,3,4,5,6,7,8,10,11,12,13,14])
      ![0,1,2,3,4,5,6,7,8,0,9,10] ![0,0,0,11,0,12,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3214_9 : Scarce source3214 core3214 hot3214 Finset.univ 9 :=
  use_cone map3214_9 payable3214 node3214_58

def factor3214_60 : List (Row 7) := [(1,![1,0,1,1,1,0,-1]), (1,![-2624,453,443,-78,3013,-4430,705]), (1,![-4029,-5267,536,5734,-3318,-531,-467]), (1,![-88,-8480,4123,-8186,756,-426,-4284]), (1,![-8765,332,-9082,242,8905,8937,-8994])]

theorem node3214_60 : Proves book3214 ![0,1,2,3,4,15,6,16,8,9,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_60) (by decide +kernel)

def factor3214_61 : List (Row 7) := [(1,![1,0,2,1,1,1,0]), (1,![-2668,475,451,-64,3060,-4518,732]), (1,![-3949,-5181,537,5623,-3267,-525,-457]), (1,![-102,-8532,4158,-8263,794,-464,-4311]), (1,![-8789,317,-9065,260,8905,8891,-8979])]

theorem node3214_61 : Proves book3214 ![0,1,2,3,4,17,15,16,8,9,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_61) (by decide +kernel)

def factor3214_62 : List (Row 7) := [(1,![-2,1,-1,-2,-2,0,1]), (1,![24,27,-4,-33,25,-2,5]), (1,![-3194,231,818,708,2867,-8648,1421]), (1,![-3760,-9239,3915,-9214,3786,540,-8965]), (1,![-8696,3814,-9163,3817,8798,4987,-4192])]

theorem node3214_62 : Proves book3214 ![0,1,2,3,4,5,15,16,8,9,11,12,13,17] :=
  Thirteen.Loss.terminal (l := factor3214_62) (by decide +kernel)

theorem node3214_63 : Proves book3214 ![0,1,2,3,4,5,15,16,8,9,11,12,13,14] := by
  refine divide (g := {5,13}) (t := 17) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,15,16,8,9,11,12,13,14] : Fin 14 → Fin 21) 5 17 = ![0,1,2,3,4,17,15,16,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_61
  · have he : Function.update (![0,1,2,3,4,5,15,16,8,9,11,12,13,14] : Fin 14 → Fin 21) 13 17 = ![0,1,2,3,4,5,15,16,8,9,11,12,13,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_62

theorem node3214_64 : Proves book3214 ![0,1,2,3,4,5,6,16,8,9,11,12,13,14] := by
  refine divide (g := {5,6}) (t := 15) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,16,8,9,11,12,13,14] : Fin 14 → Fin 21) 5 15 = ![0,1,2,3,4,15,6,16,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_60
  · have he : Function.update (![0,1,2,3,4,5,6,16,8,9,11,12,13,14] : Fin 14 → Fin 21) 6 15 = ![0,1,2,3,4,5,15,16,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_63

def factor3214_65 : List (Row 7) := [(1,![1,-1,1,1,2,0,-1]), (1,![3013,454,-705,-79,-2624,4430,-443]), (1,![-3318,-5267,467,5734,-4030,532,-536]), (1,![-756,8480,-4284,8186,88,-426,4123]), (1,![-8905,-331,-8994,-242,8765,8937,-9082])]

theorem node3214_65 : Proves book3214 ![0,1,2,16,4,15,6,7,8,9,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_65) (by decide +kernel)

def factor3214_66 : List (Row 7) := [(1,![0,0,-1,0,0,0,0]), (1,![-1,0,-1,-1,-1,0,2]), (1,![3060,475,-732,-64,-2668,4518,-451]), (1,![-3267,-5181,457,5622,-3949,525,-537]), (1,![-794,8532,-4311,8263,102,-464,4158]), (1,![-8905,-317,-8979,-260,8789,8891,-9065])]

theorem node3214_66 : Proves book3214 ![0,1,2,16,4,20,15,7,8,9,11,12,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_66) (by decide +kernel)

def factor3214_67 : List (Row 7) := [(1,![2,-1,1,2,2,0,-1]), (1,![-25,-27,5,33,-24,-2,-4]), (1,![-2867,-231,1421,-708,3194,-8648,818]), (1,![3786,-9239,8965,-9214,-3760,-540,-3915]), (1,![-8798,-3814,-4192,-3817,8696,4987,-9163])]

theorem node3214_67 : Proves book3214 ![0,1,2,16,4,5,15,7,8,9,11,20,13,14] :=
  Thirteen.Loss.terminal (l := factor3214_67) (by decide +kernel)

theorem node3214_68 : Proves book3214 ![0,1,2,16,4,5,15,7,8,9,11,12,13,14] := by
  refine divide (g := {5,11}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,16,4,5,15,7,8,9,11,12,13,14] : Fin 14 → Fin 21) 5 20 = ![0,1,2,16,4,20,15,7,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_66
  · have he : Function.update (![0,1,2,16,4,5,15,7,8,9,11,12,13,14] : Fin 14 → Fin 21) 11 20 = ![0,1,2,16,4,5,15,7,8,9,11,20,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_67

theorem node3214_69 : Proves book3214 ![0,1,2,16,4,5,6,7,8,9,11,12,13,14] := by
  refine divide (g := {5,6}) (t := 15) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,16,4,5,6,7,8,9,11,12,13,14] : Fin 14 → Fin 21) 5 15 = ![0,1,2,16,4,15,6,7,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_65
  · have he : Function.update (![0,1,2,16,4,5,6,7,8,9,11,12,13,14] : Fin 14 → Fin 21) 6 15 = ![0,1,2,16,4,5,15,7,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_68

theorem node3214_70 : Proves book3214 ![0,1,2,3,4,5,6,7,8,9,11,12,13,14] := by
  refine divide (g := {7,3}) (t := 16) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,11,12,13,14] : Fin 14 → Fin 21) 7 16 = ![0,1,2,3,4,5,6,16,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_64
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,9,11,12,13,14] : Fin 14 → Fin 21) 3 16 = ![0,1,2,16,4,5,6,7,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node3214_69

theorem map3214_10 :
    MapOK source3214 core3214 hot3214 Finset.univ 10 (select book3214 ![0,1,2,3,4,5,6,7,8,9,11,12,13,14])
      ![0,1,2,3,4,5,6,7,8,9,0,10] ![0,0,0,11,0,12,0,13,0,0,0,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3214_10 : Scarce source3214 core3214 hot3214 Finset.univ 10 :=
  use_cone map3214_10 payable3214 node3214_70

theorem ready3214 : Ready source3214 Finset.univ := by
  refine solve body3214 (by decide +kernel) (Finset.subset_univ _) paid3214 ?_
  intro j hj
  simp only [core3214, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch3214_1
  · exact branch3214_2
  · exact branch3214_4
  · exact branch3214_6
  · exact branch3214_9
  · exact branch3214_10

theorem strict3214 : Nine.Canonical (· < benchmark) 2346376042321543189 :=
  Weighted.marked_canonical signs3214 body3214 ready3214 key3214 binding3214

end

end QubitSettings.Seven.Census.Deletion.Ten.Mixed
