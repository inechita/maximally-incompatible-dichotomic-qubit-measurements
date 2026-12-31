import QubitMeasurements.Seven.TenA10MoreData566

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10More

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux566A : Finset (Fin 14) := {0,1,3,6,10,13}
def domain566A : Finset (Fin 14) := (Finset.univ |>.erase 9)

theorem grants566A :
    ∀ j ∈ domain566A, Grant (paidRow566 j) source566 (band core566 aux566A j) :=
  by decide +kernel

theorem cover566A : Paid source566 core566 aux566A domain566A :=
  fun j hj => ⟨_,grants566A j hj⟩

def cut566A_0 : List (Row 7) := [(1,![-1,0,0,-1,-1,0,0]), (1,![2,2,0,1,-1,-2,0]), (1,![87,127,5886,-6385,5573,-6991,146]), (1,![-9856,-1499,-4836,6110,5000,-5857,-1987]), (1,![-1678,-9884,6475,4676,-6625,-4096,9797])]

theorem node566A_0 : Proves book566 ![0,23,3,4,5,6,7,8,21,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_0) (by decide +kernel)

def cut566A_1 : List (Row 7) := [(1,![6,3,6,9,-2,-3,-7]), (1,![0,14,-6,11,7,-8,18]), (1,![4760,1537,-2086,1763,-5795,8980,3050]), (1,![-7531,-1251,-8211,7994,-353,2374,-5515]), (1,![-4537,-9800,5310,5740,-8140,-3700,7762])]

theorem node566A_1 : Proves book566 ![0,1,3,4,5,6,7,23,21,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_1) (by decide +kernel)

theorem node566A_2 : Proves book566 ![0,1,3,4,5,6,7,8,21,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,7}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,21,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,3,4,5,6,7,8,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_0
  · have he : Function.update (![0,1,3,4,5,6,7,8,21,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 7 23 = ![0,1,3,4,5,6,7,23,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_1

def cut566A_3 : List (Row 7) := [(1,![0,-1,-1,-1,0,0,1]), (1,![-1,-1,2,-1,-1,2,-3]), (1,![-9730,-7412,-1825,5593,1619,-4626,-2355]), (1,![-2296,6665,-6208,-2173,6809,1299,-9713]), (1,![141,775,-7622,7997,-7140,8768,-252])]

theorem node566A_3 : Proves book566 ![0,23,3,4,21,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_3) (by decide +kernel)

def cut566A_4 : List (Row 7) := [(1,![1,0,1,1,0,0,-1]), (1,![-1,2,-1,3,2,-2,3]), (1,![-5151,-21,-3777,-1281,6714,-1836,-9787]), (1,![-5524,-8705,6828,64,-541,-8772,1556]), (1,![-6551,-4917,-6251,9915,-7388,4432,-1327])]

theorem node566A_4 : Proves book566 ![0,1,3,4,21,6,7,23,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_4) (by decide +kernel)

theorem node566A_5 : Proves book566 ![0,1,3,4,21,6,7,8,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,7}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,21,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,3,4,21,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_3
  · have he : Function.update (![0,1,3,4,21,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 7 23 = ![0,1,3,4,21,6,7,23,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_4

theorem node566A_6 : Proves book566 ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {8,4}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 8 21 = ![0,1,3,4,5,6,7,8,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_2
  · have he : Function.update (![0,1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 4 21 = ![0,1,3,4,21,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_5

theorem map566A_2 :
    MapOK source566 core566 aux566A domain566A 2 (select book566 ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,19,20])
      ![0,1,0,2,3,4,5,6,7,0,8,9,10,11] ![12,13,0,14,0,0,15,0,0,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch566A_2 : Scarce source566 core566 aux566A domain566A 2 :=
  use_cone map566A_2 payable566 node566A_6

def cut566A_8 : List (Row 7) := [(1,![1,-1,-2,0,-1,-1,0]), (1,![-4,1,-2,-1,-3,0,2]), (1,![0,-9,11,-21,-8,5,-2]), (1,![1073,3803,3838,-3201,3806,-7017,6697]), (1,![-9906,-5127,500,-493,5867,-6332,-5992]), (1,![-821,-7695,9218,9459,-7145,-3261,4382])]

theorem node566A_8 : Proves book566 ![0,23,2,3,5,6,7,8,21,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_8) (by decide +kernel)

def cut566A_9 : List (Row 7) := [(1,![-1,1,2,0,0,1,-1]), (1,![0,2,-1,4,2,-2,0]), (1,![2484,1961,6735,-4506,3003,-7781,6354]), (1,![-8039,-3545,-262,-4098,4922,-5355,-7277]), (1,![-5401,-9141,7384,7929,-8168,-3277,2574])]

theorem node566A_9 : Proves book566 ![0,1,2,3,5,6,7,23,21,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_9) (by decide +kernel)

theorem node566A_10 : Proves book566 ![0,1,2,3,5,6,7,8,21,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,7}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,21,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,2,3,5,6,7,8,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_8
  · have he : Function.update (![0,1,2,3,5,6,7,8,21,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 7 23 = ![0,1,2,3,5,6,7,23,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_9

def cut566A_11 : List (Row 7) := [(1,![4,0,1,2,0,-2,-4]), (1,![-2,5,-3,7,4,-3,2]), (1,![-5384,-3635,-6771,2812,-339,4328,-8641]), (1,![-2645,-8175,5030,8926,-6581,-975,3820]), (1,![-7998,-4464,5367,-3518,7519,-8960,-3272])]

theorem node566A_11 : Proves book566 ![0,23,2,3,21,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_11) (by decide +kernel)

def cut566A_12 : List (Row 7) := [(1,![-6,-4,-9,-9,0,0,9]), (1,![3,-4,7,-14,-14,7,-6]), (1,![-4844,-1558,-4588,-1862,3925,1206,-9995]), (1,![-610,-1371,8120,-7373,7455,-8831,18]), (1,![-8725,-9780,3602,6491,-5383,-4529,230])]

theorem node566A_12 : Proves book566 ![0,1,2,3,21,6,7,23,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_12) (by decide +kernel)

theorem node566A_13 : Proves book566 ![0,1,2,3,21,6,7,8,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,7}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,21,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,2,3,21,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_11
  · have he : Function.update (![0,1,2,3,21,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 7 23 = ![0,1,2,3,21,6,7,23,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_12

theorem node566A_14 : Proves book566 ![0,1,2,3,5,6,7,8,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {8,4}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 8 21 = ![0,1,2,3,5,6,7,8,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_10
  · have he : Function.update (![0,1,2,3,5,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 4 21 = ![0,1,2,3,21,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_13

theorem map566A_4 :
    MapOK source566 core566 aux566A domain566A 4 (select book566 ![0,1,2,3,5,6,7,8,10,11,12,13,14,15,16,17,19,20])
      ![0,1,2,3,0,4,5,6,7,0,8,9,10,11] ![12,13,0,14,0,0,15,0,0,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch566A_4 : Scarce source566 core566 aux566A domain566A 4 :=
  use_cone map566A_4 payable566 node566A_14

def cut566A_16 : List (Row 7) := [(1,![-1,0,-2,-2,0,0,2]), (1,![-1,3,-1,3,2,-1,2]), (1,![506,5127,-4820,-4170,6167,2995,-8439]), (1,![-3516,-1829,-8752,8999,-5529,5933,-2705]), (1,![-9346,-8386,-366,1263,5600,-7469,-4629])]

theorem node566A_16 : Proves book566 ![0,23,2,3,4,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_16) (by decide +kernel)

def cut566A_17 : List (Row 7) := [(1,![-1,-1,-4,-3,0,0,3]), (1,![1,-2,1,-7,-7,1,-5]), (1,![-4129,930,-4524,-1877,6972,-624,-9815]), (1,![-6050,-8460,6210,-360,604,-9048,-46]), (1,![-6805,-5246,-6398,9814,-7140,4208,-1902])]

theorem node566A_17 : Proves book566 ![0,1,2,3,4,6,7,23,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_17) (by decide +kernel)

theorem node566A_18 : Proves book566 ![0,1,2,3,4,6,7,8,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,7}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,2,3,4,6,7,8,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_16
  · have he : Function.update (![0,1,2,3,4,6,7,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 7 23 = ![0,1,2,3,4,6,7,23,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_17

theorem map566A_5 :
    MapOK source566 core566 aux566A domain566A 5 (select book566 ![0,1,2,3,4,6,7,8,10,11,12,13,14,15,16,17,19,20])
      ![0,1,2,3,4,0,5,6,7,0,8,9,10,11] ![12,13,0,14,0,0,15,0,0,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch566A_5 : Scarce source566 core566 aux566A domain566A 5 :=
  use_cone map566A_5 payable566 node566A_18

def cut566A_20 : List (Row 7) := [(1,![1,1,1,2,0,0,-2]), (1,![-1,3,1,2,2,-5,5]), (1,![-5071,654,-7955,8965,-1218,4056,389]), (1,![-2530,-9044,6048,4370,-7453,-2037,3090]), (1,![-8237,-4212,-320,698,6552,-8908,-9500])]

theorem node566A_20 : Proves book566 ![0,23,2,3,4,5,6,8,21,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_20) (by decide +kernel)

def cut566A_21 : List (Row 7) := [(1,![0,0,0,0,-1,0,0]), (1,![-1,1,0,0,0,-1,1]), (1,![1825,-4626,9730,-5593,-1619,-7412,2355]), (1,![-6208,-1299,-2296,-2173,6808,-6665,-9713]), (1,![-7622,-8768,141,7997,-7140,-775,-252])]

theorem node566A_21 : Proves book566 ![0,1,2,3,4,5,6,23,21,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_21) (by decide +kernel)

theorem node566A_22 : Proves book566 ![0,1,2,3,4,5,6,8,21,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,7}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,21,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,2,3,4,5,6,8,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_20
  · have he : Function.update (![0,1,2,3,4,5,6,8,21,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 7 23 = ![0,1,2,3,4,5,6,23,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_21

def cut566A_23 : List (Row 7) := [(1,![0,1,-2,-1,-2,-3,0]), (1,![3,2,3,4,-1,-1,-4]), (1,![-1,5,0,6,4,-5,7]), (1,![335,-7138,7934,362,-4614,-3433,5765]), (1,![-6794,-5126,-5546,9952,-4542,2743,-946]), (1,![-7328,-4768,2500,-884,7618,-8981,-8113])]

theorem node566A_23 : Proves book566 ![0,23,2,3,4,21,6,8,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_23) (by decide +kernel)

def cut566A_24 : List (Row 7) := [(1,![0,0,-2,0,0,-2,1]), (1,![4,-8,-4,-6,0,3,-1]), (1,![-3777,1835,-5150,-1280,6715,21,-9787]), (1,![-6828,-8772,5525,-64,541,-8706,-1556]), (1,![-6251,-4433,-6551,9916,-7388,4917,-1326])]

theorem node566A_24 : Proves book566 ![0,1,2,3,4,21,6,23,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_24) (by decide +kernel)

theorem node566A_25 : Proves book566 ![0,1,2,3,4,21,6,8,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,7}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,21,6,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,2,3,4,21,6,8,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_23
  · have he : Function.update (![0,1,2,3,4,21,6,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 7 23 = ![0,1,2,3,4,21,6,23,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_24

theorem node566A_26 : Proves book566 ![0,1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {8,5}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 8 21 = ![0,1,2,3,4,5,6,8,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_22
  · have he : Function.update (![0,1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 5 21 = ![0,1,2,3,4,21,6,8,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_25

theorem map566A_7 :
    MapOK source566 core566 aux566A domain566A 7 (select book566 ![0,1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,19,20])
      ![0,1,2,3,4,5,6,0,7,0,8,9,10,11] ![12,13,0,14,0,0,15,0,0,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch566A_7 : Scarce source566 core566 aux566A domain566A 7 :=
  use_cone map566A_7 payable566 node566A_26

def cut566A_28 : List (Row 7) := [(1,![1,1,1,3,1,-1,-1]), (1,![2,-2,4,-1,-2,5,-4]), (1,![-4820,-2995,506,-4170,6167,-5127,-8439]), (1,![-8752,-5933,-3516,8999,-5529,1829,-2705]), (1,![-366,7469,-9346,1263,5600,8386,-4629])]

theorem node566A_28 : Proves book566 ![0,1,2,3,4,5,6,7,21,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_28) (by decide +kernel)

def cut566A_29 : List (Row 7) := [(1,![-2,-1,-2,-3,0,1,2]), (1,![-3,4,-1,4,3,-3,4]), (1,![-4525,624,-4128,-1878,6972,-930,-9815]), (1,![-6209,-9048,6050,359,-604,-8461,46]), (1,![-6398,-4208,-6805,9813,-7141,5245,-1903])]

theorem node566A_29 : Proves book566 ![0,1,2,3,4,21,6,7,10,11,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_29) (by decide +kernel)

theorem node566A_30 : Proves book566 ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,19,20] := by
  refine divide (g := {8,5}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 8 21 = ![0,1,2,3,4,5,6,7,21,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_28
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 5 21 = ![0,1,2,3,4,21,6,7,10,11,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_29

theorem map566A_8 :
    MapOK source566 core566 aux566A domain566A 8 (select book566 ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17,19,20])
      ![0,1,2,3,4,5,6,7,0,0,8,9,10,11] ![12,13,0,14,0,0,15,0,0,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch566A_8 : Scarce source566 core566 aux566A domain566A 8 :=
  use_cone map566A_8 payable566 node566A_30

def cut566A_32 : List (Row 7) := [(1,![-3,-2,-4,-3,0,1,3]), (1,![-1,-5,3,-13,0,2,-12]), (1,![-1354,3361,1044,-3836,8155,-7004,1639]), (1,![-2738,-8657,8673,1694,-3621,-6667,3457]), (1,![-9520,-3703,-4863,9076,4510,-2542,-9237])]

theorem node566A_32 : Proves book566 ![0,23,2,3,4,5,6,7,8,21,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_32) (by decide +kernel)

def cut566A_33 : List (Row 7) := [(1,![4,2,3,4,0,-2,-3]), (1,![2,-5,4,-7,-4,4,-9]), (1,![-218,-7037,3414,4661,-8192,1046,5226]), (1,![-3414,-4937,7873,-2997,5463,-9898,1282]), (1,![-9394,-5105,-5130,8322,1735,-947,-8426])]

theorem node566A_33 : Proves book566 ![0,23,2,3,4,21,6,7,8,10,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_33) (by decide +kernel)

theorem node566A_34 : Proves book566 ![0,23,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20] := by
  refine divide (g := {9,5}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,23,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 9 21 = ![0,23,2,3,4,5,6,7,8,21,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_32
  · have he : Function.update (![0,23,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 5 21 = ![0,23,2,3,4,21,6,7,8,10,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_33

def cut566A_35 : List (Row 7) := [(1,![1,0,2,2,1,0,-1]), (1,![1,-3,2,-5,-1,3,-6]), (1,![-3581,12,1241,-3448,7315,-8187,-3508]), (1,![-2593,-8549,8355,646,-6494,-5683,4660]), (1,![-8967,-5184,-5350,9362,-2067,793,-8120])]

theorem node566A_35 : Proves book566 ![0,1,2,3,4,5,6,7,23,21,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_35) (by decide +kernel)

def cut566A_36 : List (Row 7) := [(1,![0,-1,0,0,2,1,1]), (1,![-3,-1,-4,-5,0,1,4]), (1,![3,-5,3,-7,-5,5,-7]), (1,![-3354,1649,-3352,-2652,7924,-1650,-8777]), (1,![-6262,-8697,6264,0,-1,-8697,1]), (1,![-7035,-4649,-7035,9640,-6096,4648,-4788])]

theorem node566A_36 : Proves book566 ![0,1,2,3,4,21,6,7,23,10,12,13,14,15,16,17,19,20] :=
  Thirteen.Loss.terminal (l := cut566A_36) (by decide +kernel)

theorem node566A_37 : Proves book566 ![0,1,2,3,4,5,6,7,23,10,12,13,14,15,16,17,19,20] := by
  refine divide (g := {9,5}) (t := 21) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,23,10,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 9 21 = ![0,1,2,3,4,5,6,7,23,21,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_35
  · have he : Function.update (![0,1,2,3,4,5,6,7,23,10,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 5 21 = ![0,1,2,3,4,21,6,7,23,10,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_36

theorem node566A_38 : Proves book566 ![0,1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20] := by
  refine divide (g := {1,8}) (t := 23) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 1 23 = ![0,23,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_34
  · have he : Function.update (![0,1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20] : Fin 18 → Fin 24) 8 23 = ![0,1,2,3,4,5,6,7,23,10,12,13,14,15,16,17,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node566A_37

theorem map566A_11 :
    MapOK source566 core566 aux566A domain566A 11 (select book566 ![0,1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,20])
      ![0,1,2,3,4,5,6,7,8,0,9,0,10,11] ![12,13,0,14,0,0,15,0,0,0,16,0,0,17] 60 60 := by
  constructor <;> decide +kernel

theorem branch566A_11 : Scarce source566 core566 aux566A domain566A 11 :=
  use_cone map566A_11 payable566 node566A_38

theorem ready566A : Ready source566 domain566A := by
  refine solve body566 (by decide +kernel) (by decide +kernel) cover566A ?_
  intro j hj
  simp only [core566,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch566A_2
  · exact branch566A_4
  · exact branch566A_5
  · exact branch566A_7
  · exact branch566A_8
  · exact branch566A_11

end

end QubitSettings.Seven.Census.Deletion.Ten.A10More
