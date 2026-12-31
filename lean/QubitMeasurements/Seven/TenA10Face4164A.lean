import QubitMeasurements.Seven.TenA10Data4164

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux4164A : Finset (Fin 13) := {5,6,9,12}
def domain4164A : Finset (Fin 13) := (Finset.univ |>.erase 3)

theorem grants4164A :
    ∀ j ∈ domain4164A, Grant (paidRow4164 j) source4164 (band core4164 aux4164A j) :=
  by decide +kernel

theorem cover4164A : Paid source4164 core4164 aux4164A domain4164A :=
  fun j hj => ⟨_,grants4164A j hj⟩

def cut4164A_0 : List (Row 7) := [(1,![0,-1,1,0,3,1,2]), (1,![-2,1,3,3,1,2,-2]), (1,![1945,2117,-2476,1004,-169,2979,-150]), (1,![-6713,7304,-6743,3729,9025,-7123,666]), (1,![-7149,-6491,-6955,-9222,4299,6352,-9975])]

theorem node4164A_0 : Proves book4164 ![0,2,4,20,6,7,8,9,10,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_0) (by decide +kernel)

def cut4164A_1 : List (Row 7) := [(1,![-1,0,0,-1,-1,0,1]), (1,![4,2,0,-6,1,-1,2]), (1,![2546,2088,-6745,-151,267,7623,-2231]), (1,![-7060,5120,-6916,-1182,9591,-5359,560]), (1,![-6606,-8330,2574,-9927,2810,3624,-9730])]

theorem node4164A_1 : Proves book4164 ![0,2,4,5,6,7,18,9,10,11,12,14,15,16,20] :=
  Thirteen.Loss.terminal (l := cut4164A_1) (by decide +kernel)

def cut4164A_2 : List (Row 7) := [(1,![-5,3,-1,-2,-5,1,2]), (1,![-12,-8,-4,23,-2,5,-7]), (1,![-4965,-4631,6747,-1270,393,-7054,1173]), (1,![-4538,7153,-5118,1928,8964,-5887,2159]), (1,![-7397,-5229,-5314,-9728,4410,3943,-9691])]

theorem node4164A_2 : Proves book4164 ![0,2,4,18,6,7,8,9,10,11,12,14,15,16,20] :=
  Thirteen.Loss.terminal (l := cut4164A_2) (by decide +kernel)

theorem node4164A_3 : Proves book4164 ![0,2,4,5,6,7,8,9,10,11,12,14,15,16,20] := by
  refine divide (g := {6,3}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12,14,15,16,20] : Fin 15 → Fin 21) 6 18 = ![0,2,4,5,6,7,18,9,10,11,12,14,15,16,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_1
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12,14,15,16,20] : Fin 15 → Fin 21) 3 18 = ![0,2,4,18,6,7,8,9,10,11,12,14,15,16,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_2

theorem node4164A_4 : Proves book4164 ![0,2,4,5,6,7,8,9,10,11,12,14,15,16,17] := by
  refine divide (g := {3,14}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12,14,15,16,17] : Fin 15 → Fin 21) 3 20 = ![0,2,4,20,6,7,8,9,10,11,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_0
  · have he : Function.update (![0,2,4,5,6,7,8,9,10,11,12,14,15,16,17] : Fin 15 → Fin 21) 14 20 = ![0,2,4,5,6,7,8,9,10,11,12,14,15,16,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_3

theorem map4164A_1 :
    MapOK source4164 core4164 aux4164A domain4164A 1 (select book4164 ![0,2,4,5,6,7,8,9,10,11,12,14,15,16,17])
      ![0,0,1,0,2,3,4,5,6,7,8,9,10] ![0,0,0,0,0,11,12,0,0,13,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164A_1 : Scarce source4164 core4164 aux4164A domain4164A 1 :=
  use_cone map4164A_1 payable4164 node4164A_4

def cut4164A_6 : List (Row 7) := [(1,![0,-1,3,5,1,1,-1]), (1,![7,5,0,-2,9,4,0]), (1,![193,68,5161,-2403,2498,-8296,1909]), (1,![-9936,-130,-6534,1911,9203,-2767,-2991]), (1,![-1092,-9997,5535,-9515,3005,4845,-9347])]

theorem node4164A_6 : Proves book4164 ![0,1,4,5,6,7,18,9,10,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_6) (by decide +kernel)

def cut4164A_7 : List (Row 7) := [(1,![2,0,-3,-1,1,-1,0]), (1,![0,-5,-1,3,-2,-3,0]), (1,![1366,1074,-5398,4218,-4414,7140,-871]), (1,![-8600,4645,-7315,6366,6471,-4253,740]), (1,![-4913,-8788,-4161,-6453,6213,5558,-9932])]

theorem node4164A_7 : Proves book4164 ![0,1,4,18,6,7,8,9,10,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_7) (by decide +kernel)

theorem node4164A_8 : Proves book4164 ![0,1,4,5,6,7,8,9,10,11,12,14,15,16,17] := by
  refine divide (g := {6,3}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,4,5,6,7,8,9,10,11,12,14,15,16,17] : Fin 15 → Fin 21) 6 18 = ![0,1,4,5,6,7,18,9,10,11,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_6
  · have he : Function.update (![0,1,4,5,6,7,8,9,10,11,12,14,15,16,17] : Fin 15 → Fin 21) 3 18 = ![0,1,4,18,6,7,8,9,10,11,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_7

theorem map4164A_2 :
    MapOK source4164 core4164 aux4164A domain4164A 2 (select book4164 ![0,1,4,5,6,7,8,9,10,11,12,14,15,16,17])
      ![0,1,0,0,2,3,4,5,6,7,8,9,10] ![0,0,0,0,0,11,12,0,0,13,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164A_2 : Scarce source4164 core4164 aux4164A domain4164A 2 :=
  use_cone map4164A_2 payable4164 node4164A_8

def cut4164A_10 : List (Row 7) := [(1,![-1,-1,-1,-2,-2,0,1]), (1,![-7,-5,1,5,-1,2,-3]), (1,![1679,2229,-5342,1589,-1760,6156,-834]), (1,![4299,-824,3873,5798,-9501,-983,5485]), (1,![-8869,9711,-7511,7988,2568,-7817,8318])]

theorem node4164A_10 : Proves book4164 ![0,1,2,5,6,7,18,9,10,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_10) (by decide +kernel)

def cut4164A_11 : List (Row 7) := [(1,![-7,2,2,-5,-5,2,0]), (1,![-6,-9,-1,4,-1,-1,-2]), (1,![1570,1527,-4707,4823,-5723,6146,-150]), (1,![2749,-877,7110,4316,-7167,-4878,9127]), (1,![-9483,9842,-5220,7621,3979,-6196,4078])]

theorem node4164A_11 : Proves book4164 ![0,1,2,18,6,7,8,9,10,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_11) (by decide +kernel)

theorem node4164A_12 : Proves book4164 ![0,1,2,5,6,7,8,9,10,11,12,14,15,16,17] := by
  refine divide (g := {6,3}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,5,6,7,8,9,10,11,12,14,15,16,17] : Fin 15 → Fin 21) 6 18 = ![0,1,2,5,6,7,18,9,10,11,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_10
  · have he : Function.update (![0,1,2,5,6,7,8,9,10,11,12,14,15,16,17] : Fin 15 → Fin 21) 3 18 = ![0,1,2,18,6,7,8,9,10,11,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_11

theorem map4164A_4 :
    MapOK source4164 core4164 aux4164A domain4164A 4 (select book4164 ![0,1,2,5,6,7,8,9,10,11,12,14,15,16,17])
      ![0,1,2,0,0,3,4,5,6,7,8,9,10] ![0,0,0,0,0,11,12,0,0,13,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164A_4 : Scarce source4164 core4164 aux4164A domain4164A 4 :=
  use_cone map4164A_4 payable4164 node4164A_12

def cut4164A_14 : List (Row 7) := [(1,![2,2,-6,0,0,6,-3]), (1,![9,1,6,12,0,-6,-14]), (1,![-5305,-4118,-872,5292,-4284,1426,-150]), (1,![-6985,-5107,-1450,-5327,7175,-1301,-9617]), (1,![-4799,7545,-9854,6601,5488,-9810,2730])]

theorem node4164A_14 : Proves book4164 ![0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_14) (by decide +kernel)

theorem map4164A_8 :
    MapOK source4164 core4164 aux4164A domain4164A 8 (select book4164 ![0,1,2,4,5,6,7,9,10,11,12,14,15,16,17])
      ![0,1,2,0,3,4,5,6,0,7,8,9,10] ![0,0,0,0,0,11,12,0,0,13,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164A_8 : Scarce source4164 core4164 aux4164A domain4164A 8 :=
  use_cone map4164A_8 payable4164 node4164A_14

def cut4164A_16 : List (Row 7) := [(1,![-3,0,-1,0,-3,-1,1]), (1,![-1,3,-5,-10,4,1,0]), (1,![-2072,-1190,5660,-3262,2222,-8124,2019]), (1,![-9227,-5877,-1312,2095,4682,923,-7306]), (1,![-3246,8000,-8136,9216,8550,-5753,6520])]

theorem node4164A_16 : Proves book4164 ![0,1,2,4,5,6,7,18,9,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_16) (by decide +kernel)

def cut4164A_17 : List (Row 7) := [(1,![2,-4,-6,2,-5,-6,1]), (1,![-2,5,-8,-14,2,-3,2]), (1,![-5532,-4205,4566,-1659,1419,-5598,-213]), (1,![-7059,-4711,-7114,1260,2234,5261,-9359]), (1,![-4418,7752,-5338,9779,9642,-6399,3509])]

theorem node4164A_17 : Proves book4164 ![0,1,2,4,18,6,7,8,9,11,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_17) (by decide +kernel)

theorem node4164A_18 : Proves book4164 ![0,1,2,4,5,6,7,8,9,11,12,14,15,16,17] := by
  refine divide (g := {7,4}) (t := 18) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,11,12,14,15,16,17] : Fin 15 → Fin 21) 7 18 = ![0,1,2,4,5,6,7,18,9,11,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_16
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,11,12,14,15,16,17] : Fin 15 → Fin 21) 4 18 = ![0,1,2,4,18,6,7,8,9,11,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_17

theorem map4164A_10 :
    MapOK source4164 core4164 aux4164A domain4164A 10 (select book4164 ![0,1,2,4,5,6,7,8,9,11,12,14,15,16,17])
      ![0,1,2,0,3,4,5,6,7,8,0,9,10] ![0,0,0,0,0,11,12,0,0,13,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164A_10 : Scarce source4164 core4164 aux4164A domain4164A 10 :=
  use_cone map4164A_10 payable4164 node4164A_18

def cut4164A_20 : List (Row 7) := [(1,![-1,1,-2,-2,-3,0,0]), (1,![4,4,-2,2,-1,8,1]), (1,![1947,2119,168,-2979,2476,-1001,-149]), (1,![-6714,7303,-9025,7123,6743,-3730,665]), (1,![-7148,-6491,-4299,-6353,6954,9222,-9975])]

theorem node4164A_20 : Proves book4164 ![0,1,2,4,20,6,7,8,9,10,12,14,15,16,17] :=
  Thirteen.Loss.terminal (l := cut4164A_20) (by decide +kernel)

def cut4164A_21 : List (Row 7) := [(1,![-5,3,-3,-6,-6,0,2]), (1,![-31,-14,16,18,-3,-16,0]), (1,![-15,39,33,-100,147,-108,54]), (1,![3547,-9371,8394,-9421,-3423,140,-5376]), (1,![-9348,-3485,-5431,-3346,9393,9996,-8430])]

theorem node4164A_21 : Proves book4164 ![0,1,2,4,5,6,7,8,9,10,12,14,15,16,20] :=
  Thirteen.Loss.terminal (l := cut4164A_21) (by decide +kernel)

theorem node4164A_22 : Proves book4164 ![0,1,2,4,5,6,7,8,9,10,12,14,15,16,17] := by
  refine divide (g := {4,14}) (t := 20) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,12,14,15,16,17] : Fin 15 → Fin 21) 4 20 = ![0,1,2,4,20,6,7,8,9,10,12,14,15,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_20
  · have he : Function.update (![0,1,2,4,5,6,7,8,9,10,12,14,15,16,17] : Fin 15 → Fin 21) 14 20 = ![0,1,2,4,5,6,7,8,9,10,12,14,15,16,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node4164A_21

theorem map4164A_11 :
    MapOK source4164 core4164 aux4164A domain4164A 11 (select book4164 ![0,1,2,4,5,6,7,8,9,10,12,14,15,16,17])
      ![0,1,2,0,3,4,5,6,7,8,9,0,10] ![0,0,0,0,0,11,12,0,0,13,0,0,14] 60 60 := by
  constructor <;> decide +kernel

theorem branch4164A_11 : Scarce source4164 core4164 aux4164A domain4164A 11 :=
  use_cone map4164A_11 payable4164 node4164A_22

theorem ready4164A : Ready source4164 domain4164A := by
  refine solve body4164 (by decide +kernel) (by decide +kernel) cover4164A ?_
  intro j hj
  simp only [core4164,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch4164A_1
  · exact branch4164A_2
  · exact branch4164A_4
  · exact branch4164A_8
  · exact branch4164A_10
  · exact branch4164A_11

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
