import QubitMeasurements.Seven.TenA10Data3536

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux3536A : Finset (Fin 14) := {1,7,8,9,10,12}
def domain3536A : Finset (Fin 14) := (Finset.univ |>.erase 4)

theorem grants3536A :
    ∀ j ∈ domain3536A, Grant (paidRow3536 j) source3536 (band core3536 aux3536A j) :=
  by decide +kernel

theorem cover3536A : Paid source3536 core3536 aux3536A domain3536A :=
  fun j hj => ⟨_,grants3536A j hj⟩

def cut3536A_0 : List (Row 7) := [(1,![-4,0,6,0,-1,2,-3]), (1,![-1,9,0,4,-2,2,4]), (1,![-6217,-1328,1869,3263,2492,-8085,4980]), (1,![-7084,-3691,-8553,7196,-267,4174,-4422]), (1,![-3336,9196,-4828,-6126,9679,-4143,-7457])]

theorem node3536A_0 : Proves book3536 ![1,2,3,5,6,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_0) (by decide +kernel)

def cut3536A_1 : List (Row 7) := [(1,![0,1,-1,1,0,-1,1]), (1,![2,-1,-4,-2,-1,-3,1]), (1,![-6459,-4781,2957,3037,2847,-7037,2691]), (1,![-7624,662,-9001,2955,3342,2078,-8669]), (1,![-334,-8756,-3193,9056,-8982,6791,4191])]

theorem node3536A_1 : Proves book3536 ![1,2,22,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_1) (by decide +kernel)

theorem node3536A_2 : Proves book3536 ![1,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {6,2}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![1,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![1,2,3,5,6,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_0
  · have he : Function.update (![1,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 2 22 = ![1,2,22,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_1

theorem map3536A_0 :
    MapOK source3536 core3536 aux3536A domain3536A 0 (select book3536 ![1,2,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,0,1,2,0,3,4,5,6,7,8,9,10,11] ![0,12,0,0,0,0,0,13,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536A_0 : Scarce source3536 core3536 aux3536A domain3536A 0 :=
  use_cone map3536A_0 payable3536 node3536A_2

def cut3536A_4 : List (Row 7) := [(1,![-4,-1,-4,-2,-1,2,6]), (1,![2,-6,4,-10,-2,2,-2]), (1,![-6318,-3487,5967,779,2682,-8214,1605]), (1,![-7379,-6316,-4612,2756,187,3571,-8998]), (1,![-2365,6921,-6564,-9579,9630,-4443,-4052])]

theorem node3536A_4 : Proves book3536 ![0,1,3,5,6,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_4) (by decide +kernel)

def cut3536A_5 : List (Row 7) := [(1,![2,1,2,2,0,0,-4]), (1,![-3,6,-3,8,3,-2,3]), (1,![-5303,-6077,7612,3207,531,-5902,1812]), (1,![-8304,-4343,-6241,659,2599,1516,-9636]), (1,![-1699,6646,1750,-9447,9640,-7926,-1957])]

theorem node3536A_5 : Proves book3536 ![0,1,22,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_5) (by decide +kernel)

theorem node3536A_6 : Proves book3536 ![0,1,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {6,2}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![0,1,3,5,6,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_4
  · have he : Function.update (![0,1,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 2 22 = ![0,1,22,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_5

theorem map3536A_2 :
    MapOK source3536 core3536 aux3536A domain3536A 2 (select book3536 ![0,1,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,0,2,0,3,4,5,6,7,8,9,10,11] ![0,12,0,0,0,0,0,13,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536A_2 : Scarce source3536 core3536 aux3536A domain3536A 2 :=
  use_cone map3536A_2 payable3536 node3536A_6

def cut3536A_8 : List (Row 7) := [(1,![3,0,2,5,2,-1,-4]), (1,![3,-13,6,-3,1,-3,2]), (1,![-5005,-568,673,5191,232,-5360,5390]), (1,![-7358,-1185,-2360,-4123,9252,-4379,-7445]), (1,![-4557,-9911,-9692,7484,-3782,7215,-3935])]

theorem node3536A_8 : Proves book3536 ![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_8) (by decide +kernel)

theorem map3536A_3 :
    MapOK source3536 core3536 aux3536A domain3536A 3 (select book3536 ![0,1,2,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,2,0,0,3,4,5,6,7,8,9,10,11] ![0,12,0,0,0,0,0,13,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536A_3 : Scarce source3536 core3536 aux3536A domain3536A 3 :=
  use_cone map3536A_3 payable3536 node3536A_8

def cut3536A_10 : List (Row 7) := [(1,![0,0,0,1,0,-1,1]), (1,![1,1,0,1,-2,-2,-2]), (1,![-1159,-7960,7133,147,-2057,-2728,288]), (1,![-9685,-4727,-6140,5935,1733,47,-7780]), (1,![-2196,3776,3374,-8045,9629,-9619,-6273])]

theorem node3536A_10 : Proves book3536 ![0,1,2,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_10) (by decide +kernel)

def cut3536A_11 : List (Row 7) := [(1,![5,2,1,5,-1,-2,-4]), (1,![-2,1,0,5,1,-9,9]), (1,![-832,-7603,8268,-2092,-2307,-4006,-2218]), (1,![-8540,-5936,-4565,8667,-1880,2292,-3824]), (1,![-5132,2631,-3282,-4524,9545,-8869,-8968])]

theorem node3536A_11 : Proves book3536 ![0,1,2,3,6,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_11) (by decide +kernel)

theorem node3536A_12 : Proves book3536 ![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {3,6}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 3 22 = ![0,1,2,22,6,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_10
  · have he : Function.update (![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![0,1,2,3,6,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_11

theorem map3536A_5 :
    MapOK source3536 core3536 aux3536A domain3536A 5 (select book3536 ![0,1,2,3,6,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,2,3,0,0,4,5,6,7,8,9,10,11] ![0,12,0,0,0,0,0,13,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536A_5 : Scarce source3536 core3536 aux3536A domain3536A 5 :=
  use_cone map3536A_5 payable3536 node3536A_12

def cut3536A_14 : List (Row 7) := [(1,![7,-1,0,1,-3,0,-5]), (1,![2,-2,1,-9,-3,7,2]), (1,![-2514,-5950,5353,-1296,-256,-3013,-2377]), (1,![-3893,1410,-4716,-5034,5742,1193,-9418]), (1,![-8859,-7911,-7005,8540,-8181,9458,-2369])]

theorem node3536A_14 : Proves book3536 ![0,1,2,22,5,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_14) (by decide +kernel)

def cut3536A_15 : List (Row 7) := [(1,![-3,-1,2,-1,3,1,3]), (1,![0,-5,-9,-8,-4,-1,5]), (1,![-7,-2,-4,6,0,-14,0]), (1,![-1613,-6092,4660,-4702,-132,-1623,-5713]), (1,![-2796,4838,-7191,-4246,9091,960,-7223]), (1,![-9463,-6280,-5151,7735,-4160,9819,-3893])]

theorem node3536A_15 : Proves book3536 ![0,1,2,3,5,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_15) (by decide +kernel)

theorem node3536A_16 : Proves book3536 ![0,1,2,3,5,7,8,9,10,11,12,13,14,16,17,18,19,20] := by
  refine divide (g := {3,6}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 3 22 = ![0,1,2,22,5,7,8,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_14
  · have he : Function.update (![0,1,2,3,5,7,8,9,10,11,12,13,14,16,17,18,19,20] : Fin 18 → Fin 23) 6 22 = ![0,1,2,3,5,7,22,9,10,11,12,13,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_15

theorem map3536A_6 :
    MapOK source3536 core3536 aux3536A domain3536A 6 (select book3536 ![0,1,2,3,5,7,8,9,10,11,12,13,14,16,17,18,19,20])
      ![0,1,2,3,0,4,0,5,6,7,8,9,10,11] ![0,12,0,0,0,0,0,13,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536A_6 : Scarce source3536 core3536 aux3536A domain3536A 6 :=
  use_cone map3536A_6 payable3536 node3536A_16

def cut3536A_18 : List (Row 7) := [(1,![-2,-2,-3,-1,-1,1,4]), (1,![1,2,1,9,0,-2,6]), (1,![-5302,-5952,5756,139,355,-5928,-108]), (1,![-6210,5534,-6114,-259,9812,-5326,-1673]), (1,![-5769,-5823,-5426,9994,-1888,6037,-9856])]

theorem node3536A_18 : Proves book3536 ![0,1,2,3,5,6,7,22,9,10,11,12,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_18) (by decide +kernel)

def cut3536A_19 : List (Row 7) := [(1,![0,-1,-1,-1,0,0,1]), (1,![0,0,0,-2,0,0,-2]), (1,![-1990,-7395,7058,1412,-1564,-3072,1304]), (1,![-7828,2079,-629,619,8931,-7460,-4286]), (1,![-5892,-6399,-7054,9878,-4212,5905,-8938])]

theorem node3536A_19 : Proves book3536 ![0,1,2,22,5,6,7,8,9,10,11,12,14,16,17,18,19,20] :=
  Thirteen.Loss.terminal (l := cut3536A_19) (by decide +kernel)

theorem node3536A_20 : Proves book3536 ![0,1,2,3,5,6,7,8,9,10,11,12,14,16,17,18,19,20] := by
  refine divide (g := {7,3}) (t := 22) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,14,16,17,18,19,20] : Fin 18 → Fin 23) 7 22 = ![0,1,2,3,5,6,7,22,9,10,11,12,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_18
  · have he : Function.update (![0,1,2,3,5,6,7,8,9,10,11,12,14,16,17,18,19,20] : Fin 18 → Fin 23) 3 22 = ![0,1,2,22,5,6,7,8,9,10,11,12,14,16,17,18,19,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node3536A_19

theorem map3536A_13 :
    MapOK source3536 core3536 aux3536A domain3536A 13 (select book3536 ![0,1,2,3,5,6,7,8,9,10,11,12,14,16,17,18,19,20])
      ![0,1,2,3,0,4,5,6,7,8,9,10,11,0] ![0,12,0,0,0,0,0,13,14,15,16,0,17,0] 60 60 := by
  constructor <;> decide +kernel

theorem branch3536A_13 : Scarce source3536 core3536 aux3536A domain3536A 13 :=
  use_cone map3536A_13 payable3536 node3536A_20

theorem ready3536A : Ready source3536 domain3536A := by
  refine solve body3536 (by decide +kernel) (by decide +kernel) cover3536A ?_
  intro j hj
  simp only [core3536,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch3536A_0
  · exact branch3536A_2
  · exact branch3536A_3
  · exact branch3536A_5
  · exact branch3536A_6
  · exact branch3536A_13

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
