import QubitMeasurements.Seven.TenA10Data679

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def aux679B : Finset (Fin 14) := {2,4,6,13}
def domain679B : Finset (Fin 14) := (Finset.univ |>.erase 8)

theorem grants679B :
    ∀ j ∈ domain679B, Grant (paidRow679 j) source679 (band core679 aux679B j) :=
  by decide +kernel

theorem cover679B : Paid source679 core679 aux679B domain679B :=
  fun j hj => ⟨_,grants679B j hj⟩

def cut679B_0 : List (Row 7) := [(1,![-2,0,0,0,-1,0,1]), (1,![-1,-1,0,4,0,0,-2]), (1,![2224,-651,-2639,-2537,-2105,9056,-5032]), (1,![-5577,5949,-8914,-324,8852,1125,-74]), (1,![-7995,-8009,3678,-9665,4144,-4085,-8639])]

theorem node679B_0 : Proves book679 ![0,2,3,4,5,6,19,9,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_0) (by decide +kernel)

def cut679B_1 : List (Row 7) := [(1,![-6,1,-1,-2,-3,4,6]), (1,![6,3,0,-9,1,0,2]), (1,![-2383,4470,-118,1601,5972,-7156,5211]), (1,![-424,6563,-9958,1731,5425,6216,-4260]), (1,![-9701,-6076,-886,-9716,5905,-3180,-7393])]

theorem node679B_1 : Proves book679 ![0,2,3,4,5,19,7,9,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_1) (by decide +kernel)

theorem node679B_2 : Proves book679 ![0,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18] := by
  refine divide (g := {6,5}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 6 19 = ![0,2,3,4,5,6,19,9,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_0
  · have he : Function.update (![0,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 5 19 = ![0,2,3,4,5,19,7,9,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_1

theorem map679B_1 :
    MapOK source679 core679 aux679B domain679B 1 (select book679 ![0,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18])
      ![0,0,1,2,3,4,5,6,0,7,8,9,10,11] ![0,0,12,0,13,0,14,0,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679B_1 : Scarce source679 core679 aux679B domain679B 1 :=
  use_cone map679B_1 payable679 node679B_2

def cut679B_4 : List (Row 7) := [(1,![3,1,2,2,3,0,-1]), (1,![2,3,-3,-4,1,-1,0]), (1,![1528,-1721,-1775,-1450,-1629,8472,-4960]), (1,![-9348,616,-7670,4665,7335,955,-2490]), (1,![-3200,-9829,6163,-8723,6596,-5222,-8316])]

theorem node679B_4 : Proves book679 ![0,1,2,4,5,6,19,9,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_4) (by decide +kernel)

def cut679B_5 : List (Row 7) := [(1,![-3,0,-3,-6,-1,2,5]), (1,![-2,-12,1,6,-6,3,3]), (1,![5076,-1778,-285,-4439,-2300,6650,-4829]), (1,![-6866,1519,-9801,5432,2848,5658,-5759]), (1,![-5201,-9721,1955,-7123,9304,-4871,-6594])]

theorem node679B_5 : Proves book679 ![0,1,2,4,5,19,7,9,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_5) (by decide +kernel)

theorem node679B_6 : Proves book679 ![0,1,2,4,5,6,7,9,10,11,12,13,14,15,16,18] := by
  refine divide (g := {6,5}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,4,5,6,7,9,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 6 19 = ![0,1,2,4,5,6,19,9,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_4
  · have he : Function.update (![0,1,2,4,5,6,7,9,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 5 19 = ![0,1,2,4,5,19,7,9,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_5

theorem map679B_3 :
    MapOK source679 core679 aux679B domain679B 3 (select book679 ![0,1,2,4,5,6,7,9,10,11,12,13,14,15,16,18])
      ![0,1,2,0,3,4,5,6,0,7,8,9,10,11] ![0,0,12,0,13,0,14,0,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679B_3 : Scarce source679 core679 aux679B domain679B 3 :=
  use_cone map679B_3 payable679 node679B_6

def cut679B_8 : List (Row 7) := [(1,![-3,2,0,-5,-2,1,3]), (1,![-6,-3,1,2,-4,2,-3]), (1,![-3102,-2870,4716,1745,-31,-9595,4891]), (1,![6079,696,1330,4804,-9546,2788,6674]), (1,![-7307,9552,-8715,8593,2971,-365,5612])]

theorem node679B_8 : Proves book679 ![0,1,2,3,4,6,19,9,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_8) (by decide +kernel)

def cut679B_9 : List (Row 7) := [(1,![-6,1,0,-7,-5,2,3]), (1,![-7,-13,-3,6,-3,3,-4]), (1,![5304,2671,-2922,3648,-7695,7669,709]), (1,![1632,-555,-3338,-6664,4496,6394,-9935]), (1,![-8317,9619,-8960,6500,4532,523,-865])]

theorem node679B_9 : Proves book679 ![0,1,2,3,4,19,7,9,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_9) (by decide +kernel)

theorem node679B_10 : Proves book679 ![0,1,2,3,4,6,7,9,10,11,12,13,14,15,16,18] := by
  refine divide (g := {6,5}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,9,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 6 19 = ![0,1,2,3,4,6,19,9,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_8
  · have he : Function.update (![0,1,2,3,4,6,7,9,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 5 19 = ![0,1,2,3,4,19,7,9,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_9

theorem map679B_5 :
    MapOK source679 core679 aux679B domain679B 5 (select book679 ![0,1,2,3,4,6,7,9,10,11,12,13,14,15,16,18])
      ![0,1,2,3,4,0,5,6,0,7,8,9,10,11] ![0,0,12,0,13,0,14,0,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679B_5 : Scarce source679 core679 aux679B domain679B 5 :=
  use_cone map679B_5 payable679 node679B_10

def cut679B_12 : List (Row 7) := [(1,![5,-9,2,6,10,0,5]), (1,![-7,-11,-1,-3,2,25,-11]), (1,![4630,4539,-194,-6202,6037,1525,-1141]), (1,![-7352,4298,-9416,4671,6939,-1439,-1731]), (1,![-4947,-7803,3356,-6299,3919,-9776,-9781])]

theorem node679B_12 : Proves book679 ![0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_12) (by decide +kernel)

theorem map679B_7 :
    MapOK source679 core679 aux679B domain679B 7 (select book679 ![0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,18])
      ![0,1,2,3,4,5,6,0,0,7,8,9,10,11] ![0,0,12,0,13,0,14,0,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679B_7 : Scarce source679 core679 aux679B domain679B 7 :=
  use_cone map679B_7 payable679 node679B_12

def cut679B_14 : List (Row 7) := [(1,![-2,1,-1,-1,-2,-1,0]), (1,![0,2,-1,-5,3,1,0]), (1,![-267,-2085,-2232,147,-2543,7624,-6745]), (1,![-9591,-5122,562,1182,7059,-5360,-6916]), (1,![-2812,8329,-9729,9927,6608,3620,2575])]

theorem node679B_14 : Proves book679 ![0,1,2,3,4,5,6,19,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_14) (by decide +kernel)

def cut679B_15 : List (Row 7) := [(1,![-1,3,-2,-1,-4,-3,-2]), (1,![-2,-4,4,13,-7,-2,3]), (1,![-391,4616,1190,1286,4955,-7065,6754]), (1,![-8961,-7162,2164,-1928,4529,-5885,-5117]), (1,![-4417,5231,-9688,9726,7409,3926,-5306])]

theorem node679B_15 : Proves book679 ![0,1,2,3,4,5,19,7,10,11,12,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_15) (by decide +kernel)

theorem node679B_16 : Proves book679 ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,18] := by
  refine divide (g := {7,6}) (t := 19) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 7 19 = ![0,1,2,3,4,5,6,19,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_14
  · have he : Function.update (![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,18] : Fin 16 → Fin 20) 6 19 = ![0,1,2,3,4,5,19,7,10,11,12,13,14,15,16,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node679B_15

theorem map679B_9 :
    MapOK source679 core679 aux679B domain679B 9 (select book679 ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,18])
      ![0,1,2,3,4,5,6,7,0,0,8,9,10,11] ![0,0,12,0,13,0,14,0,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679B_9 : Scarce source679 core679 aux679B domain679B 9 :=
  use_cone map679B_9 payable679 node679B_16

def cut679B_18 : List (Row 7) := [(1,![21,-11,7,22,20,-1,-8]), (1,![2,23,0,-29,52,-29,29]), (1,![327,93,-121,-231,-19,231,-67]), (1,![3426,9370,-5374,9416,-3549,136,8395]), (1,![-9387,3487,-8431,3353,9347,9994,-5429])]

theorem node679B_18 : Proves book679 ![0,1,2,3,4,5,6,7,9,10,11,13,14,15,16,18] :=
  Thirteen.Loss.terminal (l := cut679B_18) (by decide +kernel)

theorem map679B_12 :
    MapOK source679 core679 aux679B domain679B 12 (select book679 ![0,1,2,3,4,5,6,7,9,10,11,13,14,15,16,18])
      ![0,1,2,3,4,5,6,7,0,8,9,10,0,11] ![0,0,12,0,13,0,14,0,0,0,0,0,0,15] 60 60 := by
  constructor <;> decide +kernel

theorem branch679B_12 : Scarce source679 core679 aux679B domain679B 12 :=
  use_cone map679B_12 payable679 node679B_18

theorem ready679B : Ready source679 domain679B := by
  refine solve body679 (by decide +kernel) (by decide +kernel) cover679B ?_
  intro j hj
  simp only [core679,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch679B_1
  · exact branch679B_3
  · exact branch679B_5
  · exact branch679B_7
  · exact branch679B_9
  · exact branch679B_12

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
