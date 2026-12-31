import QubitMeasurements.Seven.LossTree59APart0

/-! Coefficient subdivision for 59A, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node59A_44 : Proves bank59A ![32,3,15,5,6,7,13,9,35,33,37] := by
  refine divide (g := {4,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![32,3,15,5,6,7,13,9,35,33,37] : Fin 11 → Fin 38) 4 17 = ![32,3,15,5,17,7,13,9,35,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_40
  · have he : Function.update (![32,3,15,5,6,7,13,9,35,33,37] : Fin 11 → Fin 38) 2 17 = ![32,3,17,5,6,7,13,9,35,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_43

theorem node59A_45 : Proves bank59A ![32,3,4,5,6,7,13,9,35,33,37] := by
  refine divide (g := {6,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![32,3,4,5,6,7,13,9,35,33,37] : Fin 11 → Fin 38) 6 15 = ![32,3,4,5,6,7,15,9,35,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_39
  · have he : Function.update (![32,3,4,5,6,7,13,9,35,33,37] : Fin 11 → Fin 38) 2 15 = ![32,3,15,5,6,7,13,9,35,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_44

theorem node59A_46 : Proves bank59A ![32,3,4,5,6,7,13,9,10,33,37] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![32,3,4,5,6,7,13,9,10,33,37] : Fin 11 → Fin 38) 5 35 = ![32,3,4,5,6,35,13,9,10,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_38
  · have he : Function.update (![32,3,4,5,6,7,13,9,10,33,37] : Fin 11 → Fin 38) 8 35 = ![32,3,4,5,6,7,13,9,35,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_45

theorem node59A_47 : Proves bank59A ![28,3,4,5,6,7,13,9,10,33,37] := by
  refine divide (g := {6,0}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,33,37] : Fin 11 → Fin 38) 6 32 = ![28,3,4,5,6,7,32,9,10,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_37
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,33,37] : Fin 11 → Fin 38) 0 32 = ![32,3,4,5,6,7,13,9,10,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_46

theorem node59A_48 : Proves bank59A ![28,3,4,5,6,7,13,9,10,29,37] := by
  refine divide (g := {6,9}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,29,37] : Fin 11 → Fin 38) 6 33 = ![28,3,4,5,6,7,33,9,10,29,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_36
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,29,37] : Fin 11 → Fin 38) 9 33 = ![28,3,4,5,6,7,13,9,10,33,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_47

def factor59A_27 : List (Row 7) :=
  [(1,![1,-2,1,-3,-1,3,-2]),
    (1,![-4284,-8971,4566,1925,-5447,-4366,4525]),
    (1,![-8072,-3904,-3059,-1899,6440,-4909,-8472]),
    (1,![-4055,-2058,-8352,9625,-5369,7537,-2777])]

theorem node59A_49 : Proves bank59A ![28,3,4,5,6,20,13,9,10,37,12] :=
  terminal (l := factor59A_27) (by decide +kernel)

def factor59A_28 : List (Row 7) :=
  [(1,![-6897,-4859,-1697,6028,-7022,-3210,1624]),
    (1,![-7008,-5908,-2035,-2959,7040,-665,-9457]),
    (1,![-1811,6438,-9640,7407,1044,9445,-2810])]

theorem node59A_50 : Proves bank59A ![28,3,4,5,6,7,32,9,10,37,20] :=
  terminal (l := factor59A_28) (by decide +kernel)

def factor59A_29 : List (Row 7) :=
  [(1,![0,1,0,1,0,-1,1]),
    (1,![-3779,-8230,5457,1069,-4580,-5363,5009]),
    (1,![-7572,-3819,-2534,-2560,6499,-5138,-8239]),
    (1,![-5324,-4200,-7985,9605,-6062,6694,-2644])]

theorem node59A_51 : Proves bank59A ![32,3,4,5,6,35,13,9,10,37,20] :=
  terminal (l := factor59A_29) (by decide +kernel)

def factor59A_30 : List (Row 7) :=
  [(1,![-2708,-3914,1898,2045,-5793,-3522,4036]),
    (1,![-9617,-7160,-5007,1570,1248,1167,-9028]),
    (1,![-373,-5777,8443,-9660,8053,-9284,-1471])]

theorem node59A_52 : Proves bank59A ![32,3,4,5,6,7,15,9,35,37,20] :=
  terminal (l := factor59A_30) (by decide +kernel)

def factor59A_31 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,-1]),
    (1,![662,-5167,4037,-2292,-5415,2870,347]),
    (1,![-8743,-5415,-7205,5719,-3333,1353,-5585]),
    (1,![-4804,-6629,5635,-7874,7715,-9481,-8285])]

theorem node59A_53 : Proves bank59A ![32,3,15,5,17,7,13,9,35,37,20] :=
  terminal (l := factor59A_31) (by decide +kernel)

def factor59A_32 : List (Row 7) :=
  [(1,![0,1,0,1,1,-1,1]),
    (1,![4700,-82,4429,-23,-6353,1169,9792]),
    (1,![-8609,-8047,-1907,5077,-5775,-2442,1483]),
    (1,![-1944,-5934,8760,-8614,5125,-9626,1376])]

theorem node59A_54 : Proves bank59A ![32,3,17,5,6,7,13,9,35,37,20] :=
  terminal (l := factor59A_32) (by decide +kernel)

theorem node59A_55 : Proves bank59A ![32,3,15,5,6,7,13,9,35,37,20] := by
  refine divide (g := {4,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![32,3,15,5,6,7,13,9,35,37,20] : Fin 11 → Fin 38) 4 17 = ![32,3,15,5,17,7,13,9,35,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_53
  · have he : Function.update (![32,3,15,5,6,7,13,9,35,37,20] : Fin 11 → Fin 38) 2 17 = ![32,3,17,5,6,7,13,9,35,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_54

theorem node59A_56 : Proves bank59A ![32,3,4,5,6,7,13,9,35,37,20] := by
  refine divide (g := {6,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![32,3,4,5,6,7,13,9,35,37,20] : Fin 11 → Fin 38) 6 15 = ![32,3,4,5,6,7,15,9,35,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_52
  · have he : Function.update (![32,3,4,5,6,7,13,9,35,37,20] : Fin 11 → Fin 38) 2 15 = ![32,3,15,5,6,7,13,9,35,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_55

theorem node59A_57 : Proves bank59A ![32,3,4,5,6,7,13,9,10,37,20] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![32,3,4,5,6,7,13,9,10,37,20] : Fin 11 → Fin 38) 5 35 = ![32,3,4,5,6,35,13,9,10,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_51
  · have he : Function.update (![32,3,4,5,6,7,13,9,10,37,20] : Fin 11 → Fin 38) 8 35 = ![32,3,4,5,6,7,13,9,35,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_56

theorem node59A_58 : Proves bank59A ![28,3,4,5,6,7,13,9,10,37,20] := by
  refine divide (g := {6,0}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,37,20] : Fin 11 → Fin 38) 6 32 = ![28,3,4,5,6,7,32,9,10,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_50
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,37,20] : Fin 11 → Fin 38) 0 32 = ![32,3,4,5,6,7,13,9,10,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_57

theorem node59A_59 : Proves bank59A ![28,3,4,5,6,7,13,9,10,37,12] := by
  refine divide (g := {5,10}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,37,12] : Fin 11 → Fin 38) 5 20 = ![28,3,4,5,6,20,13,9,10,37,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_49
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,37,12] : Fin 11 → Fin 38) 10 20 = ![28,3,4,5,6,7,13,9,10,37,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_58

theorem node59A_60 : Proves bank59A ![28,3,4,5,6,7,13,9,10,29,12] := by
  refine divide (g := {10,9}) (t := 37) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,29,12] : Fin 11 → Fin 38) 10 37 = ![28,3,4,5,6,7,13,9,10,29,37] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_48
  · have he : Function.update (![28,3,4,5,6,7,13,9,10,29,12] : Fin 11 → Fin 38) 9 37 = ![28,3,4,5,6,7,13,9,10,37,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_59

theorem node59A_61 : Proves bank59A ![24,3,4,5,6,7,13,9,10,29,12] := by
  refine divide (g := {6,0}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![24,3,4,5,6,7,13,9,10,29,12] : Fin 11 → Fin 38) 6 28 = ![24,3,4,5,6,7,28,9,10,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_35
  · have he : Function.update (![24,3,4,5,6,7,13,9,10,29,12] : Fin 11 → Fin 38) 0 28 = ![28,3,4,5,6,7,13,9,10,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_60

theorem node59A_62 : Proves bank59A ![24,3,4,5,6,7,13,9,10,25,12] := by
  refine divide (g := {6,9}) (t := 29) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![24,3,4,5,6,7,13,9,10,25,12] : Fin 11 → Fin 38) 6 29 = ![24,3,4,5,6,7,29,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_34
  · have he : Function.update (![24,3,4,5,6,7,13,9,10,25,12] : Fin 11 → Fin 38) 9 29 = ![24,3,4,5,6,7,13,9,10,29,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_61

theorem node59A_63 : Proves bank59A ![24,3,4,5,6,7,13,9,10,11,12] := by
  refine divide (g := {6,9}) (t := 25) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![24,3,4,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 6 25 = ![24,3,4,5,6,7,25,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_33
  · have he : Function.update (![24,3,4,5,6,7,13,9,10,11,12] : Fin 11 → Fin 38) 9 25 = ![24,3,4,5,6,7,13,9,10,25,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_62

def factor59A_33 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-6829,-4821,-1684,6041,-6923,-3190,1639]),
    (1,![-7047,-5984,-1974,-3026,7118,-844,-9415]),
    (1,![-1915,6395,-9655,7370,1170,9438,-2937])]

theorem node59A_64 : Proves bank59A ![27,3,4,5,6,7,28,9,10,24,12] :=
  terminal (l := factor59A_33) (by decide +kernel)

def factor59A_34 : List (Row 7) :=
  [(1,![0,0,0,1,0,-1,0]),
    (1,![-4284,-8971,4566,1925,-5447,-4366,4525]),
    (1,![-8072,-3904,-3059,-1899,6440,-4909,-8472]),
    (1,![-4055,-2058,-8352,9625,-5368,7537,-2777])]

theorem node59A_65 : Proves bank59A ![27,3,4,5,6,20,13,9,10,28,12] :=
  terminal (l := factor59A_34) (by decide +kernel)

def factor59A_35 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-6897,-4859,-1697,6028,-7022,-3210,1624]),
    (1,![-7008,-5907,-2035,-2959,7040,-665,-9457]),
    (1,![-1811,6438,-9640,7407,1044,9445,-2810])]

theorem node59A_66 : Proves bank59A ![27,3,4,5,6,7,32,9,10,28,20] :=
  terminal (l := factor59A_35) (by decide +kernel)

def factor59A_36 : List (Row 7) :=
  [(1,![-3942,-8543,5479,1123,-5337,-5016,4867]),
    (1,![-7677,-3948,-2527,-2297,6028,-5043,-8359]),
    (1,![-5049,-3376,-7972,9665,-5928,7026,-2529])]

theorem node59A_67 : Proves bank59A ![27,3,4,5,6,35,13,9,10,32,20] :=
  terminal (l := factor59A_36) (by decide +kernel)

def factor59A_37 : List (Row 7) :=
  [(1,![0,0,0,0,1,-1,0]),
    (1,![-6716,-4701,-1301,5375,-6498,-4438,2019]),
    (1,![-7344,-5380,-3740,-1437,7366,971,-9696]),
    (1,![-960,6994,-9180,8307,-1867,8906,-1370])]

theorem node59A_68 : Proves bank59A ![27,3,4,5,6,7,31,9,35,32,20] :=
  terminal (l := factor59A_37) (by decide +kernel)

def factor59A_38 : List (Row 7) :=
  [(1,![-6716,-4701,-1301,5375,-6498,-4438,2019]),
    (1,![-7344,-5380,-3740,-1437,7366,971,-9696]),
    (1,![-960,6994,-9180,8307,-1867,8906,-1370])]

theorem node59A_69 : Proves bank59A ![31,3,4,5,6,7,23,9,35,32,20] :=
  terminal (l := factor59A_38) (by decide +kernel)

def factor59A_39 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-6716,-4701,-1301,5375,-6498,-4438,2019]),
    (1,![-7344,-5380,-3740,-1437,7366,971,-9696]),
    (1,![-960,6994,-9180,8307,-1867,8906,-1370])]

theorem node59A_70 : Proves bank59A ![31,3,4,5,6,7,34,9,35,32,23] :=
  terminal (l := factor59A_39) (by decide +kernel)

def factor59A_40 : List (Row 7) :=
  [(1,![-2689,-3806,1986,2059,-5858,-3717,4358]),
    (1,![-9629,-7452,-4575,1266,1002,821,-8916]),
    (1,![-15,5472,-8665,9702,-8040,9245,1214])]

theorem node59A_71 : Proves bank59A ![31,3,4,5,6,7,15,9,35,34,23] :=
  terminal (l := factor59A_40) (by decide +kernel)

def factor59A_41 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![872,-4918,4203,-2374,-5320,2841,602]),
    (1,![-8990,-5944,-6700,5261,-3604,1264,-5826]),
    (1,![-4287,-6359,6116,-8164,7660,-9502,-8103])]

theorem node59A_72 : Proves bank59A ![31,3,15,5,17,7,13,9,35,34,23] :=
  terminal (l := factor59A_41) (by decide +kernel)

def factor59A_42 : List (Row 7) :=
  [(1,![0,1,0,1,1,-1,1]),
    (1,![5131,810,4000,-140,-5147,1277,9602]),
    (1,![-8553,-8710,-573,3892,-6410,-2783,2535]),
    (1,![-698,-4842,9145,-9208,5690,-9517,1154])]

theorem node59A_73 : Proves bank59A ![31,3,17,5,6,7,13,9,35,34,23] :=
  terminal (l := factor59A_42) (by decide +kernel)

theorem node59A_74 : Proves bank59A ![31,3,15,5,6,7,13,9,35,34,23] := by
  refine divide (g := {4,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![31,3,15,5,6,7,13,9,35,34,23] : Fin 11 → Fin 38) 4 17 = ![31,3,15,5,17,7,13,9,35,34,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_72
  · have he : Function.update (![31,3,15,5,6,7,13,9,35,34,23] : Fin 11 → Fin 38) 2 17 = ![31,3,17,5,6,7,13,9,35,34,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_73

theorem node59A_75 : Proves bank59A ![31,3,4,5,6,7,13,9,35,34,23] := by
  refine divide (g := {6,2}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![31,3,4,5,6,7,13,9,35,34,23] : Fin 11 → Fin 38) 6 15 = ![31,3,4,5,6,7,15,9,35,34,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_71
  · have he : Function.update (![31,3,4,5,6,7,13,9,35,34,23] : Fin 11 → Fin 38) 2 15 = ![31,3,15,5,6,7,13,9,35,34,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_74

theorem node59A_76 : Proves bank59A ![31,3,4,5,6,7,13,9,35,32,23] := by
  refine divide (g := {6,9}) (t := 34) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![31,3,4,5,6,7,13,9,35,32,23] : Fin 11 → Fin 38) 6 34 = ![31,3,4,5,6,7,34,9,35,32,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_70
  · have he : Function.update (![31,3,4,5,6,7,13,9,35,32,23] : Fin 11 → Fin 38) 9 34 = ![31,3,4,5,6,7,13,9,35,34,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_75

theorem node59A_77 : Proves bank59A ![31,3,4,5,6,7,13,9,35,32,20] := by
  refine divide (g := {6,10}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![31,3,4,5,6,7,13,9,35,32,20] : Fin 11 → Fin 38) 6 23 = ![31,3,4,5,6,7,23,9,35,32,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_69
  · have he : Function.update (![31,3,4,5,6,7,13,9,35,32,20] : Fin 11 → Fin 38) 10 23 = ![31,3,4,5,6,7,13,9,35,32,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_76

theorem node59A_78 : Proves bank59A ![27,3,4,5,6,7,13,9,35,32,20] := by
  refine divide (g := {6,0}) (t := 31) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![27,3,4,5,6,7,13,9,35,32,20] : Fin 11 → Fin 38) 6 31 = ![27,3,4,5,6,7,31,9,35,32,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_68
  · have he : Function.update (![27,3,4,5,6,7,13,9,35,32,20] : Fin 11 → Fin 38) 0 31 = ![31,3,4,5,6,7,13,9,35,32,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_77

theorem node59A_79 : Proves bank59A ![27,3,4,5,6,7,13,9,10,32,20] := by
  refine divide (g := {5,8}) (t := 35) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,32,20] : Fin 11 → Fin 38) 5 35 = ![27,3,4,5,6,35,13,9,10,32,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_67
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,32,20] : Fin 11 → Fin 38) 8 35 = ![27,3,4,5,6,7,13,9,35,32,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_78

theorem node59A_80 : Proves bank59A ![27,3,4,5,6,7,13,9,10,28,20] := by
  refine divide (g := {6,9}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,28,20] : Fin 11 → Fin 38) 6 32 = ![27,3,4,5,6,7,32,9,10,28,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_66
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,28,20] : Fin 11 → Fin 38) 9 32 = ![27,3,4,5,6,7,13,9,10,32,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_79

theorem node59A_81 : Proves bank59A ![27,3,4,5,6,7,13,9,10,28,12] := by
  refine divide (g := {5,10}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,28,12] : Fin 11 → Fin 38) 5 20 = ![27,3,4,5,6,20,13,9,10,28,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_65
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,28,12] : Fin 11 → Fin 38) 10 20 = ![27,3,4,5,6,7,13,9,10,28,20] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_80

theorem node59A_82 : Proves bank59A ![27,3,4,5,6,7,13,9,10,24,12] := by
  refine divide (g := {6,9}) (t := 28) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,24,12] : Fin 11 → Fin 38) 6 28 = ![27,3,4,5,6,7,28,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_64
  · have he : Function.update (![27,3,4,5,6,7,13,9,10,24,12] : Fin 11 → Fin 38) 9 28 = ![27,3,4,5,6,7,13,9,10,28,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_81

def factor59A_43 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![1,-2,1,-2,-1,3,-2]),
    (1,![-3942,-8543,5479,1123,-5337,-5016,4867]),
    (1,![-7677,-3948,-2527,-2297,6028,-5043,-8359]),
    (1,![-5049,-3376,-7972,9665,-5928,7026,-2529])]

theorem node59A_83 : Proves bank59A ![21,3,4,5,6,20,13,9,10,27,12] :=
  terminal (l := factor59A_43) (by decide +kernel)

def factor59A_44 : List (Row 7) :=
  [(1,![-3942,-8543,5479,1123,-5337,-5016,4867]),
    (1,![-7677,-3948,-2527,-2297,6028,-5043,-8359]),
    (1,![-5049,-3376,-7972,9665,-5928,7026,-2529])]

theorem node59A_84 : Proves bank59A ![21,3,4,5,6,35,13,9,10,27,20] :=
  terminal (l := factor59A_44) (by decide +kernel)

def factor59A_45 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![-6716,-4701,-1301,5375,-6498,-4438,2019]),
    (1,![-7344,-5380,-3740,-1437,7366,971,-9696]),
    (1,![-960,6994,-9180,8307,-1867,8906,-1370])]

theorem node59A_85 : Proves bank59A ![21,3,4,5,6,7,31,9,35,27,20] :=
  terminal (l := factor59A_45) (by decide +kernel)

def factor59A_46 : List (Row 7) :=
  [(1,![-6716,-4701,-1301,5375,-6498,-4438,2019]),
    (1,![-7344,-5380,-3740,-1437,7366,971,-9696]),
    (1,![-960,6994,-9180,8307,-1867,8906,-1370])]

theorem node59A_86 : Proves bank59A ![21,3,4,5,6,7,23,9,35,31,20] :=
  terminal (l := factor59A_46) (by decide +kernel)

def factor59A_47 : List (Row 7) :=
  [(1,![0,0,0,-1,0,1,0]),
    (1,![-2626,-7108,6265,987,-5222,-5272,6278]),
    (1,![-7532,-4891,-1286,-2706,5473,-5923,-7401]),
    (1,![-6028,-5051,-7685,9574,-6537,6090,-2401])]

theorem node59A_87 : Proves bank59A ![21,3,4,5,6,22,13,9,35,31,23] :=
  terminal (l := factor59A_47) (by decide +kernel)

def factor59A_48 : List (Row 7) :=
  [(1,![-2689,-3806,1986,2059,-5858,-3717,4358]),
    (1,![-9629,-7452,-4574,1266,1002,821,-8916]),
    (1,![-15,5472,-8665,9702,-8040,9245,1214])]

theorem node59A_88 : Proves bank59A ![22,3,4,5,6,7,15,9,35,31,23] :=
  terminal (l := factor59A_48) (by decide +kernel)

def factor59A_49 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,-1]),
    (1,![872,-4918,4203,-2374,-5320,2841,602]),
    (1,![-8990,-5944,-6700,5261,-3604,1264,-5826]),
    (1,![-4287,-6359,6116,-8164,7660,-9502,-8103])]

theorem node59A_89 : Proves bank59A ![22,3,15,5,17,7,13,9,35,31,23] :=
  terminal (l := factor59A_49) (by decide +kernel)

def factor59A_50 : List (Row 7) :=
  [(1,![0,-1,0,-1,-1,1,-1]),
    (1,![5131,810,4000,-140,-5147,1277,9602]),
    (1,![-8553,-8710,-573,3892,-6410,-2783,2535]),
    (1,![-698,-4842,9145,-9208,5690,-9517,1154])]

theorem node59A_90 : Proves bank59A ![22,3,17,5,6,7,13,9,35,31,23] :=
  terminal (l := factor59A_50) (by decide +kernel)

theorem node59A_91 : Proves bank59A ![22,3,15,5,6,7,13,9,35,31,23] := by
  refine divide (g := {4,2}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![22,3,15,5,6,7,13,9,35,31,23] : Fin 11 → Fin 38) 4 17 = ![22,3,15,5,17,7,13,9,35,31,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_89
  · have he : Function.update (![22,3,15,5,6,7,13,9,35,31,23] : Fin 11 → Fin 38) 2 17 = ![22,3,17,5,6,7,13,9,35,31,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_90

end

end QubitSettings.Seven.Census.Thirteen.Loss
