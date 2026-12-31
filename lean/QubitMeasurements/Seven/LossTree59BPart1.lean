import QubitMeasurements.Seven.LossTree59BPart0

/-! Coefficient subdivision for 59B, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node59B_30 : Proves bank59B ![17,13,3,19,5,6,7,24,33,28,29] := by
  refine divide (g := {2,3}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,19,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 2 22 = ![17,13,22,19,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_26
  · have he : Function.update (![17,13,3,19,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 3 22 = ![17,13,3,22,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_29

theorem node59B_31 : Proves bank59B ![17,13,3,4,5,6,7,24,33,28,29] := by
  refine divide (g := {0,3}) (t := 19) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 0 19 = ![19,13,3,4,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_25
  · have he : Function.update (![17,13,3,4,5,6,7,24,33,28,29] : Fin 11 → Fin 34) 3 19 = ![17,13,3,19,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_30

theorem node59B_32 : Proves bank59B ![17,13,3,4,5,6,7,23,33,28,29] := by
  refine divide (g := {3,7}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,23,33,28,29] : Fin 11 → Fin 34) 3 24 = ![17,13,3,24,5,6,7,23,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_22
  · have he : Function.update (![17,13,3,4,5,6,7,23,33,28,29] : Fin 11 → Fin 34) 7 24 = ![17,13,3,4,5,6,7,24,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_31

theorem node59B_33 : Proves bank59B ![17,13,3,4,5,6,7,23,32,28,29] := by
  refine divide (g := {3,8}) (t := 33) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,23,32,28,29] : Fin 11 → Fin 34) 3 33 = ![17,13,3,33,5,6,7,23,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_19
  · have he : Function.update (![17,13,3,4,5,6,7,23,32,28,29] : Fin 11 → Fin 34) 8 33 = ![17,13,3,4,5,6,7,23,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_32

theorem node59B_34 : Proves bank59B ![17,13,3,4,5,6,7,21,32,28,29] := by
  refine divide (g := {2,7}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,21,32,28,29] : Fin 11 → Fin 34) 2 23 = ![17,13,23,4,5,6,7,21,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_18
  · have he : Function.update (![17,13,3,4,5,6,7,21,32,28,29] : Fin 11 → Fin 34) 7 23 = ![17,13,3,4,5,6,7,23,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_33

theorem node59B_35 : Proves bank59B ![17,13,3,4,5,6,7,20,32,28,29] := by
  refine divide (g := {5,7}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,20,32,28,29] : Fin 11 → Fin 34) 5 21 = ![17,13,3,4,5,21,7,20,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_17
  · have he : Function.update (![17,13,3,4,5,6,7,20,32,28,29] : Fin 11 → Fin 34) 7 21 = ![17,13,3,4,5,6,7,21,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_34

theorem node59B_36 : Proves bank59B ![17,13,3,4,5,6,7,20,31,28,29] := by
  refine divide (g := {6,8}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,20,31,28,29] : Fin 11 → Fin 34) 6 32 = ![17,13,3,4,5,6,32,20,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_16
  · have he : Function.update (![17,13,3,4,5,6,7,20,31,28,29] : Fin 11 → Fin 34) 8 32 = ![17,13,3,4,5,6,7,20,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_35

def factor59B_21 : List (Row 7) :=
  [(1,![4982,7481,3492,-2292,3317,-2362,2670]),
    (1,![-2421,6427,-9021,9473,-386,-1554,5546]),
    (1,![-8325,1647,-2533,-2233,9425,-9591,-7881])]

theorem node59B_37 : Proves bank59B ![17,13,3,20,5,21,7,18,31,28,29] :=
  terminal (l := factor59B_21) (by decide +kernel)

def factor59B_22 : List (Row 7) :=
  [(1,![714,4383,-2299,4145,451,-1111,3230]),
    (1,![7268,1843,-430,-908,-2718,7456,-307]),
    (1,![-3488,2651,-9100,450,4160,3409,-9289]),
    (1,![-5872,-8388,-3422,9043,-8666,5616,1782])]

theorem node59B_38 : Proves bank59B ![17,13,3,21,5,6,32,18,31,28,29] :=
  terminal (l := factor59B_22) (by decide +kernel)

def factor59B_23 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-8034,-5346,1932,-1935,881,-3635,-1106]),
    (1,![-5835,2989,-9636,9545,1871,569,-5964]),
    (1,![-1178,7904,1842,2268,9783,-9298,7950])]

theorem node59B_39 : Proves bank59B ![17,13,23,21,5,6,7,18,32,28,29] :=
  terminal (l := factor59B_23) (by decide +kernel)

def factor59B_24 : List (Row 7) :=
  [(1,![2483,555,-726,-5072,4102,2524,-8954]),
    (1,![-2937,2448,-3359,4024,-25,-772,1034]),
    (1,![3173,-71,716,453,-2761,2053,2113]),
    (1,![3503,7739,-5510,3830,348,3285,-1702]),
    (1,![1487,-470,6184,-5821,4683,-4891,627]),
    (1,![7755,3472,3029,-1677,-590,1047,3067]),
    (1,![718,-4639,-3146,2549,-7290,7280,-1259])]

theorem node59B_40 : Proves bank59B ![17,13,3,23,5,6,7,18,32,28,29] :=
  terminal (l := factor59B_24) (by decide +kernel)

theorem node59B_41 : Proves bank59B ![17,13,3,21,5,6,7,18,32,28,29] := by
  refine divide (g := {2,3}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,21,5,6,7,18,32,28,29] : Fin 11 → Fin 34) 2 23 = ![17,13,23,21,5,6,7,18,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_39
  · have he : Function.update (![17,13,3,21,5,6,7,18,32,28,29] : Fin 11 → Fin 34) 3 23 = ![17,13,3,23,5,6,7,18,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_40

theorem node59B_42 : Proves bank59B ![17,13,3,21,5,6,7,18,31,28,29] := by
  refine divide (g := {6,8}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,21,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 6 32 = ![17,13,3,21,5,6,32,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_38
  · have he : Function.update (![17,13,3,21,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 8 32 = ![17,13,3,21,5,6,7,18,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_41

theorem node59B_43 : Proves bank59B ![17,13,3,20,5,6,7,18,31,28,29] := by
  refine divide (g := {5,3}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,20,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 5 21 = ![17,13,3,20,5,21,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_37
  · have he : Function.update (![17,13,3,20,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 3 21 = ![17,13,3,21,5,6,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_42

theorem node59B_44 : Proves bank59B ![17,13,3,4,5,6,7,18,31,28,29] := by
  refine divide (g := {7,3}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![17,13,3,4,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 7 20 = ![17,13,3,4,5,6,7,20,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_36
  · have he : Function.update (![17,13,3,4,5,6,7,18,31,28,29] : Fin 11 → Fin 34) 3 20 = ![17,13,3,20,5,6,7,18,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_43

def factor59B_25 : List (Row 7) :=
  [(1,![4982,7481,3492,-2292,3317,-2362,2670]),
    (1,![-2421,6427,-9021,9473,-386,-1554,5546]),
    (1,![-8325,1647,-2533,-2233,9425,-9591,-7881])]

theorem node59B_45 : Proves bank59B ![18,13,3,20,5,21,7,8,31,28,29] :=
  terminal (l := factor59B_25) (by decide +kernel)

def factor59B_26 : List (Row 7) :=
  [(1,![-7920,-5870,1929,-2058,848,-3627,-1523]),
    (1,![-5528,1909,-9790,9223,1263,1847,-7167]),
    (1,![-2590,7867,647,3269,9883,-9134,6805])]

theorem node59B_46 : Proves bank59B ![18,13,23,21,5,6,7,8,31,28,29] :=
  terminal (l := factor59B_26) (by decide +kernel)

def factor59B_27 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![162,4902,-589,2984,491,-1851,3385]),
    (1,![-8511,-4999,954,1582,3628,-8556,1212]),
    (1,![4517,2554,7923,-8856,3811,-4829,2081]),
    (1,![-2668,6667,-5996,-3186,8489,-187,-9096])]

theorem node59B_47 : Proves bank59B ![18,13,3,23,5,6,32,8,31,28,29] :=
  terminal (l := factor59B_27) (by decide +kernel)

def factor59B_28 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![-5907,-5620,1249,1875,-2161,-2478,3141]),
    (1,![2290,-8240,1399,-5171,-2087,5184,-5251]),
    (1,![-7736,506,-5634,-121,5279,-264,-7909]),
    (1,![-14,501,-8046,8349,-7943,8179,74])]

theorem node59B_48 : Proves bank59B ![18,25,3,23,5,6,7,8,32,28,29] :=
  terminal (l := factor59B_28) (by decide +kernel)

def factor59B_29 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![1457,7064,213,2879,1394,-3108,5390]),
    (1,![8186,-1177,4761,-2810,-4514,3377,3756]),
    (1,![-5491,-6618,1900,3672,-4571,-3092,7520]),
    (1,![-836,-2216,8583,-8386,7535,-8329,521])]

theorem node59B_49 : Proves bank59B ![18,13,3,25,5,6,7,8,32,28,29] :=
  terminal (l := factor59B_29) (by decide +kernel)

theorem node59B_50 : Proves bank59B ![18,13,3,23,5,6,7,8,32,28,29] := by
  refine divide (g := {1,3}) (t := 25) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,13,3,23,5,6,7,8,32,28,29] : Fin 11 → Fin 34) 1 25 = ![18,25,3,23,5,6,7,8,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_48
  · have he : Function.update (![18,13,3,23,5,6,7,8,32,28,29] : Fin 11 → Fin 34) 3 25 = ![18,13,3,25,5,6,7,8,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_49

theorem node59B_51 : Proves bank59B ![18,13,3,23,5,6,7,8,31,28,29] := by
  refine divide (g := {6,8}) (t := 32) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,13,3,23,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 6 32 = ![18,13,3,23,5,6,32,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_47
  · have he : Function.update (![18,13,3,23,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 8 32 = ![18,13,3,23,5,6,7,8,32,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_50

theorem node59B_52 : Proves bank59B ![18,13,3,21,5,6,7,8,31,28,29] := by
  refine divide (g := {2,3}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,13,3,21,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 2 23 = ![18,13,23,21,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_46
  · have he : Function.update (![18,13,3,21,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 3 23 = ![18,13,3,23,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_51

theorem node59B_53 : Proves bank59B ![18,13,3,20,5,6,7,8,31,28,29] := by
  refine divide (g := {5,3}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![18,13,3,20,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 5 21 = ![18,13,3,20,5,21,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_45
  · have he : Function.update (![18,13,3,20,5,6,7,8,31,28,29] : Fin 11 → Fin 34) 3 21 = ![18,13,3,21,5,6,7,8,31,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_52

def factor59B_30 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,0]),
    (1,![-1121,2281,-773,2159,829,-1853,1745]),
    (1,![-3330,-8279,3714,2277,-3501,-3904,5028]),
    (1,![-9176,-4616,-4718,-468,6459,-3648,-8315]),
    (1,![-1853,-2222,-7958,9483,-6732,8247,-1587])]

theorem node59B_54 : Proves bank59B ![20,13,3,4,5,6,32,8,31,28,29] :=
  terminal (l := factor59B_30) (by decide +kernel)

def factor59B_31 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![4415,7940,2971,-2173,4469,-3446,2651]),
    (1,![-5290,5136,-9469,8327,2039,-4085,2120]),
    (1,![-7247,-3252,1223,-5091,8710,-8451,-9406])]

theorem node59B_55 : Proves bank59B ![20,13,3,4,5,21,7,8,32,28,29] :=
  terminal (l := factor59B_31) (by decide +kernel)

def factor59B_32 : List (Row 7) :=
  [(1,![-2436,-6242,1445,1840,-3642,-1094,3813]),
    (1,![4391,-4410,1377,-4159,-2212,4854,-3651]),
    (1,![-8225,-4587,-6745,1878,2436,1655,-8313]),
    (1,![-2667,-4531,7107,-8705,8712,-8514,-1736])]

theorem node59B_56 : Proves bank59B ![21,14,3,4,5,6,7,8,32,28,29] :=
  terminal (l := factor59B_32) (by decide +kernel)

def factor59B_33 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-8136,-4566,1661,-1344,3010,-5636,-1611]),
    (1,![3030,-6749,7723,-9337,-5420,2474,792]),
    (1,![-4960,-5796,-6130,3316,-7845,7880,-9837])]

theorem node59B_57 : Proves bank59B ![21,13,23,4,5,6,7,14,32,28,29] :=
  terminal (l := factor59B_33) (by decide +kernel)

def factor59B_34 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![3004,-5230,1969,-3916,-2929,4563,-3332]),
    (1,![-4444,129,-4424,-910,4686,489,-9205]),
    (1,![-8439,-8318,292,2036,-2830,-2688,2033]),
    (1,![-82,1853,-8744,8926,-7839,8468,-156])]

theorem node59B_58 : Proves bank59B ![23,13,3,33,5,6,7,14,32,28,29] :=
  terminal (l := factor59B_34) (by decide +kernel)

def factor59B_35 : List (Row 7) :=
  [(1,![-3800,3800,-2873,2873,3652,-3652,0]),
    (1,![630,630,-2659,-2659,3271,3271,-9740]),
    (1,![-9141,-9141,-115,-115,-1704,-1704,-2265]),
    (1,![-1258,1258,-9200,9200,-8547,8547,0])]

theorem node59B_59 : Proves bank59B ![23,13,3,24,5,6,7,26,33,28,29] :=
  terminal (l := factor59B_35) (by decide +kernel)

def factor59B_36 : List (Row 7) :=
  [(1,![3004,-5230,1969,-3916,-2929,4563,-3332]),
    (1,![-4445,128,-4424,-910,4686,488,-9205]),
    (1,![-8438,-8318,292,2036,-2830,-2688,2034]),
    (1,![-82,1853,-8744,8927,-7839,8468,-156])]

theorem node59B_60 : Proves bank59B ![23,13,3,26,5,6,7,14,33,28,29] :=
  terminal (l := factor59B_36) (by decide +kernel)

theorem node59B_61 : Proves bank59B ![23,13,3,24,5,6,7,14,33,28,29] := by
  refine divide (g := {7,3}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![23,13,3,24,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 7 26 = ![23,13,3,24,5,6,7,26,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_59
  · have he : Function.update (![23,13,3,24,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 3 26 = ![23,13,3,26,5,6,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_60

def factor59B_37 : List (Row 7) :=
  [(1,![2485,6902,566,-1479,5104,-1976,277]),
    (1,![-5115,3199,-9983,9164,897,-2415,1733]),
    (1,![-8225,-6489,80,-3717,8552,-9500,-9844])]

theorem node59B_62 : Proves bank59B ![24,13,3,4,5,16,7,15,33,28,29] :=
  terminal (l := factor59B_37) (by decide +kernel)

def factor59B_38 : List (Row 7) :=
  [(1,![-1716,1749,-1370,1740,1781,-2285,824]),
    (1,![-211,1694,-2932,-1480,4350,2061,-9466]),
    (1,![-9736,-9467,-382,358,-2509,-2512,-3115]),
    (1,![-1483,2107,-9453,9728,-8462,9176,-73])]

theorem node59B_63 : Proves bank59B ![24,13,3,4,5,6,7,16,33,28,29] :=
  terminal (l := factor59B_38) (by decide +kernel)

theorem node59B_64 : Proves bank59B ![24,13,3,4,5,6,7,15,33,28,29] := by
  refine divide (g := {5,7}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![24,13,3,4,5,6,7,15,33,28,29] : Fin 11 → Fin 34) 5 16 = ![24,13,3,4,5,16,7,15,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_62
  · have he : Function.update (![24,13,3,4,5,6,7,15,33,28,29] : Fin 11 → Fin 34) 7 16 = ![24,13,3,4,5,6,7,16,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_63

def factor59B_39 : List (Row 7) :=
  [(1,![2485,6902,566,-1479,5104,-1976,277]),
    (1,![-5115,3199,-9983,9164,897,-2415,1733]),
    (1,![-8225,-6489,80,-3718,8552,-9500,-9844])]

theorem node59B_65 : Proves bank59B ![24,13,3,15,5,16,7,14,33,28,29] :=
  terminal (l := factor59B_39) (by decide +kernel)

def factor59B_40 : List (Row 7) :=
  [(1,![2399,-2924,1820,-2512,-2513,3140,-1359]),
    (1,![162,-2055,3140,1664,-4529,-2050,9478]),
    (1,![-9690,-8982,-1242,1029,-1825,-2126,-2882]),
    (1,![-563,2558,-9234,9479,-8356,9022,-81])]

theorem node59B_66 : Proves bank59B ![24,13,3,16,5,6,7,26,33,28,29] :=
  terminal (l := factor59B_40) (by decide +kernel)

def factor59B_41 : List (Row 7) :=
  [(1,![-1970,3820,-1298,2995,2219,-3610,3028]),
    (1,![1104,-3743,4092,1411,-6198,-908,9258]),
    (1,![-9710,-7711,-2485,2682,-1104,-2296,-2235]),
    (1,![-777,-3453,8683,-9046,7445,-8992,340])]

theorem node59B_67 : Proves bank59B ![26,13,3,16,5,6,7,14,33,28,29] :=
  terminal (l := factor59B_41) (by decide +kernel)

theorem node59B_68 : Proves bank59B ![24,13,3,16,5,6,7,14,33,28,29] := by
  refine divide (g := {7,0}) (t := 26) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![24,13,3,16,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 7 26 = ![24,13,3,16,5,6,7,26,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_66
  · have he : Function.update (![24,13,3,16,5,6,7,14,33,28,29] : Fin 11 → Fin 34) 0 26 = ![26,13,3,16,5,6,7,14,33,28,29] :=
      funext (by decide +kernel)
    rw [he]
    exact node59B_67

end

end QubitSettings.Seven.Census.Thirteen.Loss
