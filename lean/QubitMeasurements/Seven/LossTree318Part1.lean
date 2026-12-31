import QubitMeasurements.Seven.LossTree318Part0

/-! Coefficient subdivision for 318, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node318_36 : Proves bank318 ![15,1,3,4,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {2,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 2 14 = ![15,1,14,4,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_30
  · have he : Function.update (![15,1,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![15,14,3,4,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_35

theorem node318_37 : Proves bank318 ![0,1,3,4,5,6,7,8,9,10,11,12,13] := by
  refine divide (g := {3,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 15 = ![0,1,3,15,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_25
  · have he : Function.update (![0,1,3,4,5,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 0 15 = ![15,1,3,4,5,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_36

def factor318_20 : List (Row 7) :=
  [(1,![-3624,-4654,3986,1587,-351,-6507,2847]),
    (1,![-4678,3464,-2967,-6989,9960,-6692,-6308]),
    (1,![-8060,-8144,-8677,6973,-807,3585,-7217])]

theorem node318_38 : Proves bank318 ![0,14,2,3,15,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_20) (by decide +kernel)

def factor318_21 : List (Row 7) :=
  [(1,![0,1,0,1,0,0,0]),
    (1,![-3691,-4769,3834,2354,-98,-7074,4696]),
    (1,![-4915,2342,-1309,-6697,9994,-6320,-6369]),
    (1,![-7885,-8470,-9140,7041,-269,3160,-6111])]

theorem node318_39 : Proves bank318 ![0,18,2,14,15,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_21) (by decide +kernel)

def factor318_22 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![-3442,-5996,5027,1660,-922,-7404,4874]),
    (1,![2390,-3234,-1159,8285,-9624,6713,4459]),
    (1,![-9078,-7318,-8564,5344,2548,270,-7504])]

theorem node318_40 : Proves bank318 ![0,1,2,14,15,6,7,8,9,10,18,12,13] :=
  terminal (l := factor318_22) (by decide +kernel)

theorem node318_41 : Proves bank318 ![0,1,2,14,15,6,7,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,14,15,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![0,18,2,14,15,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_39
  · have he : Function.update (![0,1,2,14,15,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![0,1,2,14,15,6,7,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_40

theorem node318_42 : Proves bank318 ![0,1,2,3,15,6,7,8,9,10,11,12,13] := by
  refine divide (g := {1,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,15,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![0,14,2,3,15,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_38
  · have he : Function.update (![0,1,2,3,15,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![0,1,2,14,15,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_41

def factor318_23 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![-3703,-4729,4097,1259,-401,-6672,2503]),
    (1,![-4704,3236,-3624,-6698,9885,-6297,-6744]),
    (1,![-8008,-8193,-8369,7316,-1446,3975,-6944])]

theorem node318_43 : Proves bank318 ![15,14,2,3,20,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_23) (by decide +kernel)

def factor318_24 : List (Row 7) :=
  [(1,![-4675,-4254,3812,485,110,-7612,1672]),
    (1,![-5098,1123,-6359,-4000,7932,-2848,-9223]),
    (1,![-7219,-8978,-6707,9150,-6086,5823,-3479])]

theorem node318_44 : Proves bank318 ![15,14,2,3,4,6,7,8,9,20,11,12,13] :=
  terminal (l := factor318_24) (by decide +kernel)

theorem node318_45 : Proves bank318 ![15,14,2,3,4,6,7,8,9,10,11,12,13] := by
  refine divide (g := {4,9}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,2,3,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 20 = ![15,14,2,3,20,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_43
  · have he : Function.update (![15,14,2,3,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 20 = ![15,14,2,3,4,6,7,8,9,20,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_44

def factor318_25 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![-4613,-5048,4240,631,255,-8209,2863]),
    (1,![-4856,1289,-4547,-4820,9068,-3522,-8665]),
    (1,![-7423,-8533,-7830,8737,-4204,4491,-4086])]

theorem node318_46 : Proves bank318 ![15,18,2,14,16,6,7,8,9,10,11,12,13] :=
  terminal (l := factor318_25) (by decide +kernel)

def factor318_26 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,-1]),
    (1,![-4312,-5733,5416,-538,124,-8939,2880]),
    (1,![2897,-2879,2853,6433,-9909,4073,7513]),
    (1,![-8542,-7669,-7905,7635,-1324,1859,-5935])]

theorem node318_47 : Proves bank318 ![15,1,2,14,16,6,7,8,9,10,18,12,13] :=
  terminal (l := factor318_26) (by decide +kernel)

theorem node318_48 : Proves bank318 ![15,1,2,14,16,6,7,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,16,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![15,18,2,14,16,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_46
  · have he : Function.update (![15,1,2,14,16,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![15,1,2,14,16,6,7,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_47

def factor318_27 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,1]),
    (1,![-4911,-4932,5131,-1443,1101,-9449,1572]),
    (1,![3734,-1759,5781,3785,-8531,2081,9235]),
    (1,![-7868,-8517,-6341,9141,-5096,2520,-3493])]

theorem node318_49 : Proves bank318 ![15,1,2,14,4,6,7,8,9,10,16,12,13] :=
  terminal (l := factor318_27) (by decide +kernel)

theorem node318_50 : Proves bank318 ![15,1,2,14,4,6,7,8,9,10,11,12,13] := by
  refine divide (g := {4,10}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 16 = ![15,1,2,14,16,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_48
  · have he : Function.update (![15,1,2,14,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 16 = ![15,1,2,14,4,6,7,8,9,10,16,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_49

theorem node318_51 : Proves bank318 ![15,1,2,3,4,6,7,8,9,10,11,12,13] := by
  refine divide (g := {1,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,3,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![15,14,2,3,4,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_45
  · have he : Function.update (![15,1,2,3,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![15,1,2,14,4,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_50

theorem node318_52 : Proves bank318 ![0,1,2,3,4,6,7,8,9,10,11,12,13] := by
  refine divide (g := {4,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 15 = ![0,1,2,3,15,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_42
  · have he : Function.update (![0,1,2,3,4,6,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 0 15 = ![15,1,2,3,4,6,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_51

def factor318_28 : List (Row 7) :=
  [(1,![0,-1,0,-2,0,1,-2]),
    (1,![-5743,-7071,4798,-361,-294,-7525,617]),
    (1,![1951,-6649,2434,6443,-9168,6384,293]),
    (1,![-7948,-2399,-8427,7637,3977,1607,-9975])]

theorem node318_53 : Proves bank318 ![0,14,2,21,15,5,7,8,9,10,11,12,13] :=
  terminal (l := factor318_28) (by decide +kernel)

def factor318_29 : List (Row 7) :=
  [(1,![0,-1,0,-2,0,1,-1]),
    (1,![-5194,-6225,4412,-181,-358,-6507,566]),
    (1,![-3483,6835,-3830,-5866,9799,-6892,-1840]),
    (1,![-7801,-3807,-8113,8094,1952,3182,-9811])]

theorem node318_54 : Proves bank318 ![0,14,2,3,15,5,7,8,9,21,11,12,13] :=
  terminal (l := factor318_29) (by decide +kernel)

theorem node318_55 : Proves bank318 ![0,14,2,3,15,5,7,8,9,10,11,12,13] := by
  refine divide (g := {3,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,2,3,15,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 21 = ![0,14,2,21,15,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_53
  · have he : Function.update (![0,14,2,3,15,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 21 = ![0,14,2,3,15,5,7,8,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_54

def factor318_30 : List (Row 7) :=
  [(1,![0,0,0,0,0,0,-1]),
    (1,![-5743,-7071,4798,-361,-294,-7525,617]),
    (1,![1951,-6649,2434,6443,-9168,6384,293]),
    (1,![-7948,-2399,-8427,7637,3977,1607,-9975])]

theorem node318_56 : Proves bank318 ![0,18,2,14,15,5,7,8,9,10,11,12,13] :=
  terminal (l := factor318_30) (by decide +kernel)

def factor318_31 : List (Row 7) :=
  [(1,![0,-1,0,0,0,0,0]),
    (1,![-5381,-3949,3965,-4099,3505,-9956,680]),
    (1,![2522,9082,-3101,-6568,7476,-902,-554]),
    (1,![-8040,-1376,-8638,6326,5638,151,-9959])]

theorem node318_57 : Proves bank318 ![0,1,2,14,15,5,7,8,9,10,18,12,13] :=
  terminal (l := factor318_31) (by decide +kernel)

theorem node318_58 : Proves bank318 ![0,1,2,14,15,5,7,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,14,15,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![0,18,2,14,15,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_56
  · have he : Function.update (![0,1,2,14,15,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![0,1,2,14,15,5,7,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_57

theorem node318_59 : Proves bank318 ![0,1,2,3,15,5,7,8,9,10,11,12,13] := by
  refine divide (g := {1,3}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,15,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![0,14,2,3,15,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_55
  · have he : Function.update (![0,1,2,3,15,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![0,1,2,14,15,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_58

def factor318_32 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,1]),
    (1,![-6099,-4894,3600,-1869,1551,-9018,-115]),
    (1,![59,8043,-4548,-5440,9707,-3389,-2740]),
    (1,![-7922,-3365,-8143,8178,1824,2674,-9615])]

theorem node318_60 : Proves bank318 ![15,18,2,14,16,5,7,8,9,10,11,12,13] :=
  terminal (l := factor318_32) (by decide +kernel)

def factor318_33 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,1]),
    (1,![-4882,-2915,3298,-4495,3931,-9942,-596]),
    (1,![3657,9367,-3659,-6293,8168,443,-2069]),
    (1,![-7922,-1929,-8701,6336,4218,957,-9763])]

theorem node318_61 : Proves bank318 ![15,1,2,14,16,5,7,8,9,10,18,12,13] :=
  terminal (l := factor318_33) (by decide +kernel)

theorem node318_62 : Proves bank318 ![15,1,2,14,16,5,7,8,9,10,11,12,13] := by
  refine divide (g := {1,10}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,16,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 18 = ![15,18,2,14,16,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_60
  · have he : Function.update (![15,1,2,14,16,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 18 = ![15,1,2,14,16,5,7,8,9,10,18,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_61

def factor318_34 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,-1]),
    (1,![5129,2868,-3000,3850,-3582,9874,1300]),
    (1,![1829,8230,-6128,-4292,9334,576,-5461]),
    (1,![8385,4899,7308,-8168,10,-1459,8273])]

theorem node318_63 : Proves bank318 ![15,1,2,14,4,5,7,8,9,10,16,12,13] :=
  terminal (l := factor318_34) (by decide +kernel)

theorem node318_64 : Proves bank318 ![15,1,2,14,4,5,7,8,9,10,11,12,13] := by
  refine divide (g := {4,10}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,14,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 16 = ![15,1,2,14,16,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_62
  · have he : Function.update (![15,1,2,14,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 10 16 = ![15,1,2,14,4,5,7,8,9,10,16,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_63

def factor318_35 : List (Row 7) :=
  [(1,![0,0,0,1,0,0,1]),
    (1,![-6099,-4894,3600,-1869,1551,-9018,-115]),
    (1,![59,8043,-4548,-5440,9707,-3389,-2740]),
    (1,![-7922,-3365,-8143,8178,1824,2674,-9615])]

theorem node318_65 : Proves bank318 ![15,14,2,21,20,5,7,8,9,10,11,12,13] :=
  terminal (l := factor318_35) (by decide +kernel)

def factor318_36 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,-1]),
    (1,![-5560,-5066,3737,-896,209,-7548,126]),
    (1,![2812,-6712,5925,4592,-9938,4635,5273]),
    (1,![-7819,-5408,-7133,8836,-1075,4637,-8493])]

theorem node318_66 : Proves bank318 ![15,14,2,3,20,5,7,8,9,21,11,12,13] :=
  terminal (l := factor318_36) (by decide +kernel)

theorem node318_67 : Proves bank318 ![15,14,2,3,20,5,7,8,9,10,11,12,13] := by
  refine divide (g := {3,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,2,3,20,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 21 = ![15,14,2,21,20,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_65
  · have he : Function.update (![15,14,2,3,20,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 21 = ![15,14,2,3,20,5,7,8,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_66

def factor318_37 : List (Row 7) :=
  [(1,![0,1,0,2,0,-1,1]),
    (1,![-5767,-4286,3428,-1368,775,-8303,-295]),
    (1,![2951,-5538,7680,2460,-9062,2457,7704]),
    (1,![-7615,-7136,-5406,9594,-4153,4998,-6366])]

theorem node318_68 : Proves bank318 ![15,14,2,3,4,5,7,8,9,20,11,12,13] :=
  terminal (l := factor318_37) (by decide +kernel)

theorem node318_69 : Proves bank318 ![15,14,2,3,4,5,7,8,9,10,11,12,13] := by
  refine divide (g := {4,9}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,14,2,3,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 20 = ![15,14,2,3,20,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_67
  · have he : Function.update (![15,14,2,3,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 20 = ![15,14,2,3,4,5,7,8,9,20,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_68

theorem node318_70 : Proves bank318 ![15,1,2,3,4,5,7,8,9,10,11,12,13] := by
  refine divide (g := {3,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,1,2,3,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 14 = ![15,1,2,14,4,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_64
  · have he : Function.update (![15,1,2,3,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 1 14 = ![15,14,2,3,4,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_69

theorem node318_71 : Proves bank318 ![0,1,2,3,4,5,7,8,9,10,11,12,13] := by
  refine divide (g := {4,0}) (t := 15) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 4 15 = ![0,1,2,3,15,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_59
  · have he : Function.update (![0,1,2,3,4,5,7,8,9,10,11,12,13] : Fin 13 → Fin 23) 0 15 = ![15,1,2,3,4,5,7,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_70

def factor318_38 : List (Row 7) :=
  [(1,![0,0,0,-1,0,1,0]),
    (1,![-6824,-9523,3813,1422,-2561,-3168,-2244]),
    (1,![2181,1406,7907,-6191,696,-7795,7119]),
    (1,![-6974,2699,-4785,-7721,9639,-5401,-6652])]

theorem node318_72 : Proves bank318 ![0,14,2,21,15,5,6,8,9,10,11,12,13] :=
  terminal (l := factor318_38) (by decide +kernel)

def factor318_39 : List (Row 7) :=
  [(1,![0,0,0,-1,0,0,0]),
    (1,![-5806,-7602,5038,-686,-1414,-4977,-412]),
    (1,![-5374,-4654,-7099,6007,-967,6296,-7923]),
    (1,![-6113,4528,-4918,-7962,9850,-5962,-6084])]

theorem node318_73 : Proves bank318 ![0,14,2,3,15,5,6,8,9,21,11,12,13] :=
  terminal (l := factor318_39) (by decide +kernel)

theorem node318_74 : Proves bank318 ![0,14,2,3,15,5,6,8,9,10,11,12,13] := by
  refine divide (g := {3,9}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,14,2,3,15,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 3 21 = ![0,14,2,21,15,5,6,8,9,10,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_72
  · have he : Function.update (![0,14,2,3,15,5,6,8,9,10,11,12,13] : Fin 13 → Fin 23) 9 21 = ![0,14,2,3,15,5,6,8,9,21,11,12,13] :=
      funext (by decide +kernel)
    rw [he]
    exact node318_73

end

end QubitSettings.Seven.Census.Thirteen.Loss
