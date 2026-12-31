import QubitMeasurements.Seven.LossTree67Part1

/-! Coefficient subdivision for 67, part 2. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node67_35 : Proves book67 ![15,11,2,3,4,5,6,7,8,9] := by
  refine divide (g := {0,8}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![15,11,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 0 16 = ![16,11,2,3,4,5,6,7,8,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_27
  · have he : Function.update (![15,11,2,3,4,5,6,7,8,9] : Fin 10 → Fin 25) 8 16 = ![15,11,2,3,4,5,6,7,16,9] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_34

def factor67_23 : List (Row 7) :=
  [(1,![0,0,0,0,0,-1,0]),
    (1,![-7071,7070,-4405,0,4266,-4266,-4405]),
    (1,![7065,7066,3459,-9998,3798,3798,-3460]),
    (1,![-209,209,8282,0,8206,-8206,8282])]

theorem node67_36 : Proves book67 ![0,21,2,3,4,5,6,7,8,24] :=
  terminal (l := factor67_23) (by decide +kernel)

def factor67_24 : List (Row 7) :=
  [(1,![-1,-1,0,0,0,0,0]),
    (1,![-7707,7707,-3094,0,5915,-5915,-3094]),
    (1,![6117,6117,3465,-9998,4095,4095,-3465]),
    (1,![-1775,1775,-8853,0,-6943,6943,-8853])]

theorem node67_37 : Proves book67 ![0,21,2,3,24,5,6,7,8,23] :=
  terminal (l := factor67_24) (by decide +kernel)

theorem node67_38 : Proves book67 ![0,21,2,3,4,5,6,7,8,23] := by
  refine divide (g := {9,4}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,21,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 9 24 = ![0,21,2,3,4,5,6,7,8,24] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_36
  · have he : Function.update (![0,21,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 4 24 = ![0,21,2,3,24,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_37

def factor67_25 : List (Row 7) :=
  [(1,![-1,-1,1,-1,1,1,-1]),
    (1,![-7707,7706,-3094,0,5915,-5915,-3094]),
    (1,![6117,6117,3465,-9998,4095,4095,-3465]),
    (1,![-1775,1775,-8853,0,-6943,6943,-8853])]

theorem node67_39 : Proves book67 ![0,20,2,3,21,5,6,7,8,23] :=
  terminal (l := factor67_25) (by decide +kernel)

theorem node67_40 : Proves book67 ![0,20,2,3,4,5,6,7,8,23] := by
  refine divide (g := {1,4}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,20,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 1 21 = ![0,21,2,3,4,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_38
  · have he : Function.update (![0,20,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 4 21 = ![0,20,2,3,21,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_39

def factor67_26 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![-9,-240,170,-53,34,32,58]),
    (1,![-707,-2889,-821,9833,-2696,-6002,4272]),
    (1,![-9973,-9568,-9963,1808,-9627,7996,-9039])]

theorem node67_41 : Proves book67 ![21,12,2,3,4,14,6,7,8,24] :=
  terminal (l := factor67_26) (by decide +kernel)

def factor67_27 : List (Row 7) :=
  [(1,![148,4892,-2837,2776,-199,-2132,368]),
    (1,![-7681,1280,-1629,-4070,5423,-2147,-5291]),
    (1,![-6257,-8365,-1962,8653,-942,-5284,2187]),
    (1,![-1338,-2103,-9242,908,-8344,7930,-8188])]

theorem node67_42 : Proves book67 ![21,12,2,3,4,5,6,14,8,24] :=
  terminal (l := factor67_27) (by decide +kernel)

def factor67_28 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,0]),
    (1,![1228,2181,-1160,1634,-782,-616,769]),
    (1,![6625,-5267,3546,1415,-4132,2863,4794]),
    (1,![-6900,-6729,-681,9183,703,-6965,4700]),
    (1,![-2638,-4711,-9251,3310,-9043,6548,-7368])]

theorem node67_43 : Proves book67 ![21,14,2,3,4,5,6,7,8,24] :=
  terminal (l := factor67_28) (by decide +kernel)

theorem node67_44 : Proves book67 ![21,12,2,3,4,5,6,7,8,24] := by
  refine divide (g := {5,7,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,12,2,3,4,5,6,7,8,24] : Fin 10 → Fin 25) 5 14 = ![21,12,2,3,4,14,6,7,8,24] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_41
  · have he : Function.update (![21,12,2,3,4,5,6,7,8,24] : Fin 10 → Fin 25) 7 14 = ![21,12,2,3,4,5,6,14,8,24] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_42
  · have he : Function.update (![21,12,2,3,4,5,6,7,8,24] : Fin 10 → Fin 25) 1 14 = ![21,14,2,3,4,5,6,7,8,24] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_43

def factor67_29 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,0]),
    (1,![831,-5155,3551,-1015,-232,1313,1520]),
    (1,![-1056,2657,1520,-9924,4941,4572,-3787]),
    (1,![-9907,-8144,-9222,671,-8689,8794,-9127])]

theorem node67_45 : Proves book67 ![21,12,2,3,24,14,6,7,8,23] :=
  terminal (l := factor67_29) (by decide +kernel)

def factor67_30 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![1189,5713,-2743,3247,-535,-2417,1069]),
    (1,![-9580,349,-3014,-542,4683,-4177,-4397]),
    (1,![-2514,-8186,-2345,9435,-4524,-2850,3162]),
    (1,![-674,441,-8824,-324,-7569,8279,-8336])]

theorem node67_46 : Proves book67 ![21,12,2,3,24,5,6,14,8,23] :=
  terminal (l := factor67_30) (by decide +kernel)

def factor67_31 : List (Row 7) :=
  [(1,![21,25,-10,16,-9,-7,10]),
    (1,![8767,-6283,3504,-1400,-5307,6362,2631]),
    (1,![4058,7762,2069,-9843,4022,4050,-4658]),
    (1,![-2576,486,-9132,1052,-7458,6564,-8446])]

theorem node67_47 : Proves book67 ![21,14,2,3,24,5,6,7,8,23] :=
  terminal (l := factor67_31) (by decide +kernel)

theorem node67_48 : Proves book67 ![21,12,2,3,24,5,6,7,8,23] := by
  refine divide (g := {5,7,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![21,12,2,3,24,5,6,7,8,23] : Fin 10 → Fin 25) 5 14 = ![21,12,2,3,24,14,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_45
  · have he : Function.update (![21,12,2,3,24,5,6,7,8,23] : Fin 10 → Fin 25) 7 14 = ![21,12,2,3,24,5,6,14,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_46
  · have he : Function.update (![21,12,2,3,24,5,6,7,8,23] : Fin 10 → Fin 25) 1 14 = ![21,14,2,3,24,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_47

theorem node67_49 : Proves book67 ![21,12,2,3,4,5,6,7,8,23] := by
  refine divide (g := {9,4}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![21,12,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 9 24 = ![21,12,2,3,4,5,6,7,8,24] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_44
  · have he : Function.update (![21,12,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 4 24 = ![21,12,2,3,24,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_48

def factor67_32 : List (Row 7) :=
  [(1,![-1,0,0,0,0,0,0]),
    (1,![832,-5155,3551,-1015,-232,1313,1520]),
    (1,![-1056,2657,1520,-9924,4941,4572,-3787]),
    (1,![-9907,-8144,-9222,671,-8689,8794,-9127])]

theorem node67_50 : Proves book67 ![20,12,2,3,21,14,6,7,8,23] :=
  terminal (l := factor67_32) (by decide +kernel)

def factor67_33 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![1189,5713,-2743,3247,-535,-2417,1069]),
    (1,![-9580,349,-3014,-542,4682,-4177,-4397]),
    (1,![-2514,-8186,-2345,9435,-4524,-2850,3162]),
    (1,![-674,441,-8824,-324,-7569,8279,-8336])]

theorem node67_51 : Proves book67 ![20,12,2,3,21,5,6,14,8,23] :=
  terminal (l := factor67_33) (by decide +kernel)

def factor67_34 : List (Row 7) :=
  [(1,![-7,-8,3,-5,3,2,-3]),
    (1,![8767,-6283,3504,-1400,-5307,6362,2631]),
    (1,![4058,7762,2069,-9844,4022,4050,-4658]),
    (1,![-2576,486,-9132,1051,-7458,6564,-8446])]

theorem node67_52 : Proves book67 ![20,14,2,3,21,5,6,7,8,23] :=
  terminal (l := factor67_34) (by decide +kernel)

theorem node67_53 : Proves book67 ![20,12,2,3,21,5,6,7,8,23] := by
  refine divide (g := {5,7,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![20,12,2,3,21,5,6,7,8,23] : Fin 10 → Fin 25) 5 14 = ![20,12,2,3,21,14,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_50
  · have he : Function.update (![20,12,2,3,21,5,6,7,8,23] : Fin 10 → Fin 25) 7 14 = ![20,12,2,3,21,5,6,14,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_51
  · have he : Function.update (![20,12,2,3,21,5,6,7,8,23] : Fin 10 → Fin 25) 1 14 = ![20,14,2,3,21,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_52

theorem node67_54 : Proves book67 ![20,12,2,3,4,5,6,7,8,23] := by
  refine divide (g := {0,4}) (t := 21) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![20,12,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 0 21 = ![21,12,2,3,4,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_49
  · have he : Function.update (![20,12,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 4 21 = ![20,12,2,3,21,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_53

theorem node67_55 : Proves book67 ![0,12,2,3,4,5,6,7,8,23] := by
  refine divide (g := {1,0}) (t := 20) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,12,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 1 20 = ![0,20,2,3,4,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_40
  · have he : Function.update (![0,12,2,3,4,5,6,7,8,23] : Fin 10 → Fin 25) 0 20 = ![20,12,2,3,4,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_54

def factor67_35 : List (Row 7) :=
  [(1,![-1,0,0,0,1,0,0]),
    (1,![-9,-249,176,-55,36,33,60]),
    (1,![-707,-2889,-821,9833,-2696,-6003,4272]),
    (1,![-9973,-9568,-9963,1808,-9628,7996,-9039])]

theorem node67_56 : Proves book67 ![24,12,2,3,4,18,6,7,8,16] :=
  terminal (l := factor67_35) (by decide +kernel)

def factor67_36 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![148,4892,-2837,2776,-199,-2132,368]),
    (1,![-7681,1280,-1629,-4070,5423,-2147,-5291]),
    (1,![-6257,-8365,-1962,8653,-942,-5284,2187]),
    (1,![-1338,-2103,-9242,908,-8344,7930,-8188])]

theorem node67_57 : Proves book67 ![24,12,2,3,4,5,6,18,8,16] :=
  terminal (l := factor67_36) (by decide +kernel)

def factor67_37 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![-8,-232,165,-51,32,32,56]),
    (1,![-706,-2890,-821,9833,-2697,-6002,4272]),
    (1,![-9973,-9568,-9963,1808,-9627,7996,-9039])]

theorem node67_58 : Proves book67 ![24,12,2,3,4,14,6,7,8,18] :=
  terminal (l := factor67_37) (by decide +kernel)

def factor67_38 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![148,4892,-2837,2776,-199,-2132,368]),
    (1,![-7681,1280,-1629,-4070,5423,-2147,-5291]),
    (1,![-6257,-8365,-1962,8653,-942,-5284,2187]),
    (1,![-1338,-2103,-9242,908,-8344,7930,-8188])]

theorem node67_59 : Proves book67 ![24,12,2,3,4,5,6,14,8,18] :=
  terminal (l := factor67_38) (by decide +kernel)

def factor67_39 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![1228,2181,-1160,1634,-782,-616,769]),
    (1,![6625,-5267,3546,1415,-4132,2863,4794]),
    (1,![-6900,-6729,-681,9183,703,-6965,4700]),
    (1,![-2638,-4711,-9251,3310,-9043,6548,-7368])]

theorem node67_60 : Proves book67 ![24,14,2,3,4,5,6,7,8,18] :=
  terminal (l := factor67_39) (by decide +kernel)

theorem node67_61 : Proves book67 ![24,12,2,3,4,5,6,7,8,18] := by
  refine divide (g := {5,7,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![24,12,2,3,4,5,6,7,8,18] : Fin 10 → Fin 25) 5 14 = ![24,12,2,3,4,14,6,7,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_58
  · have he : Function.update (![24,12,2,3,4,5,6,7,8,18] : Fin 10 → Fin 25) 7 14 = ![24,12,2,3,4,5,6,14,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_59
  · have he : Function.update (![24,12,2,3,4,5,6,7,8,18] : Fin 10 → Fin 25) 1 14 = ![24,14,2,3,4,5,6,7,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_60

theorem node67_62 : Proves book67 ![24,12,2,3,4,5,6,7,8,16] := by
  refine divide (g := {5,7,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![24,12,2,3,4,5,6,7,8,16] : Fin 10 → Fin 25) 5 18 = ![24,12,2,3,4,18,6,7,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_56
  · have he : Function.update (![24,12,2,3,4,5,6,7,8,16] : Fin 10 → Fin 25) 7 18 = ![24,12,2,3,4,5,6,18,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_57
  · have he : Function.update (![24,12,2,3,4,5,6,7,8,16] : Fin 10 → Fin 25) 9 18 = ![24,12,2,3,4,5,6,7,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_61

def factor67_40 : List (Row 7) :=
  [(1,![1,0,0,0,0,0,0]),
    (1,![832,-5155,3551,-1015,-232,1313,1520]),
    (1,![-1056,2657,1520,-9924,4941,4572,-3787]),
    (1,![-9907,-8144,-9222,671,-8689,8794,-9127])]

theorem node67_63 : Proves book67 ![23,12,2,3,24,18,6,7,8,16] :=
  terminal (l := factor67_40) (by decide +kernel)

def factor67_41 : List (Row 7) :=
  [(1,![0,0,1,0,0,0,0]),
    (1,![1189,5713,-2743,3247,-535,-2417,1069]),
    (1,![-9580,349,-3014,-542,4682,-4177,-4397]),
    (1,![-2514,-8186,-2345,9435,-4524,-2850,3162]),
    (1,![-674,441,-8824,-324,-7569,8279,-8336])]

theorem node67_64 : Proves book67 ![23,12,2,3,24,5,6,18,8,16] :=
  terminal (l := factor67_41) (by decide +kernel)

def factor67_42 : List (Row 7) :=
  [(1,![1,0,0,0,-1,0,0]),
    (1,![832,-5155,3551,-1015,-232,1313,1520]),
    (1,![-1056,2657,1520,-9924,4941,4572,-3787]),
    (1,![-9907,-8144,-9222,671,-8689,8794,-9127])]

theorem node67_65 : Proves book67 ![23,12,2,3,24,14,6,7,8,18] :=
  terminal (l := factor67_42) (by decide +kernel)

def factor67_43 : List (Row 7) :=
  [(1,![1189,5713,-2743,3247,-535,-2417,1069]),
    (1,![-9580,349,-3014,-542,4682,-4177,-4397]),
    (1,![-2514,-8186,-2345,9435,-4524,-2850,3162]),
    (1,![-674,441,-8824,-324,-7569,8279,-8336])]

theorem node67_66 : Proves book67 ![23,12,2,3,24,5,6,14,8,18] :=
  terminal (l := factor67_43) (by decide +kernel)

def factor67_44 : List (Row 7) :=
  [(1,![-7,-9,3,-5,3,2,-3]),
    (1,![8767,-6283,3504,-1400,-5307,6362,2631]),
    (1,![4058,7762,2069,-9843,4022,4050,-4658]),
    (1,![-2577,486,-9133,1052,-7458,6563,-8446])]

theorem node67_67 : Proves book67 ![23,14,2,3,24,5,6,7,8,18] :=
  terminal (l := factor67_44) (by decide +kernel)

theorem node67_68 : Proves book67 ![23,12,2,3,24,5,6,7,8,18] := by
  refine divide (g := {5,7,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![23,12,2,3,24,5,6,7,8,18] : Fin 10 → Fin 25) 5 14 = ![23,12,2,3,24,14,6,7,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_65
  · have he : Function.update (![23,12,2,3,24,5,6,7,8,18] : Fin 10 → Fin 25) 7 14 = ![23,12,2,3,24,5,6,14,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_66
  · have he : Function.update (![23,12,2,3,24,5,6,7,8,18] : Fin 10 → Fin 25) 1 14 = ![23,14,2,3,24,5,6,7,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_67

end

end QubitSettings.Seven.Census.Thirteen.Loss
