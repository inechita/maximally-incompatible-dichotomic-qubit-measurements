import QubitMeasurements.Seven.LossTree67Part2

/-! Coefficient subdivision for 67, part 3. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node67_69 : Proves book67 ![23,12,2,3,24,5,6,7,8,16] := by
  refine divide (g := {5,7,9}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![23,12,2,3,24,5,6,7,8,16] : Fin 10 → Fin 25) 5 18 = ![23,12,2,3,24,18,6,7,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_63
  · have he : Function.update (![23,12,2,3,24,5,6,7,8,16] : Fin 10 → Fin 25) 7 18 = ![23,12,2,3,24,5,6,18,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_64
  · have he : Function.update (![23,12,2,3,24,5,6,7,8,16] : Fin 10 → Fin 25) 9 18 = ![23,12,2,3,24,5,6,7,8,18] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_68

theorem node67_70 : Proves book67 ![23,12,2,3,4,5,6,7,8,16] := by
  refine divide (g := {0,4}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![23,12,2,3,4,5,6,7,8,16] : Fin 10 → Fin 25) 0 24 = ![24,12,2,3,4,5,6,7,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_62
  · have he : Function.update (![23,12,2,3,4,5,6,7,8,16] : Fin 10 → Fin 25) 4 24 = ![23,12,2,3,24,5,6,7,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_69

theorem node67_71 : Proves book67 ![0,12,2,3,4,5,6,7,8,16] := by
  refine divide (g := {9,0}) (t := 23) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,12,2,3,4,5,6,7,8,16] : Fin 10 → Fin 25) 9 23 = ![0,12,2,3,4,5,6,7,8,23] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_55
  · have he : Function.update (![0,12,2,3,4,5,6,7,8,16] : Fin 10 → Fin 25) 0 23 = ![23,12,2,3,4,5,6,7,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_70

def factor67_45 : List (Row 7) :=
  [(1,![-1,0,0,0,0,0,0]),
    (1,![2373,-4852,3766,-3015,-1628,4797,851]),
    (1,![-3757,-6916,5279,7375,37,-6258,9143]),
    (1,![-8956,-5346,-7610,6040,-9864,6147,-3954])]

theorem node67_72 : Proves book67 ![0,12,2,3,4,10,6,7,16,22] :=
  terminal (l := factor67_45) (by decide +kernel)

def factor67_46 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![6843,-1275,1711,3395,-5398,1974,5080]),
    (1,![-5379,-5301,-8020,7543,-6999,414,-4021]),
    (1,![-4920,-8381,5719,5616,4674,-9792,7615])]

theorem node67_73 : Proves book67 ![0,12,2,3,4,5,6,10,16,22] :=
  terminal (l := factor67_46) (by decide +kernel)

def factor67_47 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![4139,2471,-1733,2939,-2216,-540,1438]),
    (1,![-4559,6844,-3819,1558,3988,-5286,-2264]),
    (1,![-5618,-6646,586,9078,-1807,-5039,5063]),
    (1,![-5521,-1688,-9057,2547,-8711,6807,-8194])]

theorem node67_74 : Proves book67 ![0,12,2,3,10,14,6,7,16,22] :=
  terminal (l := factor67_47) (by decide +kernel)

def factor67_48 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![1078,5507,-3262,3788,-43,-3389,970]),
    (1,![-9913,-1691,-2872,877,2730,-3324,-3960]),
    (1,![-476,-7885,-1403,9158,-6332,-299,3489]),
    (1,![-551,-2147,8894,991,7239,-8794,8436])]

theorem node67_75 : Proves book67 ![0,12,2,3,10,5,6,14,16,22] :=
  terminal (l := factor67_48) (by decide +kernel)

def factor67_49 : List (Row 7) :=
  [(1,![4139,2470,-1732,2939,-2216,-540,1438]),
    (1,![-4559,6845,-3819,1558,3988,-5286,-2264]),
    (1,![-5618,-6645,587,9078,-1807,-5039,5063]),
    (1,![-5521,-1688,-9057,2547,-8711,6807,-8194])]

theorem node67_76 : Proves book67 ![0,14,2,3,10,18,6,7,16,22] :=
  terminal (l := factor67_49) (by decide +kernel)

def factor67_50 : List (Row 7) :=
  [(1,![0,0,0,0,-1,0,0]),
    (1,![1078,5507,-3262,3788,-43,-3389,970]),
    (1,![-9913,-1691,-2873,877,2730,-3324,-3960]),
    (1,![-476,-7885,-1403,9158,-6332,-299,3489]),
    (1,![-551,-2147,8894,991,7239,-8794,8436])]

theorem node67_77 : Proves book67 ![0,14,2,3,10,5,6,18,16,22] :=
  terminal (l := factor67_50) (by decide +kernel)

def factor67_51 : List (Row 7) :=
  [(1,![-259,-5473,4801,-5332,16,4610,-649]),
    (1,![9487,3803,1559,-2001,-312,1449,2401]),
    (1,![-2745,7429,-1050,-8217,6281,-600,-5910]),
    (1,![-1533,-597,8566,-61,7773,-8732,7672])]

theorem node67_78 : Proves book67 ![0,14,2,3,10,5,6,7,18,22] :=
  terminal (l := factor67_51) (by decide +kernel)

theorem node67_79 : Proves book67 ![0,14,2,3,10,5,6,7,16,22] := by
  refine divide (g := {5,7,8}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,14,2,3,10,5,6,7,16,22] : Fin 10 → Fin 25) 5 18 = ![0,14,2,3,10,18,6,7,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_76
  · have he : Function.update (![0,14,2,3,10,5,6,7,16,22] : Fin 10 → Fin 25) 7 18 = ![0,14,2,3,10,5,6,18,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_77
  · have he : Function.update (![0,14,2,3,10,5,6,7,16,22] : Fin 10 → Fin 25) 8 18 = ![0,14,2,3,10,5,6,7,18,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_78

theorem node67_80 : Proves book67 ![0,12,2,3,10,5,6,7,16,22] := by
  refine divide (g := {5,7,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,12,2,3,10,5,6,7,16,22] : Fin 10 → Fin 25) 5 14 = ![0,12,2,3,10,14,6,7,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_74
  · have he : Function.update (![0,12,2,3,10,5,6,7,16,22] : Fin 10 → Fin 25) 7 14 = ![0,12,2,3,10,5,6,14,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_75
  · have he : Function.update (![0,12,2,3,10,5,6,7,16,22] : Fin 10 → Fin 25) 1 14 = ![0,14,2,3,10,5,6,7,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_79

theorem node67_81 : Proves book67 ![0,12,2,3,4,5,6,7,16,22] := by
  refine divide (g := {5,7,4}) (t := 10) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,12,2,3,4,5,6,7,16,22] : Fin 10 → Fin 25) 5 10 = ![0,12,2,3,4,10,6,7,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_72
  · have he : Function.update (![0,12,2,3,4,5,6,7,16,22] : Fin 10 → Fin 25) 7 10 = ![0,12,2,3,4,5,6,10,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_73
  · have he : Function.update (![0,12,2,3,4,5,6,7,16,22] : Fin 10 → Fin 25) 4 10 = ![0,12,2,3,10,5,6,7,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_80

def factor67_52 : List (Row 7) :=
  [(1,![-2091,-3553,4418,-5020,1407,3260,-874]),
    (1,![-6178,-7561,4877,7615,-617,-4867,7286]),
    (1,![-7577,-5492,-7527,4095,-9879,8102,-6790])]

theorem node67_82 : Proves book67 ![22,12,2,3,4,10,6,7,16,15] :=
  terminal (l := factor67_52) (by decide +kernel)

def factor67_53 : List (Row 7) :=
  [(1,![0,-1,0,-1,0,0,0]),
    (1,![6757,351,1369,4137,-4957,821,5989]),
    (1,![-5041,-6436,-6722,7755,-7025,272,-3608]),
    (1,![-5375,-7643,7274,4764,5103,-9961,7146])]

theorem node67_83 : Proves book67 ![22,12,2,3,4,5,6,10,16,15] :=
  terminal (l := factor67_53) (by decide +kernel)

def factor67_54 : List (Row 7) :=
  [(1,![698,-516,747,-559,-333,754,345]),
    (1,![-6073,-1094,1973,-8174,4329,797,-4451]),
    (1,![-7593,-9583,3876,5665,-1803,-936,2109]),
    (1,![-2223,-2581,-8971,857,-8824,9893,-8694])]

theorem node67_84 : Proves book67 ![22,12,2,3,10,17,6,7,16,15] :=
  terminal (l := factor67_54) (by decide +kernel)

def factor67_55 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![334,-582,648,-535,-165,626,119]),
    (1,![-9747,-5894,-669,-2513,2127,-142,-5427]),
    (1,![-738,-7810,-422,9649,-5683,-284,3170]),
    (1,![-2073,-1972,9946,512,7944,-9973,7774])]

theorem node67_85 : Proves book67 ![22,12,2,3,10,5,6,17,16,15] :=
  terminal (l := factor67_55) (by decide +kernel)

def factor67_56 : List (Row 7) :=
  [(1,![3012,-3276,3813,-3227,-1277,3872,1166]),
    (1,![-8250,-3245,2058,-4892,3819,-105,-3545]),
    (1,![-4222,-8644,1863,8068,-3579,-1488,3875]),
    (1,![-2235,-1993,-8815,720,-8422,9096,-8427])]

theorem node67_86 : Proves book67 ![22,12,2,3,10,14,6,7,16,17] :=
  terminal (l := factor67_56) (by decide +kernel)

def factor67_57 : List (Row 7) :=
  [(1,![-1031,4233,-3632,3526,536,-3615,-54]),
    (1,![-9873,-4877,-1356,-305,1957,-1477,-4198]),
    (1,![-541,7472,540,-9333,6148,230,-4121]),
    (1,![-1063,-1558,9200,569,7619,-9201,8084])]

theorem node67_87 : Proves book67 ![22,12,2,3,10,5,6,14,16,17] :=
  terminal (l := factor67_57) (by decide +kernel)

def factor67_58 : List (Row 7) :=
  [(1,![3012,-3276,3813,-3227,-1277,3872,1166]),
    (1,![-8250,-3245,2058,-4892,3819,-105,-3545]),
    (1,![-4222,-8644,1863,8068,-3579,-1488,3875]),
    (1,![-2235,-1993,-8815,720,-8422,9096,-8427])]

theorem node67_88 : Proves book67 ![22,14,2,3,10,18,6,7,16,17] :=
  terminal (l := factor67_58) (by decide +kernel)

def factor67_59 : List (Row 7) :=
  [(1,![0,0,-1,0,0,0,0]),
    (1,![-1031,4233,-3632,3526,536,-3615,-54]),
    (1,![-9873,-4877,-1356,-305,1957,-1477,-4198]),
    (1,![-541,7472,540,-9333,6148,230,-4121]),
    (1,![-1063,-1558,9200,569,7619,-9201,8084])]

theorem node67_89 : Proves book67 ![22,14,2,3,10,5,6,18,16,17] :=
  terminal (l := factor67_59) (by decide +kernel)

def factor67_60 : List (Row 7) :=
  [(1,![-259,-5473,4800,-5332,16,4610,-649]),
    (1,![9487,3803,1559,-2002,-313,1449,2401]),
    (1,![-2745,7429,-1050,-8217,6281,-600,-5910]),
    (1,![-1533,-597,8566,-61,7773,-8732,7671])]

theorem node67_90 : Proves book67 ![22,14,2,3,10,5,6,7,18,17] :=
  terminal (l := factor67_60) (by decide +kernel)

theorem node67_91 : Proves book67 ![22,14,2,3,10,5,6,7,16,17] := by
  refine divide (g := {5,7,8}) (t := 18) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,14,2,3,10,5,6,7,16,17] : Fin 10 → Fin 25) 5 18 = ![22,14,2,3,10,18,6,7,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_88
  · have he : Function.update (![22,14,2,3,10,5,6,7,16,17] : Fin 10 → Fin 25) 7 18 = ![22,14,2,3,10,5,6,18,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_89
  · have he : Function.update (![22,14,2,3,10,5,6,7,16,17] : Fin 10 → Fin 25) 8 18 = ![22,14,2,3,10,5,6,7,18,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_90

theorem node67_92 : Proves book67 ![22,12,2,3,10,5,6,7,16,17] := by
  refine divide (g := {5,7,1}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,12,2,3,10,5,6,7,16,17] : Fin 10 → Fin 25) 5 14 = ![22,12,2,3,10,14,6,7,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_86
  · have he : Function.update (![22,12,2,3,10,5,6,7,16,17] : Fin 10 → Fin 25) 7 14 = ![22,12,2,3,10,5,6,14,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_87
  · have he : Function.update (![22,12,2,3,10,5,6,7,16,17] : Fin 10 → Fin 25) 1 14 = ![22,14,2,3,10,5,6,7,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_91

theorem node67_93 : Proves book67 ![22,12,2,3,10,5,6,7,16,15] := by
  refine divide (g := {5,7,9}) (t := 17) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,12,2,3,10,5,6,7,16,15] : Fin 10 → Fin 25) 5 17 = ![22,12,2,3,10,17,6,7,16,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_84
  · have he : Function.update (![22,12,2,3,10,5,6,7,16,15] : Fin 10 → Fin 25) 7 17 = ![22,12,2,3,10,5,6,17,16,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_85
  · have he : Function.update (![22,12,2,3,10,5,6,7,16,15] : Fin 10 → Fin 25) 9 17 = ![22,12,2,3,10,5,6,7,16,17] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_92

theorem node67_94 : Proves book67 ![22,12,2,3,4,5,6,7,16,15] := by
  refine divide (g := {5,7,4}) (t := 10) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![22,12,2,3,4,5,6,7,16,15] : Fin 10 → Fin 25) 5 10 = ![22,12,2,3,4,10,6,7,16,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_82
  · have he : Function.update (![22,12,2,3,4,5,6,7,16,15] : Fin 10 → Fin 25) 7 10 = ![22,12,2,3,4,5,6,10,16,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_83
  · have he : Function.update (![22,12,2,3,4,5,6,7,16,15] : Fin 10 → Fin 25) 4 10 = ![22,12,2,3,10,5,6,7,16,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_93

theorem node67_95 : Proves book67 ![0,12,2,3,4,5,6,7,16,15] := by
  refine divide (g := {9,0}) (t := 22) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,12,2,3,4,5,6,7,16,15] : Fin 10 → Fin 25) 9 22 = ![0,12,2,3,4,5,6,7,16,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_81
  · have he : Function.update (![0,12,2,3,4,5,6,7,16,15] : Fin 10 → Fin 25) 0 22 = ![22,12,2,3,4,5,6,7,16,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_94

theorem node67_96 : Proves book67 ![0,12,2,3,4,5,6,7,8,15] := by
  refine divide (g := {9,8}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,12,2,3,4,5,6,7,8,15] : Fin 10 → Fin 25) 9 16 = ![0,12,2,3,4,5,6,7,8,16] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_71
  · have he : Function.update (![0,12,2,3,4,5,6,7,8,15] : Fin 10 → Fin 25) 8 16 = ![0,12,2,3,4,5,6,7,16,15] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_95

def factor67_61 : List (Row 7) :=
  [(1,![0,0,0,0,1,0,0]),
    (1,![2373,-4852,3766,-3015,-1628,4796,851]),
    (1,![-3757,-6916,5279,7375,37,-6258,9143]),
    (1,![-8956,-5346,-7610,6040,-9864,6147,-3954])]

theorem node67_97 : Proves book67 ![0,19,2,3,4,10,6,7,12,22] :=
  terminal (l := factor67_61) (by decide +kernel)

def factor67_62 : List (Row 7) :=
  [(1,![0,1,0,0,0,0,0]),
    (1,![6843,-1275,1711,3395,-5398,1974,5080]),
    (1,![-5379,-5301,-8020,7543,-6999,414,-4021]),
    (1,![-4920,-8381,5719,5616,4674,-9792,7615])]

theorem node67_98 : Proves book67 ![0,19,2,3,4,5,6,10,12,22] :=
  terminal (l := factor67_62) (by decide +kernel)

def factor67_63 : List (Row 7) :=
  [(1,![4139,2470,-1732,2939,-2216,-540,1438]),
    (1,![-4559,6845,-3819,1558,3988,-5286,-2264]),
    (1,![-5618,-6645,587,9078,-1807,-5039,5063]),
    (1,![-5521,-1688,-9057,2547,-8711,6807,-8194])]

theorem node67_99 : Proves book67 ![0,19,2,3,10,14,6,7,12,22] :=
  terminal (l := factor67_63) (by decide +kernel)

def factor67_64 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![1078,5507,-3262,3788,-43,-3389,970]),
    (1,![-9913,-1691,-2873,877,2730,-3324,-3960]),
    (1,![-476,-7885,-1403,9158,-6332,-299,3489]),
    (1,![-551,-2147,8894,991,7239,-8794,8436])]

theorem node67_100 : Proves book67 ![0,19,2,3,10,5,6,14,12,22] :=
  terminal (l := factor67_64) (by decide +kernel)

def factor67_65 : List (Row 7) :=
  [(1,![-259,-5472,4801,-5332,16,4610,-649]),
    (1,![9487,3804,1559,-2001,-312,1449,2401]),
    (1,![-2745,7429,-1050,-8217,6281,-600,-5910]),
    (1,![-1533,-597,8566,-61,7773,-8732,7671])]

theorem node67_101 : Proves book67 ![0,19,2,3,10,5,6,7,14,22] :=
  terminal (l := factor67_65) (by decide +kernel)

theorem node67_102 : Proves book67 ![0,19,2,3,10,5,6,7,12,22] := by
  refine divide (g := {5,7,8}) (t := 14) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have he : Function.update (![0,19,2,3,10,5,6,7,12,22] : Fin 10 → Fin 25) 5 14 = ![0,19,2,3,10,14,6,7,12,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_99
  · have he : Function.update (![0,19,2,3,10,5,6,7,12,22] : Fin 10 → Fin 25) 7 14 = ![0,19,2,3,10,5,6,14,12,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_100
  · have he : Function.update (![0,19,2,3,10,5,6,7,12,22] : Fin 10 → Fin 25) 8 14 = ![0,19,2,3,10,5,6,7,14,22] :=
      funext (by decide +kernel)
    rw [he]
    exact node67_101

end

end QubitSettings.Seven.Census.Thirteen.Loss
