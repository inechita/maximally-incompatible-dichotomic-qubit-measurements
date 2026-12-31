import QubitMeasurements.Seven.TenJoint153Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness126 : List (Row 7) := [(1,![-5027,-5685,4960,-3147,-4689,5472,-5063]), (1,![1380,645,-4903,3781,5897,-6982,380]), (1,![2415,6093,-3526,6123,-6310,-895,7820]), (1,![-8183,5486,-6236,-6186,1842,4524,-3610])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,10,11,12,13,14,15,16,18,19,20,21,24,25]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

theorem check126_1 :
    Thirteen.Loss.Test (select ledger ![26,28,31,32,33,37,38,39,40,42,43,51,52,57,62,71,72,75,76,78]) witness126 := by
  decide +kernel

def rows126_1 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_1

theorem check126_2 :
    Thirteen.Loss.Test (select ledger ![79,84,85,86,87,90,91,92,94,98,99,101,102,103,105]) witness126 := by
  decide +kernel

def rows126_2 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_2

def face126 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows126_0 (PaidTree.union rows126_1 rows126_2)) 59291429350889468373320408628725 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![6369,-3811,-1987,6479,2477,-7285,2078]), (1,![-601,3109,-6842,-3905,7992,-1966,-2183]), (1,![1187,-7166,1715,2061,5074,-5195,-4149]), (1,![7591,4942,-6801,6204,-2053,-4004,8583])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,10,11,12,13,14,15,19,21]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 2686461 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![4362,632,5251,1610,-8611,2345,5548]), (1,![3841,8911,-8428,2407,1365,-2237,6522]), (1,![-6929,4262,949,-7904,-2597,8880,-2794]), (1,![-4262,1408,-677,-5394,4148,3257,-4340])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,8,10,11,12,13,14,15,16,18,19,20,21,23,24]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![25,26,28,31,39,40]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 rows38_1) 1651813252589 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![-5693,-7739,8667,-2664,-3007,3861,-6355]), (1,![-1843,-948,-1651,-2539,4479,-590,-3735]), (1,![-7480,3540,-4485,-8781,3994,5376,-6236]), (1,![-2865,5161,1413,-3050,-7410,7470,2595])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,10,11,12,13,14,15,16,18,19,21,23,25,31]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

theorem check39_1 :
    Thirteen.Loss.Test (select ledger ![39,40,42,72,76]) witness39 := by
  decide +kernel

def rows39_1 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_1

def face39 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows39_0 rows39_1) 80280230214833475026425 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-7078,-8582,9194,-305,-1333,1185,-6527]), (1,![5820,-4680,-3592,6775,5234,-9638,1029]), (1,![-926,-2098,-234,-3492,6389,-1276,-4737]), (1,![3889,70,1575,6463,-5474,-2011,5820])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,14,15,20,21,24,25,26,28]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 389086716 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-4351,-206,6730,-3237,-8151,7871,-445]), (1,![-4106,-6027,3785,-415,-1110,823,-4640]), (1,![-3413,-5790,2852,-3556,4833,-167,-7318]), (1,![-7247,5483,-5675,-8756,2988,6107,-4967])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,10,11,12,13,14,15,16,18,19,20,21,24,25,26]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

theorem check137_1 :
    Thirteen.Loss.Test (select ledger ![37,38,39,43,74,75,86,87,88,89,90,91,92,94,98,99]) witness137 := by
  decide +kernel

def rows137_1 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_1

def face137 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows137_0 rows137_1) 980371196529963645646954954232 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![-650,-7371,6368,-2294,1446,676,-5186]), (1,![9729,-1690,3163,8428,-1146,-5120,6973]), (1,![-2143,4217,-4116,2859,-4455,910,3312]), (1,![533,-4999,-5698,3936,8758,-8513,-3671])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,10,11,12,13,14,15,16,18,20,21,24,25,26]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 120978652 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![-388,4757,-9529,4564,-2418,-2388,3804]), (1,![9867,316,521,7416,839,-7547,7845]), (1,![294,8365,-429,-3462,-4259,5995,4263]), (1,![-1538,-2696,2949,3487,-8676,1168,2403])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,8,10,11,12,13,14,15,16,17,18,20,21,23,24]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![25,26,27,28,40,42,46,63,64,72]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 4750036674847044009405 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-2369,-3534,5756,-3529,-2261,4092,-3616]), (1,![-898,-2304,6465,-5787,-374,4565,-3709]), (1,![-9650,5164,-4903,-7347,1078,4830,-5020]), (1,![645,-7449,-996,-207,9672,-6249,-6922])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,12,13,14,15,18,20,21,28]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 271908092 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![2088,5030,1063,3224,-8753,3582,8210]), (1,![-4985,-175,6200,-8761,-3313,8551,-5061]), (1,![8350,-8530,7625,3544,961,-3211,-547]), (1,![1022,1365,1496,513,-3385,1925,2580])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,18,22,23,25,30]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 1120271615 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-1282,1649,1981,-4413,-1495,3964,-914]), (1,![-8872,3626,-415,-8021,-6823,8822,-4548]), (1,![2426,364,2524,-3621,5351,789,-1166]), (1,![3704,9163,-9460,1744,4747,-2406,8780])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,10,11,12,13,14,15,16,19,23,25,31,37,39]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

theorem check37_1 :
    Thirteen.Loss.Test (select ledger ![40,42,50]) witness37 := by
  decide +kernel

def rows37_1 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_1

def face37 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows37_0 rows37_1) 1132086849830365 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![1797,9218,-2676,1880,-7534,3523,8157]), (1,![-6898,-480,3069,-9604,-4941,9250,-5101]), (1,![-6903,3054,-8325,-461,1748,-779,-2599]), (1,![-1223,2330,-3751,-1996,3966,-1173,-806])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,10,11,12,13,14,15,16,18,22,23,25]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 46530005 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-9238,424,-6199,-2511,2697,749,-6534]), (1,![2075,-4432,4542,-668,1108,-93,-1688]), (1,![307,-8046,4859,1513,4496,-3077,-5332]), (1,![3198,3925,-4159,9535,8441,-9483,5098])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,11,12,13,14,15,16,22,23]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 12713431 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![-556,2729,5673,-3571,-6882,6856,2467]), (1,![9493,-3862,4523,7941,-2275,-5014,8296]), (1,![-2510,7948,-3797,1792,-6584,2599,4109]), (1,![-1799,-3798,5737,-4577,-2016,4590,-2857])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,19,23,43,107]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 162259276829213363400374112354046 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-7474,-5243,2515,-6314,275,4345,-7579]), (1,![3582,1369,7087,4314,-8033,2338,6449]), (1,![5519,-7304,5063,3452,5170,-6208,-715]), (1,![-899,4154,4216,-5437,-2936,6089,652])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,23,24,29]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

theorem check19_1 :
    Thirteen.Loss.Test (select ledger ![31,32,33,34,43,44,71,77,78,79,85,87,90,102]) witness19 := by
  decide +kernel

def rows19_1 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_1

def face19 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows19_0 rows19_1) 5072034829254616757586070732792 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![1185,1487,1954,4359,-7220,1121,5047]), (1,![-2115,6275,-8351,-539,-55,684,555]), (1,![-8431,2216,3538,-8890,-4172,9546,-4572]), (1,![-4795,-7312,-3725,-1281,5515,-2666,-7299])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,12,13,14,15,24,29,31,33]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 11291131132 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![-2165,-1017,8270,-5265,-9398,8891,-611]), (1,![-9140,1735,-4965,-6967,2250,2097,-7551]), (1,![1384,9210,-2527,-1876,-1997,2279,6470]), (1,![3132,-3331,728,4491,1607,-3366,845])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,10,11,12,13,14,15,16,24,29,31,33]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 11291196636 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-3797,-5136,3377,-4569,333,2646,-5351]), (1,![8835,-1957,5976,6471,-2583,-2157,6331]), (1,![829,3004,-6935,5954,1397,-4820,2826]), (1,![-2605,7792,2178,-1324,-9551,8066,4822])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,10,11,12,13,14,15,16,24,29,31,33]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 11291196660 (by decide +kernel)

def witness185 : List (Row 7) := [(1,![7878,-5382,6799,4945,292,-4589,4245]), (1,![5090,1354,-6250,7596,3029,-7970,4525]), (1,![-2779,-749,-3830,3856,-4237,-987,579]), (1,![2066,8283,54,1712,-8529,3795,7819])]

theorem check185_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,10,12,13,14,15,16,18,19,20,24,31,32,33,34,43]) witness185 := by
  decide +kernel

def rows185_0 : PaidTree.Certified ledger witness185 :=
  PaidTree.certify check185_0

theorem check185_1 :
    Thirteen.Loss.Test (select ledger ![44,65,66,75,87,104,105,106]) witness185 := by
  decide +kernel

def rows185_1 : PaidTree.Certified ledger witness185 :=
  PaidTree.certify check185_1

def face185 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows185_0 rows185_1) 141977022005956215993985050473660 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-2292,4550,3594,-7302,-2108,7835,-912]), (1,![-5979,131,-6732,-6327,6630,1392,-7937]), (1,![-85,-8551,6459,-1193,3727,-1773,-4569]), (1,![7677,2475,-4,2279,6138,-5787,3906])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24,31,32]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check147_1 :
    Thirteen.Loss.Test (select ledger ![33,34,37,40,42,43,44,45,52,54,55,57,58,60,62,64,65,66,70,71]) witness147 := by
  decide +kernel

def rows147_1 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_1

theorem check147_2 :
    Thirteen.Loss.Test (select ledger ![74,75,80,84,87,90,91,92,93,98,101,103,104,105,106]) witness147 := by
  decide +kernel

def rows147_2 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_2

def face147 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows147_0 (PaidTree.union rows147_1 rows147_2)) 154989030333079724590552026447800 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![9326,-640,1138,6241,4288,-7212,6531]), (1,![-388,2955,-9370,4621,5271,-5623,31]), (1,![3472,6466,1371,-466,-4625,2714,7437]), (1,![890,-7001,2999,6281,-5691,-2996,1411])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,9,10,11,12,13,14,15,16,19,20,23,24,31,32]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

theorem check40_1 :
    Thirteen.Loss.Test (select ledger ![33,37,38,39,42,43,44,48,50,64,70,71,75,77,78,79,84,85,86,87]) witness40 := by
  decide +kernel

def rows40_1 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_1

theorem check40_2 :
    Thirteen.Loss.Test (select ledger ![90,91,92,94,97,98,99,101,102,103,104,105]) witness40 := by
  decide +kernel

def rows40_2 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_2

def face40 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows40_0 (PaidTree.union rows40_1 rows40_2)) 79732295351599441947551797477340 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![-2762,1031,6535,-7638,-4349,9267,-1622]), (1,![3725,-9021,7033,3934,-3269,-2322,883]), (1,![3052,-1487,1190,-1763,6968,-2392,-1800]), (1,![8316,3914,2525,4801,-4671,-1728,9661])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,9,10,11,12,13,14,15,16,19,20,24,31,32,33,44]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

theorem check150_1 :
    Thirteen.Loss.Test (select ledger ![70,77,80,87,90,91,92]) witness150 := by
  decide +kernel

def rows150_1 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_1

def face150 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows150_0 rows150_1) 8821684002047039241126018796 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![-4052,3696,2103,-9750,3109,6800,-5845]), (1,![-9061,-4966,-1711,-1920,-4078,4315,-6143]), (1,![-294,-2648,-6814,24,8386,-5921,-5297]), (1,![1162,-7391,6795,1103,-1829,-215,52])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,12,13,14,15,19,31,32,33,37,41,70]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

theorem check152_1 :
    Thirteen.Loss.Test (select ledger ![87,90,91,92,94,101]) witness152 := by
  decide +kernel

def rows152_1 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_1

def face152 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows152_0 rows152_1) 2563928565045524844919355145980 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![1128,-5889,-4447,3493,7055,-7893,-3394]), (1,![-5114,-5341,3613,-8628,2789,5122,-8053]), (1,![-6848,4595,-8192,-3259,1710,1775,-4673]), (1,![-5064,-3955,138,1642,-6284,2876,-1325])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24,31]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

theorem check48_1 :
    Thirteen.Loss.Test (select ledger ![32,33,35,36,37,40,42,43,44,45,54,55,58,62,64,70,77,80,87,90]) witness48 := by
  decide +kernel

def rows48_1 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_1

theorem check48_2 :
    Thirteen.Loss.Test (select ledger ![91,92,97,101,104,105]) witness48 := by
  decide +kernel

def rows48_2 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_2

def face48 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows48_0 (PaidTree.union rows48_1 rows48_2)) 63549808020465446542645733097460 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![-3718,-984,-4458,-6365,8424,-168,-7884]), (1,![3062,-7161,-3482,6897,4081,-8826,-364]), (1,![4691,-1961,6903,-180,1832,-1236,1372]), (1,![7399,6623,-4507,3441,2998,-4529,5982])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,14,15,19,24,31,32,33,71,75]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

theorem check177_1 :
    Thirteen.Loss.Test (select ledger ![78,85,87,90,91,94,102]) witness177 := by
  decide +kernel

def rows177_1 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_1

def face177 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows177_0 rows177_1) 5094317032162048179942176914940 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![-3368,-2315,8600,-4691,-4890,6879,-1458]), (1,![-8897,2108,-4261,-8036,1677,5445,-7659]), (1,![320,6675,2538,1303,-8197,4586,6023]), (1,![3060,6752,1183,-3418,2457,1403,1701])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,31,33,90]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 1237940039285380285637132284 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![-2803,-3370,1654,-7301,5735,2587,-8359]), (1,![8690,-9243,7944,3492,-898,-3112,4955]), (1,![-3750,-1762,4651,-5349,-5764,7531,-2158]), (1,![1592,231,-3533,2418,5748,-5184,-943])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,9,10,11,12,13,14,15,16,18,19,31,35,39,43]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

theorem check129_1 :
    Thirteen.Loss.Test (select ledger ![81,107]) witness129 := by
  decide +kernel

def rows129_1 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_1

def face129 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows129_0 rows129_1) 162259279247065002630218716675830 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-345,-7979,4526,-2351,4023,741,-4594]), (1,![7003,1210,2137,4345,6392,-5767,5798]), (1,![3432,4036,-3797,8601,1422,-8133,5595]), (1,![6246,-4305,7778,1258,-4652,77,3734])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,8,9,10,11,12,13,14,15,16,18,31,35]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 36507615126 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![5109,-316,4218,1796,-1931,613,4462]), (1,![-4694,-8416,3582,-8759,-661,6794,-8587]), (1,![3962,-1897,995,-3812,9676,-6620,-1329]), (1,![6010,-5042,8267,-2343,-1476,3099,2130])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,36]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 68719607798 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-7288,-4931,-2902,-3931,8936,-3429,-8965]), (1,![338,-5489,5519,-5587,-2523,5652,-3329]), (1,![-5578,2396,-1527,-5623,-1615,5050,-2499]), (1,![3951,-6305,7664,-4655,-3337,5546,-1502])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,7,8,9,10,11,12,13,14,15,16,31,35]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 36507353062 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![1719,3555,-6343,2441,5684,-4938,876]), (1,![4002,3445,859,5047,-6453,-386,8612]), (1,![1808,3312,-5493,2165,5075,-4398,1032]), (1,![-8816,8030,-5369,-7990,-514,7489,-4896])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,9,10,11,12,13,14,15,16,18,19,23,31,39,41]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

theorem check131_1 :
    Thirteen.Loss.Test (select ledger ![43,44,49,54,62,69,70,81,86,87,89,92,107]) witness131 := by
  decide +kernel

def rows131_1 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_1

def face131 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows131_0 rows131_1) 162265082092774670564457171517178 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-4725,-6314,-6,-3394,6088,-1159,-8254]), (1,![7677,-3198,5621,6227,2027,-5235,3973]), (1,![714,6325,-7453,5205,7573,-7523,3665]), (1,![-4265,3131,-3581,-4750,-1204,3823,-1615])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,7,8,9,10,11,12,13,14,15,16,18,23,31]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 2156265426 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![2467,7626,-4421,928,-4262,2067,6617]), (1,![1201,-6044,5075,7403,-7202,-3125,3395]), (1,![3012,-588,-6376,3408,4897,-6166,489]), (1,![9130,2221,-3743,5716,2440,-6921,6664])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,10,11,12,13,14,15,19,24,31,39,40,75]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

theorem check167_1 :
    Thirteen.Loss.Test (select ledger ![86,87,94]) witness167 := by
  decide +kernel

def rows167_1 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_1

def face167 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows167_0 rows167_1) 20039192164863957808523574781 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![1496,-2420,8239,-3317,-5821,6602,1162]), (1,![-5433,5303,-5077,-6753,7456,3750,-5751]), (1,![-4826,-7758,1169,3215,-3239,-2509,-4329]), (1,![-6702,-2406,2222,-5747,12,6001,-6841])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,10,11,12,13,14,15,16,23,33,39,40,51,57]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

theorem check130_1 :
    Thirteen.Loss.Test (select ledger ![86,89,91,92,97]) witness130 := by
  decide +kernel

def rows130_1 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_1

def face130 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows130_0 rows130_1) 166580306536485351886868840428 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![3970,-1928,1158,497,5467,-3279,-321]), (1,![-4817,-8097,-2552,1042,6473,-4246,-7590]), (1,![7094,-1437,-2257,9926,-2018,-8202,6349]), (1,![3271,-5349,9329,-329,-4911,1977,1401])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,10,11,12,13,14,15,16,19,23,40]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 1099520671724 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-3065,439,-5993,-5342,6398,-1178,-5906]), (1,![7658,1759,-3330,2534,6792,-8517,3472]), (1,![-1762,-9655,4518,4435,-134,-4285,-4310]), (1,![-5368,1859,-5705,-6733,3589,2769,-5869])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,11,12,13,14,15,16,23,33,39,40,43,51]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

theorem check43_1 :
    Thirteen.Loss.Test (select ledger ![89,91,92,93,97]) witness43 := by
  decide +kernel

def rows43_1 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_1

def face43 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows43_0 rows43_1) 176406455598168951426897805304 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-4246,-5020,7008,-5027,-2742,5266,-4033]), (1,![-929,-7406,-3498,426,8914,-5902,-6418]), (1,![8510,-3877,5204,8593,-1691,-5935,6508]), (1,![2941,-2207,3394,-819,3182,-1475,-398])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,9,10,11,12,13,14,15,16,19,37,40]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 1236951236344 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness45 : List (Row 7) := [(1,![-1627,5219,-124,-3640,-3577,5431,1486]), (1,![-3037,7101,-4004,-3859,-3544,5560,1418]), (1,![-9377,-3838,-783,-7895,1573,5107,-9361]), (1,![-392,2752,-9127,-3080,8493,-3670,-2850])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,11,12,13,14,15,16,38,40]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 1374389665784 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![2684,3807,-2460,6451,-5221,-1525,6894]), (1,![-4351,-2155,-8834,-956,5696,-3181,-6155]), (1,![8323,-2751,78,6415,5272,-9286,3462]), (1,![2133,8559,-3982,-4034,3531,1136,1599])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,11,12,13,14,15,24,33,37,38,40,91,92]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 7427640235712283169830010872 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![3755,2176,-313,-450,5074,-3497,336]), (1,![-5754,-6409,3200,-9527,951,7014,-7102]), (1,![-4460,6275,-9427,-2030,7054,-2889,-6544]), (1,![-5733,-3843,865,-2209,-4853,5495,-2565])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,10,11,12,13,14,15,16,39,40]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 1649267572724 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-3823,6365,-9347,-2177,6731,-956,-6262]), (1,![-2598,-6650,1195,3700,-6844,-128,954]), (1,![646,-821,1066,462,-759,-101,935]), (1,![8842,-3815,-3166,9018,2690,-9951,7679])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,12,13,14,15,19,31,39,41,86,89]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 696341272098029155557900028 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-1700,783,-4751,-810,2284,-778,-2534]), (1,![-7094,1018,-2448,-8837,3664,5664,-8955]), (1,![-4810,-9616,-2769,4326,-2397,-2550,-3596]), (1,![4858,2416,-7983,1582,8693,-7795,-644])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,13,14,15,37,39,54,56,62,89]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

theorem check50_1 :
    Thirteen.Loss.Test (select ledger ![91,92,96,97]) witness50 := by
  decide +kernel

def rows50_1 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_1

def face50 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows50_0 rows50_1) 245731097802849743265645789180 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-910,116,-11,-1091,-2359,1397,-593]), (1,![5757,-519,7216,-5535,-5696,6328,3724]), (1,![7424,3880,-992,6405,7785,-6259,8773]), (1,![3298,-9199,6849,5207,-1158,-4336,-2961])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,39,50]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 1126449662787551 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![638,4683,-6554,4162,325,-3519,5243]), (1,![3037,4554,-5986,3106,5676,-4608,4242]), (1,![111,986,-1655,4397,-8222,-978,5982]), (1,![-9503,7504,-4294,-7325,-156,8086,-4323])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,10,11,12,13,14,15,16,18,31,39,42,72]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 4722366487819595414719 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![5328,-387,74,5036,475,-4536,4264]), (1,![696,-1891,-2355,-878,9803,-5364,-4207]), (1,![5974,-9102,8835,1509,-1856,-762,-628]), (1,![5949,3659,-4044,8459,430,-7073,7980])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,10,11,12,13,14,15,16,18,31,39,43,76,81]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 2493409502964520669543671 (by decide +kernel)

def witness200 : List (Row 7) := [(1,![-7920,-5565,-318,-7510,4326,4043,-9936]), (1,![-3813,2120,-889,-2639,-7037,6805,-388]), (1,![3930,-6696,9274,-4352,-4338,5685,-640]), (1,![2695,-4438,3617,4205,-3597,-2241,843])]

theorem check200_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,31,39,40,43]) witness200 := by
  decide +kernel

def rows200_0 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_0

def face200 : Ticket ledger :=
  PaidTree.finishCover rows200_0 10447508078567 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![9067,-5612,-979,9966,383,-8677,8274]), (1,![3408,-6200,2712,-648,5294,-2466,-2148]), (1,![1434,-4138,8421,-82,-8032,4209,4626]), (1,![-2021,3593,-4552,-458,2699,-932,-2343])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,15,19,31,39,81]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 2417851639229810253299454 (by decide +kernel)

def witness190 : List (Row 7) := [(1,![3451,2110,1389,3537,-8153,509,7794]), (1,![793,333,5704,-4262,-4959,5819,1471]), (1,![836,6102,-6896,3633,2940,-3976,3627]), (1,![9313,-7626,4235,7489,-505,-7073,4888])]

theorem check190_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,9,10,11,12,13,14,15,16,19,23,31,39]) witness190 := by
  decide +kernel

def rows190_0 : PaidTree.Certified ledger witness190 :=
  PaidTree.certify check190_0

def face190 : Ticket ledger :=
  PaidTree.finishCover rows190_0 551912341230 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![603,-4297,8956,-4999,-7034,6384,160]), (1,![-2168,8265,-3174,-2792,-1424,3527,2444]), (1,![5490,-1022,1097,7155,-5171,-3911,8698]), (1,![-8042,3484,-2896,-3989,-4662,5603,-4271])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,9,10,11,12,13,14,15,16,19,23,31,39,43,81]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

theorem check58_1 :
    Thirteen.Loss.Test (select ledger ![107]) witness58 := by
  decide +kernel

def rows58_1 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_1

def face58 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows58_0 rows58_1) 162259279247065002630184365063902 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![-2740,5033,-5039,-1585,1548,502,993]), (1,![-3851,8595,-6797,-1833,-544,2337,3633]), (1,![-626,352,5121,711,-9839,6221,3769]), (1,![-8788,786,1463,-9674,675,7452,-8460])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,10,11,12,13,14,15,16,23,31,39,43,49,76]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

theorem check124_1 :
    Thirteen.Loss.Test (select ledger ![81]) witness124 := by
  decide +kernel

def rows124_1 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_1

def face124 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows124_0 rows124_1) 2493409503527470631091451 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![979,-3987,4321,2691,-6688,-276,-363]), (1,![2786,955,1268,3759,-6904,50,4104]), (1,![-9465,1501,-5576,-8864,451,9941,-6872]), (1,![-1282,-8994,6970,124,-2714,-1026,-5981])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,9,10,11,12,13,14,15,16,39,43,49]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 572295802388139 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![7553,-1292,6533,4124,-3683,-1954,7535]), (1,![2655,-2339,1883,-1675,7129,-2475,-2643]), (1,![1822,9425,-3170,-4621,3466,2777,2917]), (1,![-5704,-1999,6609,-7668,-4854,9072,-5262])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,10,11,12,13,14,15,16,19,33,39,40,51,86,89]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 696341272100279862302473692 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![1597,-7420,-421,8842,-4136,-7717,1880]), (1,![-6693,-439,-1477,-796,-5731,4085,-2444]), (1,![5021,-1707,8710,464,-7050,2750,5563]), (1,![-5234,-6465,4662,-4574,554,4021,-7714])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,32,33,37,39]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

theorem check119_1 :
    Thirteen.Loss.Test (select ledger ![40,41,42,44,45,51,54,55,58,61,62,69,70]) witness119 := by
  decide +kernel

def rows119_1 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_1

def face119 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows119_0 rows119_1) 1778149546648472125356 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![-9136,-4215,3538,-3648,-5282,6712,-6315]), (1,![690,-591,-7618,2864,4475,-5435,-954]), (1,![-3833,4922,-2536,-8786,7187,4880,-7078]), (1,![-1150,-7591,4793,1121,-622,-1246,-3011])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,14,15,19,37,39,40,54,57,83]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

theorem check143_1 :
    Thirteen.Loss.Test (select ledger ![86,87,89,90,91,92,94,95,98]) witness143 := by
  decide +kernel

def rows143_1 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_1

def face143 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows143_0 rows143_1) 385860107401481012839310753276 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![5217,-4631,3600,2583,3016,-4900,1366]), (1,![8050,4973,-3465,5888,2301,-6789,7348]), (1,![2067,-858,8048,2941,-8628,3140,6641]), (1,![1918,7284,3199,-7070,3336,4473,-31])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,14,15,32,33,37,40,52,54,57]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

theorem check73_1 :
    Thirteen.Loss.Test (select ledger ![62,91,92]) witness73 := by
  decide +kernel

def rows73_1 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_1

def face73 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows73_0 rows73_1) 7427640240490602103870389756 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![9845,4181,338,5186,311,-5149,8647]), (1,![-517,2319,-9567,3453,4472,-5617,-178]), (1,![247,-4622,-332,-535,7358,-4132,-4611]), (1,![-1646,7466,-2866,-7802,5072,4983,-1974])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,10,11,12,13,14,15,16,18,19,20,24,32,33,37]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

theorem check158_1 :
    Thirteen.Loss.Test (select ledger ![40,44,45,51,52,57,62,63,64,65,71,75,78,79,85,87,90,91,92,94]) witness158 := by
  decide +kernel

def rows158_1 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_1

theorem check158_2 :
    Thirteen.Loss.Test (select ledger ![98,101,102,104]) witness158 := by
  decide +kernel

def rows158_2 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_2

def face158 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows158_0 (PaidTree.union rows158_1 rows158_2)) 28233892851016612300546484600300 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![4790,-6560,8638,3205,-3500,-1581,3257]), (1,![701,-362,-2405,7034,-5552,-2881,4463]), (1,![-6842,-489,3767,-6295,-7330,9256,-3513]), (1,![-5451,-7521,-2318,762,1774,-1869,-7556])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,9,10,11,12,13,14,15,16,19,33,40,44,52,54,57]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

theorem check145_1 :
    Thirteen.Loss.Test (select ledger ![58,62,65,89,91,92]) witness145 := by
  decide +kernel

def rows145_1 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_1

def face145 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows145_0 rows145_1) 8046610297315028215343480732 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![4781,-7922,8741,-449,2354,-1613,-1123]), (1,![8223,3370,-1795,5876,1028,-5877,8607]), (1,![-1090,485,4483,-823,-8973,5025,3259]), (1,![-2880,5061,493,-8035,3583,6129,-3741])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,10,11,12,13,14,15,16,40,52,57,60]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 1301541391821831356 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness75 : List (Row 7) := [(1,![-4133,8226,-5417,-5275,1212,4900,-1909]), (1,![2484,2957,7210,-3610,-3162,5285,3283]), (1,![-4177,-4797,4213,-7587,5136,3780,-8886]), (1,![7698,734,940,1242,7881,-5808,2565])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,10,12,13,14,15,16,32,33,40,52,60]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 1157426216630875324 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-6792,-2494,-4216,1777,-5160,1293,-2670]), (1,![1971,-9201,2762,2575,6041,-6499,-3788]), (1,![1889,2983,-8628,3768,3821,-5400,1818]), (1,![-6810,-436,-344,-8716,4716,5186,-8670])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,10,12,13,14,15,16,18,32,33,40,45,46,64]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 18446850739222738364 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-4680,-4376,499,-4940,8036,196,-8357]), (1,![65,-4907,9769,-4104,-1019,3737,-3185]), (1,![-4003,-5350,96,2099,-2268,-1226,-3569]), (1,![-7876,5302,-2066,-7369,-5404,9190,-2689])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,10,11,12,13,14,15,16,18,33,40,45]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 36292474043804 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![7533,1835,3880,-768,5149,-1722,4740]), (1,![3439,3365,-1369,4571,-4847,-1859,7794]), (1,![1356,6204,-8914,2715,7059,-5036,2094]), (1,![-5435,6839,-1889,-8432,366,8257,-3515])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,10,11,12,13,14,15,16,19,33,39,44,51]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

def face82 : Ticket ledger :=
  PaidTree.finishCover rows82_0 2269950346132636 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-1884,853,536,-7981,7978,3132,-6503]), (1,![-2297,6926,-1968,-3930,-1563,5453,394]), (1,![-9540,-4005,-1582,-3539,-3782,5912,-7523]), (1,![345,5935,-9659,2878,4424,-5046,962])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,10,11,12,13,14,15,16,18,19,33,39,44,45,51,57,65]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 37039908470213442740 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![-2325,9749,-9023,0,-685,1293,2990]), (1,![3843,-209,-518,3410,3401,-4826,2508]), (1,![2611,-1747,4006,4562,-9212,-72,5567]), (1,![8542,-1347,1495,8217,1751,-8660,7331])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,10,11,12,13,14,15,16,19,33,39,44,51]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 2269950346132664 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![6243,5249,1652,399,-1243,381,7184]), (1,![2053,3951,-8202,6713,2149,-7143,4207]), (1,![-7222,6878,-4022,-5761,-1473,6977,-2628]), (1,![-2141,3079,-3710,-4638,9572,224,-4871])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,7,10,11,12,13,14,15,19,33,39,44,51,57,61]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 2452228147635616940 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-870,-2072,8514,-1847,-9726,5665,2249]), (1,![2491,-7707,-751,7898,338,-6796,461]), (1,![-9631,-590,-3009,-5773,263,4657,-9546]), (1,![487,5993,-4226,-917,2278,-1,1890])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,10,11,12,13,14,15,19,33,39,44,45,57]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 144168522980326556 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![2571,8861,-5647,-1937,5930,-1156,1581]), (1,![-2423,2166,-5371,3626,-4018,-328,1572]), (1,![8560,-1163,5501,7473,-3682,-4904,9744]), (1,![3770,-3925,-2992,5217,5924,-8629,-210])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,10,11,12,13,14,15,19,33,39,44,45,57]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 144168522980326584 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![384,-6776,-372,7146,-5721,-3411,3400]), (1,![5283,-4487,1266,1278,6660,-5563,-341]), (1,![403,5758,-9079,4171,4556,-6228,177]), (1,![8470,-867,3975,5464,-1456,-4311,9394])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,10,11,12,13,14,15,19,39,41,44,53,57,59,61]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

theorem check96_1 :
    Thirteen.Loss.Test (select ledger ![68]) witness96 := by
  decide +kernel

def rows96_1 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_1

def face96 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows96_0 rows96_1) 298183351669166243516 (by decide +kernel)

def witness184 : List (Row 7) := [(1,![-198,4868,-2308,4350,-8008,1203,6216]), (1,![-2095,-8133,609,3678,-2617,-2208,-1955]), (1,![9429,-2929,5291,6145,-345,-5585,7514]), (1,![-2574,-1241,8140,-5454,-5373,7903,-1018])]

theorem check184_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,10,11,12,13,14,15,19,20,44,45,59,61,64,82,87]) witness184 := by
  decide +kernel

def rows184_0 : PaidTree.Certified ledger witness184 :=
  PaidTree.certify check184_0

theorem check184_1 :
    Thirteen.Loss.Test (select ledger ![90]) witness184 := by
  decide +kernel

def rows184_1 : PaidTree.Certified ledger witness184 :=
  PaidTree.certify check184_1

def face184 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows184_0 rows184_1) 1397518268803611937746779324 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![3451,2811,3194,3601,-3817,17,5271]), (1,![7053,3879,5069,5162,-2766,-2801,7809]), (1,![-6009,-8438,6697,-2391,-7908,8783,-3157]), (1,![1483,2410,4385,-7391,3899,3868,-1109])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,9,10,11,12,13,14,15,17,18,37,39,44]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 18279381270196 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![8054,5003,2395,5359,-2825,-3105,9711]), (1,![-4143,6230,-1019,-8055,-974,8602,-2320]), (1,![-4233,-2718,1558,2518,-8703,3402,500]), (1,![-40,5360,-9527,137,3911,-2180,-132])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,9,10,11,12,13,14,15,17,18,37,39,44,67]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 147573970869057683120 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-3084,-1426,3501,-2780,-1888,3378,-2638]), (1,![342,-7359,2332,1412,6548,-5328,-5121]), (1,![-4155,-5209,5747,1047,-6722,2356,-1848]), (1,![8548,-4079,7017,9442,-2888,-7390,7960])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,9,10,11,12,13,14,15,17,18,39,44,67]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 147573970731618729656 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![6527,-1306,912,1327,7189,-5571,1407]), (1,![-3340,-7224,5991,-6759,152,5317,-6231]), (1,![-5481,6599,-2513,-7205,1773,5637,-4658]), (1,![-4019,1587,-7545,-779,6717,-2979,-6120])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,9,10,11,12,13,14,15,16,18,19,31,39,41,44,54]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

theorem check132_1 :
    Thirteen.Loss.Test (select ledger ![62,69,86,89]) witness132 := by
  decide +kernel

def rows132_1 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_1

def face132 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows132_0 rows132_1) 696341867023557523386793716 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![725,1735,-6501,8572,-4615,-5356,5349]), (1,![1823,6293,2692,-929,-4951,4132,5800]), (1,![7468,2074,-248,2494,7123,-6346,3915]), (1,![-6351,7283,-7099,-4404,1844,3732,-4732])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,10,12,13,14,15,18,37,41,44,68]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 295147925108001404604 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![5891,-6503,8522,2592,-3888,-1130,4666]), (1,![-5529,-2810,4748,-8963,1514,7276,-8392]), (1,![-3875,-3542,-2076,2694,-3909,-642,-1930]), (1,![4435,-6101,699,2375,8202,-6733,-2009])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,10,11,12,13,14,15,18,41,44,53,68]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 295156932169817193660 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-535,1892,-6166,1703,3530,-3864,-2157]), (1,![9372,-2052,3277,7585,-1009,-6409,9512]), (1,![3144,7229,-5582,-1215,9089,-5041,-2195]), (1,![1397,6318,4476,-6169,1967,4306,98])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,10,11,12,13,14,15,39,54,56,69]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 590385882901008940732 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![-918,-883,-6670,-3039,8396,-3552,-5996]), (1,![1240,-7927,1589,7326,-3328,-4287,2286]), (1,![6894,5738,4677,760,-214,-304,6340]), (1,![7075,1847,-5574,6040,4282,-8299,4312])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,13,14,15,33,47,54,58,62,91]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

theorem check104_1 :
    Thirteen.Loss.Test (select ledger ![97]) witness104 := by
  decide +kernel

def rows104_1 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_1

def face104 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows104_0 rows104_1) 160932205112017507276053086204 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![-7798,4723,-5965,-4453,-571,5217,-5874]), (1,![-1801,-909,5640,412,-9036,5976,3788]), (1,![-5992,-8341,-170,-972,-1763,1802,-6266]), (1,![-1,2694,5704,-8889,3857,5812,-3442])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,10,12,13,14,15,33,44,58,70,71]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 3542063110129161664188 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-4710,-5895,1313,-37,-1281,469,-5125]), (1,![-245,-6598,-2280,8180,2312,-7539,-1809]), (1,![4842,3834,-7145,2032,8933,-6310,2620]), (1,![7367,2641,6480,5377,-3630,-1754,7973])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,9,10,11,12,13,14,15,17,44,58,62]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 4899933986765340572 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![46,-3643,-3611,7670,-3865,-4238,2770]), (1,![5216,-3325,-3790,3724,7573,-8799,-345]), (1,![7982,7917,-633,3280,-572,-2128,8594]), (1,![-3005,3598,-8495,-4062,5229,211,-4278])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,10,11,12,13,14,15,17,47,58,62]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 4900057132067651004 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-4925,7343,-223,-5621,-4342,8273,-621]), (1,![4900,6031,-4989,843,6124,-4610,2406]), (1,![-7138,-3102,-6283,-4274,4940,123,-9153]), (1,![867,193,5962,-7027,4382,3202,-3165])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,10,12,13,14,15,32,33,37,55,58]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 324259323494594492 (by decide +kernel)

def witness186 : List (Row 7) := [(1,![637,3855,-8511,1073,6089,-4825,-1142]), (1,![-8840,-1642,-2115,-8003,2270,5170,-9438]), (1,![2557,5985,4540,-5878,1638,4079,1232]), (1,![3856,-6825,1564,465,7419,-5772,-2841])]

theorem check186_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,12,13,14,15,19,32,33,44,55,58,79,87]) witness186 := by
  decide +kernel

def rows186_0 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_0

theorem check186_1 :
    Thirteen.Loss.Test (select ledger ![90,101,102]) witness186 := by
  decide +kernel

def rows186_1 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_1

def face186 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows186_0 rows186_1) 7607296888376806545882310309628 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![-9466,-413,-3100,-3534,-2204,3963,-6956]), (1,![-2688,-4420,8550,-6490,-5877,6983,-4833]), (1,![954,250,366,3385,-7756,-111,4041]), (1,![-1492,8955,-4137,-5821,-637,5956,3447])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,8,10,11,12,13,14,15,16,39,42,72]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 4722366487817447669149 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![706,6861,-5182,1463,7040,-3984,2409]), (1,![-4507,-5780,3400,-8556,-1223,8286,-7140]), (1,![-8471,4066,-7828,-1367,-3451,3525,-4443]), (1,![2716,1710,497,4771,-6083,-1733,4841])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,8,9,10,11,12,13,14,15,16,18,39,40,42]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 6047314345877 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness113 : List (Row 7) := [(1,![-2002,8671,-6305,-4452,6527,3167,2980]), (1,![-7317,547,-7534,4115,3505,-5668,-3935]), (1,![-2115,2803,-889,-3721,-4367,5597,349]), (1,![-6159,-4077,1628,-7026,5062,5146,-8688])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,11,12,13,14,15,16,18,39,42,73]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 9444732970687093144461 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![-3178,7995,-9653,1426,8950,-1948,2777]), (1,![5443,5705,2077,-5498,48,7559,6281]), (1,![-5604,99,-1173,-7361,3668,5898,-4905]), (1,![5372,1867,1048,3677,-2526,-2058,5361])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,10,11,12,13,14,15,16,18,39,73]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 9444732966289046634381 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![-3746,2192,-4758,-5956,8361,2066,-3871]), (1,![-1127,-4544,2119,610,2398,-1999,-3670]), (1,![2111,-8318,8376,2821,-137,-3421,-2683]), (1,![-8954,-2303,-1630,-7494,-4927,8944,-8018])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,7,8,9,10,11,12,13,14,15,16,18,39,40,42]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 6047314345881 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![6132,-5472,1630,2311,3466,-4525,-1577]), (1,![-1545,266,-345,-5311,7754,452,-7424]), (1,![5224,2197,-8206,7138,4123,-8584,6490]), (1,![5717,-8069,5462,3931,-3288,-2365,493])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,10,11,12,13,14,15,31,39,81]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 2417851639229810252774655 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![-7084,699,2553,-7090,-4268,7704,-5330]), (1,![-7003,7166,-6327,-5468,4139,3380,-3287]), (1,![-314,-4907,399,-331,7614,-3204,-6312]), (1,![-794,-4903,7297,-4436,-2577,4350,-4572])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,10,11,12,13,14,15,16,31,39,81]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 2417851639229810252840159 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![-4042,-2803,2028,-5802,-7805,8175,-4149]), (1,![4412,-7765,7898,-573,1829,-956,-2474]), (1,![715,-4781,5367,-3810,-4388,4808,-2548]), (1,![7978,2991,2159,7173,-4056,-3016,8374])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,10,11,12,13,14,15,16,18,39,76]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 75557863726464079625559 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![6933,112,-294,-199,8386,-5861,150]), (1,![-3680,3092,-2009,-2372,-984,3145,-1240]), (1,![-6126,-8493,8632,-9258,584,7430,-9653]), (1,![914,-4273,4618,2931,-5322,723,2287])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,11,12,13,14,15,16,19,39,86,89]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 696341272098026954387225972 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![3450,8022,-8975,2273,4459,-3627,4309]), (1,![1640,2769,-418,10,-919,506,2373]), (1,![3988,2686,4309,1716,-8882,2380,6774]), (1,![-8335,4553,-818,-9584,577,8994,-5466])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,8,10,11,12,13,14,15,16,19,24,37,38,39,86,87,89]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

theorem check136_1 :
    Thirteen.Loss.Test (select ledger ![90,91,92,94,99]) witness136 := by
  decide +kernel

def rows136_1 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_1

def face136 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows136_0 rows136_1) 663149004794687146972114713964 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![837,-7510,3443,6428,-3663,-4138,-108]), (1,![9936,4270,1473,3952,4056,-4581,9943]), (1,![-366,1118,5957,-6554,-5198,7543,757]), (1,![630,-4907,7103,258,-6564,2228,716])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,9,10,11,12,13,14,15,16,39,86,89]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 696341272098026954386702172 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![-1596,2980,-739,1627,-8100,2628,4153]), (1,![3248,3281,2105,-370,-1855,1433,4149]), (1,![-7608,6569,-3949,-8491,2929,7134,-6057]), (1,![-5383,-6096,8910,-5008,-4725,6334,-5367])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,10,11,12,13,14,15,19,37,38,83,86,90,91,92,95]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

def face141 : Ticket ledger :=
  PaidTree.finishCover rows141_0 48366704191142084433962138684 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![-9349,-2590,3056,-7783,923,7096,-9337]), (1,![2555,4608,-9226,-616,5671,-2655,543]), (1,![-2422,-3555,2326,4606,-7553,123,2005]), (1,![393,-7706,286,4219,3146,-6523,-2911])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,8,10,11,12,13,14,15,24,86,90,91,94]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

def face142 : Ticket ledger :=
  PaidTree.finishCover rows142_0 23598231998877561490281397564 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![-8598,-3568,833,-3963,-4034,5967,-6026]), (1,![-4587,-460,-5594,-4055,9147,-1023,-7695]), (1,![-896,4893,-8244,3774,-123,-2919,2096]), (1,![-2044,7942,56,-7318,27,7400,-121])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,8,9,10,11,12,13,14,15,16,19,89,91,92]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 8046610255354971786844962604 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![-8406,-6229,577,-4397,-3197,5949,-7434]), (1,![-206,507,-5174,8285,-5316,-4142,3996]), (1,![-65,3296,4550,-926,-7788,6115,4245]), (1,![5409,-7074,7222,3335,-902,-3165,3272])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,8,9,10,11,12,13,14,15,16,19,89,91,92]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 8046610255354971786844962612 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![-4211,4321,3957,-5946,-4639,9162,-594]), (1,![2199,7341,-3436,-5733,8691,-245,-2572]), (1,![472,3946,-6700,4320,-1237,-2846,3125]), (1,![-8785,-3438,-5254,-3615,1170,2804,-9123])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,8,9,10,12,13,14,15,19,89,91,92,96]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

def face148 : Ticket ledger :=
  PaidTree.finishCover rows148_0 87274772769619309380388845372 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![7021,-4003,8821,5714,-3866,-1701,5283]), (1,![-6696,-231,4438,-7630,-4714,8683,-4256]), (1,![888,9125,-1052,1235,-7877,4422,7066]), (1,![2247,-790,1161,2751,-862,-1456,2000])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,9,10,11,12,13,14,15,16,19,24,33,91,92,94]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 27234680864278366056388099704 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![8460,-2525,441,5080,9654,-7596,4266]), (1,![-755,8331,-9125,3241,-562,-1649,6623]), (1,![3642,-4747,3448,4195,-2536,-2942,2949]), (1,![-3815,1275,2143,-6788,-72,5557,-5404])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,10,11,12,13,14,15,16,43,57,74,75,86,87,92,98]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 322096580640106798695227456540 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![4919,-7619,8268,-2571,7157,-3310,-3348]), (1,![-5856,-5101,3289,-3726,-3632,5394,-5564]), (1,![3649,-1645,1689,7070,-4885,-3537,5691]), (1,![5306,3634,-4236,5432,3416,-6885,5041])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,8,10,11,12,13,14,15,16,43,57,74,75,86,87,92,98]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 322096580640106798695227456820 (by decide +kernel)

def witness166 : List (Row 7) := [(1,![1947,2573,721,2149,-4938,1056,5463]), (1,![9101,-8494,6511,5923,-692,-4873,3827]), (1,![3314,735,-6788,5730,7291,-8542,1595]), (1,![-1537,-4544,3312,-5237,4685,1461,-7275])]

theorem check166_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,10,11,12,13,14,15,16,43,57,74,86,87,92,94,98]) witness166 := by
  decide +kernel

def rows166_0 : PaidTree.Certified ledger witness166 :=
  PaidTree.certify check166_0

def face166 : Ticket ledger :=
  PaidTree.finishCover rows166_0 341903583489741020136451734652 (by decide +kernel)

def witness159 : List (Row 7) := [(1,![5485,-1172,-4445,4193,8145,-8216,832]), (1,![5237,-621,-1469,8991,-5286,-5235,7199]), (1,![-3267,8528,-8832,-932,-1455,2202,2846]), (1,![5638,5048,195,817,-1887,460,6272])]

theorem check159_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,10,11,12,13,14,15,16,43,57,74,75,87,98]) witness159 := by
  decide +kernel

def rows159_0 : PaidTree.Certified ledger witness159 :=
  PaidTree.certify check159_0

def face159 : Ticket ledger :=
  PaidTree.finishCover rows159_0 317067449230509941328449764396 (by decide +kernel)

def witness160 : List (Row 7) := [(1,![2650,-7700,3988,7879,-4678,-5426,1799]), (1,![-3185,2998,-2464,745,-5722,2944,2140]), (1,![9040,5628,-3725,5682,-388,-5035,9389]), (1,![1037,-108,8007,-2248,-6722,6042,1998])]

theorem check160_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,8,10,11,12,13,14,15,16,19,75,86,87,88]) witness160 := by
  decide +kernel

def rows160_0 : PaidTree.Certified ledger witness160 :=
  PaidTree.certify check160_0

def face160 : Ticket ledger :=
  PaidTree.finishCover rows160_0 541636546119216827430731052 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![8801,4101,-1864,6091,2261,-5348,9503]), (1,![676,-5024,947,6484,-3137,-3798,905]), (1,![673,-4683,9537,-2952,-2045,2619,-2072]), (1,![4646,-5997,2153,3481,8990,-7077,-2134])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,8,10,11,12,13,14,15,16,43,74,86,87,92]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

def face161 : Ticket ledger :=
  PaidTree.finishCover rows161_0 5183892803973470175814090012 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![706,8304,-8863,-1822,3088,527,2380]), (1,![-540,99,440,-4528,6496,701,-4409]), (1,![-9824,1903,3304,-8356,-3974,9911,-5777]), (1,![-1632,-5231,3208,-2514,5695,-978,-6441])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,10,11,12,13,14,15,43,74,75,86,87,98]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

def face164 : Ticket ledger :=
  PaidTree.finishCover rows164_0 317144820482821162407555038268 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![7965,-4501,-540,8723,3164,-9761,5364]), (1,![-2425,7917,-8025,3958,-3359,-1108,3249]), (1,![-3469,1135,-5790,-2678,8404,-1811,-7078]), (1,![-4313,-3966,-1322,1016,-2833,428,-3245])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,9,10,11,12,13,14,15,19,43,87,92,101]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

def face168 : Ticket ledger :=
  PaidTree.finishCover rows168_0 2540407703118511005423458909756 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-6783,-1406,5009,-8088,-2038,8386,-6062]), (1,![-2350,9304,-4976,-1238,-5743,5274,4396]), (1,![469,2133,-1324,-5726,7764,216,-3579]), (1,![-6943,-2621,-6954,479,1595,-1335,-5575])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,8,10,12,13,14,15,16,19,32,33,43,84,103]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 10141224144638949054849399518508 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![-8675,-2166,-2390,-2985,-1404,3324,-5855]), (1,![4786,-5489,-630,8638,1265,-8335,2325]), (1,![1069,2289,4636,1107,-9146,4336,4960]), (1,![809,7739,-8506,3899,-3568,-798,5973])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,8,10,11,12,13,14,15,16,19,33,43,87,103]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

def face170 : Ticket ledger :=
  PaidTree.finishCover rows170_0 10141359544330745893312671644972 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![4580,3301,-8280,3872,5791,-6924,2284]), (1,![8311,-2535,5063,5111,1086,-5328,5295]), (1,![-52,4769,1457,-7476,4678,3603,-2591]), (1,![3148,7739,1908,1716,-6585,3263,7746])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,10,11,12,13,14,15,19,33,87,90,100,101]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 3804344483228884257307961654332 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![-4246,5473,-1571,-9258,3296,6877,-4318]), (1,![1907,-987,8945,-1633,-2162,2630,1232]), (1,![-4701,835,3596,-1123,-8972,6571,885]), (1,![7496,8266,-2134,3212,-1980,-1603,8889])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,10,11,12,13,14,15,19,33,75,87,90,100,101]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 3804344521007816120265123363884 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness173 : List (Row 7) := [(1,![1831,7033,-5707,-2096,6771,-1060,887]), (1,![-1865,1661,-8145,4661,395,-3461,300]), (1,![-8611,-2627,-1027,-6915,1317,4814,-9862]), (1,![4357,-6393,122,5104,7225,-7976,-1330])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,10,11,12,13,14,15,19,33,75,87,90,100,101]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 3804344521007816120265123363868 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![6413,-2680,5177,4225,-1543,-3222,4464]), (1,![4131,-2057,-1093,2341,8985,-7049,-348]), (1,![1787,9350,-8484,6616,-4053,-3151,7160]), (1,![6210,1061,-19,5732,648,-5472,5349])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,10,11,12,13,14,15,19,33,75,87,90,100,101]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 3804344521007816120265123363892 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![-6098,7395,-4276,-6759,-332,6766,-2449]), (1,![6242,2371,5793,-1094,-896,1297,4837]), (1,![-199,-4753,698,-3205,9627,-2641,-6533]), (1,![-4876,-4130,6901,-6543,-2523,6747,-5280])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,10,11,12,13,14,15,16,19,32,33,43,44,75,87,101,105]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

def face175 : Ticket ledger :=
  PaidTree.finishCover rows175_0 43100275188043642212780597705772 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![-1696,-2632,-6900,1722,7108,-5636,-3909]), (1,![-5305,-3553,1677,-1062,-3349,2616,-3461]), (1,![-2226,8760,-7030,1282,-6018,2804,4890]), (1,![8000,-1920,-357,9707,-1415,-7313,6986])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,10,11,12,13,14,15,19,43,75,87,105,106]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

def face176 : Ticket ledger :=
  PaidTree.finishCover rows176_0 121694612402193865087971125427260 (by decide +kernel)

def witness180 : List (Row 7) := [(1,![6331,-583,-2701,2010,8532,-7208,351]), (1,![4336,4140,-5488,7405,-2647,-4361,7066]), (1,![6162,-2294,7724,4789,-4210,-1883,6177]), (1,![-1761,-8787,-1696,4261,1563,-5044,-3429])]

theorem check180_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,10,11,12,13,14,15,20,24,77,87,90]) witness180 := by
  decide +kernel

def rows180_0 : PaidTree.Certified ledger witness180 :=
  PaidTree.certify check180_0

def face180 : Ticket ledger :=
  PaidTree.finishCover rows180_0 1392833659923504637926243452 (by decide +kernel)

def witness181 : List (Row 7) := [(1,![-1761,-4171,-2593,6174,-4048,-3583,355]), (1,![2466,8009,-5859,4240,-2455,-1873,7297]), (1,![6961,-2591,-1509,5577,7352,-9048,2117]), (1,![-6506,3422,-7525,-3573,4848,1319,-6488])]

theorem check181_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,10,11,12,13,14,15,16,20,44,64,82,87,90]) witness181 := by
  decide +kernel

def rows181_0 : PaidTree.Certified ledger witness181 :=
  PaidTree.certify check181_0

def face181 : Ticket ledger :=
  PaidTree.finishCover rows181_0 1397518265921272991857114140 (by decide +kernel)

def witness182 : List (Row 7) := [(1,![5875,-6007,4754,1141,5939,-4609,-696]), (1,![-4346,-1434,-6154,-297,6649,-2757,-6410]), (1,![5800,-2921,-1130,9613,-2691,-7655,6225]), (1,![-3594,-7300,6181,-2484,-3639,3539,-4432])]

theorem check182_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,10,11,12,13,14,15,16,20,44,64,82,87,90]) witness182 := by
  decide +kernel

def rows182_0 : PaidTree.Certified ledger witness182 :=
  PaidTree.certify check182_0

def face182 : Ticket ledger :=
  PaidTree.finishCover rows182_0 1397518265921272991857114156 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![7282,-1899,-875,6328,6539,-9096,3281]), (1,![-2764,637,-3070,-2699,3736,398,-3690]), (1,![4696,2385,-143,7121,-6175,-2584,8455]), (1,![-4153,9501,-9474,-1385,-2264,3224,2021])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,10,11,12,13,14,15,16,20,44,64,82,87,90]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

def face183 : Ticket ledger :=
  PaidTree.finishCover rows183_0 1397518265921272991857114168 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![4634,-6850,3599,7130,-2989,-4290,4345]), (1,![8734,2940,2584,3694,1730,-3906,6742]), (1,![-33,6661,-693,2824,-7827,2914,5969]), (1,![1487,192,-8936,5245,5174,-7603,-74])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,10,11,12,13,14,15,19,33,44,90]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 1237940039285397875675692668 (by decide +kernel)

def witness192 : List (Row 7) := [(1,![9392,-7469,6478,5791,-653,-5905,5066]), (1,![-1734,-5390,3390,-5387,5488,2324,-7230]), (1,![-2366,570,-3688,484,6303,-2679,-3506]), (1,![-1776,-3845,5737,-6097,-5448,7247,-3119])]

theorem check192_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,9,10,11,12,13,14,15,16,19,23,39,43,107]) witness192 := by
  decide +kernel

def rows192_0 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_0

def face192 : Ticket ledger :=
  PaidTree.finishCover rows192_0 162259276829213363400923868167718 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![7969,-3844,8775,4557,-7808,1013,4626]), (1,![-1944,-1228,-404,1042,-1876,252,-1381]), (1,![5067,76,-1088,8127,4778,-9930,3694]), (1,![-2645,-9147,4649,-3473,3557,519,-7937])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,9,10,11,12,13,14,15,16,23,31,39,40,43]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

def face201 : Ticket ledger :=
  PaidTree.finishCover rows201_0 10447516467042 (by decide +kernel)

def witness199 : List (Row 7) := [(1,![905,1184,6173,733,-8543,4525,3919]), (1,![4509,1828,-4869,6701,1579,-6153,4175]), (1,![-395,-9625,3292,1233,4755,-4066,-5061]), (1,![-8869,1602,-5225,-7280,1369,5010,-6446])]

theorem check199_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,8,9,10,11,12,13,14,15,16,19,23,31,40,43]) witness199 := by
  decide +kernel

def rows199_0 : PaidTree.Certified ledger witness199 :=
  PaidTree.certify check199_0

def face199 : Ticket ledger :=
  PaidTree.finishCover rows199_0 9897761177448 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153
