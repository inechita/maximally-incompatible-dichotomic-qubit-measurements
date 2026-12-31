import QubitMeasurements.Seven.TenJoint172Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-5517,-3496,5724,-7715,-6126,-3937,-428]), (1,![-1553,-7391,-655,3566,7591,4347,-8768]), (1,![-925,5592,-6205,133,-370,-3435,481]), (1,![8141,-1368,5318,5265,2164,7334,4762])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,10,12,13,14,15,16,17,18,19,20,21,23]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

theorem check0_1 :
    Thirteen.Loss.Test (select ledger ![24,27,30]) witness0 := by
  decide +kernel

def rows0_1 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_1

def face0 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows0_0 rows0_1) 1237317373 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![2067,-1794,-3566,8596,8344,4700,-2672]), (1,![-7600,983,-6472,-3764,-1166,-7439,-4379]), (1,![1325,5645,-6727,3452,676,-3786,2023]), (1,![-6016,-7996,360,-37,5343,2868,-8341])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,10,13,14,15,16,17,18,19,20,21,22]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![23,24,27,30,31]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 3388991485 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![-8106,-1085,-6299,-5830,-3483,-9097,-2081]), (1,![5293,9677,-2351,1360,-4169,-422,8144]), (1,![2380,-2264,-6875,8004,7900,3807,-2655]), (1,![772,-165,2738,-277,-2833,-1595,4719])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,24]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

theorem check2_1 :
    Thirteen.Loss.Test (select ledger ![28,30,35,37,42,46,62]) witness2 := by
  decide +kernel

def rows2_1 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_1

def face2 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows2_0 rows2_1) 4611760958379917052 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![-6860,-4735,-3550,-2486,-1197,-7160,-1102]), (1,![3960,7844,-7437,2443,-2240,-1965,7119]), (1,![-5917,2127,19,-8554,-6665,-6447,-1367]), (1,![1492,3391,5662,-3828,-7007,-1814,6798])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,20,21,23,24]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

theorem check3_1 :
    Thirteen.Loss.Test (select ledger ![28,30]) witness3 := by
  decide +kernel

def rows3_1 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_1

def face3 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows3_0 rows3_1) 1371536124 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-2088,471,349,-4099,-3482,-3319,-425]), (1,![1249,-5730,2867,7048,7339,7066,-2115]), (1,![9461,7304,3994,1867,-3131,6228,9761]), (1,![-2134,-3686,8700,-5479,-4919,503,-217])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

theorem check4_1 :
    Thirteen.Loss.Test (select ledger ![24,26,27,30,31,33]) witness4 := by
  decide +kernel

def rows4_1 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_1

def face4 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows4_0 rows4_1) 12046036972 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![-4370,-266,-7357,-1143,3245,-143,-5976]), (1,![-3407,-5572,-1612,-139,1714,-1252,-2673]), (1,![2947,6984,5612,-5962,-8787,-5413,6413]), (1,![-7783,-4482,-3430,-7944,-3051,-8312,-3999])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

theorem check14_1 :
    Thirteen.Loss.Test (select ledger ![24,26,30,31]) witness14 := by
  decide +kernel

def rows14_1 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_1

def face14 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows14_0 rows14_1) 3313496060 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![-5759,-3818,3782,-5865,-4491,-5244,1506]), (1,![5021,8738,-705,-2962,-4717,255,5712]), (1,![-2637,2731,1721,-7520,-7402,-5819,5037]), (1,![-5886,1259,-9068,-503,1663,-6210,-6302])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

theorem check144_1 :
    Thirteen.Loss.Test (select ledger ![23,24,25,26,27,30,31,32,33,39,40,50,64,67]) witness144 := by
  decide +kernel

def rows144_1 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_1

def face144 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows144_0 rows144_1) 166021824228934811516 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![5366,909,5600,1164,-1067,4388,3667]), (1,![-679,-6055,7887,-7132,-6759,-779,2994]), (1,![4847,7073,-467,3047,-5117,-3560,8800]), (1,![6872,3529,2487,6203,5194,8212,366])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

theorem check7_1 :
    Thirteen.Loss.Test (select ledger ![23,24,26,30,31,64,67]) witness7 := by
  decide +kernel

def rows7_1 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_1

def face7 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows7_0 rows7_1) 166020696666707853304 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![-8330,-2870,88,-8509,-6687,-9080,-655]), (1,![431,7680,-7882,-2325,-3314,-3538,1088]), (1,![-225,3697,398,-4549,-1004,2240,-4083]), (1,![5509,4370,6139,-1216,-6578,24,9038])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

theorem check105_1 :
    Thirteen.Loss.Test (select ledger ![23,24,25,26,27,28,30,31,32,33,35,37,40,42,43,49,50,52,54,58]) witness105 := by
  decide +kernel

def rows105_1 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_1

theorem check105_2 :
    Thirteen.Loss.Test (select ledger ![60,62,64,67]) witness105 := by
  decide +kernel

def rows105_2 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_2

def face105 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows105_0 (PaidTree.union rows105_1 rows105_2)) 172097755892661878772 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![8491,5536,-3455,8461,3248,4938,5535]), (1,![-1088,5339,-5065,-2927,-6329,-7274,5979]), (1,![-3602,-776,-4900,-1089,-688,-4733,-561]), (1,![3704,6343,6195,-4317,-6993,530,5769])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21,23,24]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

theorem check9_1 :
    Thirteen.Loss.Test (select ledger ![26,27,29,30,31,32,33]) witness9 := by
  decide +kernel

def rows9_1 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_1

def face9 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows9_0 rows9_1) 16873680636 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![5942,1687,-3000,6900,5001,5444,2116]), (1,![7101,5385,-4895,4844,1576,2012,5117]), (1,![1205,8000,-6014,-4388,-6472,-8131,4145]), (1,![3578,2033,5554,-3106,-5532,433,7221])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,9,12,13,14,15,16,17,18,19,20,21,22]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

theorem check17_1 :
    Thirteen.Loss.Test (select ledger ![23,25,27,65]) witness17 := by
  decide +kernel

def rows17_1 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_1

def face17 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows17_0 rows17_1) 36893488147603649279 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![1242,-8867,7804,4397,4751,6561,-1039]), (1,![3958,3192,2963,-739,-4517,-505,7006]), (1,![7758,2513,3294,4672,212,4621,6414]), (1,![4752,2204,-4410,7634,7547,5943,-2947])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21,22]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

theorem check32_1 :
    Thirteen.Loss.Test (select ledger ![23,25,27,32,37]) witness32 := by
  decide +kernel

def rows32_1 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_1

def face32 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows32_0 rows32_1) 141918468085 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![4091,-2600,8077,-1094,-3426,3052,5319]), (1,![7992,732,2483,7004,3771,7033,3510]), (1,![2923,1278,-4198,7052,7198,4520,-2970]), (1,![-3289,-9542,3310,-38,4712,4558,-7109])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,9,10,12,13,14,15,16,17,18,19,20,21,22,23]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

theorem check19_1 :
    Thirteen.Loss.Test (select ledger ![25,32]) witness19 := by
  decide +kernel

def rows19_1 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_1

def face19 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows19_0 rows19_1) 4345296633 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![1017,5168,-2244,-3992,-6174,-2513,5828]), (1,![2712,-10,4743,-2412,-4796,3124,7072]), (1,![-6570,1116,-5307,-5359,-3980,-8900,-2658]), (1,![-6959,-8487,6655,-7036,-4798,-2167,-2988])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

theorem check20_1 :
    Thirteen.Loss.Test (select ledger ![23,25,27]) witness20 := by
  decide +kernel

def rows20_1 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_1

def face20 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows20_0 rows20_1) 184549099 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![-546,-1076,4646,-1750,-982,852,-138]), (1,![6877,1111,1019,7876,5355,9315,2563]), (1,![-7237,-9721,6246,-231,4829,766,-8570]), (1,![-114,1759,6193,-5901,-6857,-3450,4465])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,20,21,22]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

theorem check21_1 :
    Thirteen.Loss.Test (select ledger ![23,25,27,29,30,32,35,37,42,46,62,64,67]) witness21 := by
  decide +kernel

def rows21_1 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_1

def face21 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows21_0 rows21_1) 170632457626492861182 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![4916,7785,2744,-2317,-8019,-2453,9726]), (1,![50,-4528,8858,-3594,-1841,3029,-131]), (1,![3254,3673,-2564,3946,2441,2456,601]), (1,![-8076,-2322,-2723,-8132,-5130,-8874,-2239])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![25,30,32,33]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 14008975096 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![1429,7217,-8416,-4533,-5505,-4183,2279]), (1,![74,-3123,4817,2022,1314,1918,1079]), (1,![7796,3347,2395,8639,6449,8839,318]), (1,![-6095,-5190,-463,-842,5134,-830,-9671])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21,22,23]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

theorem check34_1 :
    Thirteen.Loss.Test (select ledger ![36,37,38]) witness34 := by
  decide +kernel

def rows34_1 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_1

def face34 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows34_0 rows34_1) 481053110005 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-5584,4096,-8099,-9279,-7236,-7890,-3254]), (1,![-3474,-3438,2393,-1951,-5943,-5283,7916]), (1,![3387,1184,700,2936,1642,2833,1480]), (1,![-6727,-8365,5307,-1207,3099,-1337,-4954])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,10,11,12,13,15,16,17,18,19,20,21,22,23,36]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

theorem check35_1 :
    Thirteen.Loss.Test (select ledger ![37,38]) witness35 := by
  decide +kernel

def rows35_1 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_1

def face35 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows35_0 rows35_1) 481053097205 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-8138,-7200,3120,-9787,-8044,-5762,-1506]), (1,![1355,3661,-3016,-459,-1019,-2251,536]), (1,![1527,5722,-5086,-1661,-2400,-4547,615]), (1,![-5440,1414,-7435,1104,5336,-6406,-9851])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

theorem check49_1 :
    Thirteen.Loss.Test (select ledger ![22,23,32,34,35,37,63]) witness49 := by
  decide +kernel

def rows49_1 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_1

def face49 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows49_0 rows49_1) 9223372230145081323 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![4683,4927,-1685,550,-1871,1846,4472]), (1,![2747,4346,-458,-3231,-6312,-675,7333]), (1,![-6278,3147,-7385,-8474,-6491,-9394,-4439]), (1,![5575,6850,-6510,4175,3809,2804,-2550])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

theorem check37_1 :
    Thirteen.Loss.Test (select ledger ![35,37]) witness37 := by
  decide +kernel

def rows37_1 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_1

def face37 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows37_0 rows37_1) 171832229605 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-894,-3609,2590,4225,4811,1867,-42]), (1,![51,7217,-8820,-4771,-3962,-5767,-5020]), (1,![-4450,-3386,3388,-7461,-7606,-3192,875]), (1,![-8909,-4838,-2001,-1924,1813,-7284,-8603])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,8,9,10,11,13,15,16,17,18,19,20,21,22,23]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

theorem check51_1 :
    Thirteen.Loss.Test (select ledger ![24,34,35,37]) witness51 := by
  decide +kernel

def rows51_1 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_1

def face51 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows51_0 rows51_1) 189012094951 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-649,9906,-7964,-4126,-4741,-6522,389]), (1,![8249,545,-594,8637,6639,7249,940]), (1,![1181,1240,-3040,2866,3836,2199,-3236]), (1,![5489,147,5192,379,-4326,257,9406])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,21,22,23]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

theorem check95_1 :
    Thirteen.Loss.Test (select ledger ![25,26,27,32,34,35,37,40,45,55,58,59,70]) witness95 := by
  decide +kernel

def rows95_1 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_1

def face95 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows95_0 rows95_1) 1181492377120294303221 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![-5520,-8725,4264,-7883,-4806,-3135,-1685]), (1,![-951,13,-2373,1183,6744,4585,-8123]), (1,![3531,3650,-1723,5005,5497,4991,-2338]), (1,![-7492,3245,-8556,-3375,1093,-6649,-5068])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

theorem check99_1 :
    Thirteen.Loss.Test (select ledger ![25,26,34,35,37,47,50]) witness99 := by
  decide +kernel

def rows99_1 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_1

def face99 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows99_0 rows99_1) 1266826491198968 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-696,-108,-4,-1765,-7196,-3942,7910]), (1,![-257,7989,-9831,-1272,-1133,-5514,-2949]), (1,![-2069,-2543,1770,-2381,-4462,-2269,4033]), (1,![9754,5447,453,9465,5196,6992,3529])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

theorem check53_1 :
    Thirteen.Loss.Test (select ledger ![34,35,37]) witness53 := by
  decide +kernel

def rows53_1 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_1

def face53 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows53_0 rows53_1) 188995337459 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![3696,1462,1848,2443,1047,2988,1602]), (1,![2064,-7070,9441,5831,37,-146,7362]), (1,![4058,-1611,1613,7520,9733,8588,-4138]), (1,![8099,6728,2197,1859,-2037,4157,5107])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,22,23,25]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

theorem check44_1 :
    Thirteen.Loss.Test (select ledger ![27,34,35,37,42,47,50,52,55,56]) witness44 := by
  decide +kernel

def rows44_1 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_1

def face44 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows44_0 rows44_1) 113861215289064948 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![2650,-5951,8070,6736,5257,6263,4227]), (1,![-4120,745,-2461,-6477,-6412,-5823,256]), (1,![-7898,-7946,3615,-3412,-2245,-4819,-216]), (1,![-3688,-928,-3966,1006,5118,-1904,-9055])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,22,23,25]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

theorem check93_1 :
    Thirteen.Loss.Test (select ledger ![32,34,35,37]) witness93 := by
  decide +kernel

def rows93_1 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_1

def face93 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows93_0 rows93_1) 193323843045 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![7361,7002,-3286,5199,3331,3923,466]), (1,![-3783,-5676,3931,-999,1832,552,-2752]), (1,![-5426,2276,-6278,-8121,-8543,-9132,926]), (1,![1430,-3681,5858,2452,-3543,939,9557])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,10,11,12,13,15,16,17,18,19,20,21,22,23,27]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

theorem check54_1 :
    Thirteen.Loss.Test (select ledger ![34,35,37]) witness54 := by
  decide +kernel

def rows54_1 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_1

def face54 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows54_0 rows54_1) 189129538803 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-1081,1217,-4492,4732,8318,6420,-6712]), (1,![4174,-3924,7569,7807,3207,6612,6075]), (1,![-5415,-2972,-3,-3910,-893,-3235,-2927]), (1,![-7216,-8618,4745,1165,4440,2142,-3075])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,9,12,13,14,15,16,17,18,19,20,21,22]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

theorem check47_1 :
    Thirteen.Loss.Test (select ledger ![23,34,37,70]) witness47 := by
  decide +kernel

def rows47_1 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_1

def face47 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows47_0 rows47_1) 1180591620872046900215 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-9740,-7222,1662,-4577,-565,-6201,-4486]), (1,![354,-620,-311,2945,3671,3294,-1574]), (1,![-103,-5956,4884,8325,8207,6530,-416]), (1,![2229,-3459,8560,1025,-4339,-2835,8787])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

theorem check48_1 :
    Thirteen.Loss.Test (select ledger ![23,26,34,37]) witness48 := by
  decide +kernel

def rows48_1 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_1

def face48 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows48_0 rows48_1) 154702707702 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-4917,-4029,3468,-4730,-4188,-3567,409]), (1,![-1456,6011,-8154,-7662,-6837,-8237,-5116]), (1,![-4983,-2996,-1740,2309,5593,-2252,-8416]), (1,![6989,6215,-4294,3684,2102,3786,1679])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,9,11,12,13,15,16,17,18,19,20,21,23,24,34]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

theorem check50_1 :
    Thirteen.Loss.Test (select ledger ![35,37]) witness50 := by
  decide +kernel

def rows50_1 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_1

def face50 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows50_0 rows50_1) 189007903463 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-1679,-4385,4867,929,313,-33,2150]), (1,![6574,8901,-6784,592,-2738,1073,4164]), (1,![-2084,-284,-2121,-956,3659,741,-8832]), (1,![7043,-1201,5077,9892,8888,9914,112])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,9,11,12,13,14,15,16,17,18,19,20,21,22]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

theorem check52_1 :
    Thirteen.Loss.Test (select ledger ![23,37]) witness52 := by
  decide +kernel

def rows52_1 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_1

def face52 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows52_0 rows52_1) 137455729399 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![-3953,6913,-6324,-5070,-3430,-6348,-5408]), (1,![-6895,-5046,3493,-2848,543,522,-6747]), (1,![4435,-1590,-2566,7382,8744,7608,-4551]), (1,![4141,4919,-6419,3416,3384,1238,-2120])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,12,13,14,15,16,17,18,19,20,21,22,23]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

theorem check73_1 :
    Thirteen.Loss.Test (select ledger ![25,26,27,32,34,35,37,65,70]) witness73 := by
  decide +kernel

def rows73_1 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_1

def face73 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows73_0 rows73_1) 1217485109058355589375 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![7507,514,1078,7109,4828,7251,3582]), (1,![5359,1883,-4177,6066,6188,6333,-1438]), (1,![2071,-567,4856,256,-4406,-2512,9193]), (1,![3259,9790,-7602,-3546,-4354,-993,755])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,23,25]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

theorem check79_1 :
    Thirteen.Loss.Test (select ledger ![26,27,32,34,35,37,40,45,54,68,69,71]) witness79 := by
  decide +kernel

def rows79_1 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_1

def face79 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows79_0 rows79_1) 3246645007848799467766 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![9292,2866,2212,4973,2041,9049,9015]), (1,![-3628,-9569,7701,3065,3344,2983,2927]), (1,![574,-413,4854,-5999,-6868,2573,2650]), (1,![-377,-189,-3496,5466,6121,-1606,-1769])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,9,10,11,13,15,16,17,18,19,20,21,23]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

theorem check55_1 :
    Thirteen.Loss.Test (select ledger ![24,34,35,38]) witness55 := by
  decide +kernel

def rows55_1 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_1

def face55 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows55_0 rows55_1) 326446854127 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
