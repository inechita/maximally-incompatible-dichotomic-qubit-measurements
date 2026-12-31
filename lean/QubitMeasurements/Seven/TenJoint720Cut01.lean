import QubitMeasurements.Seven.TenJoint720Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness45 : List (Row 7) := [(1,![4774,2304,935,3907,-7644,-5902,-1429]), (1,![-2374,4189,9179,-5221,4842,2896,8085]), (1,![5338,-1382,2664,7423,-4070,-6550,3993]), (1,![-6562,-8673,2783,-1530,1238,-3723,-4077])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,9,15,16,17,27,30,32,33,34,35,41]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 2264655954549 (by decide +kernel)

def witness384 : List (Row 7) := [(1,![-5401,-5752,-9122,-1150,-2339,-1015,-9764]), (1,![-3341,3856,2953,-6721,3905,6123,1129]), (1,![-6884,-429,-555,-6857,6369,7534,-970]), (1,![-3501,-7200,-2781,2542,6221,2168,1556])]

theorem check384_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,17,19,23,25,27,30]) witness384 := by
  decide +kernel

def rows384_0 : PaidTree.Certified ledger witness384 :=
  PaidTree.certify check384_0

theorem check384_1 :
    Thirteen.Loss.Test (select ledger ![31,33,36,37,43,46,48,50,51,52,55,56,58,68,70,78,139]) witness384 := by
  decide +kernel

def rows384_1 : PaidTree.Certified ledger witness384 :=
  PaidTree.certify check384_1

def face384 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows384_0 rows384_1) 696898287454081973476698795008739871752179 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![624,-2603,-2676,2166,405,194,-682]), (1,![-4955,-8346,-7144,233,2218,2221,-5770]), (1,![-412,-4596,6394,2935,5558,-1625,8100]), (1,![-8652,1560,-947,-9307,8000,9611,-786])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,9,10,11,12,13,14,15,16,17,19,30,48,52,139]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 696898287454081973172991200805336975670993 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-3520,-7450,3285,1685,-2201,-6950,-4378]), (1,![423,-4442,-2078,3969,4406,607,3753]), (1,![-6417,-4887,-7206,-4120,3709,3151,-7572]), (1,![6799,-930,-5740,8025,-7872,-6433,-3065])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,9,10,14,16,17,19,27,30,31,33,36,37]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 218104547041 (by decide +kernel)

def witness341 : List (Row 7) := [(1,![229,-8989,-8613,5449,-2991,-2491,-6955]), (1,![2913,2860,-4254,885,-4791,1534,-3082]), (1,![-929,-2445,2631,783,2955,-2032,2854]), (1,![-9517,-2242,-878,-8300,7704,9343,-5827])]

theorem check341_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,10,11,12,13,14,17,31,42,44,45,47,50]) witness341 := by
  decide +kernel

def rows341_0 : PaidTree.Certified ledger witness341 :=
  PaidTree.certify check341_0

theorem check341_1 :
    Thirteen.Loss.Test (select ledger ![51,52,53,55,56,112,155]) witness341 := by
  decide +kernel

def rows341_1 : PaidTree.Certified ledger witness341 :=
  PaidTree.certify check341_1

def face341 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows341_0 rows341_1) 45671926166595908490723685850137547664477290455 (by decide +kernel)

def witness342 : List (Row 7) := [(1,![-613,9159,6772,-6710,2311,3688,4178]), (1,![3728,129,5458,3584,268,-5614,7216]), (1,![-8026,-3101,2837,-5831,9521,5768,327]), (1,![-4614,-2540,-4035,-2848,1977,4646,-5509])]

theorem check342_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,10,11,12,13,14,42,43,44,47,52,56,112]) witness342 := by
  decide +kernel

def rows342_0 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_0

def face342 : Ticket ledger :=
  PaidTree.finishCover rows342_0 5192296858534827705263213808484307 (by decide +kernel)

def witness343 : List (Row 7) := [(1,![-7138,-3276,-2938,-5589,306,5105,-7887]), (1,![4860,7076,-100,854,-7876,-4723,-1047]), (1,![-4996,2903,4051,-7138,5617,6544,983]), (1,![671,-5545,-8656,4129,-2512,2964,-5976])]

theorem check343_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,14,42,43,47,128]) witness343 := by
  decide +kernel

def rows343_0 : PaidTree.Certified ledger witness343 :=
  PaidTree.certify check343_0

def face343 : Ticket ledger :=
  PaidTree.finishCover rows343_0 340282366920938463463374761363396132822 (by decide +kernel)

def witness355 : List (Row 7) := [(1,![-3207,1879,4628,-4392,4013,1304,3705]), (1,![6021,5,-6763,5410,-6010,-283,-4430]), (1,![-4829,-9811,-4712,2909,1231,-1137,-7342]), (1,![5488,-446,3258,6554,-6800,-9844,3567])]

theorem check355_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,9,10,11,12,13,14,15,42,43,47,129,130]) witness355 := by
  decide +kernel

def rows355_0 : PaidTree.Certified ledger witness355 :=
  PaidTree.certify check355_0

def face355 : Ticket ledger :=
  PaidTree.finishCover rows355_0 2041694201525630780780247798522237222743 (by decide +kernel)

def witness695 : List (Row 7) := [(1,![2900,-3869,-1093,4625,-5966,-5719,-802]), (1,![3190,-3617,-7905,4054,-1805,2103,-4340]), (1,![-8084,807,183,-7882,7359,7890,-3164]), (1,![4005,8442,6022,-165,2639,-770,8396])]

theorem check695_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,11,12,13,14,15,42,43,47,112]) witness695 := by
  decide +kernel

def rows695_0 : PaidTree.Certified ledger witness695 :=
  PaidTree.certify check695_0

def face695 : Ticket ledger :=
  PaidTree.finishCover rows695_0 5192296858534827628684427957173719 (by decide +kernel)

def witness422 : List (Row 7) := [(1,![2006,-8008,-2171,7210,1266,-4283,2046]), (1,![4505,-2312,-4595,5397,-5599,-3980,-2771]), (1,![-8379,-5513,-6303,-4060,5401,8098,-7078]), (1,![2334,348,-5867,1545,-6153,-455,-6166])]

theorem check422_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,9,10,11,12,13,14,15,16,17,42,43,44,47,50,52]) witness422 := by
  decide +kernel

def rows422_0 : PaidTree.Certified ledger witness422 :=
  PaidTree.certify check422_0

theorem check422_1 :
    Thirteen.Loss.Test (select ledger ![55,56,68,108,112,131,152,153,154]) witness422 := by
  decide +kernel

def rows422_1 : PaidTree.Certified ledger witness422 :=
  PaidTree.certify check422_1

def face422 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows422_0 rows422_1) 39962938118031328852551908401199829518970519251 (by decide +kernel)

def witness354 : List (Row 7) := [(1,![-1941,-7463,-7831,1677,-186,2824,-7300]), (1,![5484,751,3474,5006,-3293,-7691,5418]), (1,![-5903,4718,3796,-7960,2368,4183,-1361]), (1,![5593,4632,-3490,2957,-9138,-3920,-3935])]

theorem check354_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,9,10,11,12,13,14,15,16,17,42,43,44,47,50,52]) witness354 := by
  decide +kernel

def rows354_0 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_0

theorem check354_1 :
    Thirteen.Loss.Test (select ledger ![55,56,68,108,112,130,131,152,154]) witness354 := by
  decide +kernel

def rows354_1 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_1

def face354 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows354_0 rows354_1) 28544957937513117487839474499102298154981392086 (by decide +kernel)

def witness356 : List (Row 7) := [(1,![-854,-169,-7536,-1227,-932,5265,-8042]), (1,![-98,-1530,764,892,1388,-623,1699]), (1,![-8690,-6517,-1699,-4660,8082,5861,-3652]), (1,![4871,-7425,-6302,8716,-5645,-6125,-4369])]

theorem check356_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,9,10,11,12,13,14,15,16,17,42,43,44,45,47,50]) witness356 := by
  decide +kernel

def rows356_0 : PaidTree.Certified ledger witness356 :=
  PaidTree.certify check356_0

theorem check356_1 :
    Thirteen.Loss.Test (select ledger ![52,53,55,56,68,73,95,108,112,130,131,152,153,154,161,169,175,188]) witness356 := by
  decide +kernel

def rows356_1 : PaidTree.Certified ledger witness356 :=
  PaidTree.certify check356_1

def face356 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows356_0 rows356_1) 392367500199124134329821290565001467294429840191630081623 (by decide +kernel)

def witness396 : List (Row 7) := [(1,![-13,270,8722,304,-351,-7244,6383]), (1,![6563,9793,472,3610,-1977,-84,5120]), (1,![4180,-1668,1589,5647,-172,-4119,5020]), (1,![6280,-1106,-4600,7414,-9794,-5526,-2797])]

theorem check396_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,10,11,12,13,14,15,42,43,44,47,52,55,56,66]) witness396 := by
  decide +kernel

def rows396_0 : PaidTree.Certified ledger witness396 :=
  PaidTree.certify check396_0

theorem check396_1 :
    Thirteen.Loss.Test (select ledger ![112]) witness396 := by
  decide +kernel

def rows396_1 : PaidTree.Certified ledger witness396 :=
  PaidTree.certify check396_1

def face396 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows396_0 rows396_1) 5192296858534901528268305665687508 (by decide +kernel)

def witness397 : List (Row 7) := [(1,![-3981,-8776,-284,1724,26,-3782,-3917]), (1,![-2703,-3859,-8287,-736,962,4965,-8831]), (1,![-2448,2796,-1494,-4727,3595,6030,-1414]), (1,![-8416,-505,5384,-8609,9281,4966,2156])]

theorem check397_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,8,9,10,11,12,13,14,15,42,43,44,47,52,56,112,129]) witness397 := by
  decide +kernel

def rows397_0 : PaidTree.Certified ledger witness397 :=
  PaidTree.certify check397_0

def face397 : Ticket ledger :=
  PaidTree.finishCover rows397_0 680569926138735461754454478077344939861 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![5336,6493,6922,2070,-4235,-3613,5421]), (1,![7414,-2261,-6333,9289,-7319,-6558,-1156]), (1,![2625,-71,131,2950,-2057,-2494,1156]), (1,![-3106,-7260,-3456,844,-4924,-6140,-8242])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,10,11,12,13,14,19,27,31,36,48,49,139]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 696898287454081973172991196864757228928503 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![5872,2258,1741,5267,-6887,-6538,1101]), (1,![-2616,5662,7029,-6770,6260,7348,6543]), (1,![-7494,-5517,27,-4759,3640,1309,-4853]), (1,![-1578,-5690,-6896,1941,-331,-1231,-5693])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,8,9,10,11,12,13,14,17,18,19,21,27,31,32]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

theorem check65_1 :
    Thirteen.Loss.Test (select ledger ![33,34,36,39,40,46,48,49,52,56,139,145,155,156]) witness65 := by
  decide +kernel

def rows65_1 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_1

def face65 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows65_0 rows65_1) 137061076888456663909851697494970327814728744823 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![579,-3799,-9064,2839,-2067,-1441,-5288]), (1,![-3584,-6862,-3963,271,-2886,-4675,-8096]), (1,![-9194,-1930,-515,-9279,8989,8473,-2098]), (1,![1504,5894,-1359,-2398,-2563,2062,-1439])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,12,13,14,17,27,31,33,34,36,48,49,50]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

theorem check68_1 :
    Thirteen.Loss.Test (select ledger ![52]) witness68 := by
  decide +kernel

def rows68_1 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_1

def face68 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows68_0 rows68_1) 6474021235488753 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-5446,875,-2212,-6305,3176,7548,-4344]), (1,![-6515,1054,7453,-7571,6867,4445,3348]), (1,![-4422,-6350,-4766,-847,-2203,-1027,-8360]), (1,![-2885,-7601,-4102,1476,6155,4711,-114])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,14,43,45,48,56]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 72383049479782358 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![6360,3232,-531,4622,130,42,5743]), (1,![-6466,-633,3900,-5952,9178,6251,2911]), (1,![364,9364,7919,-4410,1625,1644,6110]), (1,![-4194,1202,-4667,-4873,3616,7628,-4604])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,11,12,13,14,43,45,48,52,56]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 76886649107152343 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![-4595,-9130,-6604,515,4765,4296,-4078]), (1,![-4122,-3329,1972,-2396,272,-1978,-2536]), (1,![-3655,1995,7242,-4965,8403,6252,7206]), (1,![6965,-1250,-194,8326,-2567,-6207,4999])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,14,45,48,49,56]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 72937203340181462 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-4567,5869,3532,-7811,7456,9249,2974]), (1,![8394,5406,2224,5649,-2426,-2413,7609]), (1,![207,-4759,-8807,2568,356,2096,-4715]), (1,![2936,3696,-2234,673,-6194,-2052,-3318])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,12,13,14,45,48,49,52,56]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 77440802967549399 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![3327,6822,546,-900,-2471,1056,1255]), (1,![1373,-4012,-9344,3809,-4180,-512,-8441]), (1,![-7300,1941,1710,-8872,8169,9540,277]), (1,![-5808,-5794,-3073,-2441,3110,2754,-5204])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,9,10,11,12,13,14,43,45,48,52,56]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 76886649107152727 (by decide +kernel)

def witness401 : List (Row 7) := [(1,![-3051,-6310,-433,552,-408,-2885,-3997]), (1,![-7826,-574,7268,-8154,8540,4392,4145]), (1,![298,-6073,1453,4443,-3754,-7096,-1721]), (1,![5417,4792,6698,3667,-3576,-4693,7991])]

theorem check401_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,8,9,10,12,13,14,15,16,17,31,43,45,46,48,49,52]) witness401 := by
  decide +kernel

def rows401_0 : PaidTree.Certified ledger witness401 :=
  PaidTree.certify check401_0

theorem check401_1 :
    Thirteen.Loss.Test (select ledger ![56,112,139]) witness401 := by
  decide +kernel

def rows401_1 : PaidTree.Certified ledger witness401 :=
  PaidTree.certify check401_1

def face401 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows401_0 rows401_1) 696898292646378831707818902070727578744661 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-760,482,3786,-1146,4920,3004,4969]), (1,![-7179,-5906,-8504,-2623,1283,3129,-8489]), (1,![5469,-5177,-3298,9565,-5171,-8293,-384]), (1,![4237,6170,1563,-548,-6884,-3521,-1757])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,10,11,12,13,14,48,50,54]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 19421773393067987 (by decide +kernel)

def witness403 : List (Row 7) := [(1,![-2920,-5160,-3123,-30,-2985,-3550,-6971]), (1,![7804,495,4233,8301,-6074,-8510,4733]), (1,![4033,-2223,-8285,5450,-5831,-3865,-5333]), (1,![-3778,-8257,-1915,1170,4492,134,-738])]

theorem check403_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,8,9,10,11,12,13,14,43,45,46,48,49,50,52,53,54]) witness403 := by
  decide +kernel

def rows403_0 : PaidTree.Certified ledger witness403 :=
  PaidTree.certify check403_0

theorem check403_1 :
    Thirteen.Loss.Test (select ledger ![56,68,78]) witness403 := by
  decide +kernel

def rows403_1 : PaidTree.Certified ledger witness403 :=
  PaidTree.certify check403_1

def face403 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows403_0 rows403_1) 302526708476302122319825 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-4288,-7918,-5213,-5,4729,1879,-3291]), (1,![-5370,2692,80,-7397,4479,7490,-2242]), (1,![1286,-4444,-8409,3598,-6267,-5576,-8490]), (1,![7148,3209,-1447,5685,-4275,-3042,3469])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,10,12,13,14,45,49,52,53]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 14108933207652307 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![5625,-1467,-6330,6692,-9282,-8361,-4640]), (1,![-5575,-8929,-4162,-793,2789,-487,-5791]), (1,![5702,1217,3709,5708,-2114,-4856,6578]), (1,![2180,-4078,-5369,4689,-1260,-2503,-1277])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,10,13,45,49,51,52,55]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 43382330785540055 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-4247,-6357,-8238,-1179,8688,5394,-7938]), (1,![5691,-4779,-2165,7724,-3558,-7520,4421]), (1,![4989,5292,-2479,1843,-3039,1613,3388]), (1,![4967,-2954,-4614,5961,-1617,-3425,2436])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,10,11,12,13,14,16,42,47]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 145135534964623 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-512,1143,1995,-1280,3372,1362,2926]), (1,![-2073,-9760,-7159,5698,5712,837,-2054]), (1,![-9211,772,-4960,-8003,7481,9560,-7290]), (1,![3254,1678,4488,1349,-142,-2456,5836])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,11,12,13,14,15,16,17,42,43,47,72,75]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 42501298499758435073995 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![-2914,1071,-2174,-3591,-618,2980,-5551]), (1,![-6593,3780,5902,-8920,-5698,-3732,-6586]), (1,![-6429,-9149,-6067,-1634,8125,7862,-5015]), (1,![-2586,-919,4859,-2204,-1060,-3919,797])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,7,8,9,10,11,12,13,14,15,16,17,18,26,30,42,43,45]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

theorem check88_1 :
    Thirteen.Loss.Test (select ledger ![47,50,51,52,53,55,56,60,66,72,73,75,76,78,79,80,81,90,94,95]) witness88 := by
  decide +kernel

def rows88_1 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_1

theorem check88_2 :
    Thirteen.Loss.Test (select ledger ![98,100,113,114,115,117,121,126,127,149,161,168,169,175,178,188,190]) witness88 := by
  decide +kernel

def rows88_2 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_2

def face88 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows88_0 (PaidTree.union rows88_1 rows88_2)) 1962026432036180638839806555114625368687833741421913309070 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-3222,5347,9572,-5590,-1097,-3086,4836]), (1,![6687,6709,2882,1711,1238,-693,8274]), (1,![6534,-4280,226,8099,-9580,-9296,1894]), (1,![-1481,-2839,-64,457,-2339,-1887,-2131])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,10,11,12,13,14,15,17,30,42,43,47]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 153932701826511 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-1221,2119,224,-2569,-2611,450,-2838]), (1,![-773,6695,-4748,-4899,6955,9468,-1138]), (1,![-9831,-4880,1867,-7342,6339,3019,-5101]), (1,![-1115,5182,8597,-3934,2147,-1014,8038])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,10,11,12,13,14,15,16,17,30,42,43,45,47,72,75]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

theorem check90_1 :
    Thirteen.Loss.Test (select ledger ![78]) witness90 := by
  decide +kernel

def rows90_1 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_1

def face90 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows90_0 rows90_1) 344732753438601174580621 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![-4579,5188,4590,-6506,1651,2460,1126]), (1,![-5454,-5298,-7095,-2152,7708,7741,-8167]), (1,![-7004,367,4702,-5920,5946,2495,2198]), (1,![460,-6698,2542,4241,1579,-5270,5214])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,9,10,11,12,13,14,16,17,30,42,43,47,55,56]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

theorem check93_1 :
    Thirteen.Loss.Test (select ledger ![72,112,120,121,131,168]) witness93 := by
  decide +kernel

def rows93_1 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_1

def face93 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows93_0 rows93_1) 374144419159437398871795038170244264566243450912463 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![5024,-1378,-1560,6049,-6327,-5184,-1895]), (1,![4048,9736,2434,-4525,-685,3441,6890]), (1,![-4936,388,8905,-5119,542,-3092,5667]), (1,![-5830,-1770,-3509,-4088,7693,7191,-4099])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,9,10,11,12,13,14,15,30,42,43,47]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 153932701695823 (by decide +kernel)

def witness571 : List (Row 7) := [(1,![8755,5205,3632,5936,-9431,-7038,7249]), (1,![-69,5005,222,-2674,3023,5109,4108]), (1,![4800,-5864,-8492,7369,-1274,-2413,-4419]), (1,![536,3667,-3823,-1814,517,4304,-3322])]

theorem check571_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,7,8,9,10,11,12,13,14,16,17,30,42,45,47,56,72]) witness571 := by
  decide +kernel

def rows571_0 : PaidTree.Certified ledger witness571 :=
  PaidTree.certify check571_0

theorem check571_1 :
    Thirteen.Loss.Test (select ledger ![75,78,110,161,168]) witness571 := by
  decide +kernel

def rows571_1 : PaidTree.Certified ledger witness571 :=
  PaidTree.certify check571_1

def face571 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows571_0 rows571_1) 377067422431372954194624901819240751691253797846989 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-8183,250,4621,-9347,7533,4362,951]), (1,![4326,4412,6362,1636,-5841,-5284,8126]), (1,![3770,8253,-5573,-2193,1534,7117,-253]), (1,![-313,-3514,-2662,2266,-2600,-1545,-5743])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,8,9,10,11,12,13,14,16,30,42,43,45,47,72,75,78]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 344732753438601174417165 (by decide +kernel)

def witness578 : List (Row 7) := [(1,![-6598,-4988,-6317,-3525,6510,6575,-8192]), (1,![-5960,7566,4308,-8732,479,3520,-1721]), (1,![-4031,-3242,6098,-1606,-1854,-4916,713]), (1,![-2163,2711,2081,-2955,7344,4494,5422])]

theorem check578_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,10,11,12,13,14,15,16,17,18,26,27,28,30,42]) witness578 := by
  decide +kernel

def rows578_0 : PaidTree.Certified ledger witness578 :=
  PaidTree.certify check578_0

theorem check578_1 :
    Thirteen.Loss.Test (select ledger ![43,45,50,51,52,53,55,56,60,66,73,75,79,80,90,94,98,99,107,110]) witness578 := by
  decide +kernel

def rows578_1 : PaidTree.Certified ledger witness578 :=
  PaidTree.certify check578_1

theorem check578_2 :
    Thirteen.Loss.Test (select ledger ![113,114,115,117,121,122,126,141,149,161,167,168,169,175,177,188]) witness578 := by
  decide +kernel

def rows578_2 : PaidTree.Certified ledger witness578 :=
  PaidTree.certify check578_2

def face578 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows578_0 (PaidTree.union rows578_1 rows578_2)) 392559623319114577557464940516585968608930231665694342351 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-218,-8051,-3933,4606,3869,-359,-612]), (1,![-4442,-853,-7212,-3810,5735,8806,-8620]), (1,![-7279,2823,5552,-7877,6716,4670,4661]), (1,![5218,5144,-1297,1482,-2648,700,1891])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,9,10,11,12,13,14,15,16,30,42,43,45,75,121,161]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

theorem check96_1 :
    Thirteen.Loss.Test (select ledger ![168]) witness96 := by
  decide +kernel

def rows96_1 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_1

def face96 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows96_0 rows96_1) 377067422431375611352542256710325758596687903981135 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![-4478,-5647,-9658,-136,1250,2341,-7993]), (1,![-6066,3306,962,-7281,5071,7323,-62]), (1,![-2716,6324,714,-6441,-3209,1811,-5805]), (1,![-5979,-4144,-2295,-2337,7899,6131,1544])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,9,10,11,12,13,14,15,16,17,18,19,22,26,27,28]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
