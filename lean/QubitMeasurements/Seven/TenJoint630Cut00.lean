import QubitMeasurements.Seven.TenJoint630Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint630
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness24 : List (Row 7) := [(1,![-1414,3884,-3645,2743,1408,1008,-5924]), (1,![6935,1610,7742,6552,-7461,-340,4378]), (1,![2778,8240,-2991,6946,-5261,-2383,-4666]), (1,![6492,3790,4218,-1123,3825,9651,-4890])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,17,19,22,25,26]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

theorem check24_1 :
    Thirteen.Loss.Test (select ledger ![28,29]) witness24 := by
  decide +kernel

def rows24_1 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_1

def face24 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows24_0 rows24_1) 910884855 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![2808,-5251,7415,-2541,-2197,-572,9158]), (1,![-1275,1967,-5305,2073,-5151,-7015,2028]), (1,![-8601,-5189,-3965,1283,-490,-5411,3248]), (1,![-4058,-6450,-1056,-9357,8268,4598,1195])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,12,13,14]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 30718 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-2526,5367,-7382,8776,-7042,-9061,-2011]), (1,![-7058,-3783,-3428,2762,4052,-730,-1892]), (1,![3272,-3311,5804,-3901,-5442,-3590,8975]), (1,![5750,6773,-178,324,-2082,2106,-3433])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,16,17,18,19,20,21,26,29,32]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 4903083902 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![2303,8207,-4656,7259,-3460,-1327,-6595]), (1,![-8953,-3607,-7879,1218,-562,-7058,1905]), (1,![-3578,-1581,-1923,-2220,9300,6900,-5250]), (1,![-1305,4134,-3535,6392,-1087,-878,-5027])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,12,17,18,26]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 67509758 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-3873,5031,-3450,4529,-438,-1753,-6701]), (1,![5127,5386,-8848,-6552,1596,-3696,-340]), (1,![-7443,-4122,-3120,-1699,9587,9075,-4362]), (1,![1808,-5352,198,-5800,2303,930,5993])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,13,16,18,19,20,22,23]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 14492021 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-2412,8053,-2294,7207,-2307,-1942,-7973]), (1,![5842,-544,9378,5245,-6778,-355,4539]), (1,![-7668,-5702,2595,2820,5913,8554,-3969]), (1,![-1100,1517,136,3545,-3706,-4784,167])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,10,13,16,19,20,21,22,23,24]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 33105781 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![3331,-627,-5658,-7386,1285,-2094,4358]), (1,![-2618,6914,-6112,5895,-4110,-6268,-6159]), (1,![3992,5726,-5055,-3154,2888,2985,-4416]), (1,![8129,4357,2246,844,-8549,-6883,4851])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,9,10,13,16,18,19,21,23,24,29]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 564995956 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![-1145,5162,-3196,2374,4022,7806,-8304]), (1,![-9010,-4385,-6391,361,6606,-474,-3572]), (1,![3264,-2066,-3583,-9700,5886,4530,3130]), (1,![-2612,-7058,6005,305,2345,4276,2905])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,11,12,16,18,19,21,22,23,24]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 32316277 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![5752,1551,-4153,-7982,8358,7357,-1488]), (1,![8155,-176,2674,-2712,-5092,-3338,6423]), (1,![-302,-8888,2219,-4951,1953,431,7354]), (1,![525,-4303,8405,2094,598,5874,1552])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,9,13,16,18,19,21,23,24]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 28123765 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-1562,1087,-1006,3303,-5426,-8586,773]), (1,![6048,2272,8921,3791,-7072,444,3042]), (1,![-7229,-47,409,8304,-1945,-2660,-6593]), (1,![-2946,-9675,4381,-2393,4089,4356,6830])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,8,9,13,16,18,19,21,23,24]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 28124005 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![-290,7325,224,8457,-6554,-6692,-2766]), (1,![-7033,755,-4392,3899,5648,6055,-8598]), (1,![4793,-1671,8979,3487,-4766,2858,4062]), (1,![5237,6553,-91,-1043,-1542,3218,-1369])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,10,11,12,16,19,22]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

def face14 : Ticket ledger :=
  PaidTree.finishCover rows14_0 4792181 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![6234,1346,9731,2926,-5031,2941,2950]), (1,![7055,7774,-1038,-519,-3005,717,-3523]), (1,![342,-5980,1915,-5436,1929,66,8845]), (1,![3349,-1395,725,-7847,7868,9528,793])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,9,12,13,15,18,19,25]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 34386917 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![-3578,-8374,1949,-3384,-1170,-7187,8854]), (1,![-3700,-1585,3159,8332,-4663,-5117,438]), (1,![-4479,-5170,-2255,-3731,7666,3696,-125]), (1,![7307,754,9005,-2270,-4250,2911,4621])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,11,12,15,18,19,25,27,28]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 437033973 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![5055,204,9461,4410,-5947,2067,2851]), (1,![-3871,-363,-1594,2189,3142,1286,-3637]), (1,![1409,9405,-1573,5918,-1535,1858,-8487]), (1,![7579,3367,2331,-6379,7237,9517,-2564])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,9,10,11,12,13,14,15,18,19,25,26]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 101514999 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![3477,8432,-7237,218,-1440,-1733,-6036]), (1,![7563,5146,6429,2672,-3869,2943,-1251]), (1,![-4576,1484,1924,9620,-5095,-4410,-3683]), (1,![-3119,417,-1596,-483,7547,8297,-6957])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,12,13,15,18,19,22]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 5026677 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![729,-5562,8356,2067,-3810,-557,6539]), (1,![313,-4493,-2821,-7277,2085,-1665,5725]), (1,![-4432,-6939,4476,-1942,8972,9794,-1143]), (1,![-8927,-831,-1468,6242,770,-975,-4808])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,10,13,16,18,19,20,29]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

def face25 : Ticket ledger :=
  PaidTree.finishCover rows25_0 538781052 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-4299,-2775,-6227,-7066,4741,-599,-293]), (1,![5037,-7645,7383,-6412,3108,5880,7036]), (1,![5532,2588,-278,-158,-8157,-7991,7070]), (1,![5050,5207,-2570,-2984,-1136,-1076,-624])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,9,10,11,13,16,17,20,26,29]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 605237116 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![353,8729,-6383,8025,-5229,-4586,-6354]), (1,![7972,4365,5176,2179,1135,6552,-4140]), (1,![5375,426,3923,2775,-8419,-5293,6038]), (1,![-2720,-2126,-4127,-4807,678,-2827,2448])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,17,26]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 67255804 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-893,-3292,-1063,-5656,4435,1896,2893]), (1,![-9085,-4547,-6630,-2365,5170,-2581,19]), (1,![-3596,-3110,139,2614,-4415,-6396,5055]), (1,![1919,-7665,7407,-7453,5837,6987,8126])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,18,26]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 67387374 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![8935,4830,9277,-139,1276,7814,-2937]), (1,![-2372,-7322,-565,-9064,8617,4657,2937]), (1,![-3394,3318,-2797,4188,4584,3948,-8988]), (1,![1727,3466,-2397,492,-1749,-1273,-1386])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,10,11,12,13,17,18,19,26,30]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 1141784030 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![3161,-750,8329,4245,-4593,459,2795]), (1,![-1476,7222,-1001,8468,-995,1383,-9334]), (1,![1316,-2602,5337,-2731,7905,9891,-2199]), (1,![9277,6361,1049,-1661,-3922,-31,429])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,10,11,12,13,17,18,20,26]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 68566364 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-4017,-9139,690,-9884,7829,3667,3263]), (1,![-7132,-827,-8337,1241,-2904,-8419,1404]), (1,![418,-3960,2489,-642,-3891,-3928,7762]), (1,![-5725,-270,-4877,563,3885,458,-5205])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,9,10,11,12,13,17,20,26]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 68304734 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-1443,-9377,3329,-6200,1186,-565,9232]), (1,![9760,1403,7398,-3844,2922,7156,390]), (1,![-1454,-2522,5815,5254,-4546,-1946,2805]), (1,![-707,-1926,568,-4375,8328,6681,-2589])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,12,13,14,18,26]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 67401468 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![1699,-2955,5597,1546,-3372,680,4924]), (1,![4129,-6162,1896,-9585,6859,6900,8304]), (1,![8945,5986,7052,2358,-6099,5477,169]), (1,![1,-4175,3912,-352,2082,4679,2594])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,8,9,10,11,12,13,16,18]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 343911 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![830,-4055,1857,-3525,1029,370,5451]), (1,![6100,-466,4840,-2735,-2262,2160,5450]), (1,![1631,9048,-952,8947,-9682,-4524,-6281]), (1,![7707,1195,8496,-71,185,8642,1043])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,8,9,10,11,12,13,16,18]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 343918 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-1397,-318,1296,4416,-4889,-3934,1168]), (1,![-6,8364,-4803,4989,-2700,-1919,-9779]), (1,![-8743,-5432,-8292,-4331,6526,-5191,625]), (1,![4645,-630,2540,-6067,5117,7338,1607])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,8,9,10,11,12,13,18]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 278503 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![4108,8346,7595,7159,-8565,-1672,-1512]), (1,![1148,-2123,3222,252,-3091,-2408,3893]), (1,![-6632,1727,-2794,6487,2697,2020,-8789]), (1,![-6147,-4776,-4907,2564,-3128,-9343,2298])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,11,12,16,18,20,21,22,23,31]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 2163546455 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![9135,4185,8686,-442,-3749,4665,2843]), (1,![-3359,6790,-410,6827,1468,4533,-9459]), (1,![58,-4935,-1017,-5558,7134,7201,-923]), (1,![-2288,-3462,-4828,-4718,5732,2409,-1247])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,9,10,11,12,16,20,21,22,31]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 2154897239 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![4889,-2435,-1914,-7281,-1962,-3957,8696]), (1,![774,7641,-1682,4549,-4587,-3036,-3937]), (1,![-4883,-4043,-7334,-4602,8252,2669,-2488]), (1,![7184,4394,6300,-2252,2640,8244,-1627])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,10,11,13,16,18,20,21,23,29,31,32]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 6991195478 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![1675,-5911,-3540,-8375,2535,-1657,6152]), (1,![-5749,-745,-3798,2,7190,5589,-7636]), (1,![-1819,-7924,-1261,-5421,6467,4284,1012]), (1,![7797,1298,8451,-653,-140,6901,1668])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,9,10,11,13,16,20,21,29,32]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 4835061591 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-5019,-2636,1241,1735,6621,6046,-5714]), (1,![3064,7674,5002,7912,-6815,-1689,-3285]), (1,![1642,-5652,2002,-4328,-954,-1714,7473]), (1,![-7918,-1475,-8330,3951,-2960,-7590,-821])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,10,11,13,16,17,18,20,29]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 538389854 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![5876,3410,4415,3576,-7469,-3336,4580]), (1,![-6927,5317,-6816,6609,-2330,-5162,-6352]), (1,![1805,2749,-4697,-2463,-5367,-7688,4854]), (1,![3766,7246,3459,6117,-3153,1754,-3880])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,9,10,11,13,16,20,29]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 537997150 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![797,-4101,-3001,-8910,6321,3364,3477]), (1,![-6232,-2469,-7045,-1427,7518,2835,-5370]), (1,![-5802,-8737,-4361,-2108,-895,-7454,7492]), (1,![5179,841,4723,-3753,1639,5004,1704])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,11,12,13,18,22]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 4471767 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![6935,-441,6641,-6278,3324,6512,2997]), (1,![4218,5195,4076,5127,-8821,-4210,1863]), (1,![2371,7877,4393,5853,1161,6278,-9203]), (1,![-5334,-3274,-4466,1,3124,-648,-1677])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,10,11,12,13,17,18,20,29]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 538328406 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-9096,587,-2396,8594,-7556,-8737,-2113]), (1,![-849,9765,-5732,812,5140,3936,-9395]), (1,![3445,-444,4085,366,-2500,670,2433]), (1,![2153,2016,6684,5031,-3193,2772,-1148])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,9,10,11,12,13,14,16,18,29]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 537230967 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![1468,8248,-6310,-2408,5942,3552,-7901]), (1,![-4962,-3356,-2635,-1050,3488,-69,-702]), (1,![8420,-4371,4850,-9219,6513,6946,4814]), (1,![1513,1245,5450,2840,3170,6251,-3724])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,9,10,13,14,16,18,29]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 537224830 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![1254,-3096,4785,1887,-7452,-3991,5900]), (1,![1229,8517,-1593,7134,-2117,721,-7508]), (1,![2313,-3345,929,-6731,5383,3371,2385]), (1,![-9567,-2579,-8583,453,-3310,-8494,1759])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,10,11,12,13,17,18]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 408830 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![-128,-7048,-1697,-8438,2747,-1107,6882]), (1,![4002,-5465,8702,-2533,1626,4376,4858]), (1,![9161,4448,4374,-2687,1169,5297,-810]), (1,![69,-796,1489,3890,-9402,-7178,5323])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,9,10,11,12,13,17,18]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 409214 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-6106,-9023,-803,-7986,1167,-5438,8070]), (1,![7258,-1264,8698,5403,-4231,3672,3977]), (1,![656,-3639,4864,1309,2364,4243,1401]), (1,![-3093,-1928,70,-2298,8666,6237,-4130])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,10,11,12,13,15,19,22,33,34,36,37,38]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 506810908147 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![7729,2395,6359,6484,-4295,3145,-260]), (1,![548,8508,-3300,6563,1755,3317,-9900]), (1,![-1317,-3799,6376,1596,7814,8869,-1369]), (1,![-6180,-2722,-2826,-3505,4168,-645,113])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,10,11,12,13,33,35]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 42949688826 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![321,5213,-612,6971,-1073,1467,-5790]), (1,![-2484,3151,-1387,3114,5807,5345,-7998]), (1,![-9679,-4507,-5250,-5818,6210,-2027,-387]), (1,![41,-6522,8373,2795,5150,8070,1519])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,10,11,12,13,33,34,35]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 60129557882 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![-5894,-5423,-266,111,6441,1521,-225]), (1,![397,-4041,-970,-9802,-4419,-7118,8933]), (1,![-3420,5903,-9747,-815,-1573,-6850,-4219]), (1,![-7306,-4402,-1986,1787,6038,202,-1517])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,10,11,12,16,18,21,29,33,34,35,38]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

def face62 : Ticket ledger :=
  PaidTree.finishCover rows62_0 335546752378 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![7580,-287,9155,2695,-2701,5514,1876]), (1,![-1285,3913,1313,8991,6474,7989,-8664]), (1,![-4502,-5771,2141,-1432,3266,243,3167]), (1,![-4537,-7160,3135,-3130,6331,2382,3368])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,10,11,12,18,33,35]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 42949942778 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![9357,2805,1085,-1103,-8916,-6974,4461]), (1,![-836,8138,-4557,2575,1289,1001,-8055]), (1,![-2282,-4998,444,-2635,3070,832,3028]), (1,![2551,942,-8822,-9229,3063,-7045,2449])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,13,16,18,19,21,22,23,33,34]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 25785344369 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![8407,-380,7052,3129,-8819,-2923,6584]), (1,![543,1871,-4449,-3315,-303,-5020,398]), (1,![1334,9795,-3459,3873,-4593,-3756,-5039]), (1,![-5216,617,4298,8011,998,7219,-5573])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,10,13,16,19,22,23,33,34]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 25782986097 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![-2890,-8303,7269,2985,-1143,2533,4358]), (1,![4684,5093,3115,3864,-5486,2154,-1877]), (1,![8346,-957,3379,-4484,-7816,-6751,8010]), (1,![148,-2042,-5099,-7485,2732,-6582,3644])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,11,12,16,18,19,21,22,23,33,34]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

def face67 : Ticket ledger :=
  PaidTree.finishCover rows67_0 25785342321 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![6071,-2754,2151,-5262,-5154,-7229,8201]), (1,![928,8984,-6059,-995,-1209,-4418,-3808]), (1,![-7768,-3199,-6789,-4305,8358,-1475,-2600]), (1,![1380,-1201,-3538,-7262,1438,-5099,3383])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,10,11,12,16,19,22,33,34]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

def face68 : Ticket ledger :=
  PaidTree.finishCover rows68_0 25774595441 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![-2512,-15,6516,7941,2584,9649,-4953]), (1,![7278,230,6369,2318,-8423,-992,4467]), (1,![5295,9790,-3260,2913,-2872,437,-7390]), (1,![-3556,-2013,2513,4800,-3754,-2382,931])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,12,13,15,18,19,22,33,34,36]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

def face69 : Ticket ledger :=
  PaidTree.finishCover rows69_0 94494306801 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![1528,-3574,-2227,-9139,-2589,-9233,7355]), (1,![-5826,-1249,-3964,804,4375,-1642,-2024]), (1,![-7823,-6096,-3597,-2776,6811,-3005,1516]), (1,![1577,6962,-8145,-2842,5266,1725,-6283])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,11,12,18,19,33,34,37]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 163209550321 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-5996,-8884,5021,-65,8069,8118,814]), (1,![3939,-2923,2855,-1715,-4781,-3363,6372]), (1,![4403,-1204,7829,3412,-3457,3398,2264]), (1,![5395,-3323,-2302,-9240,223,-3346,7319])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,10,11,13,16,18,29,33,34]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 26307014008 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-6996,-786,5238,7868,5111,9294,-6475]), (1,![-3384,-8406,460,-6012,7304,2969,4326]), (1,![5772,70,4156,20,-2200,2094,2167]), (1,![2499,-5355,7419,1384,-3956,622,5885])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,11,13,16,18,21,29,33,34]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 26309111152 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![-1366,1110,-3022,-1608,2221,-368,-1868]), (1,![-5544,2260,-800,4632,7148,6220,-8136]), (1,![-4117,-2536,-7300,-8713,2618,-6334,3142]), (1,![-7100,-9337,6075,93,6090,4584,4518])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,10,12,13,14,18,33,34]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 25770096120 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-1642,3509,-1977,2267,4459,4280,-6528]), (1,![1197,-5302,3849,-2868,-1666,-1155,6955]), (1,![4144,2618,7696,9056,-3677,5876,-2969]), (1,![-8869,-7258,4692,2140,7986,6766,411])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,13,14,18,19,33,34]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 25770620400 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-5998,-8803,4923,761,5521,2445,3879]), (1,![-7595,136,-8227,-1347,6420,-2685,-4112]), (1,![2113,4696,2508,8839,1539,7205,-6933]), (1,![1355,-629,-1325,-4409,-5088,-5904,4465])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,11,12,14,18,19,33,34]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 25770614256 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![-3635,-5672,-2083,-4418,6030,-927,3573]), (1,![550,-7295,1028,-6901,6452,2907,7371]), (1,![-6713,-3159,1882,5339,2923,3898,-3578]), (1,![-6433,2144,-9540,-2078,3665,-8687,-4479])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,10,11,12,13,15,16,18,29,33,34,35]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

def face76 : Ticket ledger :=
  PaidTree.finishCover rows76_0 60666789219 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-1586,-2364,-2743,-4255,4594,-1213,1592]), (1,![-3528,6984,-1360,7884,-3093,126,-9490]), (1,![-5748,1623,-8835,-3089,1499,-7925,-2440]), (1,![7207,6554,-3539,-3187,-8188,-5973,1181])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,10,11,13,16,18,29,33,34]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 26307013994 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![3492,-6701,6396,-5371,4008,6837,8959]), (1,![3623,2049,-665,-1826,-2749,-2047,1071]), (1,![-3257,-1783,-7318,-7647,5114,-6719,2473]), (1,![8002,6905,2249,3050,-7085,1970,-3526])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,11,12,13,15,18,33,35]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 42949982691 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-3600,3225,-8629,-1828,-810,-7297,-3333]), (1,![-2344,1766,2801,7594,2564,6017,-6572]), (1,![8998,7703,1892,4657,-8851,596,-3765]), (1,![728,-5207,3754,-4157,3793,3187,5612])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,10,11,12,13,18,33,35]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 42949950954 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-3094,-1641,5439,7312,4109,8149,-4423]), (1,![9041,1197,6889,1124,-5181,4271,3519]), (1,![-151,1122,-3591,-3137,496,-2813,-184]), (1,![-2937,-9725,3165,-5948,7483,2721,8245])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,10,11,12,13,18,33,34,35]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

def face80 : Ticket ledger :=
  PaidTree.finishCover rows80_0 60129820010 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![6989,5341,1795,-1945,-6001,-1819,3984]), (1,![3389,7565,9406,9248,-3973,7764,-7085]), (1,![-901,-2758,2255,-95,5375,5836,-2191]), (1,![6231,2571,1783,-3263,-4389,-1522,5392])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,10,11,12,13,16,18,33,34]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 25770147155 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![-6905,-7054,-1818,-790,6421,548,19]), (1,![-6819,-4437,-4909,-1662,6866,-279,-2187]), (1,![2157,4720,2176,4363,-2530,1961,-4185]), (1,![1058,2869,8236,8805,2276,9785,-8812])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,10,11,12,13,18,33,34]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

def face82 : Ticket ledger :=
  PaidTree.finishCover rows82_0 25770081747 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-1287,-3056,5746,2706,6049,7930,-3357]), (1,![-9836,-7102,-5675,-1102,7636,-1295,-1781]), (1,![-744,1921,5665,7811,938,5946,-6373]), (1,![-998,6041,-1626,5515,-2044,-209,-6701])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,10,11,12,13,16,18,33,34]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

def face83 : Ticket ledger :=
  PaidTree.finishCover rows83_0 25770147162 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![2029,8358,1925,8602,-1598,3920,-8939]), (1,![7533,4244,5423,2496,-5871,1929,638]), (1,![-3066,-220,-8040,-3705,-3694,-8105,2937]), (1,![5448,3469,-1484,-2452,-7021,-3897,3320])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,10,11,12,13,18,33,34]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 25770081754 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint630
