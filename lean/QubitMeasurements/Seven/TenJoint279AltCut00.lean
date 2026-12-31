import QubitMeasurements.Seven.TenJoint279AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness17 : List (Row 7) := [(1,![4393,-920,5946,-544,-3420,3420,3076]), (1,![3225,1030,-5244,-5551,7946,3579,-637]), (1,![7728,9863,-2526,2380,-4256,2921,-1839]), (1,![3249,-890,-5544,-7950,-2652,-8182,9313])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,14,15,16,17,19,21,23,28,29]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 816563069 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![9360,6381,-134,-1083,-5173,2821,3380]), (1,![2534,4648,-8199,-1478,377,-1034,-1235]), (1,![70,-4235,4628,-2343,-4686,-9437,8513]), (1,![2436,-4441,-3365,-9546,7150,1375,3816])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,9,14,15,19,21,29]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 539542399 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![1903,3517,-7646,-3130,5954,4255,-3946]), (1,![627,-5522,3399,-4479,5051,4195,914]), (1,![1397,-4036,-3791,-8365,-28,-7331,8094]), (1,![9696,6390,3950,-369,-6246,3246,4248])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,12,14,15,16,17,19,20,21,27]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 138138494 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-1904,2077,788,4678,4537,8130,-8777]), (1,![-8480,-5058,2053,4777,-1157,-5257,-1596]), (1,![-4441,-6008,-6920,-6435,8809,-1279,-1226]), (1,![2171,-5830,6874,-3724,678,2149,4346])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,14,15,16,17]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 253822 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-2111,1205,-4159,334,-1564,-4741,437]), (1,![3003,4104,268,2136,6053,7928,-6653]), (1,![-9221,-8286,5630,2264,4452,671,-3505]), (1,![1218,-3609,-7136,-9496,6409,-3769,6576])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,13,16,18,21,23,27,29]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 681910653 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![-551,-3031,-7191,-8944,4659,-6931,6580]), (1,![-6308,-4446,2869,2709,7555,4403,-7238]), (1,![-2691,-5758,4105,-1675,3044,1073,1377]), (1,![-7256,-6154,4815,3137,-3454,-5604,1547])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,8,9,13,16,17,18,21,22,23,27,28,29]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 954671933 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![3440,3511,871,1041,-1082,2842,-782]), (1,![5811,1616,-1077,-4394,6178,6333,-974]), (1,![570,3988,8259,8804,-3548,6549,-7404]), (1,![7352,8315,-5463,-1444,-6932,-2985,6603])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,8,13,17,21,23,27,29]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 681713983 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![7094,2101,-4881,-6148,5687,3774,1726]), (1,![-1420,-37,8372,6075,2841,8912,-8427]), (1,![-6636,-6994,-1358,-2610,7546,-1109,-1598]), (1,![-1897,-6830,2054,-4297,1622,-2254,4840])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,16,17,19,21,23,24,26,27,28,29,31,36]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

theorem check16_1 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,88,119,120,125,126,127,155,156]) witness16 := by
  decide +kernel

def rows16_1 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_1

def face16 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows16_0 rows16_1) 137015778799513061631403467416781506666029580671 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![5782,2222,14,-2741,-3014,3125,3482]), (1,![2016,-251,-8589,-7704,2536,-7973,7752]), (1,![-7898,-9413,2937,-1939,8496,-1906,777]), (1,![305,2526,4194,5417,-3505,4798,-5211])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,13,21,23,24,26,27,29,30,41,42,44,46,49,50,88]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

theorem check10_1 :
    Thirteen.Loss.Test (select ledger ![123,124,126,127,130,131]) witness10 := by
  decide +kernel

def rows10_1 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_1

def face10 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows10_0 rows10_1) 4370501650141112875117540742680197210199 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![-6255,-2494,1939,3106,-5880,-4840,569]), (1,![2077,6519,5937,8415,-3238,6303,-8286]), (1,![-5739,-1666,3131,4280,-3985,-2125,-2176]), (1,![-4859,-6963,7153,1097,6247,5684,-5125])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,13,21,23,24,27,28,29,30,31,37]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 141626974327 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![-7254,-6675,8628,4476,2450,4008,-5001]), (1,![550,5798,4723,8804,-6819,2991,-6018]), (1,![-6833,-4119,-1745,-125,-788,-6391,1381]), (1,![-608,-2200,420,-1557,-6845,-5842,6071])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,13,16,17,22,23,28]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 281223549 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![678,1120,-7093,-3674,-371,-5325,3207]), (1,![-5303,-5464,-1734,-2327,9603,2657,-5203]), (1,![8439,6957,-4645,-3105,-2038,2683,2510]), (1,![441,4524,5009,8451,-1866,7574,-7505])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,8,9,15,16,17,18,19,28,29]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 806323007 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![6300,5320,7854,5148,-7473,4882,468]), (1,![3136,8413,-5701,887,2186,3533,-4585]), (1,![740,-943,1866,-246,6130,7785,-4286]), (1,![-7064,-102,1520,8522,1330,1749,-7770])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,9,12,16,17,18,19,27]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 135205756 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-2154,-2901,1386,617,-6247,-7599,5467]), (1,![5949,7104,8518,6446,-6737,5454,-854]), (1,![-2546,-6318,4889,478,3538,3484,-2012]), (1,![7312,-1082,1268,-7604,-1747,-593,8082])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,12,16,17,23]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 8592894 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![-7013,-8254,-7584,-6765,5860,-7869,2222]), (1,![-5405,796,-569,6083,4891,4221,-7849]), (1,![-208,4405,-6358,-2266,3708,-650,-2000]), (1,![-4640,-3437,1307,3475,5289,4453,-5426])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,16,17,18,23,31]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

def face26 : Ticket ledger :=
  PaidTree.finishCover rows26_0 2156339196 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-3220,-306,7609,7891,-980,4173,-5750]), (1,![-7772,-4033,-5670,566,8167,-139,-6474]), (1,![-4803,-8652,-2305,-4667,633,-7319,4965]), (1,![2480,-2959,2147,-3951,5650,5383,-590])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,12,16,17,18,23,31]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 2156335614 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-4899,-5305,-5888,-4153,5861,-3464,-806]), (1,![6234,1971,2083,-3551,4071,6938,-746]), (1,![-779,1756,6884,8120,-1748,5210,-6636]), (1,![6042,8054,-3685,-2047,-6782,-3565,7398])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,13,16,17,18,23,25,33]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 8632345022 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![6199,7182,-5907,-6159,1509,-606,3631]), (1,![-997,-3190,-1417,-2832,8519,2952,-2498]), (1,![1032,4899,4897,7336,2439,7829,-8787]), (1,![7713,3772,6253,460,-4380,5441,1827])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,13,16,17,18,25,31,33]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 10771440060 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-8752,-3549,-2244,3383,-2697,-6434,-877]), (1,![-3290,-362,-6169,-1834,6753,-440,-3240]), (1,![-2100,428,7354,7398,2643,7630,-9299]), (1,![2853,9331,1674,5518,-6333,416,-1496])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,16,17,28,31,32]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 6711083518 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![-9189,-3581,-3189,2967,1600,-4202,-3935]), (1,![-3408,-8170,3621,-1003,5586,3004,-2568]), (1,![1776,-199,-4066,-4595,8131,3076,-1829]), (1,![881,4514,7757,8310,-311,7990,-8634])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,16,17,18,28,31,32]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 6711345598 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![2592,-451,-3241,-5295,249,-2217,5570]), (1,![-9400,-9555,-971,-1892,9793,-5290,97]), (1,![1877,-650,-8309,-8127,1994,-7138,8111]), (1,![-1175,2837,-4416,1522,-215,-4016,-1774])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,13,16,17,18,21,24,26,28,29,30,31,32,34,35]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![37,42,43,44,46,49,50,88,119,120,121,123,124,125,126,127,130,131,133,136]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

theorem check38_2 :
    Thirteen.Loss.Test (select ledger ![142,143,144,145,147,148,150,153,155,156,160]) witness38 := by
  decide +kernel

def rows38_2 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_2

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 (PaidTree.union rows38_1 rows38_2)) 1611981593163298847728737341748058841469923303774 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![5375,-447,-3459,-7424,5129,1273,4393]), (1,![-4953,-3749,429,1389,-2745,-3832,1075]), (1,![-4047,-6194,6576,2859,7012,6537,-7788]), (1,![5494,6881,6678,5896,-4120,6398,-4345])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,8,13,16,17,18,21,28,29,31,32,35,36,37,39,42]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![44,45,49,88,120,123,125,133,136,137,158,160,161,162]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 rows42_1) 10595887142929438041554976843691615893382381379902 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![1874,-5744,6838,-6376,7370,4768,737]), (1,![-3929,-1510,3367,4598,5318,3514,-7284]), (1,![-7149,-3936,-1381,3159,4082,-1671,-4854]), (1,![-5469,-7016,-6323,-5311,847,-7881,4776])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,13,16,17,28,31,32,35,36]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 109790306682 (by decide +kernel)

def witness247 : List (Row 7) := [(1,![-1884,-4011,-7880,-7973,-97,-9439,8793]), (1,![-9482,-6183,4461,4213,1430,-20,-4373]), (1,![-723,-4716,-560,-4315,9355,3251,-30]), (1,![2449,4840,-4203,-183,3227,562,-1880])]

theorem check247_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,13,21,24,26,28,29,31,36,37,43,44,45,46,49,88,119]) witness247 := by
  decide +kernel

def rows247_0 : PaidTree.Certified ledger witness247 :=
  PaidTree.certify check247_0

theorem check247_1 :
    Thirteen.Loss.Test (select ledger ![120,123,124,126,133,147,150,153,156,157,163]) witness247 := by
  decide +kernel

def rows247_1 : PaidTree.Certified ledger witness247 :=
  PaidTree.certify check247_1

def face247 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows247_0 rows247_1) 11979068301850711173800416713798494076433384611956 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![3457,7569,4242,7968,-3220,6736,-7159]), (1,![-8594,-4598,2119,4034,274,-2690,-3155]), (1,![3198,4523,-8763,-4331,2353,-3562,2234]), (1,![-1986,-1042,846,1211,9165,5889,-5812])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,13,16,17,21,28,31,36]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 71137698172 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-6475,393,-619,5281,-1477,-2605,-4517]), (1,![-4775,-4154,1228,1439,-8149,-5981,3614]), (1,![-4886,-8278,-4907,-6070,5150,-4598,3956]), (1,![-3374,-3748,8603,5760,2205,6024,-7132])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,13,16,21,28,29,31,32,36,37,38,66,77,78]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 453420969332269064986996 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![5366,5666,5183,3794,2560,9308,-7500]), (1,![5476,5256,-8243,-4165,1796,-889,3088]), (1,![-2933,-5645,1384,-1985,7162,2547,-3202]), (1,![5709,-2896,-1803,-8018,6237,2463,4892])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,13,21,23,28,29,31,38,39,78]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 302231454904484890681718 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-3270,7554,-1992,6332,-8231,-4587,-1052]), (1,![1404,1474,8562,5568,-26,6959,-7831]), (1,![9315,6260,-3625,-4187,5499,4281,629]), (1,![735,-1244,-3093,-3369,-1412,-3492,6095])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,13,21,28,29,31,32,38,39,42,44,45,46,49,66,78]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

theorem check47_1 :
    Thirteen.Loss.Test (select ledger ![83,88,123,125,133,136,137,161,162]) witness47 := by
  decide +kernel

def rows47_1 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_1

def face47 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows47_0 rows47_1) 8769010096264480165804595860635157179140818346102 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![624,920,-7827,-7567,711,-6596,5151]), (1,![2509,7961,809,5301,-6803,-1067,-98]), (1,![-6213,-5979,624,2498,-3583,-7418,2652]), (1,![7395,90,6138,-2896,-6353,554,8149])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,16,17,18,23,25,31,33]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 10779820988 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![2329,-5325,6592,-7350,4600,5774,2184]), (1,![-6097,264,-7351,4149,6847,1548,-9313]), (1,![-3505,-5587,-909,-4838,5434,-512,-198]), (1,![6715,6351,-1289,-2310,1553,7999,-2905])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,40,42,43,44,45,46,47,48,50,51,54,55,56]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 130038140705447424 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![1319,-6935,9255,-8810,2047,1380,7144]), (1,![-3257,14,-3133,3375,-7973,-9295,5320]), (1,![-9192,-6451,-907,2812,5532,-3277,-4322]), (1,![-1773,-3206,1919,-1753,1267,-972,1399])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,8,13,17,23,38,40,42,43,44,45,46,47,48,49,50,51,52]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

theorem check54_1 :
    Thirteen.Loss.Test (select ledger ![53,54,55,68,75,78,86,87]) witness54 := by
  decide +kernel

def rows54_1 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_1

def face54 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows54_0 rows54_1) 232454062972735165741277490 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![-3834,-5218,-1615,-5726,7242,547,-1204]), (1,![103,-2250,3773,102,5863,7294,-3954]), (1,![-7210,-7461,2204,2142,-511,-6426,2558]), (1,![5770,-3468,8848,-7911,-3592,2275,8738])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![9,40,43,44,45,46,47,48,49,50,51,52,53,54,55]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 72049897456534016 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-7950,-7829,6549,1414,-291,-7240,3321]), (1,![5415,1565,2860,-2708,-7405,-3344,8531]), (1,![1396,2010,-1850,469,-909,419,-554]), (1,![2348,-5674,6745,-9509,6650,6017,3983])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![9,40,41,42,43,44,45,46,48,49,50,51,52,55,56]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 116951753311650304 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![-5976,-1864,2371,4609,343,178,-6076]), (1,![-5015,-1552,-1897,1231,-4831,-8815,4219]), (1,![1264,9535,-7110,4570,-1900,-375,-6725]), (1,![6125,1780,-6341,-7506,8539,4701,-192])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,13,15,16,17,18,21,23,24,27,29,57,72,73,77]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

theorem check62_1 :
    Thirteen.Loss.Test (select ledger ![81]) witness62 := by
  decide +kernel

def rows62_1 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_1

def face62 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows62_0 rows62_1) 2583134610244884706599285 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![-2997,-2591,-2578,-1374,1741,-2873,162]), (1,![-219,-4611,4981,-2162,6103,6030,-4040]), (1,![9258,1198,-5902,-9021,7694,5683,3229]), (1,![-2289,-8401,5805,-3471,-701,-4803,8556])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,8,15,21,23,24,27,29,57]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 144115188774240631 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![5125,5894,-6174,-1482,258,1356,-3150]), (1,![-7541,-5936,-4143,-9620,7462,-5939,2747]), (1,![791,35,2187,2009,-2594,-181,1256]), (1,![4027,5478,-6318,-1101,6124,7927,-8997])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,9,12,13,15,21,23,24,27,40,41,42,43,45,46,48]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

theorem check167_1 :
    Thirteen.Loss.Test (select ledger ![49,50,51,57,60,61,88]) witness167 := by
  decide +kernel

def rows167_1 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_1

def face167 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows167_0 rows167_1) 309485013428568941224047207 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![-1220,849,-2858,27,-135,-2057,-120]), (1,![-3065,-9541,4222,-4415,1436,-2711,6526]), (1,![8837,1692,-7175,-8774,7237,2839,4706]), (1,![-3317,2316,-4744,1869,-6747,-8963,5936])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,13,15,21,23,24,27,29,61,77]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

def face157 : Ticket ledger :=
  PaidTree.finishCover rows157_0 151118033294838558924919 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![-1109,243,-3131,-775,-3348,-7217,5359]), (1,![-5474,5431,-4719,6654,-2095,-2472,-8076]), (1,![7221,3580,-8009,-6709,8011,6458,-2428]), (1,![4079,7590,-1940,3176,-4495,289,-385])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,15,21,23,27,29,57,59,61,77]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

def face67 : Ticket ledger :=
  PaidTree.finishCover rows67_0 151118753870778921418871 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![-3060,2628,640,5786,-5728,-3240,-3118]), (1,![-2488,1111,-4523,-1058,2005,-4390,-3201]), (1,![2221,-7977,5931,-5616,4559,5660,8576]), (1,![-8916,-5310,6629,5817,-6509,-6178,2543])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,13,15,21,23,27,59,61,62,102,103,104,106,108,110,166]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

theorem check68_1 :
    Thirteen.Loss.Test (select ledger ![167,171,174,177,182,183]) witness68 := by
  decide +kernel

def rows68_1 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_1

def face68 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows68_0 rows68_1) 18608727439492553143545322347145520044568127201043587159 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![-735,78,-69,536,1160,1067,-2711]), (1,![575,-9314,6067,-5536,5035,3640,3463]), (1,![9779,3203,-6940,-7807,8159,4915,1327]), (1,![-1866,-1721,-3874,-2847,-2593,-7838,8881])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,13,15,21,23,27,29,61,62,77]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

def face158 : Ticket ledger :=
  PaidTree.finishCover rows158_0 151122644980856969535607 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-2869,175,2211,4190,-5678,-3969,954]), (1,![-5546,-7530,8624,2290,-1117,145,763]), (1,![7491,1477,-1960,-6100,8092,9166,-1764]), (1,![2208,-6408,4108,-6322,1003,-439,9766])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,13,15,16,17,18,21,23,28,57,59,77,79]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 755579357835083892892533 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![8814,7438,-4288,-2957,3690,8057,-2606]), (1,![3851,-6622,4294,-7962,4454,3532,6213]), (1,![1241,-273,6427,2836,-8148,-2915,5435]), (1,![2431,854,-4674,-4451,-387,-3754,5005])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,15,16,18,19,21,27,57]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 144115188213056373 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-466,-1211,6861,3021,-1476,3342,-1136]), (1,![-2916,-6791,7248,-766,-4502,-7551,8197]), (1,![-3093,5559,381,9009,-8348,-5120,-2663]), (1,![9038,4635,-471,-3018,-2800,2361,4940])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,8,9,14,15,19,20,21,27,57]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 144115188213793655 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-8071,3715,-4798,8543,-2566,-5428,-6695]), (1,![165,-14,-2645,-2033,30,-2445,1922]), (1,![-2305,-4489,8299,3935,-8944,-7251,7147]), (1,![-5432,-8125,-1039,-2718,3660,-3458,612])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,9,12,15,16,17,18,19,21,22,27,57]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 144115188217385844 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-1474,3140,-6563,735,6608,6813,-8747]), (1,![455,6286,-6312,2173,-687,-106,-3367]), (1,![5529,-2601,-2195,-9710,6333,4886,3026]), (1,![8187,6621,3501,657,-3967,5448,1728])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,9,12,15,19,21,27,57]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 144115188212732790 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![1258,-4751,-3481,-8697,4954,-2237,5666]), (1,![-6516,-1777,-3022,1840,5680,1095,-7265]), (1,![-2299,-7809,8231,-1463,1705,1906,2466]), (1,![-7117,-3643,3313,4337,-6346,-9494,3001])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,14,15,16,20,21,57]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

def face76 : Ticket ledger :=
  PaidTree.finishCover rows76_0 144115188079117173 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![6673,-1675,4134,-7242,-1456,2907,7239]), (1,![1943,-244,5662,2019,-6305,193,2733]), (1,![3866,1172,-3818,-6569,6537,4279,420]), (1,![6061,9785,-6021,547,3921,8555,-6319])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,12,14,15,16,57,63]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 9367487224930751349 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-2827,-1478,7510,6419,-8329,-5399,3318]), (1,![7795,-2554,5680,-6539,-1322,1965,8493]), (1,![-606,2113,-3309,466,-4112,-6571,3253]), (1,![5555,9317,601,3975,-3456,4877,-2501])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,9,10,11,12,14,15,16,17,20,21,22,23,27,57]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

theorem check83_1 :
    Thirteen.Loss.Test (select ledger ![63,65]) witness83 := by
  decide +kernel

def rows83_1 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_1

def face83 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows83_0 rows83_1) 46260975372499935094 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![1524,-254,-2631,-3132,7897,7599,-7558]), (1,![-3813,6753,-4509,7781,-4806,-2903,-6267]), (1,![-1285,-1018,7612,4397,-3707,1018,-270]), (1,![9026,7299,-3845,-3209,883,5725,1872])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,8,15,17,21,23,24,27,29,57,64,73]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 9463323825001774350646 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-8969,-4618,6847,7279,-7063,-7103,770]), (1,![770,2625,3250,4186,-1618,4553,-5144]), (1,![-3460,-5384,2218,-1265,5776,3616,-6940]), (1,![2641,-6540,6133,-5281,3758,3965,4976])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,15,17,21,23,24,27,29,67]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 147573952590374936630 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![-6844,723,1868,7415,-5492,-4120,-5419]), (1,![1342,6846,-3083,4410,-2778,1592,-5576]), (1,![1905,-3301,3052,-3149,6842,8376,-6213]), (1,![6907,6456,-8813,-3954,3909,3210,-958])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,15,21,23,24,27,29,60,67]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 148726874094981652534 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-7925,-8326,9237,3378,-3711,-4034,2529]), (1,![-5638,5177,-2566,8125,-7718,-7329,-3194]), (1,![-2177,254,2808,3800,-272,3546,-8024]), (1,![-805,1946,417,2847,-5154,-4173,4359])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,15,21,23,27,29,57,60,67]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 148870989283040731190 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![3718,-3127,4402,-6143,5325,5752,-49]), (1,![6573,8391,-1547,5286,-1199,5370,-6194]), (1,![-6475,-3900,-2882,-2164,373,-5998,2594]), (1,![-1011,2140,-8361,-5442,8369,1443,-7408])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,8,13,15,16,17,18,21,23,24,27,28,29,32,38,57,59]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

theorem check113_1 :
    Thirteen.Loss.Test (select ledger ![60,61,66,69,70,71,72,73,77,79,80,81]) witness113 := by
  decide +kernel

def rows113_1 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_1

def face113 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows113_0 rows113_1) 4400733232541179811701094 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![-6298,-4874,3230,1842,-2158,-4122,2345]), (1,![-2817,-3145,7759,6033,-7319,167,4105]), (1,![4648,1251,-339,-2000,1855,4056,495]), (1,![5547,-8048,5407,-7496,6189,8155,8797])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,13,15,16,17,18,21,23,27,28,29,32,57,59,61,62,69]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

theorem check99_1 :
    Thirteen.Loss.Test (select ledger ![70,71,72,73,74,77,79,82,84,101,103,104,106,108,110,164,166,167,169,170]) witness99 := by
  decide +kernel

def rows99_1 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_1

theorem check99_2 :
    Thirteen.Loss.Test (select ledger ![171,173,174,177,178,179,181,182,183,184,185,187,188]) witness99 := by
  decide +kernel

def rows99_2 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_2

def face99 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows99_0 (PaidTree.union rows99_1 rows99_2)) 684875404702891886632871666570476195911909404502017941590 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![5841,636,-3507,-8073,8046,7206,-1273]), (1,![-5513,497,-5676,2346,5387,1639,-8813]), (1,![-509,9044,-3820,5202,-1968,337,-4545]), (1,![5933,4188,6393,1500,-1532,6727,-163])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,11,12,16,17,23,27,57]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 144115188218666486 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![8478,-1666,5603,-6368,819,6855,4549]), (1,![-3883,-1926,-6557,-3505,9513,2980,-5881]), (1,![-2290,-1789,4755,6054,-2503,733,-1632]), (1,![2790,9502,-1727,3239,1596,6601,-6484])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,10,11,12,16,17,18,23,27,57]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 144115188218929140 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-1781,-9845,7064,86,-5793,-3035,7347]), (1,![4709,795,-125,-4694,7204,7504,-2433]), (1,![1703,-1360,-4069,-7929,3398,-1801,3993]), (1,![-8470,756,-5789,3882,1725,-5586,-4912])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,13,16,17,18,24,57,66]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 73931091482931307508 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![2038,3343,5561,6541,-5796,2316,-814]), (1,![-6891,-3597,716,5387,-7467,-9131,3629]), (1,![5789,-5291,6837,-4417,-2627,2143,8624]), (1,![-3851,-6919,4669,2945,1932,2579,-3431])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,9,13,16,17,18,24,57,58,66]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

def face104 : Ticket ledger :=
  PaidTree.finishCover rows104_0 74219321859083018932 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![4093,1829,3031,-999,3519,8203,-3560]), (1,![4628,8540,-5337,-3626,2869,3653,-1893]), (1,![-1396,4755,2879,8274,-8252,-3527,885]), (1,![7737,-1043,7350,-4168,-3357,2627,9107])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,16,17,18,23,24,57,58,66]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 74219321859091399604 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![1144,7439,-3334,2134,-2809,-1523,-621]), (1,![-5664,-5083,1808,3466,-7142,-9392,5060]), (1,![-8062,1048,-7974,3215,4152,-2715,-7753]), (1,![-1264,4209,4691,8549,-4883,1443,-3727])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,16,17,18,21,23,27,38,57,67]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 147718068052775338484 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
