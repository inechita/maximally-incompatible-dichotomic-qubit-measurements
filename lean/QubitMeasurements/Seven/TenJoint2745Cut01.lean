import QubitMeasurements.Seven.TenJoint2745Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness58 : List (Row 7) := [(1,![8099,4358,220,4146,-735,1755,8291]), (1,![-3818,5902,-7413,-9052,4615,2661,1144]), (1,![-2894,-4932,-6173,679,8318,-5978,3182]), (1,![3380,4671,-2619,-603,-2988,-7352,-4447])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,9,10,11,12,13,14,15,16,17,32,34,36,40,46,49,50]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

theorem check58_1 :
    Thirteen.Loss.Test (select ledger ![51,52,61]) witness58 := by
  decide +kernel

def rows58_1 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_1

def face58 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows58_0 rows58_1) 2314358816965394129 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-1355,-7251,-2253,4225,3712,-9360,-2980]), (1,![3874,-3676,8889,6175,-6684,-126,-2084]), (1,![8207,994,3937,6587,-1022,2956,8565]), (1,![3974,5734,605,-763,-6361,-1896,-3661])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,9,10,11,12,13,14,15,34,40,46,49,50,68,69]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 885445475873354481307 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![7942,7069,-1576,2846,-2233,-1901,5722]), (1,![-3724,-2875,-7201,-1614,9025,-4542,3395]), (1,![-1798,5223,-6123,-5853,1308,-3860,-4759]), (1,![4449,-3801,2851,7416,-3436,-7799,-5748])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,9,10,11,12,14,15,17,34,36,40,46,49,53]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 9641703363501653 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![97,-5630,7810,4209,-6146,837,-7632]), (1,![5055,-3353,1454,7798,-666,-6316,330]), (1,![-2399,-4445,3767,791,1232,7239,5500]), (1,![8284,6105,4757,4558,-7759,2643,3364])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,9,10,11,12,13,14,15,16,17,32,34,36,40,49,53]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 9571338914365013 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![-900,-1453,-2416,319,6231,2243,7797]), (1,![-9008,-5765,3024,-4484,1685,6322,-6003]), (1,![-648,7943,-4941,-8234,231,4167,1219]), (1,![-4193,-1235,-7783,-3456,7632,-6133,-1279])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,9,10,11,12,14,17,40,46,49,51]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 2886218023067349 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-4564,4556,-9395,-8576,7011,2208,3025]), (1,![6137,6801,1744,158,-4057,7484,4298]), (1,![4009,5717,2917,-838,-5396,6126,121]), (1,![-5040,514,381,-5068,-2287,-1247,-8504])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,9,10,11,12,13,14,17,18,32,46,48,49]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 914797969702611 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![-1123,-5631,6291,2859,-525,6510,2751]), (1,![9182,6713,2160,7600,-3175,-59,6457]), (1,![-541,-4801,-3534,2655,7510,-476,5750]), (1,![-3754,372,6575,-5194,-5763,7573,-4200])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,10,11,12,13,14,15,16,32,49]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

def face62 : Ticket ledger :=
  PaidTree.finishCover rows62_0 562954248519636 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![4031,7489,-134,-2905,-5992,83,-1724]), (1,![-8078,-4050,584,-6247,-275,698,-8644]), (1,![687,-4908,9978,6303,-6564,6245,-1761]), (1,![-4241,-1838,-178,-3573,4571,7776,4378])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,8,9,10,12,13,14,15,16,29,32,49]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 562954785388497 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![7093,1315,1685,6093,-3918,-4988,351]), (1,![-2028,-6568,924,2238,3883,807,3262]), (1,![6659,2568,8531,5046,-6750,4504,4193]), (1,![1078,-6963,4847,5688,-4895,-7358,-8462])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,9,10,11,12,13,14,15,16,17,18,19,34,35,39,40]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

theorem check65_1 :
    Thirteen.Loss.Test (select ledger ![41,48,49,50,54]) witness65 := by
  decide +kernel

def rows65_1 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_1

def face65 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows65_0 rows65_1) 19988623177809455 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![-3796,2304,-9101,-4957,8890,697,3163]), (1,![8391,5448,1521,4963,-4142,-1683,3416]), (1,![-2164,-3631,-2614,-85,-1929,-8863,-8789]), (1,![-3236,7196,-2828,-7124,225,4253,-1016])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,10,11,12,13,14,15,16,17,18,19,41,50,54]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 19142497440627887 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![4159,8381,3079,-1530,-6840,2814,-1776]), (1,![2681,-2714,2934,4446,-4718,-8004,-5282]), (1,![990,4711,-4108,-2391,3439,4447,5625]), (1,![8631,-395,8061,8494,-4368,2864,6104])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,9,10,11,12,13,14,15,16,17,18,30,33,34,39,41]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

theorem check70_1 :
    Thirteen.Loss.Test (select ledger ![47,48,49,50,54,61]) witness70 := by
  decide +kernel

def rows70_1 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_1

def face70 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows70_0 rows70_1) 2325971245671644843 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-5474,3741,-7180,-8793,6682,8317,3032]), (1,![7103,6972,269,3751,-526,4790,9183]), (1,![-688,1938,-4753,-2247,3679,519,2536]), (1,![4366,5797,5073,1876,-6442,2753,-97])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,9,10,11,12,13,14,17,18,19,41,48,50,54]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 19423972417240814 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![8187,-2207,9854,9433,-8101,-2893,-310]), (1,![4544,8886,1678,-798,-5101,3632,734]), (1,![-3241,79,207,-3011,-2719,-3847,-8050]), (1,![1332,4014,-33,-1129,956,7975,5876])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,9,10,11,12,13,14,16,17,18,19,41,48,50,54]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

def face69 : Ticket ledger :=
  PaidTree.finishCover rows69_0 19423972417306283 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![9164,1414,6622,9361,-6190,-591,4654]), (1,![-3861,-8659,4610,1219,1933,6508,2000]), (1,![1024,1423,4955,803,-6002,2127,-3077]), (1,![-142,4577,-3210,-3193,4677,7262,8051])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,7,9,10,11,12,13,14,15,16,17,18,34,36,39,48,50]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 1408010539237037 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![6553,1555,5753,6985,-7888,-5290,-1582]), (1,![1461,-3652,5534,4320,-5666,-5567,-5451]), (1,![-7251,-5706,-1521,-4909,2233,-4084,-8229]), (1,![-1520,-7186,5825,2899,-805,4929,153])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,9,10,11,12,13,14,18,41,48,50,54]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 19423972416585445 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-3608,-6276,-2069,-315,2904,-6356,-3053]), (1,![-5078,1016,-6048,-6447,5115,-487,-1081]), (1,![7683,2547,1569,6874,-3200,-4671,2836]), (1,![1459,7283,-7526,-3325,7425,6124,9024])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,11,13,14,18,48,50,54,56,57]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 235594555507108071 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![-7724,-7140,-4815,-3926,7112,-4702,-3149]), (1,![433,6411,-6563,-3751,4961,6900,7691]), (1,![-5700,1882,-5571,-7283,4842,4804,42]), (1,![-2760,2085,-1632,-4177,-1153,-2677,-5557])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,9,10,11,12,13,14,17,19,48,50,54,58]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

def face140 : Ticket ledger :=
  PaidTree.finishCover rows140_0 307652149545434859 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![2454,9981,2530,-2464,-3358,6525,3373]), (1,![7446,104,8735,7326,-5494,1003,3525]), (1,![4342,-518,1585,4517,1170,802,5737]), (1,![4431,-248,3839,4453,-7559,-7465,-6575])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,7,9,10,11,12,13,14,15,34,40,49,50]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 1689966551826086 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![-4460,1593,-600,-5150,-2199,-703,-7265]), (1,![1043,4336,-3104,-1440,62,-1703,-332]), (1,![3795,8867,2784,-820,-2413,8609,6042]), (1,![-8036,18,-9067,-8408,9450,4739,3250])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,9,10,11,12,13,14,15,16,47,49,59]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

def face82 : Ticket ledger :=
  PaidTree.finishCover rows82_0 577164439745330790 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![1241,9161,-2318,-4726,1580,5471,5021]), (1,![-4229,1606,-2142,-4729,-2954,-4696,-8570]), (1,![-8481,-413,-3561,-7405,4651,3231,94]), (1,![-2934,-3644,-8793,-657,8191,-6126,1137])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,10,11,12,13,14,15,17,33,34,35,36,37,40,49,60]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

theorem check85_1 :
    Thirteen.Loss.Test (select ledger ![64]) witness85 := by
  decide +kernel

def rows85_1 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_1

def face85 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows85_0 rows85_1) 19600229894069615834 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-484,6381,-6270,-4331,3788,730,2696]), (1,![1495,5885,-320,-1874,2971,6976,8769]), (1,![9479,4240,7677,7633,-8615,-598,913]), (1,![-2762,2574,1264,-4409,1601,7100,3867])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,8,10,11,12,13,14,15,17,34,36,41]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 2284922797414 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-2125,4054,3932,-4100,-1423,8465,2347]), (1,![7506,5670,1850,4611,569,4131,8980]), (1,![6158,-2948,8628,7537,-9850,-3314,-3700]), (1,![-1089,-6533,2578,2255,769,498,349])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,7,8,10,11,12,13,14,15,17,33,36,41,62]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 4611688294760250854 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![2528,2510,-3998,969,6454,2833,7985]), (1,![5306,-4778,6405,8208,-3374,-657,1149]), (1,![6216,8400,6007,1277,-4653,7739,5038]), (1,![-5175,518,-2620,-5480,5026,5622,3082])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,10,11,12,13,14,15,17,33,34,36,41,62]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 4611688311940120034 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-7372,-1416,-5151,-7961,2732,-1490,-6729]), (1,![-138,-5819,8475,4376,-5761,1510,-2438]), (1,![4078,1179,-806,4153,-6864,-9762,-6530]), (1,![5381,7918,-978,439,-3492,-406,2472])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,7,8,10,11,12,13,14,15,17,34,36,50]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 1125985806384549 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![1265,4441,4284,-721,-4688,2635,-1204]), (1,![7136,1179,3668,7171,-4488,-3496,-216]), (1,![-1720,-8748,-8147,2153,6370,-8943,-1988]), (1,![6669,1524,-1334,6587,4152,900,9720])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,10,11,12,13,14,15,33,34,37]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 163208822230 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![2885,5918,-4704,-306,5785,1139,7491]), (1,![-6364,-6831,-6535,-2699,6008,-5194,-3567]), (1,![-6823,4135,-4565,-9241,5494,3707,2420]), (1,![-2136,1084,3781,-2679,440,7612,5026])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,10,11,12,13,14,15,18,33,34,35,36,37]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

def face91 : Ticket ledger :=
  PaidTree.finishCover rows91_0 266288299350 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-4780,3244,-5226,-6558,8385,4428,6672]), (1,![-2705,-9084,-2714,1697,290,-7096,-6692]), (1,![3131,-55,8077,3411,-5391,4965,1857]), (1,![7744,2633,-85,6514,-695,-2309,2682])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,8,10,11,12,13,14,15,18,33,34,35,36]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 128849345894 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![-4178,-7361,5924,270,-6349,-1490,-7488]), (1,![-6963,4142,-4596,-9614,6230,6923,1690]), (1,![-3727,-3036,-4445,-1945,4086,-2937,-2216]), (1,![-4471,-4383,-4883,-1872,1960,-6403,-6006])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,10,11,12,13,14,15,33,36,49,62]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 4612249045690285540 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-904,7349,749,-4578,-1647,5352,606]), (1,![4342,6374,-5017,923,319,-5999,-187]), (1,![-8924,-1739,-7523,-8615,5967,-1861,-4195]), (1,![808,-1514,4199,1982,-7845,-5645,-9053])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,10,11,12,13,14,15,33,34,36,49,62]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 4612249062870154468 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![4657,458,4160,4941,-5207,-484,-2765]), (1,![7756,1286,7272,7229,-8175,579,-3278]), (1,![4004,9284,4304,-4380,567,9881,8937]), (1,![-1445,-3450,3353,2026,-2385,1328,-1305])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,10,11,12,13,14,15,35,36]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 103079280506 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![-171,-8744,-5181,5094,6637,-6677,928]), (1,![-9145,1655,-6620,-8551,5670,2257,-2271]), (1,![1446,678,-126,802,-4006,-3900,-6838]), (1,![3745,4497,5405,337,-2772,5919,6864])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,9,10,11,12,13,14,15,35,38,46,68,69]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 885443786216040365726 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![2984,4939,1984,-287,-6501,147,-4021]), (1,![-977,8582,-1004,-5765,-2366,6173,1457]), (1,![3347,-1367,8667,3812,-4346,6892,8774]), (1,![-8883,-234,-4461,-7219,5764,3788,-2162])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,9,10,11,12,13,14,38,46,68,78]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 302526602879480268619423 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![-5225,-2509,3688,-2888,904,8607,3843]), (1,![-2643,-9221,-1774,2979,6524,-3635,1583]), (1,![2241,-1849,3710,3309,-5295,-2798,-5813]), (1,![7788,-2283,8333,8473,-5343,2200,6992])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,9,10,11,12,13,14,15,35,36,38,46,68,69]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 885443786284759842461 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![-5856,5241,-5135,-8740,1822,2555,-3368]), (1,![7044,8041,6731,2753,-7426,5227,2707]), (1,![-691,2645,-5006,-2326,6416,5392,9010]), (1,![-3948,-921,1795,-3256,582,6086,325])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,30,34]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

theorem check104_1 :
    Thirteen.Loss.Test (select ledger ![35,68,69,73]) witness104 := by
  decide +kernel

def rows104_1 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_1

def face104 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows104_0 rows104_1) 10330176681329966448334 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![-7165,-5910,-5081,-2632,7889,-5388,-4782]), (1,![6587,1559,-2759,5093,1380,-7882,6228]), (1,![-2269,4234,-7370,-6212,5926,1755,6186]), (1,![-301,-6684,3496,5339,836,-2393,-181])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,9,10,11,12,14,17,21,63,69]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 599519182395562679967 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-1030,-5755,-2430,3575,4332,-9631,-2286]), (1,![6232,-2230,8581,9067,-8316,-2006,-3880]), (1,![-7710,-7534,2213,-1798,1698,1165,-7781]), (1,![774,2259,-3939,-1315,3026,-1346,4374])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,9,10,11,12,14,17,18,19,20,21,68,69,75,79]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 643127285385809811627615 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![2908,-2918,6085,5038,-2295,4089,5794]), (1,![3301,-3138,7532,5793,-6975,-2252,-6338]), (1,![8677,3630,187,5244,-2530,-4400,5120]), (1,![-2305,-8272,-2484,3677,6296,-7668,56])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,10,11,12,14,17,19,20,21,69]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 590295810358709477007 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![742,8992,-2005,-6632,-2712,8628,2252]), (1,![-218,-2418,7812,2193,-5800,4841,-4460]), (1,![9846,3626,3420,6845,-5237,-1347,6500]), (1,![1556,-344,4819,2078,-5616,-520,-5723])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,10,11,12,14,21,46,68,69,75,78,79]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 945358740359835847515871 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![7832,3978,5534,7974,-6327,-141,3097]), (1,![-5751,-4551,2765,-3981,-612,4382,-5533]), (1,![-245,-7447,-2747,4525,4730,-8200,1366]), (1,![-2342,-2821,7358,-208,-6097,3674,-7608])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,9,10,11,12,14,18,19,20,54,75]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 37778949877355673050844 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![2033,2816,-8595,-642,8361,-5996,5925]), (1,![-3146,-9312,2539,3154,-1722,-7180,-7522]), (1,![-5006,1883,-2720,-6284,2294,2585,-1808]), (1,![7801,1328,3499,7079,-4672,-2402,2236])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,10,11,12,14,18,19,71,75]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 40140115104391985126623 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![5802,4628,1270,2651,-3906,1346,4164]), (1,![2360,3750,-7689,-841,5901,-4991,8243]), (1,![-3144,-7936,682,3046,3400,-7511,-3733]), (1,![-7130,1225,-6225,-9107,6191,4102,-861])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,10,11,12,14,19,20,75]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 37778931862957163306719 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![778,1566,2569,-68,-1510,7825,2829]), (1,![1888,-2148,7304,3504,-7606,-4109,-8030]), (1,![3436,-7046,4763,7880,-534,-3586,2326]), (1,![-9161,-6575,-4160,-5056,6287,-2995,-4696])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,7,9,10,11,12,13,14,18,20,68,73,79]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 614202790678233231949513 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![-1069,-4581,5157,2392,-1603,2734,-1159]), (1,![793,-2033,-3983,1985,5620,-3583,5846]), (1,![6169,8467,424,274,-3218,6993,8009]), (1,![-7755,1773,-7570,-9499,7446,5545,542])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,7,9,10,11,12,13,14,20,68,73,79]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

def face123 : Ticket ledger :=
  PaidTree.finishCover rows123_0 614202790678233231687373 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![9022,2711,2987,8880,-5170,-4722,4318]), (1,![-789,-4218,7230,3231,-6835,1161,-8663]), (1,![-2224,-6675,5894,3264,-475,8038,2401]), (1,![-3604,-5501,-2002,38,5124,-3423,-701])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,9,10,11,12,13,14,18,20,70,74,76,80]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 1304553740892739491626717 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![5204,-2121,1442,7027,-1970,-8667,-924]), (1,![-2645,-7392,8244,3481,-3428,3912,-4527]), (1,![-3980,-6200,-3691,604,8581,-1672,5187]), (1,![7075,1539,4040,6173,-3273,2597,7192])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,9,10,11,12,14,18,67,70,73,74,76,80]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 1314146047811068457410269 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![535,3635,1638,-1971,-5682,-1169,-8461]), (1,![6285,4464,-4100,2778,-67,-7373,551]), (1,![5421,-5038,7793,9349,-6064,-2351,-2433]), (1,![5549,6437,4441,974,-5558,6221,4707])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,9,11,12,14,15,35,36,39,40,68,72,74]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

def face126 : Ticket ledger :=
  PaidTree.finishCover rows126_0 23906980321279925607004 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![1298,-8952,439,6164,2373,-5852,1241]), (1,![-8945,-3886,-6332,-6310,8004,1751,1720]), (1,![-936,2162,-7173,-2611,5441,-3500,2927]), (1,![-4166,237,-2865,-3913,-805,-7099,-9321])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,7,9,11,12,14,15,36,39,40,68,72,74]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 23906980321245565868760 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![-5741,-2125,-9856,-4258,8350,-4427,595]), (1,![7502,254,1026,6500,-156,-1877,6684]), (1,![2343,-5993,1309,5767,-1360,-8652,-4570]), (1,![2286,7711,216,-2511,-5326,-1410,-5834])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,9,11,14,15,35,40,68,72,74,77]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 175022707772490097150684 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![-7789,-1809,102,-8672,-1107,2189,-9245]), (1,![-6112,-9160,-901,-2854,6843,5564,3525]), (1,![1015,212,-5674,569,4281,-6484,1095]), (1,![950,-3569,8182,4036,-5795,4709,-929])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,9,11,12,14,18,35,40,72,74,77]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 174727559867310744558300 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![-80,-5570,3816,4578,-2008,-974,-2175]), (1,![5908,4894,-205,4590,488,3516,8508]), (1,![5990,3017,7557,7104,-9673,-500,-3952]), (1,![-5403,-5989,5316,-2734,-1453,9296,-2689])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,9,10,11,12,13,14,15,35,70,72,74]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 24792424035099997175516 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![-1673,5872,-2659,-4840,-1961,-792,-4747]), (1,![-1339,7819,2888,-5654,-3347,7174,890]), (1,![7039,1996,4366,4402,-8414,-3575,-5070]), (1,![-6769,-598,-8093,-5018,3757,-5924,-7136])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,9,10,11,12,13,14,15,34,35,36,38,64]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

def face131 : Ticket ledger :=
  PaidTree.finishCover rows131_0 18446744468846608026 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-9379,-5863,-4882,-3174,64,-8844,-8684]), (1,![3063,-4263,6502,6990,-7736,56,-4286]), (1,![-953,-446,-3756,-888,4188,-1452,1858]), (1,![1308,-6872,-4444,6343,4750,-4431,1650])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,10,11,12,13,14,15,34,36,38,64]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 18446744434486869210 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![-3598,-9608,-1636,3087,2387,-6816,-4397]), (1,![2052,1064,-1186,1197,-3079,-7016,-6875]), (1,![-7159,-384,-9757,-6745,9155,-1553,2516]), (1,![5618,-2522,826,6596,978,-1367,5198])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,9,10,11,12,13,14,15,34,35,36,39]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 670014963290 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![1288,5549,1680,-2471,-448,8115,4792]), (1,![705,5146,4141,-2460,-7630,-307,-8114]), (1,![-3795,-6194,-2624,715,2746,-5566,-2671]), (1,![9132,-2080,8551,9343,-5831,1741,2006])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,9,10,11,12,13,14,15,34,36,39]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 635655225050 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![6674,-1623,4825,7596,-8389,-7525,-4467]), (1,![7342,3651,7418,5347,-1471,5086,8881]), (1,![-617,-897,-2988,-217,1560,-1504,-483]), (1,![-1061,-9121,-3567,3691,4999,-3900,949])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,9,10,11,12,13,14,15,17,34,35,38,46,65]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

def face136 : Ticket ledger :=
  PaidTree.finishCover rows136_0 36893558842580991662 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
