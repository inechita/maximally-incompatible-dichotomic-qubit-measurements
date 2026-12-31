import QubitMeasurements.Seven.TenJoint2926Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![5263,7243,-1153,-4186,898,8945,-2416]), (1,![-988,-946,-4192,30,8447,3089,192]), (1,![-5834,1915,1584,-8812,-4656,1109,-6009]), (1,![-6105,-6555,8864,2184,2476,3028,-7614])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,11,12,13,14,16,17,18,23,24,26]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 92765139 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![1661,2723,5321,-1712,-9474,-4404,-62]), (1,![6689,5688,-7489,508,-258,-1922,8268]), (1,![5004,-1943,2448,9015,637,-1453,3958]), (1,![5236,7511,3088,-3935,-3118,8647,-3992])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,23,24,25,26]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![33,34]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 25896157141 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![-8149,-2367,-2088,-5655,4070,-373,-3773]), (1,![1653,6886,1802,-7183,-5345,7020,-5240]), (1,![-5528,-6597,9543,2658,-3722,401,-6632]), (1,![-514,1845,-1132,-3052,6400,7098,-3777])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,12,13,14,16,17,18,23,24,25,26]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 126317526 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![5900,5207,-248,185,-901,4624,2361]), (1,![-1053,900,3976,-2611,-7619,-6613,-2677]), (1,![-2421,4630,-8632,-9644,-636,-5691,9252]), (1,![7628,7113,3094,-292,-6379,1567,1275])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,9,10,11,12,13,14,15,16,17,18,20,23,24,26]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![30,32,33,34,35,61,94,120]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 1329228015591956503775734533472124823 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-4797,-7417,1040,3534,8309,770,-2058]), (1,![3373,-4596,5885,8803,-1546,-3945,2683]), (1,![2157,2233,6883,-329,-4314,8555,-6744]), (1,![7805,4341,-4107,3141,3149,3257,6561])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,10,11,12,13,14,15,18,23,24,26,31,46]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

theorem check173_1 :
    Thirteen.Loss.Test (select ledger ![68,81,82,91]) witness173 := by
  decide +kernel

def rows173_1 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_1

def face173 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows173_0 rows173_1) 2483133928636423875183574999 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![-7590,-2434,5773,-4843,-408,4196,-7986]), (1,![-2716,-7362,343,8139,4353,-5539,2981]), (1,![5759,6301,-7555,-3068,-64,-251,4868]), (1,![1345,357,3071,925,-8991,-7184,1894])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,10,11,12,13,14,15,16,18,19,20,22,23,24,26]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![27]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 232652243 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![4009,7694,-6825,-5074,1910,5171,2292]), (1,![1155,-1948,6362,3653,-3168,3543,-3358]), (1,![3095,5747,3452,-3693,-8448,4149,-4336]), (1,![-8543,-1983,993,-6873,3861,6592,-8039])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,10,11,12,13,14,18,20,23,24,26]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 93617622 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![8710,7549,-4977,782,-2155,-361,7129]), (1,![2043,3678,5604,-2245,-6253,6898,-6231]), (1,![4207,456,4415,4428,-4742,1234,-100]), (1,![1493,-5407,4929,8643,-5808,-7122,3209])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,14,15,16,18,23,24,33,34]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 25795362774 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![-324,-412,-5187,208,6850,4791,1268]), (1,![-4832,-7463,7464,5872,-1883,-7319,-596]), (1,![6149,-1030,-4159,7427,1581,-4842,9890]), (1,![-6219,-6560,-173,3206,6855,23,-413])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,20,22,23,34]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

theorem check10_1 :
    Thirteen.Loss.Test (select ledger ![58]) witness10 := by
  decide +kernel

def rows10_1 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_1

def face10 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows10_0 rows10_1) 288230393345474511 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![1921,-6756,2265,9833,4289,-2689,3707]), (1,![-7384,-4811,-1653,-1645,7840,4459,-3882]), (1,![-4487,-3414,-1985,-491,-235,-8308,2114]), (1,![-4648,-4418,9388,542,-4475,1947,-8164])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,11,12,13,14,15,16,18,22,27,33,34]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 25908608471 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![-5807,-897,5761,-5703,-809,5238,-9292]), (1,![7556,6417,-7369,-620,5391,6931,3498]), (1,![623,3991,-191,-5258,-8028,-4240,1136]), (1,![2959,6485,-3526,-6277,-2408,2550,317])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,11,12,13,14,15,16,17,19,22,24]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 21756359 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![-6032,-1408,5580,-4595,-6111,-2702,-6306]), (1,![-2358,-8523,4050,8541,2127,-5784,1842]), (1,![-4826,-4069,5587,176,3068,7674,-7533]), (1,![-5893,-2961,-4605,-2423,6977,-561,242])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,10,11,12,13,14,15,16,22,24,27]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

def face14 : Ticket ledger :=
  PaidTree.finishCover rows14_0 155319751 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![8699,5761,-890,151,-4747,-1831,3923]), (1,![-1596,2334,5452,-5396,-8486,-2680,-3740]), (1,![4302,7749,-7407,-7506,1856,3177,2642]), (1,![-1797,1125,3818,-3805,1400,8907,-7975])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,10,11,12,13,14,15,16,17,20,22]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 5504407 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![7991,9092,-7043,-7245,1529,2192,3119]), (1,![-5881,-1643,1213,-3101,4669,6633,-6344]), (1,![-973,-3134,-3694,4272,8329,5949,-857]), (1,![-760,2183,5935,-4427,-2544,3970,-7019])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,8,10,11,12,13,14,15,16,17,18,20,22]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 5766587 (by decide +kernel)

def witness227 : List (Row 7) := [(1,![-5730,3731,-2339,-7593,-2548,-342,-2588]), (1,![-6229,-5981,-3858,109,9663,9736,-6724]), (1,![-2407,5562,-7137,-6503,8,-155,1791]), (1,![-4747,-4396,5355,-97,-316,2242,-6697])]

theorem check227_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,10,11,12,13,14,15,16,18,21,22,29,30,31]) witness227 := by
  decide +kernel

def rows227_0 : PaidTree.Certified ledger witness227 :=
  PaidTree.certify check227_0

theorem check227_1 :
    Thirteen.Loss.Test (select ledger ![32,34,40,54,66,69,70,76,77,78,79,102,105,107]) witness227 := by
  decide +kernel

def rows227_1 : PaidTree.Certified ledger witness227 :=
  PaidTree.certify check227_1

def face227 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows227_0 rows227_1) 207894699572642270157068392857067 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![5469,9040,-4185,-9731,-711,8101,-2503]), (1,![6839,2724,-6436,2135,-2933,-5407,9086]), (1,![-4191,-2745,-5231,457,9505,1630,-303]), (1,![-2385,-1808,3693,696,711,1557,-3323])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,9,10,11,12,13,14,15,16,18,21,24,29,42,43]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

theorem check63_1 :
    Thirteen.Loss.Test (select ledger ![46,47,83]) witness63 := by
  decide +kernel

def rows63_1 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_1

def face63 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows63_0 rows63_1) 9671406557141334325854131 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![-8834,-7999,4058,-3514,1480,-3154,-5732]), (1,![375,4078,-4260,-6147,-8482,-8460,6179]), (1,![-4618,-2372,6174,-4963,-3821,-3383,-3787]), (1,![-672,-3704,-5218,5020,3351,-2646,3818])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22,29,47]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

theorem check67_1 :
    Thirteen.Loss.Test (select ledger ![48]) witness67 := by
  decide +kernel

def rows67_1 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_1

def face67 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows67_0 rows67_1) 422213008752625 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![1348,-4499,-2188,8380,-3221,-9634,8639]), (1,![-5257,-1930,-1428,-3566,2172,-1912,-1302]), (1,![-7614,-8631,8445,3260,817,-1468,-4851]), (1,![-3541,-1222,-4670,-2530,9176,1156,-312])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22,29,43]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![47,48,49,50,51]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 rows26_1) 4371658775724018 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![-1150,-8205,4905,6915,2505,-2114,557]), (1,![-628,2560,-1932,-3279,-8220,-6786,4321]), (1,![4820,1352,3826,4115,3587,6774,-3048]), (1,![-8661,-4925,7585,-4945,-3639,-1884,-8467])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,12,13,14,15,16,17,18,21,22,28,29]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

theorem check154_1 :
    Thirteen.Loss.Test (select ledger ![31,32,34,40,47,48,62,66,69,70,72,73,83,89,102,110]) witness154 := by
  decide +kernel

def rows154_1 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_1

def face154 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows154_0 rows154_1) 1303145445692062410311116471663603 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![4359,1459,4377,3397,-4582,2065,566]), (1,![2287,-557,-5587,3792,-3199,-7826,8858]), (1,![6851,9832,-6629,-3501,-3901,2569,4403]), (1,![-5365,922,-2377,-7859,-7315,-5276,-1334])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,18,21,29,42,47,48]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 426611050872819 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![-6230,-4209,411,-490,5955,2506,-4615]), (1,![2825,8260,-4193,-9100,-403,7660,-4606]), (1,![-6529,-2120,8948,-3974,-5335,-3465,-5859]), (1,![3247,3082,-1473,-1062,-5989,-4792,4810])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,29,32]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

theorem check24_1 :
    Thirteen.Loss.Test (select ledger ![34,40,47,48,54,62,65,66,69,76,77,79]) witness24 := by
  decide +kernel

def rows24_1 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_1

def face24 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows24_0 rows24_1) 831842107383609450561515 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![549,-5452,4607,4046,4336,5396,-4508]), (1,![2549,7608,-4353,-3137,-6581,-7161,7290]), (1,![8686,-2832,7338,8387,-3527,-3160,4204]), (1,![-4192,-2021,-2402,-1854,5037,3057,-2891])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,10,11,12,13,14,15,16,18,21,22,30,31,36]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

theorem check46_1 :
    Thirteen.Loss.Test (select ledger ![47,48,61,66,72,85,102]) witness46 := by
  decide +kernel

def rows46_1 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_1

def face46 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows46_0 rows46_1) 5070641091337604998578512985587 (by decide +kernel)

def witness248 : List (Row 7) := [(1,![-6750,-3490,-8352,-4129,5846,-782,1720]), (1,![5311,2537,-14,3573,5693,8964,-3496]), (1,![5044,6840,-2637,-3378,-2330,1292,4879]), (1,![-869,-5879,4822,7664,5287,4162,-7809])]

theorem check248_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,9,10,11,12,13,14,15,16,17,18,30,32,34,37]) witness248 := by
  decide +kernel

def rows248_0 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_0

theorem check248_1 :
    Thirteen.Loss.Test (select ledger ![38,39,47,48,62,63,64,65,66,70,72,73,105]) witness248 := by
  decide +kernel

def rows248_1 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_1

def face248 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows248_0 rows248_1) 40564819222793994606989185384371 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-4802,-8619,6435,3878,1842,-476,-6501]), (1,![7533,-16,4062,7907,1426,4496,3472]), (1,![-2680,-5056,-5664,2472,8858,-7089,6004]), (1,![3603,-298,3154,4036,-4008,-5411,3097])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,10,11,12,13,14,15,18,30,31,32,33,34]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

theorem check29_1 :
    Thirteen.Loss.Test (select ledger ![59,81,91,103,115]) witness29 := by
  decide +kernel

def rows29_1 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_1

def face29 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows29_0 rows29_1) 41548518551378377649906537996812247 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![2841,2031,6513,1370,-6057,6860,-6358]), (1,![6262,-235,5008,8130,-7087,-1401,2606]), (1,![-4429,-860,860,-4632,3375,5339,-6467]), (1,![-5750,-9748,5632,3244,-1287,-4734,-3302])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,14,15,16,17,19,27,30,33,34]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

theorem check31_1 :
    Thirteen.Loss.Test (select ledger ![61,85,94,115,116]) witness31 := by
  decide +kernel

def rows31_1 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_1

def face31 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows31_0 rows31_1) 124615144450562120184327480070111190 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-5783,-2245,-3462,-3130,-1143,-7040,1799]), (1,![-3276,-3745,-1137,1249,8420,4683,-2964]), (1,![-6405,-7949,9086,3133,-2741,-3221,-5688]), (1,![-3842,4208,2029,-8876,-4498,4254,-7455])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,9,11,12,13,14,15,16,17,18,19,21,31,32,33]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

theorem check41_1 :
    Thirteen.Loss.Test (select ledger ![34,94]) witness41 := by
  decide +kernel

def rows41_1 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_1

def face41 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows41_0 rows41_1) 19807040628566084430601386951 (by decide +kernel)

def witness268 : List (Row 7) := [(1,![3645,-1595,-3784,6129,8072,790,6172]), (1,![4756,3821,250,1688,-3133,-188,3231]), (1,![4088,-2494,6629,7656,4699,9354,-3577]), (1,![6881,8752,-6453,-959,1703,3435,6215])]

theorem check268_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,11,12,13,14,15,18,19,21,31,32,33,34]) witness268 := by
  decide +kernel

def rows268_0 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_0

theorem check268_1 :
    Thirteen.Loss.Test (select ledger ![94,103,116]) witness268 := by
  decide +kernel

def rows268_1 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_1

def face268 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows268_0 rows268_1) 83086910748399696457784345494354903 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-3697,2916,-423,-9044,-7692,-7466,448]), (1,![-5157,-4899,-3970,-2511,2964,-481,-2029]), (1,![-861,980,7527,-2409,-4078,6023,-9505]), (1,![7675,8154,5233,2460,-3922,2779,2304])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,10,11,12,13,14,15,16,17,30,33,34,57,61]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

theorem check34_1 :
    Thirteen.Loss.Test (select ledger ![66,85,115,116]) witness34 := by
  decide +kernel

def rows34_1 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_1

def face34 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows34_0 rows34_1) 124615124643521565549334564463443925 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![6927,3868,8238,3538,-8025,-1485,624]), (1,![298,-5842,3682,5967,3885,2121,-2066]), (1,![2484,-4510,-4206,6976,4163,-5238,9711]), (1,![6744,5500,938,1761,1672,8099,-927])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,8,9,10,11,12,13,14,15,16,17,18,20,22,24,30,31]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

theorem check93_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,59,61,66,81,84,85,86,91,96,97,98,99,115,116]) witness93 := by
  decide +kernel

def rows93_1 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_1

def face93 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows93_0 rows93_1) 124616315640971275725904180439154517 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![2844,7683,-4457,-5458,-2660,1822,574]), (1,![-3456,-2466,1905,-6,1800,2621,-3322]), (1,![8539,-1702,5793,7556,-5732,-6706,4597]), (1,![2649,5653,6551,-3617,-7536,6693,-8213])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,10,11,12,13,14,15,16,18,20,22,24,30,31,32]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

theorem check183_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,52,55,59,69,85,100]) witness183 := by
  decide +kernel

def rows183_1 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_1

def face183 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows183_0 rows183_1) 1267689286445369873205617360215 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![2188,-5008,5054,7099,582,602,179]), (1,![-3865,-6606,-4331,2593,4561,-9024,7108]), (1,![-5472,-5565,6039,38,-2817,-1740,-5722]), (1,![7091,519,4381,6545,-8419,-3891,4081])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,9,10,11,12,13,14,15,16,17,18,20,21,22,24,30]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![31,32,33,34,35,41,59,61,72,81,85,91,98,115,116]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 124615444034474201828529125671305046 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![4310,6679,-5807,-2975,2997,5735,3678]), (1,![-3380,4044,-5294,-7990,-4725,-7464,5000]), (1,![7775,3228,3189,4436,-4196,-820,3989]), (1,![3085,5346,5296,-2754,-7145,3269,-6746])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,9,10,11,12,13,14,15,16,17,18,20,24,30,31,32]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

theorem check88_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,59,61,69,81,94,98,100]) witness88 := by
  decide +kernel

def rows88_1 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_1

def face88 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows88_0 rows88_1) 1604372709358670179715501260567 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![635,-1074,6103,1511,-4785,-1479,-4181]), (1,![1302,-3317,7793,4072,-2957,4373,-5544]), (1,![5795,9250,370,-2852,-8034,-8510,2948]), (1,![-8018,1495,-1357,-8542,-1942,2496,-6561])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,11,12,13,14,15,16,26,30,33,34,61,66]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

theorem check87_1 :
    Thirteen.Loss.Test (select ledger ![72,85,120]) witness87 := by
  decide +kernel

def rows87_1 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_1

def face87 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows87_0 rows87_1) 1329227995823606297590777394478841303 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![8459,-86,9065,9757,3580,7267,1467]), (1,![3305,7384,-218,-1807,-2200,5889,-1670]), (1,![-4103,-6118,3913,-99,7194,2857,-9304]), (1,![-798,-2827,1562,1213,5528,2077,-2909])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,30,36]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 69793284083 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-961,4709,-2754,-4870,-6607,-4496,3894]), (1,![5237,7701,8917,-1339,-4815,4872,-4849]), (1,![-5888,2751,-3133,-8054,1650,3953,-7828]), (1,![6078,3300,-1744,3098,5514,6355,176])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,11,12,13,14,15,16,17,22,30,31,32,34,37,39]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

theorem check47_1 :
    Thirteen.Loss.Test (select ledger ![41,119]) witness47 := by
  decide +kernel

def rows47_1 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_1

def face47 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows47_0 rows47_1) 664613997892457936451906441058712433 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![-4486,-9829,-7250,5092,4533,-6959,7102]), (1,![-6000,1320,-2541,-6805,-2189,-1476,-2717]), (1,![-6618,-1011,-6286,-5184,4332,1809,-4115]), (1,![222,-761,-1192,922,7474,6788,-5020])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,10,11,12,13,14,15,16,17,18,22,24,30,31,32]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

theorem check153_1 :
    Thirteen.Loss.Test (select ledger ![39,40,41,61,71,73,75,83,102]) witness153 := by
  decide +kernel

def rows153_1 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_1

def face153 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows153_0 rows153_1) 5070612121906628440016527294321 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![5208,7937,7256,-696,-6458,538,1012]), (1,![-417,2216,6253,-2934,-1051,5476,-7935]), (1,![-3887,-5457,-555,-7,4550,3059,-5982]), (1,![-7587,-1507,-2812,-9533,-6037,-7768,-446])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,11,12,13,14,15,16,30,34,62,119]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 664613997892457941063589566821302257 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-6010,1740,-7528,-9457,168,-2831,163]), (1,![1666,-1064,537,3164,-8295,-8680,7432]), (1,![7812,9782,-32,726,-3606,3473,3397]), (1,![214,346,-6557,-58,4256,-2129,5758])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,9,10,11,12,13,14,15,16,30,36,37]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 207232303088 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![-3148,3390,-4663,-7438,-6484,-7390,4980]), (1,![2678,70,-5693,2513,3762,-1593,7939]), (1,![8444,9327,-3855,-3903,-1966,4857,2359]), (1,![3402,-1212,5563,4804,-6316,-4384,2561])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,9,11,12,13,14,15,16,21,36,40,42,45,46]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 111119396109219 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![1977,-6145,6096,9149,2977,1510,-1181]), (1,![3966,1054,-3848,3527,-1800,-4451,7833]), (1,![8642,7452,-6511,1943,8294,7734,2730]), (1,![-2378,-2356,2365,-187,4371,4251,-5457])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,9,11,12,13,14,15,16,21,36,44,46]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 88029651925986 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![9875,6764,-2351,2716,-7121,-732,5819]), (1,![-1198,-2068,8306,1650,-4617,863,-4398]), (1,![953,6983,-2200,-9392,4663,9918,-6469]), (1,![-312,-1081,4538,1289,-2489,553,-2214])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,9,11,12,13,14,15,16,21,36,42,44]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 22058954259426 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
