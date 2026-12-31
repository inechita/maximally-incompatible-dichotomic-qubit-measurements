import QubitMeasurements.Seven.TenJoint1529AltLeftBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![4022,7816,-2602,2849,-5077,4093,-3809]), (1,![-7250,-938,-4157,-256,7317,7118,-7953]), (1,![-1768,5955,-8709,-363,-1677,-1690,-4003]), (1,![-5303,1597,-284,9574,-4225,-5450,-2490])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,10,11,12,13,14,15,16,24,34,35,36,37]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

theorem check0_1 :
    Thirteen.Loss.Test (select ledger ![38,39,40,41,43,45]) witness0 := by
  decide +kernel

def rows0_1 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_1

def face0 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows0_0 rows0_1) 48361348660989 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-1888,7974,-8057,9043,-6777,-5819,-3177]), (1,![-4762,-3550,-1891,-1366,2421,-3602,1220]), (1,![3034,-3061,4652,-823,-5702,-6538,9252]), (1,![-8033,-3798,-3139,3957,3958,-3224,-1669])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,8,9,10,11,12,13,14,16,18,19,21,34,35,36]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![37,38,39,40,41,42,43]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 17575009157053 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![770,-4592,7326,4500,1210,4354,-167]), (1,![3900,-4282,4933,-5320,5125,8432,24]), (1,![-9159,-3369,-4237,-485,7625,2806,-7897]), (1,![542,-7014,2004,-7155,3755,-1434,6131])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,8,9,10,11,14,17,18,19,21,32,33]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 12887936957 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![4898,-6193,6187,-1966,-479,-3475,8081]), (1,![6857,-3177,6966,1037,-2411,-231,5733]), (1,![-4722,7178,-3491,9634,-9542,-8359,-273]), (1,![-2584,73,-995,1494,-1699,-4240,1321])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,10,11,12,13,14,15,16,18,19,21,34,35,36]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

theorem check5_1 :
    Thirteen.Loss.Test (select ledger ![38,39,40,41,42,43,45]) witness5 := by
  decide +kernel

def rows5_1 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_1

def face5 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows5_0 rows5_1) 52621942325173 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-6567,-713,-5489,-932,896,-6598,30]), (1,![-3175,6256,-8117,-1505,-448,-1447,-5101]), (1,![-6362,395,-328,7520,1474,2635,-8209]), (1,![-2509,-7757,1964,-6348,9839,6885,-2563])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,10,11,14,15,17,18,19,21]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 3067829 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![7946,317,3600,-6646,-2473,967,6528]), (1,![5438,-460,8368,2166,-5960,-1316,5516]), (1,![705,4351,2550,7076,-7473,-6011,947]), (1,![2601,8985,-3239,1027,-1578,7822,-5102])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,10,11,12,13,14,16,18,24]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 17136894 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-1152,32,-6837,-7650,7514,5636,-2868]), (1,![7425,7084,-1817,-1455,-6327,-421,1823]), (1,![1607,3752,2272,3887,-1868,7620,-3891]), (1,![6399,-5976,6690,-4922,-31,-3158,8561])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,10,11,13,14,15,16,18,22,23,24,26]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 96857326 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![56,6314,-2590,3643,-2950,3309,-4757]), (1,![-2987,4678,-8809,-1828,4740,8702,-7581]), (1,![974,-3754,-2589,-8457,6513,2925,2328]), (1,![9492,4913,2994,-3441,-5137,2178,3804])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,13,14,16,18,22,23,24,26]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 96821502 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![5071,4499,3247,4134,-8008,-1722,1530]), (1,![7295,-3905,6209,-5275,-1654,-4945,9222]), (1,![-1468,1137,2464,6849,-5422,-5399,51]), (1,![4346,7949,-6694,-2855,-1928,6589,-3547])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,13,14,15,16,18,22,23,24,26]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 96854268 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![1816,6997,986,6330,-2070,6187,-5909]), (1,![-8728,-2491,-7804,-5427,8218,1284,-6408]), (1,![4298,-6040,6164,-1541,552,2750,4424]), (1,![-1425,2888,-330,5300,-5278,-7245,2104])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,8,9,10,11,12,13,14,15,16,23,27,28,51,54,55,56]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

theorem check14_1 :
    Thirteen.Loss.Test (select ledger ![62,65,74,78,85,91,96,108]) witness14 := by
  decide +kernel

def rows14_1 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_1

def face14 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows14_0 rows14_1) 324600296707808343911324465627030 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![9393,-9585,9046,-3054,-512,3488,8778]), (1,![-2616,2542,-164,4011,-4204,-4758,472]), (1,![751,-913,-2361,-4675,7235,7564,-4764]), (1,![2083,-904,-3542,-7260,5450,2824,-66])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,11,12,13,14,16,19,23,31,34,36,38,39]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

theorem check34_1 :
    Thirteen.Loss.Test (select ledger ![40,41,42,43,44,45]) witness34 := by
  decide +kernel

def rows34_1 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_1

def face34 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows34_0 rows34_1) 70181922111414 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![-6196,4134,-1355,7004,-3452,-2973,-4007]), (1,![2675,-8648,1883,-5103,2888,-1811,5798]), (1,![6685,-401,9674,4662,-4316,4281,1700]), (1,![3121,2818,1006,1774,-7817,-8339,6885])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,11,12,14,15,16,18,19,20,23,28,29,31]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

theorem check21_1 :
    Thirteen.Loss.Test (select ledger ![33]) witness21 := by
  decide +kernel

def rows21_1 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_1

def face21 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows21_0 rows21_1) 11553071030 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![1421,-1224,-2471,-7949,7085,7768,-2227]), (1,![2619,-7973,3137,-5667,457,-2406,7095]), (1,![-8931,-4235,-8163,1175,6915,-1073,-6463]), (1,![-3368,-4121,-4172,-1818,1325,-5719,1704])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,11,12,13,14,16,25,29]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 570522558 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![2592,-6324,5616,-2912,557,254,4931]), (1,![9463,2667,7844,-2497,-6115,880,6854]), (1,![1355,7265,2610,8245,-5376,1343,-3108]), (1,![1372,284,322,-4157,5777,9866,-4361])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,10,11,12,13,14,16,18,19,20,25,29,30,33]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 10236035004 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![522,-6941,-2055,-9497,6928,3634,1570]), (1,![-9613,-4410,-8053,2385,4763,-5395,-4778]), (1,![-1878,5676,-5532,-915,3736,4211,-6427]), (1,![-1943,376,-549,1805,3916,6319,-5778])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,11,12,13,14,29,30]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 1610645438 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![-6331,555,-5493,1105,3436,1278,-5960]), (1,![-1461,-8728,-5026,-8845,5777,-2981,4465]), (1,![5984,2289,4012,526,-6141,-4693,6649]), (1,![-4686,4272,-5334,4500,-4134,-8212,-557])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,11,12,14,27,29,30]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 1744854974 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-5252,619,-7283,-2838,6595,3676,-6982]), (1,![6316,2908,6691,106,-557,8320,-1186]), (1,![-1023,9251,-743,7734,-7156,-3302,-2802]), (1,![5609,2359,-1271,-5665,-2226,-2517,6479])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,10,11,12,14,19,27,29,30]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 1745379260 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![5706,-3899,3317,-5458,-1028,-2468,8833]), (1,![6979,-1512,9207,2537,-2192,6196,2565]), (1,![-3640,-3810,2038,3350,2534,2712,-3354]), (1,![2337,8245,234,7248,-9364,-6938,2033])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,10,11,12,14,15,19,27,32]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 4429766588 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![-6330,4025,-6338,1660,1903,142,-6783]), (1,![-2122,1346,-7102,-4801,-799,-9023,3769]), (1,![6800,6569,2890,3117,-8591,-3775,4745]), (1,![-3027,6230,-1005,8029,-4682,-2075,-4154])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,7,8,9,10,11,12,14,15,17,18,19,27,29,32,33]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 13556965292 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![3094,3082,2022,4330,-8347,-7384,6137]), (1,![-6931,6058,-4669,7319,-2700,-2064,-7549]), (1,![-6398,-4881,-5296,-3320,4281,-4839,636]), (1,![1197,5473,-6785,-4080,-2163,-4218,2218])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,10,11,14,15,17,18,19,29,33]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 9127776180 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![1689,3236,-4724,-5146,2702,6445,-3918]), (1,![-748,-2560,-2334,-5034,1043,-6144,4304]), (1,![-8558,-5272,-937,-1149,8639,4112,-4703]), (1,![4831,-7427,8446,-6843,4118,1947,6632])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,10,11,14,16,17,18,19,29,33]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 9127808700 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-1493,-3923,6630,5493,-1263,-2686,2488]), (1,![-3155,6047,-6292,5802,-6189,-6566,-2028]), (1,![9046,724,3922,-1682,-6144,-5324,8164]), (1,![-2443,-6892,1022,-5772,4726,-4616,4799])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,9,10,11,14,15,16,17,18,19,29,33]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 9127841460 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-1617,-338,-1026,496,-285,-2253,499]), (1,![7931,-3671,9428,-1020,-1686,4332,5857]), (1,![-2092,-730,-3132,-7267,8127,8102,-7215]), (1,![5485,9265,-472,6774,-5568,3239,-3658])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,34,36,37,38,40,41,42,43,44,45,46]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 140136192965632 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-1821,3696,-3874,7146,-6357,-7420,1957]), (1,![-4133,-6709,1601,-6900,7184,2269,356]), (1,![6464,-3758,9074,986,-2711,-184,8433]), (1,![6147,5214,258,-570,-774,6304,-4990])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,14,34,35,36,37,38,40,41,42,43,45,46]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 122578366651392 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![7937,-277,8201,796,-5456,1722,6884]), (1,![3627,-5442,3156,-9918,7096,7339,5565]), (1,![4783,8259,-4664,-506,-4454,5833,-4444]), (1,![-980,-1443,1003,846,-120,-3019,1369])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,34,35,36,37,38,39,40,42,43,45]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 50560355040256 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![-6211,-6304,2404,4088,1052,-9426,1404]), (1,![-5163,4426,-7114,2980,-110,-1783,-7869]), (1,![-4331,-5327,-5552,-7230,9722,730,446]), (1,![-4000,3503,-3572,4702,-2082,-2723,-5990])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,34,36,37,38,39,40,42,43,44,45]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 68118181346304 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-8809,-5259,-4226,-1130,8152,1775,-4993]), (1,![-2536,8082,-7963,2335,-580,5152,-8539]), (1,![-3944,-171,4307,9039,-4285,-5699,-1460]), (1,![623,-2640,396,-3397,3850,6149,70])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,34,36,37,38,39,40,41,43,44,45]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 65919158090752 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![4350,-3359,5056,-6527,5070,8797,2721]), (1,![2064,1596,-431,-1881,-1107,798,406]), (1,![8331,7404,-2502,-6318,-7145,-15,2494]), (1,![-2718,5597,-8244,-3731,4690,4687,-9284])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,34,35,37,38,39,40,41,43,47,48,50,51,52,53,54,56]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![57,59,63,75,134,135]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 rows42_1) 65334214448820185022756907833645747696640 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-8067,-1037,-1302,6287,3833,1251,-7304]), (1,![1372,5807,-2825,3595,-8954,-5259,-574]), (1,![-2694,-8069,8542,6854,-1295,-7393,6211]), (1,![-5076,255,-4163,736,1853,-4012,-2779])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![10,13,14,47,48,50,51,52,53,54,56,57,58,59,63,75,87,95,96]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 118997024065578602938840933376 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![3129,3677,-944,1738,-9755,-6877,6219]), (1,![-8992,-2220,-4908,7989,888,-7191,-4139]), (1,![-1145,7490,-8197,-3689,-303,-369,-6599]), (1,![-2831,-5044,2795,4418,1985,-913,795])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,34,35,37,38,39,41,42,43,46,47,48,50,51,52,54,55,56]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

theorem check44_1 :
    Thirteen.Loss.Test (select ledger ![57,59,62,63,65,66,69,71,134,135]) witness44 := by
  decide +kernel

def rows44_1 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_1

def face44 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows44_0 rows44_1) 65334214448820184988044774268207842219008 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![5111,435,3424,-6789,3237,7936,581]), (1,![67,7913,-7708,-5922,1438,2612,-6727]), (1,![-1017,3763,-4418,1195,-4685,-5468,395]), (1,![-8534,-4798,-3053,4170,8093,-532,-7365])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,34,37,38,39,41,42,43,46,47,50,51,52,54,55,56,57,59]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

theorem check72_1 :
    Thirteen.Loss.Test (select ledger ![62,63,65,66,67,69,71,73,75,77,84,92,93,94,121,124,129,131,134,135]) witness72 := by
  decide +kernel

def rows72_1 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_1

theorem check72_2 :
    Thirteen.Loss.Test (select ledger ![136]) witness72 := by
  decide +kernel

def rows72_2 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_2

def face72 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows72_0 (PaidTree.union rows72_1 rows72_2)) 155873250153748626617414758805512642384896 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-5431,3811,-8526,-425,5993,1451,-9665]), (1,![3873,7146,-164,997,-7954,-2933,2413]), (1,![-5399,-5816,1668,9427,-347,-4771,-753]), (1,![-5131,-757,-4947,3153,-820,-8156,-425])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,34,37,38,39,41,42,43,46,50,51,52,54,55,56,57,59]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

theorem check71_1 :
    Thirteen.Loss.Test (select ledger ![66,67,69,75,88,93,94,119,135,136]) witness71 := by
  decide +kernel

def rows71_1 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_1

def face71 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows71_0 rows71_1) 130669093511668282512416414875966272205824 (by decide +kernel)

def witness248 : List (Row 7) := [(1,![7993,-3634,5405,-2369,-3512,-127,8533]), (1,![-5816,3039,-2659,6975,-7478,-8930,-816]), (1,![1370,-1059,2111,2528,-5058,-3915,4128]), (1,![620,8742,-7696,-6271,-2478,-2212,-3076])]

theorem check248_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,34,35,38,39,40,41,42,43,45,47,48,51,52,54,55,56]) witness248 := by
  decide +kernel

def rows248_0 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_0

theorem check248_1 :
    Thirteen.Loss.Test (select ledger ![57,58,59,61,62,63,65,66,71,89,91,98,99,104,105,134]) witness248 := by
  decide +kernel

def rows248_1 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_1

def face248 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows248_0 rows248_1) 21778071544741123275369518393497493730304 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-7561,275,-4043,2590,2757,-735,-5769]), (1,![-3899,-4978,3841,6490,-2714,-8965,6215]), (1,![-4664,1050,-359,7146,-1038,359,-5253]), (1,![-2419,-8604,8292,305,9162,4352,696])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![10,14,47,48,51,52,54,56,58,59,60,62,63,66,71,89]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 618972470562828159908070400 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-3084,-8873,9099,2980,7144,1999,1945]), (1,![-6258,2109,-3111,8004,-2515,-2606,-5413]), (1,![2304,3461,-2283,-4946,4087,9437,-6929]), (1,![6783,2196,1518,-1602,-5090,-362,4346])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![10,14,47,48,50,51,52,54,56,59,60,62,63,66,71,89]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 618972470275723683663201280 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![5940,6513,-4151,-7441,-4766,-140,3960]), (1,![-203,-5028,4427,6087,-4661,-5211,6985]), (1,![4034,449,945,-1741,-2819,-363,4868]), (1,![6956,-5663,7891,-2128,6899,8525,3437])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![10,14,47,48,51,52,54,55,56,61,62,63,65,66,71,72]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 7210504368212693500928 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![2340,-7842,9364,-136,5753,5914,3479]), (1,![-7714,-2808,-3085,2322,7517,770,-8455]), (1,![-2016,-1829,-65,4105,-3206,-5854,3931]), (1,![-5561,-5220,1666,8815,-316,-5489,968])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![10,14,47,48,50,51,52,54,55,56,62,63,65,66,71,72]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 7208199651103386649600 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-1995,-8266,8018,6454,3732,2957,-170]), (1,![-4305,4180,-4381,7587,-6325,-7792,-1824]), (1,![4205,-310,2583,342,-5241,-4216,9426]), (1,![7732,3753,3135,-801,-4310,3569,2789])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![10,14,48,50,51,52,54,55,56,58,60,61,62,63,66,71]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 2452686534238806230016 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![2009,1182,3475,3427,-5755,-2964,1895]), (1,![-3363,4652,-9154,-2709,6228,6388,-8504]), (1,![-8686,-8331,1182,6394,4170,-6371,-1773]), (1,![3030,-2745,1649,-6326,3269,3129,4575])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,47,49,50,51,52,53,54,57,59,62,63,67,75,76,77,80]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

theorem check60_1 :
    Thirteen.Loss.Test (select ledger ![84,102,103,108,116,121,123,127,128]) witness60 := by
  decide +kernel

def rows60_1 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_1

def face60 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows60_0 rows60_1) 523799246819375088685257753374176080896 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![8637,62,4834,-6000,-2703,1980,7593]), (1,![-4312,-9408,5635,3680,2220,-5325,2980]), (1,![-2584,-612,-6643,-6529,9314,6199,-4074]), (1,![338,3330,850,2794,-998,5411,-4104])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,49,50,51,52,53,54,57,59,62,63,74,75,76,80,87,91]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

theorem check93_1 :
    Thirteen.Loss.Test (select ledger ![95]) witness93 := by
  decide +kernel

def rows93_1 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_1

def face93 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows93_0 rows93_1) 42246045007285836702900319232 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![679,-2340,7288,5095,-3634,-2705,2630]), (1,![9327,4218,2376,-1989,-7326,-1848,5429]), (1,![-3024,6223,-3226,7933,-5593,-1493,-5665]), (1,![1840,6164,-5551,-2670,1349,9328,-5613])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![10,13,14,50,51,52,53,54,56,58,59,62,63,74,75,76,80,87,95,96]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 118998327443195023578806379520 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![297,2883,1159,4710,-5337,-1295,-1594]), (1,![-1680,-7736,9560,5636,-3131,-9874,6298]), (1,![9764,3564,2487,-4107,-6544,-187,6008]), (1,![1318,-4373,1028,-5401,4344,-876,4657])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![13,47,49,50,51,52,53,54,58,59,62,63,76,80,81]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 3702350057925570138742784 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![-2093,3137,-6506,-2636,4537,4649,-5476]), (1,![3310,-2787,7377,2553,-6135,-5583,6854]), (1,![-8624,-4137,694,9058,1255,-6435,-4224]), (1,![-3205,-8078,1658,-2112,6340,-2406,2275])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![10,13,47,49,50,51,52,53,54,59,62,63,76,80,81]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 3702349769695193987032064 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![5450,2965,-1984,-6825,900,1318,4329]), (1,![7496,-4375,6428,751,-5241,1197,8669]), (1,![-2096,8149,-7080,-3532,-3436,-6311,-543]), (1,![-3113,-2376,2144,6353,-7739,-7549,2407])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,49,51,52,54,55,56,57,58,59,65,67,73,74,77,84,86]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

theorem check67_1 :
    Thirteen.Loss.Test (select ledger ![87,88,116,121,129]) witness67 := by
  decide +kernel

def rows67_1 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_1

def face67 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows67_0 rows67_1) 683306266583744437130450660839022154752 (by decide +kernel)

def witness249 : List (Row 7) := [(1,![-2030,5608,-4826,-1620,-2130,-4816,-606]), (1,![3100,3325,-3549,-6800,1967,218,1504]), (1,![9181,-6964,6175,-4498,2017,5484,7116]), (1,![1399,-2997,5095,5557,-9354,-6831,6834])]

theorem check249_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,34,38,39,40,41,42,43,44,45,47,51,52,54,55,56,57]) witness249 := by
  decide +kernel

def rows249_0 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_0

theorem check249_1 :
    Thirteen.Loss.Test (select ledger ![58,59,62,65,66,74,86,88,91,99,134]) witness249 := by
  decide +kernel

def rows249_1 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_1

def face249 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows249_0 rows249_1) 21778071483576749717116836973560559858688 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![-715,-3664,3770,6374,-4622,-5152,4571]), (1,![903,-5637,5283,-1244,6647,7460,-1248]), (1,![-8823,-6719,-922,7211,4605,-3980,-5820]), (1,![-4563,3104,-7550,-2411,3637,-1395,-6607])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,50,51,52,54,55,56,57,66,67,87,88,89,93]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

def face69 : Ticket ledger :=
  PaidTree.finishCover rows69_0 10986718070296916838722851840 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![-873,634,1040,4510,-3587,-1507,-1027]), (1,![1937,9119,-6618,-5247,-4378,-2462,425]), (1,![-9767,-823,-6556,4576,3508,-5930,-7255]), (1,![-251,-3968,3481,5583,-7459,-7516,6790])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,51,52,54,55,56,57,59,63,65,66,89,92,93]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 15474250611824662782226224128 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-182,-3955,5646,7053,-2864,-219,713]), (1,![-47,8205,-6055,-821,-7430,-7073,1651]), (1,![-3233,2746,-4914,-3508,5839,3239,-7907]), (1,![9460,3077,2701,-6103,-1574,6278,5850])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,51,52,54,55,56,57,58,66,87,89,92]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 5725472756047202556970030080 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![2924,5428,-4928,-8837,2859,4167,-1639]), (1,![4093,5420,781,2555,-8305,-3613,4732]), (1,![5046,4693,-1322,-3835,-4735,-2531,6814]), (1,![-7015,4372,-8564,804,-644,-7947,-5335])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,50,51,52,54,55,56,57,58,62,66,75,85,87,91,92,103]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

theorem check144_1 :
    Thirteen.Loss.Test (select ledger ![108]) witness144 := by
  decide +kernel

def rows144_1 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_1

def face144 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows144_0 rows144_1) 334667379566477309611108051473408 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-2758,5520,-7511,-988,1449,823,-7278]), (1,![4664,7691,-3854,-3456,-7671,-2322,1847]), (1,![-483,2120,-3474,-5337,6156,6287,-5589]), (1,![8390,2421,4080,-7653,-1070,7374,3516])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,47,50,51,52,54,56,57,59,62,63,65,66,71,77,84,89]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

theorem check78_1 :
    Thirteen.Loss.Test (select ledger ![116,121,127]) witness78 := by
  decide +kernel

def rows78_1 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_1

def face78 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows78_0 rows78_1) 172882716202414087154552815712729068544 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![1741,484,2623,-171,2980,7291,-3722]), (1,![-1167,-593,-2384,-5493,7841,5210,-4362]), (1,![2923,9931,-6547,-6318,-3059,720,-2386]), (1,![-9330,-881,-6675,5465,4501,-4376,-7836])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,50,52,54,55,56,57,59,62,63,65,66,71,75,89,93,94]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 30329571227974890591520576512 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![1062,8901,-8561,-6978,-1593,-1418,-1538]), (1,![-1873,-1921,1035,-236,6308,7024,-7624]), (1,![-5957,-3528,-3130,-2500,6828,-716,-3600]), (1,![-7736,2148,-3977,6707,-3320,-6937,-5150])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![10,14,47,51,52,54,55,56,58,60,62,63,66,71,89]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 618972470022114729646900224 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-8821,-5576,-1782,-1269,7975,593,-7042]), (1,![1760,-2192,4003,861,3266,7574,-4672]), (1,![3948,-1885,907,-8337,4944,6024,1721]), (1,![1865,-7780,8942,5304,1123,2445,5060])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![10,14,47,50,51,54,55,56,60,62,63,64,66,71,89]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 618972488177250727484212224 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![-2259,4429,-6896,-860,-3514,-7054,587]), (1,![997,2783,-3793,-8393,6698,6458,-4064]), (1,![-5890,2197,-6159,1735,2575,-1773,-8169]), (1,![-7694,-8233,304,5079,6012,-2315,-4048])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![10,14,47,50,51,52,54,55,56,62,63,64,66,71,89]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 618972487028832822504735744 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![1056,2366,-2308,-2126,-3106,-4697,2834]), (1,![906,-9231,9250,7426,-5166,-2957,6023]), (1,![9436,-2022,2974,-6342,3259,7352,6211]), (1,![-3002,-2255,-487,-289,7282,3889,-4135])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,51,52,54,56,57,58,59,65,74,86,87]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 232132684831062136063030272 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![4629,-282,-2178,-9190,4238,5230,2324]), (1,![5717,9342,-3986,-105,-5811,4567,-2631]), (1,![-5970,3536,-7516,2210,2916,4204,-8332]), (1,![-3197,-344,-4782,-3260,6305,5839,-4269])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,56,59,63,74,87,95,96]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 118997005175670896484312708096 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
