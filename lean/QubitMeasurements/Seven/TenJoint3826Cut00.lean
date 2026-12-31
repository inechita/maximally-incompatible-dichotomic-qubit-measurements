import QubitMeasurements.Seven.TenJoint3826Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3826
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness6 : List (Row 7) := [(1,![-9145,-391,-5376,-2907,3927,2650,-5885]), (1,![-2284,-2830,-146,-2969,-1524,1315,-2313]), (1,![1448,-9560,7457,-5498,-4410,8023,-6324]), (1,![3005,652,-3930,-7245,-7923,-5182,4472])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 1834997 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![5053,8055,258,8993,5195,-2716,6101]), (1,![-5314,5560,-7937,-1232,3620,-4811,1788]), (1,![-259,-1996,3449,2895,6184,8162,-6240]), (1,![-6793,435,-5002,-3034,4653,1683,-4542])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,24,27]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

theorem check11_1 :
    Thirteen.Loss.Test (select ledger ![28,31,32,33,34]) witness11 := by
  decide +kernel

def rows11_1 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_1

def face11 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows11_0 rows11_1) 32634306547 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![6651,-5158,3459,-4760,-8192,1572,-1422]), (1,![3921,-2771,4806,1161,-1772,1493,-1350]), (1,![-1711,-5405,5764,5341,5356,7010,-6929]), (1,![-6119,-6040,-5630,-6889,-1021,6792,-6937])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 131039 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![-1032,-1458,1599,312,2904,3429,-3301]), (1,![-5388,2378,-7661,477,-1209,-6781,2971]), (1,![8299,1421,2989,-2204,-7955,-3306,6603]), (1,![1002,9496,-5458,9736,5177,-5595,6055])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,10,11,12,13,14,15,18,19]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 851957 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![3987,4543,2786,7234,5081,-1586,4476]), (1,![-2267,670,-4620,-2843,-2083,-2769,705]), (1,![4968,6488,-3601,1472,-1470,-6872,8569]), (1,![7366,-6066,7610,-6116,-8226,6524,-2452])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,10,11,12,13,14,15,16,18,19]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 917365 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![-5509,9357,-6803,7421,6733,-5585,4116]), (1,![6938,-222,3584,1149,-2649,-851,3664]), (1,![786,2766,-5258,-2588,-6353,-8250,7977]), (1,![4570,2175,3635,6073,2695,11,2446])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,10,11,12,13,14,15,16,18,19]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 916981 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![5866,-7435,7765,-6108,-7806,4377,-1365]), (1,![7236,6556,-1560,1483,-3243,-6909,9701]), (1,![2729,929,4385,6873,4958,4453,-1448]), (1,![2400,-929,4246,3638,1988,3641,-1379])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 2097077 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![2076,-2576,-1930,-6464,-6631,47,-98]), (1,![-5024,7271,-6858,4171,2346,-7810,5911]), (1,![8253,5660,2024,3988,487,-2684,6164]), (1,![1525,2905,-6717,-4990,-7090,-5638,5199])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,20,22]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 5767132 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![6161,214,9361,3905,1637,5588,-1975]), (1,![-5970,4297,-3219,8569,9115,-1958,822]), (1,![-45,1197,-994,313,-355,-1495,1377]), (1,![5135,8946,-996,3348,-3753,-7918,9670])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,10,11,12,13,14,15,17,18,20,21]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 3604437 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![-9264,-95,-3896,3620,7100,-1396,-4536]), (1,![-1053,-750,-4657,-6875,-4186,-528,-1245]), (1,![651,9942,-5176,4524,5600,-9614,8749]), (1,![-3552,756,-6027,-4375,-824,-2307,-1143])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,10,11,12,13,14,15,16,17,18,20]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 1572725 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![6509,-6513,8152,4413,59,2629,-2629]), (1,![2757,-2752,5117,3419,3024,5031,-5030]), (1,![6518,-6516,2198,-3197,-8580,-3647,3646]), (1,![-2743,2744,1586,7654,4149,-7380,7381])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,20,23]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

theorem check21_1 :
    Thirteen.Loss.Test (select ledger ![24,29,31,34]) witness21 := by
  decide +kernel

def rows21_1 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_1

def face21 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows21_0 rows21_1) 19890961919 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![7592,-3940,6196,-297,-4897,1793,758]), (1,![-6324,-5862,-4575,-9739,-6505,1113,-4459]), (1,![1205,5999,-5989,-1003,-5354,-9476,8651]), (1,![-953,3756,-2188,2008,2241,-2394,2163])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,22,24,28]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 289931226 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![-3527,-2979,-6423,-7479,-891,4136,-5466]), (1,![4241,-7822,4083,-1059,-626,7817,-7167]), (1,![8139,-4473,3608,-4105,-9025,-283,1646]), (1,![1817,-3149,5389,5106,4164,4657,-4003])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,11,12,13,14,15,17,18,21]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 2555351 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-7755,-3232,-6682,-1469,3852,-859,-2364]), (1,![551,-394,6434,7205,7216,5550,-4202]), (1,![-6281,686,-3276,2934,5608,-2252,186]), (1,![-288,-9429,-1788,-6107,-1273,7960,-8758])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,10,11,12,13,14,15,17,18,21,22]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 6749919 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![1415,3928,-6212,-7758,-5802,-400,5249]), (1,![-7890,-5073,-6530,-4573,844,2014,-5799]), (1,![-1881,-2498,-961,-1051,-14,1468,-2667]), (1,![5673,-7251,4222,-4216,-8100,9675,-5629])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,18]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 393055 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-8951,2560,-3418,4869,9981,1306,-3009]), (1,![-224,-5985,7678,6441,573,878,-1750]), (1,![-184,4126,-5076,-3626,190,-804,1252]), (1,![-4446,-6371,1890,-4653,-29,9842,-9290])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,9,10,11,13,14,15,16,17,23,24,26,27]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 226750437 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![6863,-5355,6350,-417,-8703,657,45]), (1,![-5970,-3139,149,-2106,3493,5984,-6239]), (1,![3594,-229,4469,9690,3421,-1256,1728]), (1,![-2077,-7835,6298,1212,578,7884,-7620])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,11,13,14,15,16,17,23,24,26,27,29,31]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

theorem check23_1 :
    Thirteen.Loss.Test (select ledger ![34]) witness23 := by
  decide +kernel

def rows23_1 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_1

def face23 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows23_0 rows23_1) 20090974179 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![6646,-9041,8196,1963,-3288,5266,-4666]), (1,![1300,1414,-4020,-8265,-5965,588,155]), (1,![7270,2780,3936,677,-6467,-7326,8008]), (1,![-1126,2919,1078,5231,3430,-4269,3749])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,10,11,13,14,15,16,17,23,24,26]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 92532167 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![5481,3459,1562,5910,1456,-4691,6501]), (1,![-4001,8168,-6933,1854,1310,-8159,6119]), (1,![-7216,-2970,2929,4739,8222,2568,-4379]), (1,![1366,-3532,6395,6258,5343,2191,-1048])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,7,8,9,10,11,13,14,15,16,17,23,24,25,30]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 1132720076 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![-4079,-2410,986,3498,5362,2681,-3568]), (1,![-4282,-3291,2918,6167,7313,2777,-3945]), (1,![-1750,9042,-3372,2918,3895,-8392,7292]), (1,![7870,-1261,8895,6419,-1606,-3829,4302])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,8,9,11,13,14,15,16,17,23,24,25]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

def face26 : Ticket ledger :=
  PaidTree.finishCover rows26_0 58977230 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-2364,-668,-2791,-4515,-4193,-1164,-402]), (1,![846,-3339,6915,7906,8161,4545,-3627]), (1,![-9636,-1241,-2072,3691,3974,-3298,-1120]), (1,![-906,-9319,6331,-1861,12,8191,-9242])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![2,3,7,8,9,10,11,13,14,15,16,17,18,23,24,30]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 1099427724 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![3823,3511,214,3976,-674,-3424,5311]), (1,![-8335,3464,-7045,1801,1628,-7058,3087]), (1,![1402,2138,763,6581,2019,-4145,4921]), (1,![-3732,-8431,7051,6134,9633,4610,-6166])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,7,8,9,10,11,13,14,15,17,18,23,24,25,30]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 1132916684 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![8278,3234,1718,954,-997,91,4004]), (1,![-3657,3875,-7140,-4932,-4873,-3997,1809]), (1,![-1963,7032,-4385,5692,4006,-9015,8485]), (1,![3771,5006,-5179,-6508,-7694,-1649,2945])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,8,9,10,11,13,14,15,16,17,18,19,20,23,24,30]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 1101000524 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-4380,-8985,5282,4924,8567,5848,-7483]), (1,![4333,-619,3447,1487,-3323,114,2182]), (1,![-3796,3932,-3763,7445,1789,-8057,5542]), (1,![-6900,1843,-6785,-4254,3512,-925,-2916])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,7,8,9,10,11,13,14,15,17,18,19,23,24,26]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 93253573 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![2881,4582,-4550,-6131,-6095,-2999,3714]), (1,![-3896,-2470,-2467,-7756,-1209,4578,-6411]), (1,![7288,-2144,3108,-1470,-7790,-844,3659]), (1,![4836,-8263,7970,-253,-829,8326,-5630])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,7,8,10,11,13,14,15,16,17,18,19,23,24]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 26209733 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-811,1873,-4696,-7508,-2968,826,-1328]), (1,![-3794,7149,-5115,4626,6281,-5945,3588]), (1,![6314,-2616,6412,4361,-2049,452,2447]), (1,![-6712,-6207,3264,1785,6893,7984,-8908])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,7,8,9,10,11,13,14,15,16,17,19,23,24]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 25948101 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![3739,1731,2384,5113,546,-2051,4060]), (1,![-2172,-9096,5862,639,2344,9092,-8895]), (1,![-3333,-377,1756,8348,8453,511,-1538]), (1,![8377,-3756,7540,1933,-4768,3584,1420])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,9,10,11,13,14,15,16,17,18,19,23,24]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 26210181 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-9003,981,-4546,5092,9683,-6834,85]), (1,![852,-5387,7155,7208,1399,1369,-485]), (1,![-4016,-5177,818,-4358,-1897,5630,-8472]), (1,![-1441,-6573,5238,1762,-813,4439,-5287])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,8,9,10,11,13,14,15,16,17,18,20,23,24,27,31]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 2308435813 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-8925,9350,-8808,1355,5633,-5661,2562]), (1,![1126,2481,-3574,-6641,-2300,1716,-1703]), (1,![-3449,-2173,1746,707,7035,7732,-9353]), (1,![-2676,-1295,2566,7317,3670,-2282,1744])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,10,11,13,14,15,16,18,23,24,27,31]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 2307255781 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![4581,-6156,9017,-2366,-3771,8634,-4761]), (1,![-3208,-4619,1942,5255,192,-1232,-1348]), (1,![-7732,-6200,-53,5929,5192,-344,-5557]), (1,![2985,-1520,3859,5623,-7666,-4878,6679])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,9,10,11,13,14,15,18,23,24,27,31]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 2307190757 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![866,3941,-4867,-7132,-5276,-8211,7202]), (1,![8732,2810,2281,-4625,-3196,2304,4576]), (1,![4661,-5152,6029,-4361,-7772,2050,1200]), (1,![-1120,-7072,5895,2950,-1235,4802,-5073])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,7,8,9,10,11,13,14,15,16,18,23,24,27,31]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 2307256229 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![5702,-4022,9097,5258,3262,7392,-3605]), (1,![-4774,-5378,1134,-7016,-1353,5390,-9128]), (1,![-1913,3081,-2768,1183,7815,1078,-1833]), (1,![6404,6737,-2878,-4659,5141,3888,556])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,9,11,13,14,15,16,18,23,24,28,31,32]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 6736440288 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-4196,1725,-2843,7503,3913,-6304,3684]), (1,![6398,-2129,8044,5328,1406,5003,149]), (1,![6140,7302,-3392,-907,-2963,-4500,9037]), (1,![-1934,-6257,3961,3805,-8597,-3868,2171])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,9,11,13,14,15,18,23,24,27,29,31,32]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 7139027936 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![5724,6779,-3265,-4978,3653,3207,643]), (1,![7139,2870,2960,6412,-1288,-2939,7974]), (1,![-3947,5283,-8781,-1746,-2029,-9001,5998]), (1,![815,-4228,1857,-5571,-8992,-191,-5])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,9,11,13,14,15,16,18,24,27,29,31,32]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 7130704864 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![2321,-210,2130,5535,-2668,-1702,2580]), (1,![8756,2753,3958,4086,-9162,-2628,7484]), (1,![-354,8894,-7273,-5491,1542,-5584,5057]), (1,![-4219,3640,-5186,4744,2556,-7681,3425])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,11,13,14,15,18,23,24,31]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 2172973027 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-850,-4350,4446,5981,4475,6519,-5658]), (1,![-5383,-5067,166,-7529,-2633,1723,-4971]), (1,![5298,2956,-478,-1831,-5900,-4481,6039]), (1,![-6497,6830,-8942,-2040,6182,-5868,2606])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,9,10,11,13,14,15,16,17,18,23,24,29,31,34]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 19889909667 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-1214,-2605,-941,-7717,-7377,5492,-5384]), (1,![-9801,-1374,-5180,-2809,6020,-1382,-5736]), (1,![1490,-4599,5474,5601,843,1744,-461]), (1,![480,-8376,6504,1082,-2936,8054,-6154])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,11,13,14,15,16,17,18,23,24,29,31,34]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 19889909603 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![3324,4617,-1194,7789,2312,-5280,7915]), (1,![-6104,-6383,3037,1852,-1658,471,-4656]), (1,![2902,-6144,7997,5467,-4931,1316,-63]), (1,![6577,416,5037,2448,8220,8375,-3956])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,9,11,13,14,15,16,18,23,24,28,31]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 2441472994 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-9330,-3830,-2991,-4803,-567,1677,-5883]), (1,![586,-3019,-23,-7264,-5196,5520,-5050]), (1,![-2875,8622,-9528,-4831,-5272,-7905,5886]), (1,![2078,-1364,500,-901,-6698,-2053,2286])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,7,8,9,11,13,14,15,16,17,18,23,24,28]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 294120394 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![5852,5685,53,3338,-6247,-5327,7872]), (1,![-3717,-5307,1736,1761,5023,2887,-5002]), (1,![5027,-2837,4801,-4905,-5352,7384,-3503]), (1,![-5162,5608,-8598,-7853,2661,-2957,846])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,8,9,10,11,13,14,15,17,18,23,24,26,33]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 8682663875 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![-4867,2707,-3926,210,8663,-1990,-1023]), (1,![5814,-5698,8774,7655,2787,6122,-1166]), (1,![-1391,2682,-2680,-2476,3630,296,-846]), (1,![-6367,-7279,630,-5933,1997,7645,-9841])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,8,9,11,13,14,15,17,18,23,24,29,33,34]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 26332294083 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![-1471,4882,-7475,-6629,-8623,-5764,4284]), (1,![-2689,-8598,3826,-5675,-2511,7939,-8700]), (1,![-1093,302,-2167,-4652,-2626,984,-1445]), (1,![9454,-1458,4977,1480,-3523,1661,1962])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![1,6,7,8,9,10,11,13,14,15,16,17,18,24,29,34]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

def face62 : Ticket ledger :=
  PaidTree.finishCover rows62_0 17734037442 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![2313,-7223,5496,4355,3404,5670,-4656]), (1,![-6007,-2125,-939,5800,8798,576,-2031]), (1,![-3397,6505,-1569,4249,2229,-8028,7403]), (1,![-6857,992,-8150,-5415,2453,1749,-4401])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,10,11,13,14,15,17,18,23,24,26]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 92728775 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![-2037,-2081,3135,8429,6252,-3815,2665]), (1,![4708,3526,715,-3545,-5874,791,1373]), (1,![3490,8585,-282,871,-5004,-7754,9365]), (1,![-7841,3085,-9464,-3950,1164,-4967,1815])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,8,9,11,13,14,15,17,18,23,24,25]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 59173838 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![1124,7590,436,4964,4832,-8415,9270]), (1,![-4597,-5001,3059,6877,7238,-2964,-3213]), (1,![-8757,2243,-8271,-2770,4528,-4505,-1515]), (1,![948,-3512,4693,4514,1932,295,-1193])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,9,10,11,13,14,15,16,18,23,24]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 25554767 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3826
