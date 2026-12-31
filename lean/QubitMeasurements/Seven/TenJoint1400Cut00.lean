import QubitMeasurements.Seven.TenJoint1400Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness61 : List (Row 7) := [(1,![-2532,6112,-3303,7891,-6555,-8440,-1107]), (1,![-8780,-6138,-3190,5549,2887,-4008,-2962]), (1,![3582,-2998,8848,1479,-5371,-2263,9347]), (1,![-1910,-3995,-777,-2176,4453,2751,-1618])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,9,10,11,12,13,15,17,19,20,21,22,24,28,33,34]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

theorem check61_1 :
    Thirteen.Loss.Test (select ledger ![37,38]) witness61 := by
  decide +kernel

def rows61_1 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_1

def face61 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows61_0 rows61_1) 438379921308 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![-9044,-2914,-5530,2346,4776,-1212,-9407]), (1,![-4051,2337,-1677,6538,-3981,-5113,-1663]), (1,![618,853,-5160,-7183,4064,651,-2103]), (1,![1179,9236,-6321,369,-6694,-8482,2073])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,8,9,10,11,12,14,15,18,19,20,24]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 18669469 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![5596,9225,-991,-2452,-2520,1560,-458]), (1,![2448,3033,5201,2764,-6306,-3227,5685]), (1,![-867,-762,-5864,-3999,6360,4255,-6268]), (1,![7869,-2258,6129,-8387,3663,8308,5308])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,10,11,12,13,15,19,20,22,24,28,36,38]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 343888412596 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![4485,-8793,5709,-4408,5084,8517,2543]), (1,![-722,1063,-7728,-6821,7920,3972,-6966]), (1,![-8569,-4641,-2707,4647,2331,-1720,-6706]), (1,![2433,23,-575,-3527,2444,2950,-148])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,11,12,14,15,16,18,19,20,21,22,23,24]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

theorem check78_1 :
    Thirteen.Loss.Test (select ledger ![26,27,28,29,31,32,33,34,36,38,39,40,43,45]) witness78 := by
  decide +kernel

def rows78_1 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_1

def face78 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows78_0 rows78_1) 46006582239158 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![6945,7095,-2062,-4925,-3342,-1425,4104]), (1,![5565,-7038,6897,-6041,6059,8840,3425]), (1,![-2291,64,2184,5805,-4795,-4187,2426]), (1,![3940,-325,6587,2353,-5395,-1510,8094])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,10,11,12,14,15,20,21,23,24,29,33,38,45]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 35468405170101 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![5725,2305,-1421,-7293,3687,5411,-430]), (1,![-5149,-8827,-4385,-1957,8769,5220,-7474]), (1,![-251,-3667,4622,-3,929,1508,2684]), (1,![6374,-1818,7574,-6554,2937,6417,6061])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,10,11,12,15,20,22,23,24,27,29,30,31,32]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 8217731004 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![-7419,-412,-4665,8735,-4818,-8559,-3243]), (1,![-4243,-5371,4340,4709,-733,-1482,1868]), (1,![-4191,-8418,-1104,-1218,8273,4875,-5788]), (1,![3063,302,7626,-126,-2791,872,7244])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,12,13,15,20,22,23,24,25,28,32,36,38]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

theorem check56_1 :
    Thirteen.Loss.Test (select ledger ![46]) witness56 := by
  decide +kernel

def rows56_1 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_1

def face56 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows56_0 rows56_1) 70716968974328 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![-1870,-4689,3620,366,2274,2211,77]), (1,![8941,3137,8330,-6191,-1165,1910,9088]), (1,![-336,-8141,1899,-5780,9141,8565,-3482]), (1,![4052,-1369,3725,-5302,3143,4252,2293])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,8,9,10,11,12,15,24,29]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 553689021 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![2142,-184,44,-3409,2509,2728,-128]), (1,![5000,7467,-4872,-3654,-2334,-1683,536]), (1,![442,6573,-396,5047,-9363,-8337,4647]), (1,![8379,989,8722,-7038,760,4495,8836])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,10,12,15,18,20,21,24,29,38]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 275435001853 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![-7873,-3227,-4580,1457,5279,1753,-7394]), (1,![-5818,-456,-2320,4076,494,-2540,-4654]), (1,![1625,8607,-7897,-1898,-1231,-2966,-4669]), (1,![-1228,3907,3355,8811,-8387,-9036,1360])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,9,10,11,12,14,15,18,19,20,21,22,23,24,28,29]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

theorem check140_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,35,38,42,44,45]) witness140 := by
  decide +kernel

def rows140_1 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_1

def face140 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows140_0 rows140_1) 57514745716382 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![2060,1874,7908,7432,-7165,-2486,5238]), (1,![6651,-392,5671,-3626,-766,5000,6496]), (1,![-6189,-5036,1628,5411,1601,1058,-4133]), (1,![-3633,-8424,1625,-1522,6744,8227,-3643])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,9,10,12,13,14,15,20,22,24,28]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 290518686 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![3649,-3881,4200,-3943,2094,4964,5063]), (1,![-2442,-2742,-5998,-5964,9576,7916,-6429]), (1,![-8029,-3104,-1728,5484,1537,-2922,-5382]), (1,![4029,8232,-6586,-4335,-1237,-2034,-2014])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,9,10,12,13,14,15,16,17,18,19,20,21,22,23,24]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

theorem check133_1 :
    Thirteen.Loss.Test (select ledger ![26,28,29,30,32,33,34,35,36,38,40,42,43,44,45,47]) witness133 := by
  decide +kernel

def rows133_1 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_1

def face133 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows133_0 rows133_1) 208217699251930 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![-7065,-1743,-1389,6289,-826,-3055,-4494]), (1,![-2937,7194,-6608,4240,-6437,-8276,-3080]), (1,![-5842,-6672,4486,5768,936,245,-804]), (1,![2702,817,5853,3030,-7549,-4700,8346])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,9,10,12,13,14,15,16,18,19,20,21,22,23,24,25]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![28,29,30,33,36,38,47]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 rows26_1) 141091621697265 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![1250,-4986,9966,-938,1066,2049,8456]), (1,![-6889,-7893,402,1080,6266,3523,-4666]), (1,![-2280,-3545,-474,-990,3925,2772,-2589]), (1,![6764,-501,-530,-9846,6646,8700,-68])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,9,10,12,14,15,18,20,24,33]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 8608077501 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-2612,575,1653,7005,-3375,-2248,-1385]), (1,![-682,6874,-3606,1595,-5326,-8675,2100]), (1,![6233,263,9177,4876,-6173,3683,6325]), (1,![-7338,-7234,158,4958,4701,2471,-7324])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,8,9,10,11,12,13,14,15,16,21,24]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 19005338 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![-5461,252,-6099,3431,2284,-2657,-5826]), (1,![7258,9079,130,-4347,-3984,1951,773]), (1,![-2682,2032,-7589,-2374,5891,2511,-8088]), (1,![3208,-3655,2274,-7980,6647,9100,-148])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,7,8,9,10,11,12,13,15,16,18,20,21,22,24,33,35,37]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

theorem check62_1 :
    Thirteen.Loss.Test (select ledger ![38]) witness62 := by
  decide +kernel

def rows62_1 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_1

def face62 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows62_0 rows62_1) 455291027416 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![4722,9587,-5110,-2335,-4496,-5234,548]), (1,![-1208,-1835,1585,1492,161,477,65]), (1,![1742,2008,7274,7040,-8928,-6640,6987]), (1,![-8555,-817,-4295,6537,202,-5317,-7132])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,9,10,11,12,13,14,15,16,18,21,22,23,24,26,29]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

theorem check135_1 :
    Thirteen.Loss.Test (select ledger ![30,38]) witness135 := by
  decide +kernel

def rows135_1 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_1

def face135 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows135_0 rows135_1) 276587478746 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![-251,-2249,-2921,-6403,6739,3216,-3636]), (1,![-5400,2528,-8653,-356,831,-6368,-5568]), (1,![-7512,-3643,-144,7549,486,-2218,-5444]), (1,![-3785,-8675,4069,1364,7324,6646,-5111])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,12,13,14,15,21,24]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 18937817 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-8929,-4119,-1641,6601,792,-3407,-5251]), (1,![-929,-4528,-1398,-4017,8032,6276,-4902]), (1,![964,-5404,8377,4998,-4204,-159,6377]), (1,![-4298,5771,-5015,3911,-4142,-6996,-2777])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,9,10,11,12,13,14,15,16,18,21,23,24,33,34]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 25797459888 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![-58,-8985,9244,3475,1341,4046,4185]), (1,![-7953,-1192,-3440,5541,671,-3164,-6335]), (1,![2717,4124,1319,1973,-8100,-5288,6503]), (1,![-5417,909,-974,7301,-5668,-6756,-195])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,8,9,10,12,13,14,15,16,18,21,24,33]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 8609200049 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-4728,4502,-6792,5757,-4702,-6839,-3995]), (1,![1078,3896,1568,3498,-8668,-6951,5975]), (1,![-357,-5693,6987,1552,-255,624,5099]), (1,![-8737,-5668,-1606,7224,1633,-2122,-4724])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,12,13,15,16,18,20,21,24,33,34,38]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 300668008433 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-5086,-5878,2508,4235,470,-1287,57]), (1,![-1500,7005,-2655,6731,-9067,-9113,1249]), (1,![-2008,-626,-7095,-1408,4072,1680,-7099]), (1,![-8236,-3995,-6026,5895,979,-3530,-6929])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,12,15,18,20,21,22,23,24,29,34,35]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

theorem check72_1 :
    Thirteen.Loss.Test (select ledger ![36,38]) witness72 := by
  decide +kernel

def rows72_1 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_1

def face72 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows72_0 rows72_1) 395706669052 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![3144,-193,6915,1252,-3439,1187,4816]), (1,![-205,-4098,4460,309,2276,4098,457]), (1,![7885,8347,821,-4437,-7827,-4638,7718]), (1,![5281,-3670,5622,-8867,4659,7763,4125])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,11,12,15,18,22,24]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 21274585 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![5211,5858,-4749,-5738,-1104,-656,156]), (1,![-1452,-5662,-423,-5623,9781,9179,-3976]), (1,![7798,-1307,7010,-4690,-1147,3555,9069]), (1,![-3148,-5648,5302,3667,1334,1632,1377])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,9,10,12,13,14,15,16,21,22,23,24,25,30,33]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 9728816857 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![6599,8760,-3722,-1917,-5013,-3565,2331]), (1,![3458,-711,8164,1826,-4323,-2179,8799]), (1,![-4544,2233,-4100,4266,-2130,-3844,-4043]), (1,![-4882,4213,-1635,8647,-7185,-8231,-877])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,9,10,11,12,14,15,18,21,22,23,24,29,30,33,34,38]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 302290099889 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-1659,-2942,-6550,-4421,6314,4381,-7341]), (1,![5556,6641,-1252,-653,-4549,-3215,3984]), (1,![2295,-6616,7450,-5226,5909,7586,3744]), (1,![-7816,-1857,-124,7259,-2122,-3591,-4025])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,7,9,10,11,12,14,15,24,29,30,38]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 276505353913 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-9745,-8191,-6126,2418,7252,-271,-9062]), (1,![-770,524,-3110,-2227,2997,2544,-4218]), (1,![1621,-4458,-990,-8653,6195,6108,-257]), (1,![1338,-3570,7197,3781,-166,7492,-40])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,8,9,10,11,12,13,15,17,19,22,24,27,28,31,32]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 6866780062 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![1937,-6357,7309,1184,2638,9114,-693]), (1,![-5998,-1181,-3570,2763,1409,-2914,-5161]), (1,![-7743,-7319,-2596,1070,6711,2125,-8438]), (1,![-539,2143,5203,9476,-6781,-1976,1289])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,8,9,10,11,12,14,15,19,24]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 17358750 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![5299,6048,5936,2098,-7782,-2723,6869]), (1,![885,6933,-6416,-4063,3771,2795,-5533]), (1,![-799,1966,1051,3188,-3403,-3031,1009]), (1,![8395,-3385,4741,-8301,3689,8693,4601])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,11,12,15,17,19,20,22,24,28,31,32,33]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![35,38]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 324561182646 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-8099,146,-5278,7661,-3052,-7888,-6211]), (1,![-828,-795,5730,3641,-3701,-3157,4891]), (1,![-5788,-9457,472,558,5269,2063,-2500]), (1,![450,3144,6249,5265,-7015,-4851,5588])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,11,12,15,22,23,24,26,27,30,31]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 3451951806 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-6290,-3907,-7234,2412,3117,-2086,-7473]), (1,![6246,5096,-5097,-7981,4022,5604,-2408]), (1,![3774,6511,3895,1298,-6641,-4046,6007]), (1,![2674,-4044,2550,-5365,5476,6918,1496])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,9,12,13,15,22,24,27,28,31]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 2571154106 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![5913,-647,733,-7925,4826,7469,1609]), (1,![1198,-5949,7871,306,-1349,83,7338]), (1,![5889,7812,6109,1782,-8188,-2749,6564]), (1,![-5375,-1770,-413,5823,-2796,-6053,-668])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,9,12,13,15,22,24,27,28,31]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 2571154102 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![2823,7564,-7691,-2008,-1899,-3509,-2499]), (1,![3740,-1983,-4690,-8841,8782,9077,-3464]), (1,![7449,4344,3240,-4129,-1903,1617,6929]), (1,![4747,4467,2887,-857,-3954,-1632,5807])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,9,12,13,14,15,19,22,24,26,28,38]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 275235009274 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-4204,-3212,3000,9345,-2861,-3056,-423]), (1,![-812,-6177,1131,-2760,4938,5374,-1243]), (1,![2825,5414,-1270,-2127,-4453,-6699,5592]), (1,![-8583,-4710,-9385,-717,6897,-4110,-8184])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,9,10,11,12,13,15,16,18,22,24,30,32]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 5390057434 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-9172,-5971,-647,7047,762,-2829,-6324]), (1,![-2317,3299,-6817,-2965,3653,-1111,-5532]), (1,![1721,-3886,-1621,-6366,9249,7722,-4666]), (1,![2741,-6192,7103,1004,718,5578,2758])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,9,10,12,13,14,15,16,22,24]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 21100466 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-6669,-6889,2365,8394,-3739,-5779,441]), (1,![942,708,4410,3663,-6035,-3078,4646]), (1,![5735,2711,6297,-165,-6238,-691,8055]), (1,![-4660,6684,-5940,4010,-3265,-7525,-3649])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,10,12,13,15,16,18,19,20,22,24,26,31,32]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

theorem check87_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,36,38,46]) witness87 := by
  decide +kernel

def rows87_1 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_1

def face87 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows87_0 rows87_1) 70779003582450 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-604,-1767,6237,4695,-5085,-3495,5067]), (1,![-737,-6378,7435,2293,-598,1049,4889]), (1,![-9492,-1728,-2267,8053,-1900,-6126,-5773]), (1,![-2996,-7293,-814,-2799,8376,7009,-4132])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,9,10,12,13,14,15,16,18,19,22,24,30,32,33,38]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 288858437362 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![7982,8059,4321,-2976,-4835,1452,5307]), (1,![5839,-3050,2919,-8828,6601,9452,1688]), (1,![291,4930,-7242,-2803,3176,1730,-6768]), (1,![-1446,-1194,-4510,-2311,4790,2353,-4814])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,9,10,11,12,13,15,20,22,24,30,32,36,38,46]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 70717732339696 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![4555,1967,-3971,-6996,4305,4839,-1186]), (1,![-2987,-9649,1515,-2554,7438,6453,-1893]), (1,![8346,-1345,6942,-4379,-537,4302,8581]), (1,![803,1092,-5807,-5034,5083,4052,-4622])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,9,11,12,14,15,22,23,24,26,30,38]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 276048173746 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![-1562,-4447,4345,299,1416,176,4227]), (1,![4586,-2225,8393,-4682,1550,5105,8314]), (1,![8560,8147,1481,-3956,-4051,3347,1763]), (1,![1800,-2982,-2909,-7894,8897,7917,-3144])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,9,10,12,15,18,20,21,22,23,33,34,35,37]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 197584525148 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![7943,2989,5949,-3027,-7042,-2625,9076]), (1,![3824,-7693,7806,-7464,5746,8556,3667]), (1,![2922,1639,-1143,-5530,2656,4214,-1860]), (1,![-3705,-5402,1529,2128,3212,1456,-837])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,8,9,10,12,15,20,21,33,38]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 283471026077 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![4575,3034,3954,210,-8083,-4746,8059]), (1,![-471,3658,-2288,2718,-4761,-5083,704]), (1,![-3910,-8678,5606,4116,2782,1537,1987]), (1,![-7971,1448,-6905,8695,-2058,-7018,-5531])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,12,13,15,16,20,21,24,33,38]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 283487877081 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![328,-482,6123,5594,-7796,-5241,6299]), (1,![-6052,-1607,-216,7497,-4099,-6851,-747]), (1,![2521,9692,-963,460,-4303,-2560,787]), (1,![7542,-1795,7843,-3503,-1970,4362,7689])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,9,10,11,12,13,15,16,17,18,19,33,34,35,39]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 609886388146 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-8957,-3343,-4749,3007,4612,-714,-8069]), (1,![2189,-2950,-1008,-5925,6553,6962,-1177]), (1,![252,-8950,8366,1729,217,2454,5639]), (1,![3861,-6,-2533,-7269,5977,6707,-1299])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,9,10,11,12,13,14,15,16,18,33,34,38,39]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 850403917490 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![-3263,1150,-6199,-2732,4807,344,-6653]), (1,![-4156,6226,-2992,6693,-7131,-8930,-664]), (1,![7804,3759,4156,-1951,-3638,2873,5336]), (1,![3340,6764,-5943,-6627,3576,3443,-5177])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![1,5,7,8,9,10,11,12,13,14,15,16,33,39]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

def face82 : Ticket ledger :=
  PaidTree.finishCover rows82_0 558345879458 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![6117,7598,-457,-2471,-4468,-783,3245]), (1,![5475,-1782,6882,-101,-3217,2775,7329]), (1,![-5480,1978,863,9473,-8195,-9391,-49]), (1,![1600,-5930,7188,2030,-1583,1864,5977])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,8,9,10,11,12,13,14,15,16,18,23,33,34,35,38,39]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

def face83 : Ticket ledger :=
  PaidTree.finishCover rows83_0 884772044594 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![-3822,3771,-4199,4553,-2517,-6092,-3893]), (1,![-8276,-7433,-4786,-1305,8051,851,-5818]), (1,![741,2812,-5198,-4309,3254,3515,-4944]), (1,![4041,4754,-5694,-7680,4271,7056,-5151])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,7,9,10,11,12,13,14,15,16,18,21,24,33]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 8609201866 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![2596,-4890,7610,-5036,4687,5266,4706]), (1,![-8511,-8628,-409,3706,4825,-927,-1945]), (1,![4552,-1269,3797,-6673,4706,6640,476]), (1,![-292,-130,5243,4044,-5709,-5225,8592])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,8,9,10,12,15,20,24,33,45]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 35192979888109 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
