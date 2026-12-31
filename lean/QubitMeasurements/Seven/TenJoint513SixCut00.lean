import QubitMeasurements.Seven.TenJoint513SixBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness18 : List (Row 7) := [(1,![7421,927,8291,-3047,-3131,-1248,5908]), (1,![-3791,1442,3627,7804,-9349,7675,2157]), (1,![-2762,4959,-2172,5087,-606,-1951,-6515]), (1,![4782,8510,3653,1971,-1537,-5975,-4237])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,9,12,13,14,15,16,17,18,20]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 1569663 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![1090,7132,-5668,1400,1225,-3795,-6946]), (1,![4811,-4144,-2441,-9616,8581,-7362,1636]), (1,![-7740,-5404,-5078,1009,2992,4059,-538]), (1,![3966,-1647,6007,-2126,-3982,3856,6982])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,10,12,13,14,15,16,17,18]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 522109 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![3839,6376,7322,4363,-8443,1637,1565]), (1,![-4504,3675,-3829,6311,2868,-4609,-9538]), (1,![-3921,-6227,-5115,-2763,3010,4243,2517]), (1,![7040,2653,2350,-5786,3373,-7618,-454])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,9,12,13,14,15,16,17,18,20]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

def face25 : Ticket ledger :=
  PaidTree.finishCover rows25_0 1569783 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![4720,-5245,2885,-8937,2400,-360,7763]), (1,![5245,7512,-805,818,-3175,-2419,-2795]), (1,![-6996,-3825,-6868,-1,6094,-325,-3346]), (1,![1106,1181,-6619,-4408,6853,-9689,-4548])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,10,12,13,14,15,16,17,18]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 522229 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-3627,-7015,-7602,-6933,7649,1207,1725]), (1,![2924,-5550,3718,-5411,896,1088,7212]), (1,![7269,4456,-394,-4193,6321,-9704,-5911]), (1,![5042,-310,5310,-2242,-826,-1774,3165])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,11,12,13,14,15,16,17,18,20]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 1571706 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![2012,2773,-2463,-972,2556,-3633,-3823]), (1,![1753,-7877,4560,-6824,1848,1586,8554]), (1,![9166,3687,3071,-4420,3474,-8982,-2921]), (1,![2972,4078,7979,5737,-8829,1887,1908])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 4194168 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![9119,3532,5969,-5591,-1094,-4578,2141]), (1,![3404,5029,3360,5425,-6137,-701,-1577]), (1,![-1280,-1275,-5171,-5334,7762,-4951,-2944]), (1,![1891,7783,-5128,3289,919,-7349,-9177])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 524275 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-4840,-8376,-1495,-2759,2107,5026,5261]), (1,![-1478,1323,-7811,-2627,7073,-5244,-7689]), (1,![-4904,-2645,-5165,-445,3062,1581,-1747]), (1,![-7091,4589,-3165,9231,-6005,6684,-3176])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,10,12,13,14,15,16,17,20]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 1308537 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-175,2157,-5121,-2919,5168,-4575,-5883]), (1,![-6428,-8259,-4039,-6765,7857,827,1885]), (1,![-2307,4502,-6615,3784,1329,-1806,-7714]), (1,![-7301,-2613,-3695,5600,-3121,8665,1515])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,16,20]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 1179635 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![533,-7100,2347,-5701,4613,-1716,4183]), (1,![6881,3573,7846,-755,-6033,173,4299]), (1,![4459,4852,-2711,-3111,5576,-8937,-6582]), (1,![-5695,3639,-5054,7564,-3340,4133,-4544])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,8,9,10,12,13,14,15,16,17,18,20]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

def face14 : Ticket ledger :=
  PaidTree.finishCover rows14_0 1570669 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-1958,-7511,3404,-1666,-2421,7193,8184]), (1,![6535,-1434,7530,-8736,2384,-5561,4960]), (1,![-6966,-5345,-5351,145,6182,-195,-2521]), (1,![-2211,-3594,-1740,-4566,7086,-4155,-1423])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,8,9,10,12,13,14,15,16,18,20]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 1439719 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-816,533,3388,6281,-8820,7826,4496]), (1,![3941,8524,-873,5697,-3771,-3055,-6246]), (1,![9138,2777,8587,-4698,-2677,-4646,2931]), (1,![523,4395,-3742,2445,879,-2789,-5670])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,11,12,13,14,15,16,18,20]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 1441763 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-846,6929,-5345,1847,4962,-6213,-9073]), (1,![4588,5882,4703,2181,-2697,-4153,-2032]), (1,![-8816,1963,-4060,7827,-3624,6289,-3612]), (1,![677,3674,5725,5526,-7411,2133,672])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,10,12,13,14,15,17,18,20]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 1505149 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![977,-4848,840,-4335,3189,-134,4570]), (1,![-4241,5364,-1295,8386,-6254,4053,-5784]), (1,![812,-3630,8242,2765,-6696,2505,6753]), (1,![-8964,-5874,-5444,1783,2412,8788,99])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,9,10,12,13,14,15,16,17,18,20]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 1570429 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![-4166,-2244,961,4692,-1159,3120,-1090]), (1,![-7776,-2819,-3347,4831,849,9256,-2471]), (1,![-1840,7816,-6156,4270,-738,-154,-9619]), (1,![4330,5087,7068,6031,-9867,-2127,370])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,9,10,12,13,14,15,16,17,18,20]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 1570549 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![3783,-1979,4558,-5309,1252,-3246,5106]), (1,![-2161,-6776,5102,1567,-3728,4378,7987]), (1,![8229,3945,6327,-2401,-2004,-8316,1288]), (1,![3642,5880,3624,7972,-8971,-1049,-2904])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,9,10,11,12,13,14,15,16,18,20]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 1441523 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![2327,84,5922,2063,-6305,3763,4803]), (1,![-318,126,3551,5417,-6977,5253,2904]), (1,![-4815,-9493,-1002,-5825,3211,6342,7619]), (1,![8442,3133,7161,-5695,-1101,-4241,3226])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,12,13,14,15,16,18,20]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

def face26 : Ticket ledger :=
  PaidTree.finishCover rows26_0 1440755 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-1917,3141,-6442,115,6184,-3523,-9130]), (1,![-6553,-5444,2051,9488,-6709,7367,118]), (1,![-3059,-4346,-4164,-317,2064,4045,455]), (1,![6633,6447,6076,-3135,-3527,-4114,4048])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,8,12,15,16,17,18,20,22,23,24,25,27]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 198676831 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-4248,-8335,2940,1620,-437,6226,5327]), (1,![6776,4278,-3196,-8605,5065,-6504,458]), (1,![-2903,3041,-2970,4727,-3051,3862,-4246]), (1,![-5251,-1714,-8502,974,8050,-1992,-7304])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,8,10,12,15,16,17,18,22,23]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 13079901 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-4393,-7416,2784,4501,-4106,7212,6382]), (1,![-7792,-5605,-4052,6491,-1809,6538,-663]), (1,![-4418,-743,-8424,-2850,7981,-1844,-4923]), (1,![655,-3604,2198,-5426,4016,-780,5878])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,8,10,11,12,15,16,18,22,23]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 12950875 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![8382,6342,8335,-3028,-6714,-3678,5613]), (1,![-2094,-6045,1363,819,-4883,9061,7940]), (1,![3593,1898,-4656,-9457,4789,-1222,2119]), (1,![-3522,-4427,-2636,829,2847,1683,-960])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,12,15,16,17,18,20,22,23,26]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 81236439 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![5650,1206,116,-7842,764,-524,4669]), (1,![4101,-355,7504,-1178,-6533,5467,7825]), (1,![1142,1563,5549,4069,-7420,4723,2752]), (1,![-7065,-9795,3583,4530,1281,6892,3060])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,10,12,15,16,17,18,22,23]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 13080021 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![-2760,2895,-8674,-1136,6510,-3678,-8162]), (1,![-6811,-8440,-447,2748,1177,8168,4932]), (1,![6278,4474,4951,-1417,-4920,61,1122]), (1,![-2557,564,87,9440,-5655,4439,-2785])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,10,11,12,15,16,18,22,23]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 12950995 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-4881,1222,-8858,1220,1345,3054,-7802]), (1,![6132,6208,3692,-396,-5244,-2529,-530]), (1,![725,1635,-2636,-5275,6460,-4782,-3253]), (1,![-6165,-7567,954,8396,-5377,7834,5314])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,8,10,11,12,15,16,20,22,23]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 13737307 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![1566,5825,-4588,-2835,590,-1908,-6474]), (1,![-3875,-5975,2671,7016,-3151,6161,5762]), (1,![7710,4866,5285,-4933,-1734,-7497,1083]), (1,![4801,2578,6622,4285,-9310,1471,4865])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,10,11,12,15,16,20,22,23]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 13737427 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-3289,-6074,1504,2456,-1426,3383,3923]), (1,![-4874,-3012,-7130,-263,8590,-2117,-4662]), (1,![-3119,-7249,2673,1831,-2687,5909,6214]), (1,![-7459,-1197,-6302,9514,-4114,7008,-4921])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,10,12,15,16,18,20,22,23]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 13997391 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-5471,-160,-7388,5949,-1147,3421,-5897]), (1,![-7986,-9887,-680,6202,-455,7932,5341]), (1,![-1746,-944,-400,3599,-3817,3541,334]), (1,![-1790,1138,-6691,-3627,9159,-3579,-6047])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,8,10,11,12,15,16,18,20,22,23]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 13999435 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-5343,1707,-7432,7630,-539,3787,-6128]), (1,![-109,-4341,5134,3021,-6692,7373,7885]), (1,![1989,4537,5,2641,-6249,3375,-455]), (1,![-8214,-7591,-4287,5064,3980,4457,-159])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,10,12,15,16,18,20,22,23]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 13997511 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![-593,-5100,7699,3470,-6732,5528,9443]), (1,![8680,7555,5165,-3854,-4179,-6612,-1068]), (1,![-3785,1043,-3576,8542,-3201,4633,-3024]), (1,![-3153,-3973,-1109,307,5189,-2055,-713])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,8,10,11,12,15,16,18,20,22,23]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 13999555 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![-666,3293,-699,2048,-1781,1339,-1646]), (1,![-9730,-3581,-5337,7935,112,6400,-5398]), (1,![-2197,-8033,766,-312,-3397,7092,6781]), (1,![138,-3430,8390,5719,-9232,2628,4705])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,8,10,12,15,17,18,20,22,23]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 14062941 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![8175,4143,8953,-1201,-5400,-4188,3616]), (1,![4098,6978,-2931,-5329,6336,-8751,-5880]), (1,![3050,5724,-2516,-3518,4255,-2119,-5234]), (1,![2650,-1155,2210,-7600,3544,-629,4991])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,8,10,11,12,15,18,20,22,23]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 13933915 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![7573,2532,4923,-6082,-1,-7396,4491]), (1,![1395,4888,-8380,-4847,8511,-4986,-7138]), (1,![3621,8290,1521,1728,-5061,-2772,-3225]), (1,![-5248,-969,-1787,6040,-1384,3565,-4294])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,10,12,15,16,17,18,20,22,23]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 14128221 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![1586,-5676,8847,724,-4685,1376,9298]), (1,![-2893,571,2409,7978,-5112,3615,-2843]), (1,![-9425,-8056,-3600,4316,5649,8704,-2162]), (1,![-475,1584,1710,4140,-4466,3037,-862])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,10,12,15,16,17,18,20,22,23]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 14128341 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![987,467,1448,398,-1474,905,618]), (1,![-9094,-7561,-6288,2901,3258,7922,103]), (1,![-1630,-6507,7140,5251,-7755,3412,8806]), (1,![3691,-484,2710,-7988,5199,-4650,4692])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,10,11,12,15,16,18,20,22,23]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 13999195 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![4255,4735,634,-2340,156,-7503,-2585]), (1,![2879,1570,6722,6684,-9738,-510,2072]), (1,![-8386,-4437,-5448,7045,2054,6243,-2916]), (1,![1800,7442,-4969,421,943,-2105,-8971])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,10,11,12,15,16,18,20,22,23]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 13999315 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-430,288,4963,4463,-6441,809,1362]), (1,![6064,4699,-652,-7805,4672,-5979,-1064]), (1,![-6336,-8765,-770,3616,-774,7874,5941]), (1,![-4780,-996,-8621,2463,6004,1259,-7854])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,11,12,15,16,17,18,20,22,23]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 14129498 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-4338,-7242,1942,2451,-4016,8878,8780]), (1,![7667,4739,4478,-7158,-3661,-2373,4600]), (1,![-882,-329,5511,6304,-5969,1199,1284]), (1,![4645,4995,6765,1723,-5899,-3750,-250])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,7,8,11,15,16,17,18,20,22,23,26]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 81234386 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
