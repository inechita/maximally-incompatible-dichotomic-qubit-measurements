import QubitMeasurements.Seven.TenJoint1688Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1688
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![5162,8140,7569,-1871,-5791,-70,7266]), (1,![7624,-2453,4617,8158,3679,5486,5279]), (1,![-3829,-5150,1503,-3484,-5133,-7707,3284]), (1,![-739,1092,4372,-4217,-5154,-3237,2922])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,19,21]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 2752510 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![1544,-4314,3396,5797,5172,2105,3556]), (1,![-6695,-1375,-1643,-6537,-5173,-7309,-5631]), (1,![-6577,-4270,-4932,4258,6211,-4923,-6848]), (1,![3083,7826,-7837,2348,2809,4231,-2955])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![22]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 8388574 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![7463,3926,3214,2240,1411,6229,3281]), (1,![1214,8629,-5546,-4557,-4776,-4512,2674]), (1,![-2771,-904,-7652,6360,6916,100,-8941]), (1,![-5927,-3048,586,-5810,-5229,-6389,1455])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 4194238 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![674,1964,-3215,4189,5665,2985,-3439]), (1,![2194,-4299,8795,-4611,-5240,1952,3807]), (1,![-5073,-7619,1060,-3863,4213,3135,-8419]), (1,![8305,4425,3343,6801,4763,8800,1668])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 4194300 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![7086,1830,47,7858,7492,8584,-816]), (1,![5285,-2354,8044,5804,3004,4215,5102]), (1,![16,-1290,5595,-1269,-3782,-2913,5791]), (1,![-4673,-9456,1992,1716,4530,228,-6305])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 4194298 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![-6150,-8820,2486,-1666,3966,740,-8693]), (1,![7523,2281,4849,3982,5302,9266,-1938]), (1,![-792,3296,-2252,-2077,-4122,-3477,3097]), (1,![2220,-2473,-8075,8777,6257,-1216,3326])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,12,13,14,15,16,17,19,21]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 2881406 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-1953,-7214,6736,3346,4987,4436,-3706]), (1,![-9752,-5774,6132,-7185,-4268,-7689,-5332]), (1,![-371,-2033,-3756,4193,6707,4201,-7406]), (1,![-962,3236,-1703,-4425,-3451,-1880,-1723])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,18,20]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 1572223 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![1483,-5409,4031,7524,6059,-299,4132]), (1,![-7036,-8235,6312,-2562,-1857,-6638,-820]), (1,![1490,480,5516,-5590,-7678,-7159,4845]), (1,![-6786,-1638,-3670,-2358,936,2139,-7665])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,18,20,21,22]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 7732735 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![6336,3006,4377,349,-3172,1984,6712]), (1,![-1395,-9022,7812,-1318,2400,6839,-4034]), (1,![6729,2372,3427,2511,-892,3251,5739]), (1,![-3551,1980,2837,-9582,-9130,-6221,2391])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,12,13,14,15,16,17,18,20,21,29,30]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![31]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 rows38_1) 3761763326 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-1918,-6779,6072,2143,1241,-1202,1542]), (1,![-7403,-6007,-2599,-1634,1930,-4126,-5394]), (1,![2036,840,-4423,3352,7541,6633,-7525]), (1,![6111,-4151,6066,9027,6152,6125,3446])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,22,25,27]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 173014778 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![5432,-2323,6411,8771,5524,6461,5327]), (1,![-6662,-8618,6754,-1959,-2706,-5924,1371]), (1,![-2762,-4209,783,4355,6521,4259,-4242]), (1,![-4296,-1614,-3558,488,4429,2236,-7193])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,22]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 4455931 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![4414,-1404,3213,5001,3726,4782,6103]), (1,![-3206,-4728,-1515,7676,8849,920,-2195]), (1,![-2727,-7766,9340,-2078,-2356,-4415,3909]), (1,![7924,3916,358,3425,1499,7388,6529])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,10,11,12,13,14,15,16,17,22]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

def face14 : Ticket ledger :=
  PaidTree.finishCover rows14_0 4455903 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![7373,4470,-2389,5022,3109,5303,1062]), (1,![-6157,2427,-8505,-2107,234,-6500,-5256]), (1,![-2031,-8582,695,6629,5696,658,-496]), (1,![1894,672,-4631,5135,7604,5401,-8425])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,10,11,12,13,14,15,16,17,18,22,23]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

def face26 : Ticket ledger :=
  PaidTree.finishCover rows26_0 13106878 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![818,2287,971,-6109,-6166,-4806,3439]), (1,![9918,7285,-1032,2181,1931,5769,4769]), (1,![-44,2185,1010,-7596,-7618,-6428,3469]), (1,![-971,6076,-9846,-448,438,-1511,-7306])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,22]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 4455871 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![4686,-2949,2499,5558,2173,2666,8225]), (1,![8646,7566,-8771,7691,7448,5860,-406]), (1,![1173,-3833,2402,3113,6301,7619,-5091]), (1,![1373,4398,-3322,-496,275,700,-2498])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,10,11,12,13,14,15,16,17,18,22,26]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 71826557 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![337,4831,-7480,-504,3463,5428,-9154]), (1,![8062,7004,-5933,2713,450,3343,3719]), (1,![4223,-5033,-1699,9099,9041,6842,951]), (1,![-4128,-1502,2436,-3094,-2459,-3541,-1201])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,10,11,12,13,14,15,16,18,22,26]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 71695487 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![-7856,-3174,900,-4086,-734,-3891,-7357]), (1,![-861,-2586,-1867,3861,2652,-2281,2309]), (1,![-1331,7006,-4516,-6969,-7506,-6755,827]), (1,![-5979,-5842,8677,-4452,-6005,-5831,6311])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,10,11,12,13,14,15,16,17,18,22,26]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 71826495 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![-9550,-6633,6827,-5454,-3284,-5957,-3233]), (1,![-2354,6483,-4177,-7737,-6787,-4034,-2887]), (1,![-1797,1769,-1359,-3147,-5985,-6507,5096]), (1,![-51,-3289,5838,687,-2705,-2426,7431])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,10,11,12,13,14,15,16,17,18,19,22,23,26]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 80739451 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![4457,5792,-458,-132,-1201,2741,1781]), (1,![-174,2457,7351,-6190,-8999,-6102,6299]), (1,![8230,-2306,2662,7788,3532,5694,6911]), (1,![-3514,-7421,6217,-998,-2255,-4776,3059])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,10,11,12,13,14,15,16,18,22,23]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 12975358 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-412,5244,-9809,1933,4455,-749,-6402]), (1,![3622,8381,1297,-5442,-5605,2579,-342]), (1,![-270,-1482,876,517,3798,4498,-5852]), (1,![9307,219,1144,8146,5856,8517,4962])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,9,10,11,12,13,14,15,16,17,18,22,23]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 13106910 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![-4276,5853,-7781,-5243,-2186,-5252,-5260]), (1,![5684,3225,-4554,7949,8154,8126,-2959]), (1,![6859,6998,762,601,-3919,855,7546]), (1,![-1529,-2520,4256,-2990,-3655,-2373,2570])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,22,23]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

def face25 : Ticket ledger :=
  PaidTree.finishCover rows25_0 13106428 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-995,6873,-6286,-3689,-316,501,-5919]), (1,![6726,149,4297,5164,7700,9842,-3741]), (1,![-1434,2501,6383,-7157,-6015,183,-1158]), (1,![-7190,-6816,1116,-2911,2101,-1680,-7044])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,9,10,11,12,13,14,15,16,17,19,23,24,25,27]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 193724024 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-2425,-3943,-411,1879,4900,3000,-6155]), (1,![-1479,-1509,-2601,2632,5484,2883,-6551]), (1,![-9586,1258,-2250,-9451,-6718,-8558,-3077]), (1,![-109,-8976,9380,-435,-871,3071,3117])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,22,23,25,27]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

theorem check53_1 :
    Thirteen.Loss.Test (select ledger ![29,30,31]) witness53 := by
  decide +kernel

def rows53_1 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_1

def face53 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows53_0 rows53_1) 3939498746 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![8766,4103,3130,7283,2324,6246,5020]), (1,![560,8091,-6560,3857,1518,-2565,775]), (1,![-3789,2869,-6450,281,4477,-602,-6611]), (1,![-2910,-3073,2354,-5655,-8499,-7351,5520])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,19,22,28]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 273415932 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![-5943,-4166,-6335,1366,4499,-3417,-4544]), (1,![-4797,-8142,6926,-4658,-3791,-2117,10]), (1,![-1928,-649,-3103,742,-5242,-7816,8091]), (1,![-6159,3989,-1500,-8710,-6155,-4767,-3725])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,10,11,12,13,14,15,16,17,19,23,28]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 277610108 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-7053,-4521,-294,-4406,-6054,-9535,2338]), (1,![-3583,-4769,-8432,5142,7788,-308,-4115]), (1,![5973,-7063,5339,7357,447,-371,8589]), (1,![-1313,-2629,548,-65,-1575,-2972,1949])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,22,28]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 272760574 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-7955,-3531,-1660,-5126,-5709,-9751,1242]), (1,![-5028,3295,-2832,-6338,584,1008,-8852]), (1,![-3377,-8246,-3394,4777,7695,1051,-4433]), (1,![15,-2944,8814,-3274,-2800,1667,656])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,23,28]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 276954878 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![6272,-7061,2983,6801,6818,8673,-866]), (1,![4792,2702,-5219,7153,6438,3682,-965]), (1,![-6103,2190,-6541,-1127,3414,-1089,-9632]), (1,![-654,-6167,4589,-1136,616,3165,-2351])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,11,12,13,14,16,21,22,23,29,30,31]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 3772873470 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![524,-4702,889,5383,6741,6143,-4171]), (1,![-7084,-8662,9280,-3262,-1407,291,-2645]), (1,![-5809,677,-3167,-3800,-1090,-3813,-8414]), (1,![-3973,1540,1743,-6777,-7167,-6901,2189])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,11,12,13,14,16,17,18,29,30]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 1611102591 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![997,-4896,8893,-1450,-2264,1480,5225]), (1,![-7109,890,1079,-9696,-9107,-8475,-368]), (1,![-480,-6034,4152,1934,2529,4524,-760]), (1,![6944,6230,1580,350,-2350,-2344,8483])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,11,12,13,14,16,18,21,29,30]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 1613068798 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![-5242,3221,-9179,-2615,-828,-4654,-6488]), (1,![5439,9129,-3456,1270,-1157,-1371,5793]), (1,![2027,-2468,-1944,6122,7265,5750,-4927]), (1,![6230,429,28,7352,6721,6587,229])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,11,12,13,14,16,17,18,29,30]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 1611103226 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![3839,-1799,2881,2322,-416,1319,7420]), (1,![7285,2375,-2961,5337,2850,2309,4775]), (1,![4146,-4283,30,8037,9513,9413,-3812]), (1,![3870,8530,-9105,1229,1092,-2076,-2754])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,11,12,13,14,16,17,18,19,22,29,30,31]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 3763304575 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![1110,5005,-4149,-8193,-9221,-9138,1993]), (1,![6690,7059,-4181,3938,3603,3770,59]), (1,![4875,4507,-1503,322,-1299,-807,2844]), (1,![5497,-2190,7939,4152,-527,1270,9376])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,12,13,14,16,17,22,29,30,31]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 3762516475 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![5007,3058,307,10,-983,376,3740]), (1,![-673,6400,-3122,-8304,-8316,-9019,-2859]), (1,![6773,-72,4953,1229,-479,3054,8516]), (1,![-5347,-7047,8100,-5432,-5443,-3029,2300])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,11,12,13,14,16,17,22,29,30,31]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 3762518239 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![2964,-4690,8467,1591,74,6137,8028]), (1,![5635,7751,-3735,-2141,-3258,-2397,1307]), (1,![-4565,-1483,3533,-9586,-9057,-7058,-2416]), (1,![-6213,-3962,-1366,987,2708,-1928,-5291])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,12,13,14,16,17,22,29,30,31]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 3762516447 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-5123,-1504,-3299,-66,2498,-2129,-6686]), (1,![5963,6168,-6049,5831,4065,1414,1536]), (1,![-4652,5917,-1489,-8038,-8722,-8711,2400]), (1,![4066,-4967,7092,1165,-1071,4191,6867])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,9,11,12,13,14,16,17,18,19,22,23,29,30,31]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 3771693790 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-4926,-1758,2531,-8419,-7720,-4249,-2936]), (1,![-3595,-8075,7083,-113,104,2089,1966]), (1,![-6293,-5069,-2381,4356,6146,-2031,-5343]), (1,![-4815,2446,-6142,-3179,-1610,-8391,-7678])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,12,13,14,16,17,22,29,30,31]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 3762516958 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![-1940,-5369,-1364,5639,8175,4771,-8221]), (1,![2064,8064,-8968,3724,3503,-1313,-3716]), (1,![-9126,2357,-4206,-6404,-3655,-8207,-4294]), (1,![2943,-757,22,3647,2742,2853,374])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,11,12,13,14,16,17,18,19,22,23,29,30]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 1624210110 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-5576,572,-1373,-5810,-5768,-6698,586]), (1,![6754,9459,-2448,-567,-1377,-1527,5315]), (1,![-1753,966,-8570,7073,6878,-647,-8433]), (1,![4494,-3040,4319,3985,4185,7237,515])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,11,12,13,14,16,17,18,29,30]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 1611103166 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-8100,-5683,-771,1361,2106,435,-6665]), (1,![-4700,-4358,5448,-7725,-7561,-5548,3176]), (1,![1637,-6581,8109,4608,4241,7771,4502]), (1,![3097,2320,1988,-4148,-4515,-2936,5021])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,8,11,12,13,14,16,17,22,29,30]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 1615034815 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![336,8877,-5141,-1446,-4482,-6786,4199]), (1,![6009,-1273,4035,2688,-955,2791,6428]), (1,![-749,4398,-7560,4353,6305,559,-6233]), (1,![7950,474,-356,8469,6263,6769,1476])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,11,12,13,14,16,17,18,19,22,23,29,30]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 1624210172 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![-853,-7439,6350,527,506,3783,2439]), (1,![4944,-3617,7225,-44,-3373,-2276,9053]), (1,![2663,5505,-1396,-2301,-4231,-6503,3176]), (1,![8229,-1116,-2346,9716,8393,6181,1411])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,11,12,13,14,16,18,19,22,29,30,31]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 3763173630 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-8561,-8842,3143,722,3204,8638,-4496]), (1,![-3327,4628,-9025,-902,1280,2126,-8550]), (1,![3873,-332,-2341,9922,9337,4441,1881]), (1,![787,-520,1780,-445,-944,-1056,1768])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,12,13,14,16,22,29,30,31]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 3762385407 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1688
