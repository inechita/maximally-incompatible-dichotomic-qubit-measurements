import QubitMeasurements.Seven.TenJoint58AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-248,-1016,-648,-2008,-1178,-3149,3503]), (1,![9055,-8835,8583,234,6009,2054,2163]), (1,![-4208,-4304,-4953,-9779,3418,-6909,6176]), (1,![-470,1540,-1168,-514,-7128,-6173,6700])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,9,10,11,12,13,14,15,16,17,18]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 524010 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![-1967,4991,-1058,3747,-1580,7983,-8849]), (1,![1602,2783,2034,5439,-4941,1796,-1795]), (1,![6968,-1981,6998,7319,-5341,-1629,3372]), (1,![-6708,7963,-6764,-1672,-6674,-5512,2662])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,8,9,10,11,12,13,14,15,16,17,18]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

def face25 : Ticket ledger :=
  PaidTree.finishCover rows25_0 524206 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![7130,-6286,8075,1348,7701,6625,-3318]), (1,![181,-4275,3737,2722,526,-2489,-1483]), (1,![-4203,1873,-4246,-1670,-4760,-6444,3496]), (1,![-5607,6219,-1669,9379,-4212,2893,-8634])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,10,11,12,13,14,15,16,17,18]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 523514 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![3671,-4541,1834,-5184,3066,-1832,4982]), (1,![-7530,5876,-8517,-3153,-7951,-8152,3410]), (1,![5457,-6653,4165,-4511,776,-5193,7840]), (1,![146,-752,-2596,-6543,5173,1791,1437])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,10,11,12,13,14,15,16,17,18]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 523706 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![4383,1012,3960,3840,-3026,1394,1319]), (1,![-278,7775,-2992,1106,-1271,5794,-3657]), (1,![538,-4827,3787,2526,8058,5214,-9190]), (1,![8966,3899,7811,8811,-4926,6106,-642])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,9,10,11,12,13,14,15,16,17,37,76,77,79,80,81]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

theorem check158_1 :
    Thirteen.Loss.Test (select ledger ![82,84,85,86,87]) witness158 := by
  decide +kernel

def rows158_1 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_1

def face158 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows158_0 rows158_1) 299435813945798601149251308 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![778,-389,-6876,-8521,6477,95,5044]), (1,![2182,-3440,4461,1613,-1215,-233,-367]), (1,![3418,3357,1298,681,6231,9820,-7516]), (1,![-9106,8759,-5578,4931,-4210,-1865,-4231])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,12,13,14,15,16,17,18]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 523516 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![5247,-7240,2813,-4710,1049,-2691,7120]), (1,![-6246,6005,-8375,-2791,3440,401,-2828]), (1,![2391,1350,4678,5078,763,6948,-6416]), (1,![5265,-3111,-223,-6650,9299,6656,349])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,10,11,12,13,14,15,16,17,18]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 523708 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![5816,2029,6327,9377,-2187,3968,-6728]), (1,![-138,-797,-322,-1305,-5877,-6703,6460]), (1,![-7177,7345,-6872,540,-953,6261,-3553]), (1,![-3824,6425,-3552,3170,-7730,335,599])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,9,10,11,12,13,14,15,16,17,18]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 523883 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-21,-2975,-867,-4926,-4796,-9536,9187]), (1,![9013,-6988,8888,1986,2225,-2454,2512]), (1,![-2423,-3323,-3235,-7887,6665,-994,2186]), (1,![3587,-5591,3124,-3092,5254,-1430,2120])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,8,9,10,11,12,13,14,15,16,17,18]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 524075 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![6637,-5033,3885,-3317,7190,2024,-149]), (1,![-591,-1711,-4308,-7763,-2820,-7084,9727]), (1,![-5206,7629,-8076,-873,-314,6517,-1379]), (1,![-5336,3677,-1055,5286,-6342,-1798,-1855])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,10,11,12,13,14,15,16,17,18]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 523387 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-160,-1748,-2971,-6996,710,-4072,6268]), (1,![-2576,4547,-1547,4144,2146,7703,-7565]), (1,![-8609,7635,-6324,3865,-9213,-2409,-1485]), (1,![4382,-4237,6984,4351,-3162,-4273,1122])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,8,10,11,12,13,14,15,16,17,18]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 523579 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-6437,1245,-6330,-5212,8653,4563,-4492]), (1,![6795,-5214,6850,2123,3008,403,-409]), (1,![-306,8225,22,8025,-3099,8611,-8647]), (1,![3505,-1893,3603,1976,2540,2202,-2203])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,8,9,10,11,12,13,14,15,16,17,18]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 524077 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![7365,-6459,5493,-2415,3244,249,2828]), (1,![-2294,-2548,-922,-1597,-5211,-9123,6852]), (1,![-2711,2122,-7973,-7498,7128,3065,1096]), (1,![-5756,6875,-2322,5947,-3390,2701,-6621])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,8,10,11,12,13,14,15,16,17,18]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 523581 (by decide +kernel)

def witness253 : List (Row 7) := [(1,![-3056,398,-6007,-6315,-2276,-3121,8245]), (1,![4077,9232,-1896,4035,-3637,7469,-2689]), (1,![1606,-3599,3107,17,-2877,-5304,4215]), (1,![-8452,-1283,-7117,-6619,8561,2513,-2646])]

theorem check253_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,9,10,11,12,13,14,15,16,17,37,74,76,77,79,80]) witness253 := by
  decide +kernel

def rows253_0 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_0

theorem check253_1 :
    Thirteen.Loss.Test (select ledger ![81,84,85,86,87]) witness253 := by
  decide +kernel

def rows253_1 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_1

def face253 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows253_0 rows253_1) 294619000133271563031281261 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![1595,545,5890,6182,-2088,2129,-6026]), (1,![384,2226,3188,5018,-547,3619,-6217]), (1,![7765,-9724,7253,-2977,980,-4551,4709]), (1,![6083,-410,-1586,-5265,9714,7851,-1689])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,10,11,12,13,14,15,16,17,18]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 523389 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![3334,-7626,5460,1037,4126,440,-3845]), (1,![-4370,5551,-3228,1087,-5430,-5689,6147]), (1,![-908,3134,424,3835,-5479,-2923,3038]), (1,![-8303,1088,-7718,-9111,4842,-7673,6179])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,9,10,11,12,13,14,17,18]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 425710 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![-1106,-6684,-504,-7294,8152,-2406,2197]), (1,![277,1635,-125,1365,-196,3625,-3433]), (1,![4210,-3016,5335,4603,-4631,-8774,4746]), (1,![-8998,6598,-8441,-4872,-3469,-2015,7801])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,9,10,11,12,13,14,17,18]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

def face26 : Ticket ledger :=
  PaidTree.finishCover rows26_0 425583 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-6374,5040,-5813,-2060,-1882,-3577,-2806]), (1,![-2610,-830,4516,7957,-5295,-5018,-7670]), (1,![-261,4707,1673,5522,-7320,7706,-4259]), (1,![-7244,7192,-6557,-1390,-3848,-1619,-3890])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,18]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 294878 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-724,-1747,-4810,-8542,7483,-4094,6534]), (1,![6406,-7791,7152,2284,2995,-4415,2464]), (1,![7610,-5479,3909,-2266,5557,3436,6368]), (1,![714,2490,-3226,-4082,2035,7205,3265])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,8,9,10,11,12,13,14,18]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 294751 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![7473,-8502,5722,-175,-89,-6737,4797]), (1,![749,-621,5804,6306,-2202,-1052,-4014]), (1,![6309,2341,4027,1791,-8695,-7248,4908]), (1,![-1945,4672,4163,7548,-4418,971,-6064])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,10,11,12,13,15,18]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 311165 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![619,6127,-140,2970,-8122,-2601,827]), (1,![5798,-6200,8109,3524,4210,-2946,-634]), (1,![7645,-4428,1605,-5443,-1938,-8985,9603]), (1,![2746,2095,5625,7008,-3541,-1952,-2585])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,9,10,11,12,13,15,18]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 311163 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![1281,2919,-1332,-1055,-3590,1408,3517]), (1,![8976,1608,4674,4754,-3084,5866,1914]), (1,![2117,5867,-3467,-4088,5590,7970,-3655]), (1,![3646,-7379,8021,7717,6807,254,-8402])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21,24,25,26]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

theorem check70_1 :
    Thirteen.Loss.Test (select ledger ![27,29,30,31,32,33,34,35,37,38,39,41]) witness70 := by
  decide +kernel

def rows70_1 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_1

def face70 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows70_0 rows70_1) 3229534383843 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![-45,8096,-5721,-6723,-3569,2635,6005]), (1,![-4843,40,-3942,-3885,723,-3591,121]), (1,![6933,-2986,7083,6124,-9061,-1347,7632]), (1,![-5334,-5051,-1241,-1481,-2147,-8850,2376])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,19,20,22,24,26,27,28,29,30,31,32,33,34,35,36,37,41]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 2473856609280 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-1606,2357,-4198,-4713,-7023,-6557,5159]), (1,![5013,-1270,5778,5095,-3577,-2942,5125]), (1,![-7947,-3792,-3439,-2247,4961,-2230,-6394]), (1,![3020,8856,-6094,-6838,-3639,6585,2492])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,8,9,10,11,14,15,16,17,19,20,21,24,26,28,29,30,31]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

theorem check43_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,35,36,38,39,40]) witness43 := by
  decide +kernel

def rows43_1 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_1

def face43 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows43_0 rows43_1) 2061403672355 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-3337,1030,-1346,1303,-9710,-8360,5385]), (1,![2655,-7486,9483,8003,416,-1519,-2853]), (1,![5738,2943,-445,-2639,-337,3619,3748]), (1,![-6991,-5850,2836,5222,2324,-3834,-6986])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,10,11,13,14,15,16,17,19,20,21,23,24,25,26,30]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

theorem check44_1 :
    Thirteen.Loss.Test (select ledger ![31,32,33,34,35,38,39,42,43,44,47,48,49,50,54,55,56,58]) witness44 := by
  decide +kernel

def rows44_1 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_1

def face44 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows44_0 rows44_1) 416473906778205299 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![4189,-5517,8579,6420,-4304,-1152,1282]), (1,![6603,3045,2752,50,-7829,-3777,8901]), (1,![290,1463,-981,-966,-1104,-1119,1564]), (1,![6224,7625,-4224,-7605,4353,9118,4081])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,8,10,11,13,14,15,16,17,19,20,22,23,24,26,28,30]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

theorem check45_1 :
    Thirteen.Loss.Test (select ledger ![31,32,33,34,35,36,38,39,40,42,43,46,47,48,50,52,53,54,56,58]) witness45 := by
  decide +kernel

def rows45_1 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_1

theorem check45_2 :
    Thirteen.Loss.Test (select ledger ![61]) witness45 := by
  decide +kernel

def rows45_2 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_2

def face45 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows45_0 (PaidTree.union rows45_1 rows45_2)) 2699289912927841589 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-874,4941,-4788,-2503,-8239,-5130,4100]), (1,![2623,-789,3876,3507,-5037,-4315,4805]), (1,![-9232,-3269,-3819,1788,2547,-3840,-7605]), (1,![2664,8016,-6888,-8844,-501,6348,1500])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,8,10,11,14,15,16,17,19,20,21,23,24,26,28,30,31]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

theorem check80_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,35,36,38,39,40]) witness80 := by
  decide +kernel

def rows80_1 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_1

def face80 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows80_0 rows80_1) 2060875189555 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-4197,-890,-3855,-4054,-4199,-9091,3795]), (1,![8488,5337,4861,5175,-5797,3904,7202]), (1,![-3208,1512,-4586,-4491,1645,869,-3451]), (1,![176,8272,-6361,-6048,-6785,-1155,4670])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,20,21,24,26,27,28,29,30,31,32,33,34,35]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 68672302080 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![9356,3276,-284,-6279,6708,9692,1674]), (1,![3521,-4727,5941,3300,4756,2456,-4314]), (1,![-84,5583,-5451,-4782,-4079,-125,6270]), (1,![210,-5978,5907,5177,3966,-64,-6265])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,20,21,23,24,25,26,27,30,31,32,33,34,35,36,37,43,44]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

theorem check115_1 :
    Thirteen.Loss.Test (select ledger ![47,48,49,50,51,53,54,55,56,59,61,63,71,72,73]) witness115 := by
  decide +kernel

def rows115_1 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_1

def face115 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows115_0 rows115_1) 16540527863355436706816 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-7241,-243,-4210,2839,-5681,-9717,-750]), (1,![-4582,-6561,1812,4478,3492,-903,-6491]), (1,![1646,7529,-6249,-7260,-392,1217,3275]), (1,![4882,432,6319,4376,-7441,-1807,6823])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,20,23,24,26,27,28,30,31,32,33,34,35,36,43,47,48,50]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

theorem check50_1 :
    Thirteen.Loss.Test (select ledger ![51,52,53,54,55,58,59,60,61,62]) witness50 := by
  decide +kernel

def rows50_1 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_1

def face50 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows50_0 rows50_1) 9006504500253436928 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-6445,-522,-6694,-2767,3925,-594,-7661]), (1,![-5721,-9563,4888,8116,3466,-3454,-5910]), (1,![-1863,2390,-4519,-2828,-682,-1113,-881]), (1,![-4717,1598,-3295,4295,-8491,-9298,2361])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![10,11,20,21,23,24,26,27,28,30,31,32,33,34,36,37,43,44,47,48]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

theorem check52_1 :
    Thirteen.Loss.Test (select ledger ![50,51,52,53,54,58,60,61]) witness52 := by
  decide +kernel

def rows52_1 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_1

def face52 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows52_0 rows52_1) 3782346627771010048 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![1236,7684,-6489,-6618,3994,8599,-406]), (1,![101,3168,-3050,-3114,-1367,323,2909]), (1,![9793,2406,5949,5669,-5365,3908,2984]), (1,![-1596,-5012,3632,3788,7306,3263,-9080])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,9,10,11,13,14,15,16,17,19,20,22,24,25,26,29,30]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

theorem check53_1 :
    Thirteen.Loss.Test (select ledger ![31,32,33,34,35,38,39]) witness53 := by
  decide +kernel

def rows53_1 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_1

def face53 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows53_0 rows53_1) 892939791973 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-6775,3556,-6964,-3985,3221,546,-2968]), (1,![-127,-3066,1977,923,8936,5771,-7647]), (1,![-5943,-8706,6898,8912,-2346,-7139,-5586]), (1,![4331,1463,2,-1955,2059,3926,1222])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,10,11,13,14,15,16,17,19,20,22,23,24,25,26,30]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

theorem check54_1 :
    Thirteen.Loss.Test (select ledger ![31,32,33,34,35,38,39,42,43,46,47,48,49,50,53,54,55,56,58,59]) witness54 := by
  decide +kernel

def rows54_1 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_1

theorem check54_2 :
    Thirteen.Loss.Test (select ledger ![61,62,69,70,71,72,73]) witness54 := by
  decide +kernel

def rows54_2 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_2

def face54 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows54_0 (PaidTree.union rows54_1 rows54_2)) 18307089644782412885109 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![6996,-1183,7910,8003,-3730,2706,-188]), (1,![-6264,-2704,-3897,-4077,2568,-4945,-328]), (1,![3429,9459,-4615,-4294,-5382,2470,7079]), (1,![-182,-1338,964,928,-7107,-7881,7051])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,20,22,24,25,26,27,29,30,31,32,33,34,35]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 68439518208 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![2348,2824,231,-429,-4871,-1444,5582]), (1,![-1300,1448,-121,1817,-7674,-5227,5133]), (1,![-6274,-9071,5958,9453,-3931,-4561,-6337]), (1,![-7308,2762,-8026,-2670,-1382,-7055,1520])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,20,22,23,24,25,26,27,30,31,32,33,34,35,37]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 205349989376 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![8409,8205,-1314,-7779,466,6304,6963]), (1,![1136,-3927,1766,-1466,9058,7617,-5971]), (1,![4089,-4106,8411,5332,-2595,1390,2445]), (1,![-3355,618,-4938,-2981,3314,-540,-3140])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,20,22,23,24,26,27,28,30,31,32,33,34,37,43,46,47,48]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

theorem check58_1 :
    Thirteen.Loss.Test (select ledger ![50,51,52,53,54,58,61]) witness58 := by
  decide +kernel

def rows58_1 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_1

def face58 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows58_0 rows58_1) 2629477831004924928 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![-2395,8635,-8369,-9708,-6506,2288,3147]), (1,![-8058,-4589,-3331,-2190,-4411,-9464,-211]), (1,![3238,-1206,2614,-432,-3492,-1214,5457]), (1,![4338,-1704,3465,-863,-5099,-1923,7762])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,9,10,11,13,16,17,18,30,31,38,39]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 827855417251 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![-3325,-9115,4638,4568,-3481,-8680,-674]), (1,![2893,-2319,4759,5179,7111,2574,-6659]), (1,![6662,-3393,7064,1117,5843,3426,-2296]), (1,![6015,-23,2435,-7144,-1778,2504,7065])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,10,11,13,16,17,18,30,31,38,39,43,44,45,47]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

theorem check61_1 :
    Thirteen.Loss.Test (select ledger ![48,50,51,54,55,61,65]) witness61 := by
  decide +kernel

def rows61_1 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_1

def face61 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows61_0 rows61_1) 39257236664853409011 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![8530,-3841,9354,3246,-154,3317,1184]), (1,![-301,3200,-2072,82,3335,2429,-1915]), (1,![4608,3054,-233,-9457,-2502,3731,8909]), (1,![2428,8103,-2852,99,9087,8316,-3943])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,8,10,11,13,16,17,18,30,31,38,39,40,42,43,45,47]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

theorem check62_1 :
    Thirteen.Loss.Test (select ledger ![48,50,51,52,54,55,59,60,61,65]) witness62 := by
  decide +kernel

def rows62_1 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_1

def face62 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows62_0 rows62_1) 40991110426763144625 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![-1145,5580,-5898,-8582,-7590,230,4950]), (1,![-8812,-9,-5682,4415,-1001,-4135,-6618]), (1,![685,-7667,5453,615,-1390,-5869,4422]), (1,![-4533,-3171,-1782,-2541,-6280,-6956,3482])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,10,11,16,17,18,30,31,38,39,40]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 1927367036339 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![7754,-5861,9705,9489,-1463,1671,-7035]), (1,![3120,6762,-2347,740,-5310,6003,881]), (1,![-2785,-2116,-218,-147,-1076,-3524,2375]), (1,![4729,3928,-480,-3061,8276,6981,-6639])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,19,20,22,24,25,26,27,29,30,31,32,35,41]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 2241693494272 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![7879,2222,4111,3982,-4274,4175,6362]), (1,![-4368,8065,-9076,-9139,-4665,1185,364]), (1,![3314,4077,-570,-615,6252,8752,-6491]), (1,![-2800,-3658,622,477,4568,-2131,-4152])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![10,11,19,20,21,24,26,27,28,29,30,31,32,33,36,37,41,42,43,45]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

theorem check69_1 :
    Thirteen.Loss.Test (select ledger ![48,50,52,54,57,60,61,63,68]) witness69 := by
  decide +kernel

def rows69_1 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_1

def face69 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows69_0 rows69_1) 307998133091950922752 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-555,-5240,5092,8501,-7672,-3958,-6149]), (1,![-4819,-1142,-1500,2920,-2935,-4385,-5565]), (1,![6697,4547,2257,-663,-5600,8047,5432]), (1,![-5621,7110,-8167,-4330,-1073,575,-1303])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,10,11,13,15,18,30,31,38,39]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 827855253461 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![4739,6471,-1811,-5083,-5696,5143,8412]), (1,![-44,-5112,3510,3581,3682,-2234,-2879]), (1,![7121,-5303,9168,6507,-889,1189,2200]), (1,![-5178,-1962,-579,4357,-7293,-8193,-4010])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,10,11,13,15,18,30,31,38,39]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 827855253459 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![1246,4813,-4710,-7012,1082,2525,5305]), (1,![-8879,3516,-3763,2511,500,924,-7991]), (1,![4423,-7997,7850,6248,-544,-2805,-1118]), (1,![-176,-707,1418,2337,-9913,-9213,2594])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,10,11,13,14,15,18,30,31,38,42,43,45,46]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

theorem check73_1 :
    Thirteen.Loss.Test (select ledger ![47,48,49,52,53,54,55,56,58,60,61,62,63,65,69,70,72]) witness73 := by
  decide +kernel

def rows73_1 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_1

def face73 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows73_0 rows73_1) 6547870170814657916789 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![4216,-1091,5874,6205,-1169,2925,-1877]), (1,![-6681,94,-5739,-4271,9771,5149,-8487]), (1,![2710,-1790,4895,5320,-355,1979,-2353]), (1,![-5498,-9776,2929,3865,1733,-7810,-4345])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,8,9,10,11,13,14,15,16,17,30,31,38,39,40]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 1927366831909 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![5394,-3085,3107,-1090,9240,8177,653]), (1,![6937,-1211,1323,-5051,-3086,-3438,9803]), (1,![2299,-2096,2032,517,1893,1092,583]), (1,![4180,-9198,9189,8544,-1222,-4483,-1763])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,10,11,13,14,15,18,30,31,38,42,43,44,45]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

theorem check78_1 :
    Thirteen.Loss.Test (select ledger ![47,48,49,54,55,56,57,58,60,63,64,68]) witness78 := by
  decide +kernel

def rows78_1 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_1

def face78 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows78_0 rows78_1) 324530440559533551475 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![-6862,8082,-8350,-1851,-8160,-5546,4788]), (1,![-183,5738,-5376,-4969,2986,5895,-1895]), (1,![-6748,-1250,1158,8048,-2777,-3463,-8470]), (1,![2704,409,-153,-2665,4094,4742,-1314])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,43,44,45,47,48,49,51,53,54,55,56,58,61,63,65]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

theorem check149_1 :
    Thirteen.Loss.Test (select ledger ![70,71,72]) witness149 := by
  decide +kernel

def rows149_1 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_1

def face149 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows149_0 rows149_1) 8312990685118444088320 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![8831,1750,3518,-5768,6055,7631,1801]), (1,![3406,-8374,8548,3050,1716,-2491,-1043]), (1,![-2703,-2197,-880,-1626,-7192,-5514,6405]), (1,![1754,4687,-3710,-7400,-2940,2266,7391])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,44,45,47,48,49,50,51,54,55,58,59,60,64]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

theorem check88_1 :
    Thirteen.Loss.Test (select ledger ![65,72,73]) witness88 := by
  decide +kernel

def rows88_1 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_1

def face88 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows88_0 rows88_1) 14224515765494712642560 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-8130,-4081,1889,6784,-4828,-8169,-3298]), (1,![-2286,-2311,2083,3837,-5281,-5411,1984]), (1,![-5059,2257,-4400,-1733,4222,1991,-6440]), (1,![1751,-8537,8527,6019,5564,-22,-6610])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,47,48,50,53,54,55,60,61,63]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 12746748255191182336 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![9167,-171,3489,-1996,-2796,1403,9575]), (1,![3693,1149,-1402,-5368,9185,6886,-2826]), (1,![-1240,-8660,8008,7615,-2738,-6787,-435]), (1,![-876,4861,-4660,-3033,-545,2130,349])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,47,48,50,52,53,54,59,60,61,63]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 13291683810103004160 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
