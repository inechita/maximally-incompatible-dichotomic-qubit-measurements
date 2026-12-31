import QubitMeasurements.Seven.TenJoint903Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness168 : List (Row 7) := [(1,![-8543,-3863,-6588,-4897,6675,-8134,-6987]), (1,![518,2486,-2872,770,-308,468,3142]), (1,![-364,3301,-5230,-3785,-1753,3843,2281]), (1,![-5158,-8245,4581,-7815,-7229,4340,-6007])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,23,24,25,26]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

theorem check168_1 :
    Thirteen.Loss.Test (select ledger ![51,54,57,61,62,69,72,74,75,77]) witness168 := by
  decide +kernel

def rows168_1 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_1

def face168 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows168_0 rows168_1) 213103869449906906726357 (by decide +kernel)

def witness179 : List (Row 7) := [(1,![3072,276,3389,5024,-1981,-1038,3774]), (1,![3656,3520,266,-4227,-6120,8983,-457]), (1,![4108,-3754,9376,1494,-7568,4256,-1647]), (1,![7766,8569,-720,7392,1152,311,9100])]

theorem check179_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,23,24,29,32]) witness179 := by
  decide +kernel

def rows179_0 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_0

theorem check179_1 :
    Thirteen.Loss.Test (select ledger ![34,35,37,38,39,42,51,54,55,60,61,66,70,75,77,78,85]) witness179 := by
  decide +kernel

def rows179_1 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_1

def face179 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows179_0 rows179_1) 39178010235548514621325297 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-7257,-431,-6897,-1554,9375,-6612,-5852]), (1,![-2963,492,-1873,7328,2861,-6742,4175]), (1,![-4327,-7685,4657,-6539,1272,1898,-6853]), (1,![4451,6364,-5218,-1058,-1510,2684,1159])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 523261 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![-8588,-2698,-6847,-7378,3635,4,-5639]), (1,![2076,4731,-1361,1689,-4152,1673,4341]), (1,![-10,-8278,6109,-24,6575,-3208,-6168]), (1,![-4681,-1338,-3731,6534,5128,-9321,3360])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 458749 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-3515,-334,-1877,58,4032,-5400,-932]), (1,![2730,8417,-7175,-1658,615,3805,3266]), (1,![-8351,-38,-6269,-6658,9122,-7056,-5885]), (1,![3229,5387,-2385,7273,-363,-2561,7336])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,7,8,9,10,11,12,13,14,15,16,17,18,23,24,51,54]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

theorem check151_1 :
    Thirteen.Loss.Test (select ledger ![55,61,72,75,77]) witness151 := by
  decide +kernel

def rows151_1 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_1

def face151 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows151_0 rows151_1) 193619387935660035276749 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![3828,6936,-4302,-3380,-795,6485,138]), (1,![-7149,-3328,-4135,-6634,5997,-2563,-5556]), (1,![5651,2085,3834,5208,-5092,2170,4057]), (1,![-1512,6037,-7048,4175,6121,-6829,7255])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,23,24,31,32]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

theorem check123_1 :
    Thirteen.Loss.Test (select ledger ![40,42,44,45,50,51,53,55,56,61,75]) witness123 := by
  decide +kernel

def rows123_1 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_1

def face123 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows123_0 rows123_1) 37781358235536991977449 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![3181,-3631,9781,-190,-4246,5763,-2493]), (1,![7145,6104,1646,6398,-3463,5425,9028]), (1,![3643,3664,50,5606,7240,-5880,-257]), (1,![5053,6010,-1266,5252,4188,-1666,3491])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,9,10,11,12,13,14,15,16,17,20,23,24,25,26,31]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

theorem check169_1 :
    Thirteen.Loss.Test (select ledger ![51,54,57,61,62,69,72,73,75,96,97]) witness169 := by
  decide +kernel

def rows169_1 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_1

def face169 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows169_0 rows169_1) 237684540086202045121749581463 (by decide +kernel)

def witness180 : List (Row 7) := [(1,![-3933,-8498,6905,-3845,-3418,-494,-8018]), (1,![-2579,-3307,1098,-6618,-8892,7043,990]), (1,![-7027,-3348,-5564,-5119,2115,-5457,-4546]), (1,![-5337,-2370,-4487,-3897,2183,-4511,-3748])]

theorem check180_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,9,10,11,12,13,14,15,16,23,25,26,51,57,72]) witness180 := by
  decide +kernel

def rows180_0 : PaidTree.Certified ledger witness180 :=
  PaidTree.certify check180_0

def face180 : Ticket ledger :=
  PaidTree.finishCover rows180_0 4722512849857643937687 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![-2673,-41,-4173,2821,7255,-8717,-3172]), (1,![2945,-2361,8416,2977,-5610,3642,3561]), (1,![-8797,-8470,-582,-8902,-3717,-110,-8762]), (1,![-2601,-4760,3377,1977,-1434,-3273,-682])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,8,9,10,11,12,13,14,15,16,17,20,23,25,26,51,54]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

theorem check203_1 :
    Thirteen.Loss.Test (select ledger ![72]) witness203 := by
  decide +kernel

def rows203_1 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_1

def face203 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows203_0 rows203_1) 4722386749068078743446 (by decide +kernel)

def witness219 : List (Row 7) := [(1,![4463,7044,-4338,6808,-2093,2522,9056]), (1,![6501,2201,7985,2580,-2605,6758,1570]), (1,![-5623,-6690,784,-4701,-5497,1505,-1584]), (1,![2487,867,4096,4988,7655,-6759,-3604])]

theorem check219_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,10,11,12,13,14,15,16,17,20,23,24,25,26,29]) witness219 := by
  decide +kernel

def rows219_0 : PaidTree.Certified ledger witness219 :=
  PaidTree.certify check219_0

theorem check219_1 :
    Thirteen.Loss.Test (select ledger ![36,42,54,55,75,92]) witness219 := by
  decide +kernel

def rows219_1 : PaidTree.Certified ledger witness219 :=
  PaidTree.certify check219_1

def face219 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows219_0 rows219_1) 4951797936127431719716650391 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![3511,727,4563,2336,5816,-5010,-2903]), (1,![-3776,-6173,2064,1250,-7272,2155,816]), (1,![7725,2680,7598,4482,253,8252,80]), (1,![3705,7360,-4143,8536,-3635,1465,9533])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,10,11,12,13,14,15,16,23,25,27]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 176291727 (by decide +kernel)

def witness198 : List (Row 7) := [(1,![-860,-4759,5030,-3991,4795,-2813,-7612]), (1,![2184,5516,-3989,1599,8435,-8153,-293]), (1,![-4252,-5430,839,-7817,1091,953,-6477]), (1,![8740,4174,7620,4516,2157,4969,3])]

theorem check198_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,10,11,12,13,14,15,16,17,20,21,22,23,24,25]) witness198 := by
  decide +kernel

def rows198_0 : PaidTree.Certified ledger witness198 :=
  PaidTree.certify check198_0

theorem check198_1 :
    Thirteen.Loss.Test (select ledger ![27,55,57,61,62,63,73,75,77,83]) witness198 := by
  decide +kernel

def rows198_1 : PaidTree.Certified ledger witness198 :=
  PaidTree.certify check198_1

def face198 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows198_0 rows198_1) 9869762270242608287841935 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![5225,5592,-342,2069,-8020,8416,6466]), (1,![663,-3969,7559,-2361,3924,-580,-6537]), (1,![2835,4928,-1363,7436,4444,-3715,3371]), (1,![8013,5355,6393,5902,712,3874,2016])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,9,10,11,12,13,14,15,16,17,23,25,27]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 176422789 (by decide +kernel)

def witness186 : List (Row 7) := [(1,![6630,1701,5257,2811,-4486,8201,5106]), (1,![-7373,-7821,2067,-3816,-3757,-1353,-4189]), (1,![-1290,764,-2481,-7969,1295,4515,-6140]), (1,![-56,-5944,7869,3744,-8004,3242,4320])]

theorem check186_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,7,8,9,10,11,12,13,14,15,16,17,20,23,25,27,51,54]) witness186 := by
  decide +kernel

def rows186_0 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_0

theorem check186_1 :
    Thirteen.Loss.Test (select ledger ![55,63,72,75,77]) witness186 := by
  decide +kernel

def rows186_1 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_1

def face186 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows186_0 rows186_1) 193626305464687828139918 (by decide +kernel)

def witness195 : List (Row 7) := [(1,![-5389,-3342,-2989,-8685,3733,-3334,-6708]), (1,![4186,6532,-3402,3556,8800,-4802,-225]), (1,![1372,5938,-7001,1328,-2684,3286,6996]), (1,![7179,3297,5519,-3184,1187,7416,-2446])]

theorem check195_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,11,12,13,14,15,16,17,20,23,24,25,27,55]) witness195 := by
  decide +kernel

def rows195_0 : PaidTree.Certified ledger witness195 :=
  PaidTree.certify check195_0

theorem check195_1 :
    Thirteen.Loss.Test (select ledger ![57,63,72]) witness195 := by
  decide +kernel

def rows195_1 : PaidTree.Certified ledger witness195 :=
  PaidTree.certify check195_1

def face195 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows195_0 rows195_1) 4731769998891789056911 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![6824,5142,1553,9254,231,-1170,6646]), (1,![-4421,-5465,3453,-939,4773,-9550,-6659]), (1,![-522,5181,-8961,-3609,4627,-1559,447]), (1,![5796,4103,2313,653,7466,-2233,-3357])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,10,11,12,13,14,15,16,17,18,20,21,22,23,24]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

theorem check63_1 :
    Thirteen.Loss.Test (select ledger ![25,27,29,30,31,42,44,45,55,56,57,61,63,70,72,87,91,95]) witness63 := by
  decide +kernel

def rows63_1 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_1

def face63 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows63_0 rows63_1) 42244709755353179271753891215 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![1162,-4093,7378,-6720,1859,4109,-7444]), (1,![-3945,-3113,-4417,-4157,-9164,6800,3022]), (1,![2167,838,2687,3231,-1768,883,2253]), (1,![8853,8534,4337,5207,-3069,6006,5510])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![2,3,7,8,9,10,11,12,13,14,15,16,17,20,22,24,28]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 290717580 (by decide +kernel)

def witness204 : List (Row 7) := [(1,![3429,-321,6472,-722,5264,-110,-6246]), (1,![6046,2625,6589,1206,-5683,8565,3081]), (1,![-7184,-9231,941,-9590,-5051,2362,-6403]), (1,![244,2788,-3714,-2456,-3803,4587,3236])]

theorem check204_0 :
    Thirteen.Loss.Test (select ledger ![2,4,7,8,9,10,11,12,13,14,15,16,17,20,23,24,28,54,55,63]) witness204 := by
  decide +kernel

def rows204_0 : PaidTree.Certified ledger witness204 :=
  PaidTree.certify check204_0

def face204 : Ticket ledger :=
  PaidTree.finishCover rows204_0 9277415232678133652 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![7811,8167,4015,1007,-4592,5446,4283]), (1,![-4716,-4802,-6945,-3371,-7176,5377,2837]), (1,![938,-2205,4034,-8112,-949,6059,-5610]), (1,![3980,2317,4399,4668,-5147,2168,6491])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,9,10,11,12,13,14,15,16,17,20,28]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 269746076 (by decide +kernel)

def witness322 : List (Row 7) := [(1,![-9709,-7937,-5584,-4299,1034,-6011,-4557]), (1,![-1749,-3840,2374,3824,-6620,-963,5628]), (1,![-176,-4715,6670,-4817,-3966,4713,-6885]), (1,![1622,-104,4323,6608,6274,-6380,354])]

theorem check322_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,9,10,11,12,13,14,15,16,17,19,22,23,29,32,35]) witness322 := by
  decide +kernel

def rows322_0 : PaidTree.Certified ledger witness322 :=
  PaidTree.certify check322_0

theorem check322_1 :
    Thirteen.Loss.Test (select ledger ![37,38,42,54,55,61,62,66,75]) witness322 := by
  decide +kernel

def rows322_1 : PaidTree.Certified ledger witness322 :=
  PaidTree.certify check322_1

def face322 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows322_0 rows322_1) 37859690416324737761202 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![-8040,-3590,-6755,-991,4929,-8368,-393]), (1,![-5533,-5666,-854,-9830,-2691,3972,-8482]), (1,![-1049,-6466,7124,755,1164,-2556,-5244]), (1,![-1902,-3629,1694,-1343,-8191,2765,619])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,22,24,29,32]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

theorem check178_1 :
    Thirteen.Loss.Test (select ledger ![35,37,39,54,55,57,60,61,62,66,75]) witness178 := by
  decide +kernel

def rows178_1 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_1

def face178 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows178_0 rows178_1) 37860987448894260248561 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![2565,7538,-7936,1366,5894,-1419,3675]), (1,![-49,-1497,1913,-6690,-6804,8514,-2674]), (1,![5590,4709,1197,7081,-3974,2241,8879]), (1,![-7883,-4330,-5649,-1794,-1777,-4524,702])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,9,11,12,13,14,15,16,17,19,20,22,23,24,29]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

theorem check176_1 :
    Thirteen.Loss.Test (select ledger ![32,33,35,36,37,38,39,42,51,54,55,57,59,66,72,75,85]) witness176 := by
  decide +kernel

def rows176_1 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_1

def face176 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows176_0 rows176_1) 38728202089866667608505267 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![7495,3387,7308,7354,-2687,3235,4412]), (1,![5589,5501,997,1373,3611,3355,732]), (1,![3300,7528,-5850,5123,3762,-1986,8511]), (1,![1292,-1255,3369,-4215,-8097,8621,-2745])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,9,10,11,12,13,14,15,16,22,23,29,33,34,35]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

theorem check28_1 :
    Thirteen.Loss.Test (select ledger ![36,42,51,54,55,62,65,66,69,72,75,79]) witness28 := by
  decide +kernel

def rows28_1 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_1

def face28 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows28_0 rows28_1) 647669852413483571871667 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![-3834,4679,-8611,1442,8959,-9549,556]), (1,![-2706,-3638,-1878,-4008,-3786,2828,-1233]), (1,![-6906,-4964,-3605,-6525,-1227,-541,-5241]), (1,![5501,6341,-3052,6266,1971,-714,8407])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,9,10,11,12,13,14,15,16,17,18,23,24,29,31]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

theorem check175_1 :
    Thirteen.Loss.Test (select ledger ![32,34,35,37,38,42,51,54,55,58,59,61,75,78,80,96,97,98]) witness175 := by
  decide +kernel

def rows175_1 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_1

def face175 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows175_0 rows175_1) 554598686539283578400356695795 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-703,-2305,1364,-1999,-9704,7218,1670]), (1,![-4573,1324,-8989,1281,1595,-6528,4900]), (1,![6235,4539,3519,8650,390,-1585,6207]), (1,![6301,8504,-2220,4417,1766,1659,5887])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,9,10,11,12,13,14,16,17,19,22,24,29,32,34,35]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 56393170611 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![4842,5149,427,9781,4604,-5319,8702]), (1,![-3224,-5640,3151,-20,2656,-4630,-4451]), (1,![7140,5749,2549,1045,3335,5067,-551]), (1,![3894,-2935,9131,1795,-7785,4958,-2033])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,9,10,11,12,13,14,16,22,32,34,35,36,37,38]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

theorem check229_1 :
    Thirteen.Loss.Test (select ledger ![39,51,54,55,66,70,75]) witness229 := by
  decide +kernel

def rows229_1 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_1

def face229 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows229_0 rows229_1) 39033366756051384369075 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![248,-682,1034,1682,-4862,2198,2974]), (1,![-9279,-7643,-6008,-7903,-5969,205,-1966]), (1,![3553,922,4254,-4364,-4589,9642,-1673]), (1,![1095,6344,-6687,3956,-4434,1462,9191])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![1,4,7,8,9,10,11,12,13,14,16,17,24,32,35,37]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 176110665618 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![-5833,-5120,-1731,-3487,-3429,-667,-1750]), (1,![-7426,-4991,-4354,-7876,-2576,1093,-4846]), (1,![1232,-4629,8398,-3542,-8718,9694,-2768]), (1,![-3048,-5237,2738,-3639,2362,-2090,-8110])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,9,10,11,12,13,14,16,17,22,24,32,33,34,36,37]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

theorem check117_1 :
    Thirteen.Loss.Test (select ledger ![39,51,54,55,61,62,66,72,75,78,80]) witness117 := by
  decide +kernel

def rows117_1 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_1

def face117 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows117_0 rows117_1) 1553739333665217096941235 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-6147,-3754,-5567,-6167,-6897,2408,1130]), (1,![-6938,-8695,349,-6018,2803,-5628,-8117]), (1,![3560,192,5839,-445,4412,794,-4725]), (1,![-1176,3202,-5897,5053,5009,-7866,3238])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,9,10,11,12,13,14,16,17,24,35,37,38]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 446693605267 (by decide +kernel)

def witness346 : List (Row 7) := [(1,![299,2536,-4009,-3282,-7756,7937,3793]), (1,![-3066,-6961,5737,1075,-6218,-621,-1059]), (1,![4811,5712,-1011,8851,1081,-3379,9190]), (1,![8206,3532,7069,3116,29,5017,96])]

theorem check346_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,10,11,12,13,14,16,17,18,22,24,31,32,35,36,37]) witness346 := by
  decide +kernel

def rows346_0 : PaidTree.Certified ledger witness346 :=
  PaidTree.certify check346_0

theorem check346_1 :
    Thirteen.Loss.Test (select ledger ![38,47,48,61,76,82,90,92,93]) witness346 := by
  decide +kernel

def rows346_1 : PaidTree.Certified ledger witness346 :=
  PaidTree.certify check346_1

def face346 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows346_0 rows346_1) 16098131774158393748249607571 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![6700,8614,-931,-477,6959,1981,-858]), (1,![4470,4927,997,9783,-823,-2897,9794]), (1,![-2303,-1026,-677,-502,3625,-4452,-1643]), (1,![-5459,672,-9882,-1945,6143,-8236,788])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,10,11,12,13,14,15,16,31,32,41]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 2205465837482 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![952,3519,-3655,8591,2209,-6165,6455]), (1,![-8668,-3771,-6956,-2214,-60,-6186,272]), (1,![-2646,-3782,1386,4597,-9632,107,5277]), (1,![4115,7686,-6027,367,-1525,4868,5513])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,11,12,13,14,15,16,17,19,20,22,23,24,29]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

theorem check81_1 :
    Thirteen.Loss.Test (select ledger ![30,31,32,33,34,40,41,42,46,47,52,53,55]) witness81 := by
  decide +kernel

def rows81_1 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_1

def face81 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows81_0 rows81_1) 49758432569064363 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-6703,-7517,923,-9703,331,3178,-9210]), (1,![-401,-1088,644,1009,-2434,1066,1229]), (1,![2112,6358,-4165,-1525,9687,-6592,-1970]), (1,![7101,-1364,9021,1580,-313,6730,-3125])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,9,10,11,12,13,14,15,16,17,18,20,23,24,27,29]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

theorem check83_1 :
    Thirteen.Loss.Test (select ledger ![30,31,32,34,40,41,42,44,45,49,50,51,53,54,55,56,61,66,70,75]) witness83 := by
  decide +kernel

def rows83_1 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_1

theorem check83_2 :
    Thirteen.Loss.Test (select ledger ![76,77,81,82,90,93,96,97]) witness83 := by
  decide +kernel

def rows83_2 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_2

def face83 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows83_0 (PaidTree.union rows83_1 rows83_2)) 248833467160625712888395857579 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![-5518,-2012,-4395,2728,-3168,-8675,5389]), (1,![-3968,2147,-8087,-7132,4826,316,-1576]), (1,![5166,8475,-3892,3850,6689,-3027,5596]), (1,![-5205,-4415,-348,-5182,4681,-3932,-6094])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,11,12,13,14,15,16,18,23,29,30,31,33]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

theorem check56_1 :
    Thirteen.Loss.Test (select ledger ![34,40,41,42,43,44,45,46,50,51,53,54,55,56,77]) witness56 := by
  decide +kernel

def rows56_1 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_1

def face56 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows56_0 rows56_1) 151115866077184701890475 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
