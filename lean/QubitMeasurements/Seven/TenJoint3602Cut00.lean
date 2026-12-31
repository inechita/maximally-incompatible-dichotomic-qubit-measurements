import QubitMeasurements.Seven.TenJoint3602Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![2589,5341,5938,-8015,-9078,-484,256]), (1,![-8169,-3096,-6094,-4162,3392,1612,-8091]), (1,![-3731,-477,-2061,-3630,14,666,-4051]), (1,![-3554,7851,-4830,2291,-2463,-9834,4248])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,14,15,16,19,21,26,32,33,50]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 1125912861605846 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-6765,-1713,-209,-8158,-5475,387,-7886]), (1,![-6598,-908,-7966,3149,710,-4499,-1538]), (1,![-3068,-444,-6038,4783,2327,-3342,950]), (1,![-1124,9799,-143,-797,-8006,-8272,5876])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,11,12,13,14,15,16,19,31,32,33,50]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 1125914939882462 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-4475,-1968,-3349,-6914,723,-242,-6469]), (1,![3647,3446,-819,4910,3770,4252,4998]), (1,![3195,7087,7329,-5289,-8909,-5292,5747]), (1,![7513,-5831,5863,305,2422,7337,-361])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,19,23,33,51]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

theorem check12_1 :
    Thirteen.Loss.Test (select ledger ![53,56,68,69]) witness12 := by
  decide +kernel

def rows12_1 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_1

def face12 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows12_0 rows12_1) 885527032139763941358 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![6450,3634,3599,5042,179,1699,6686]), (1,![-2089,7104,5429,-4589,-9182,-6274,0]), (1,![1451,-2518,314,-6734,2828,6545,-7374]), (1,![-7205,-5474,-7580,2856,2763,-3859,-946])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,19]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 622590 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![462,561,1803,-1158,-2102,-1719,599]), (1,![2468,-6615,4567,-5206,136,4115,-4625]), (1,![2306,-6762,-2370,7828,8307,5225,-1206]), (1,![-9400,-3193,-8382,-3204,5152,7265,-8762])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,21,22,23]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

theorem check212_1 :
    Thirteen.Loss.Test (select ledger ![24,26,27,33,40,50,51,53,56,63,68,69,70,79]) witness212 := by
  decide +kernel

def rows212_1 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_1

def face212 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows212_0 rows212_1) 606538252959208260500982 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![-6417,-2034,2813,-6980,-5211,-328,-6136]), (1,![-3116,-8644,-5586,5789,6138,2101,-3856]), (1,![2774,3977,6096,3745,-3273,-6494,6716]), (1,![-6435,2303,-4869,1928,-4943,-7299,1535])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,11,12,13,14,16,17,19,20,21,23,24,27]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

theorem check5_1 :
    Thirteen.Loss.Test (select ledger ![28,53]) witness5 := by
  decide +kernel

def rows5_1 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_1

def face5 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows5_0 rows5_1) 9007199686457854 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![8902,1774,5580,-2512,3180,5704,3230]), (1,![-1348,-2939,4538,-4181,-5298,-2204,-1337]), (1,![2723,5695,-5357,6924,6574,1563,3708]), (1,![-3393,-7468,-4422,-5315,4311,7755,-8603])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,12,13,14,15,16,17,19,23,33,50,51,53]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

theorem check148_1 :
    Thirteen.Loss.Test (select ledger ![63]) witness148 := by
  decide +kernel

def rows148_1 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_1

def face148 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows148_0 rows148_1) 9235756944429152762 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![-8547,-1516,-2507,-6998,-4195,194,-7026]), (1,![-2214,6894,720,-2191,-7162,-7033,3695]), (1,![4398,3143,8748,-5463,-4743,-968,2068]), (1,![-1639,6347,-4081,4044,-2930,-7038,5717])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,11,12,13,14,15,16,17,19,20,23,31,33,37]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

theorem check146_1 :
    Thirteen.Loss.Test (select ledger ![50,51,53,58,60,63,65,66,67,73,77,80]) witness146 := by
  decide +kernel

def rows146_1 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_1

def face146 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows146_0 rows146_1) 1369755211358193820891614 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![7909,6652,5045,1981,-3508,-2988,8530]), (1,![5971,-6824,4087,2765,7668,7342,-3445]), (1,![-644,2738,-1772,-9403,-1438,4096,-3874]), (1,![1163,1289,-7395,-20,5177,4513,576])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,22,23,31]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

theorem check82_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,37,38,40,45,46,50,51,53,54,58,63,64,69,70,79]) witness82 := by
  decide +kernel

def rows82_1 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_1

def face82 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows82_0 rows82_1) 606261786091302141557244 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![1654,-6297,6880,-4399,416,7720,-7453]), (1,![8850,5996,5209,1118,-5779,-488,5289]), (1,![2872,-3643,-3138,8909,8049,3561,3273]), (1,![3267,-3332,3958,-52,1271,5240,-2398])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,9,10,11,12,13,14,15,16,18,21,25,26,27,32]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

theorem check13_1 :
    Thirteen.Loss.Test (select ledger ![33,38]) witness13 := by
  decide +kernel

def rows13_1 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_1

def face13 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows13_0 rows13_1) 288000179927 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![-4761,-1324,-6483,-934,6159,7470,-1885]), (1,![6828,5338,3279,-1956,-5954,-4630,3400]), (1,![5088,-7053,2480,6168,4682,2688,-1875]), (1,![2194,4470,-6406,7566,2159,-3939,9019])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,10,11,12,13,14,15,17,20,22,23,24,26,27]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

def face14 : Ticket ledger :=
  PaidTree.finishCover rows14_0 231931127 (by decide +kernel)

def witness266 : List (Row 7) := [(1,![9154,-1664,8042,1379,-2862,-1472,4598]), (1,![-3837,-221,-1120,-2146,-3345,-3566,-2141]), (1,![129,-1687,4326,-6850,-8629,-5762,-1147]), (1,![-1200,-9712,3915,-6823,2479,7204,-8540])]

theorem check266_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,10,11,12,13,14,15,16,18,20,22,24,26,27]) witness266 := by
  decide +kernel

def rows266_0 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_0

theorem check266_1 :
    Thirteen.Loss.Test (select ledger ![30,31,33,42,75]) witness266 := by
  decide +kernel

def rows266_1 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_1

def face266 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows266_0 rows266_1) 37778931867367243120115 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![1059,-4266,-4618,8712,8131,8925,2660]), (1,![4314,4927,2174,-1779,-4676,-3279,3229]), (1,![-7372,3296,-7388,-2896,3336,857,849]), (1,![5090,6830,-4399,3541,940,2974,9042])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,10,11,12,13,14,15,16,21,22,24,26,27,33,42]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 4406860971239 (by decide +kernel)

def witness225 : List (Row 7) := [(1,![1304,-8578,1591,256,5911,9332,-7158]), (1,![4022,-1102,-2884,9265,5208,-852,6954]), (1,![7205,-2397,8802,-780,-6012,-3302,-467]), (1,![-5494,4410,-3415,-3669,-1334,-1124,-393])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,10,11,12,13,14,15,16,18,21,22,24,25,26,27]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

theorem check225_1 :
    Thirteen.Loss.Test (select ledger ![30,32,33]) witness225 := by
  decide +kernel

def rows225_1 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_1

def face225 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows225_0 rows225_1) 14216985719 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![-2309,3265,-7122,-2450,3139,4209,686]), (1,![5631,-1896,651,1487,3946,4389,-328]), (1,![-3176,4130,-5944,8072,503,-6179,7738]), (1,![-7270,-8286,-3674,5159,8620,4983,-6287])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,7,10,11,12,13,14,15,16,18,20,21,22,24,26,27]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

theorem check171_1 :
    Thirteen.Loss.Test (select ledger ![32,33,42,54,57,59,66]) witness171 := by
  decide +kernel

def rows171_1 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_1

def face171 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows171_0 rows171_1) 74525571044884217015 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![4521,7187,322,3775,-2518,-2749,7260]), (1,![6189,-31,9709,-5244,-6656,1,-2189]), (1,![6334,-1741,-1011,7256,6285,7234,2797]), (1,![1054,-6730,2140,-2364,3136,6332,-5887])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,10,11,12,13,14,15,16,18,21,24,25,26]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 119930083 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![4468,4391,839,8288,1277,2119,7169]), (1,![-2163,-8271,-4148,-396,6973,5361,-6756]), (1,![-3954,1275,-7909,5420,6455,1484,1693]), (1,![-7727,3266,-4419,-1325,-2838,-8034,265])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,9,10,11,12,13,14,15,16,18,21,25]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 36044514 (by decide +kernel)

def witness263 : List (Row 7) := [(1,![-5238,-7294,-4315,1924,6045,2223,-4694]), (1,![-5629,-220,3186,-9443,-6569,-1399,-6240]), (1,![4191,1935,3528,-347,-1204,1148,1579]), (1,![4827,-6557,7665,-2644,4340,9579,-6043])]

theorem check263_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,11,12,13,14,15,16,17,18,20,21,23,24]) witness263 := by
  decide +kernel

def rows263_0 : PaidTree.Certified ledger witness263 :=
  PaidTree.certify check263_0

theorem check263_1 :
    Thirteen.Loss.Test (select ledger ![25,26,27,28,31,32,33,35,37,39,40,41,42,44,45,49,50,55,57,58]) witness263 := by
  decide +kernel

def rows263_1 : PaidTree.Certified ledger witness263 :=
  PaidTree.certify check263_1

theorem check263_2 :
    Thirteen.Loss.Test (select ledger ![60,66,67,70,73,77,78,79,80]) witness263 := by
  decide +kernel

def rows263_2 : PaidTree.Certified ledger witness263 :=
  PaidTree.certify check263_2

def face263 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows263_0 (PaidTree.union rows263_1 rows263_2)) 2277584220338696891136735 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![3646,4895,-512,4997,-2066,-5513,8310]), (1,![-3342,153,8407,-4411,-7981,-5142,-2396]), (1,![-4407,-8236,-686,6638,5058,163,-3070]), (1,![-7489,2857,-5345,3390,-2536,-6566,3970])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,11,12,13,14,16,18,20,21,22,24,25,26,27]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

theorem check33_1 :
    Thirteen.Loss.Test (select ledger ![28,40,42,55,57,66,78]) witness33 := by
  decide +kernel

def rows33_1 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_1

def face33 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows33_0 rows33_1) 302305422029435312634047 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![3565,4764,6388,-5300,-8173,-5938,3518]), (1,![-4724,3644,-5312,-5528,-1115,-81,-769]), (1,![-8001,360,-490,-4791,-5586,-6624,-3090]), (1,![-971,-7992,5542,-4287,854,4566,-8801])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,11,12,13,14,15,16,17,20,21,22,23,24,25]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

theorem check41_1 :
    Thirteen.Loss.Test (select ledger ![26,27,28,31,32,34,35,37,38,39,40,41,42,44,45,46,48,51,52,53]) witness41 := by
  decide +kernel

def rows41_1 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_1

theorem check41_2 :
    Thirteen.Loss.Test (select ledger ![54,55,57,58,59,62,64,66,67,69,70,71,74,76,78,79]) witness41 := by
  decide +kernel

def rows41_2 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_2

def face41 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows41_0 (PaidTree.union rows41_1 rows41_2)) 1005519263425300582889711 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![-2296,-7103,-3206,-2983,7236,8423,-7513]), (1,![3315,3106,-6044,9152,6598,1928,5994]), (1,![6239,3003,2265,-2607,188,3095,2142]), (1,![-6693,5556,-6931,-726,-2015,-3967,1736])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,11,12,13,14,15,16,17,18,20,22,23,24,25]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![26,27,28,31,34,35,37,38,39,40,41,42,44,45,46,48,50,51,53,54]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

theorem check42_2 :
    Thirteen.Loss.Test (select ledger ![55,57,58,59,60,64,65,66,69,70,71,72,76,78,79]) witness42 := by
  decide +kernel

def rows42_2 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_2

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 (PaidTree.union rows42_1 rows42_2)) 991238021370031552067835 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![-3061,7276,-3672,1985,-3047,-6185,6698]), (1,![-1701,5161,-3951,3105,-500,-3668,5545]), (1,![5436,-1005,8391,-217,-5292,-6320,3345]), (1,![7626,-4404,-689,9292,7902,2886,3632])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,11,12,13,14,15,16,18,20,21,22,24,25,26]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

theorem check158_1 :
    Thirteen.Loss.Test (select ledger ![27,28,30,31,32,33,37,40,41,51,53,54,55,57,58,64,66,67,68,69]) witness158 := by
  decide +kernel

def rows158_1 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_1

theorem check158_2 :
    Thirteen.Loss.Test (select ledger ![70,71,73,75,76,78,79]) witness158 := by
  decide +kernel

def rows158_2 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_2

def face158 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows158_0 (PaidTree.union rows158_1 rows158_2)) 1034143417167442605373567 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![1741,-5919,-2112,-1154,7680,9885,-6059]), (1,![1143,-2761,9569,-5216,-3973,778,-4905]), (1,![4134,7564,-1651,-5010,-2901,1223,3076]), (1,![-8863,316,-1109,-6808,-4098,-406,-5455])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,11,12,13,14,20,23,24,26,27,28,29,38]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

theorem check45_1 :
    Thirteen.Loss.Test (select ledger ![40,42,45,46,48,51,52,55,57,66]) witness45 := by
  decide +kernel

def rows45_1 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_1

def face45 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows45_0 rows45_1) 73974268480935983359 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![-4571,-3046,7839,-3682,-5722,-3537,-4037]), (1,![1306,8147,2292,-6317,-7171,-2984,3075]), (1,![6242,-4220,4843,-1789,3968,6931,-3165]), (1,![-6198,-2554,-3132,-6581,266,5525,-8013])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,11,12,13,14,17,20,23,26,29]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 613579006 (by decide +kernel)

def witness242 : List (Row 7) := [(1,![-5053,4435,2812,-3974,-9584,-8055,1473]), (1,![-2063,-7014,6750,-1205,-422,852,-6361]), (1,![-7918,3489,-6792,-8703,-1977,3873,-4602]), (1,![2737,4352,-610,2644,-2012,-4402,6014])]

theorem check242_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,11,12,13,14,15,17,20,23,26,51,53,76]) witness242 := by
  decide +kernel

def rows242_0 : PaidTree.Certified ledger witness242 :=
  PaidTree.certify check242_0

def face242 : Ticket ledger :=
  PaidTree.finishCover rows242_0 75557874984913468586109 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-4657,3013,-6876,4841,865,-5017,4932]), (1,![-2037,-9175,-5321,423,8687,6979,-5106]), (1,![2334,-201,4807,-5419,-2029,2635,-3676]), (1,![-8288,-2584,1133,-6855,-4434,-4377,-6006])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,11,12,13,14,16,18,21,24,25,26]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 119896314 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-4582,2144,-8181,7129,4810,-1463,5425]), (1,![-1482,-9511,-4621,-1699,7495,5839,-6578]), (1,![-6925,-1852,-697,-6640,-4535,-7015,-4976]), (1,![5370,1222,3348,1477,325,3813,1585])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,9,11,12,13,14,16,18,21,25,26]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 103119594 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![4609,8505,4240,5786,-3907,-2875,8692]), (1,![5922,-40,933,3909,3917,5144,3238]), (1,![5594,-3902,8793,-7147,-4709,3003,-3349]), (1,![-3516,3523,1954,-381,-6870,-7499,1648])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,9,11,12,13,14,15,16,25,26]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 100793082 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![9158,-5107,9726,2277,-2643,3564,251]), (1,![1028,6959,397,2792,-7757,-9119,9630]), (1,![3859,-4543,2222,8438,4462,1707,2625]), (1,![397,-2197,-542,3975,3594,1100,544])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,8,9,10,11,12,13,14,15,16,21,25,30,32]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 5404491604 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-5307,-2897,-4297,2279,7452,2544,-4414]), (1,![7460,-5983,8962,1069,1408,7463,-1235]), (1,![-1536,-4924,106,1519,6508,5193,-4446]), (1,![-3716,-5616,1093,-9557,321,3294,-7694])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![4,6,7,8,9,10,11,12,13,14,15,16,25,30,32]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 5402394576 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![-3289,7664,-2833,-2868,-4879,-7210,2816]), (1,![-5015,5862,-7696,2424,2442,-6589,5201]), (1,![6635,-1195,567,8820,2879,-1091,8025]), (1,![-4471,-2337,-5692,2844,7869,1841,-774])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,9,10,11,12,13,14,15,16,18,21,25,26,30,38]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 276054802007 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![1165,-4280,5442,-9142,-7664,-541,-3341]), (1,![-1475,656,-1186,-1554,-646,-945,-580]), (1,![9256,-2554,8201,1019,-1579,5329,3481]), (1,![-3284,-8643,1305,-3600,6191,8390,-8739])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,10,11,12,13,14,15,16,25,26,30,38]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 276052443091 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![3229,6579,470,-6005,-8267,-2710,5186]), (1,![-5157,6508,-9653,2208,4554,-7770,1710]), (1,![-6665,940,-2461,-7113,-3299,2063,-5636]), (1,![4305,3668,-725,2909,123,-5164,6196])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,10,11,12,13,14,15,26,30,38]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 276018823127 (by decide +kernel)

def witness222 : List (Row 7) := [(1,![2900,-3066,-1538,9980,5543,-843,5310]), (1,![-7066,8062,-7094,368,151,-5792,968]), (1,![5932,4843,6233,112,-7670,-7691,7974]), (1,![-2541,-1459,-2905,476,3224,2562,-2695])]

theorem check222_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,10,11,12,13,14,15,16,18,19,21,26,30,32,33]) witness222 := by
  decide +kernel

def rows222_0 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_0

theorem check222_1 :
    Thirteen.Loss.Test (select ledger ![50]) witness222 := by
  decide +kernel

def rows222_1 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_1

def face222 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows222_0 rows222_1) 1125913935609206 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![-2065,4349,-2309,-7800,-4513,-3967,2003]), (1,![4091,-6807,5707,1281,1345,4553,-4090]), (1,![2374,5608,-695,3207,-4312,-5795,7579]), (1,![-8564,1812,-7848,-5217,7695,5472,-4669])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,10,11,12,13,14,15,16,25,30,32]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 5402393969 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![9939,-1808,5775,5624,-589,-567,2647]), (1,![-656,5004,-5567,4421,619,-3922,6866]), (1,![769,8465,1912,-2389,-8613,-9172,5406]), (1,![431,151,5656,-6565,-5006,-385,-4075])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,10,11,12,13,14,15,16,20,21,22,24,25,33,37,38]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

theorem check61_1 :
    Thirteen.Loss.Test (select ledger ![40,42,46,48]) witness61 := by
  decide +kernel

def rows61_1 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_1

def face61 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows61_0 rows61_1) 357762243624053 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
