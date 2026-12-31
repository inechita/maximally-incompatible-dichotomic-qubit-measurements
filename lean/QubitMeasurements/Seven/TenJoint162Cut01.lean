import QubitMeasurements.Seven.TenJoint162Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness23 : List (Row 7) := [(1,![4222,1557,386,759,2548,4665,1832]), (1,![8771,-558,384,4433,4462,6535,5929]), (1,![-392,-4059,-9969,5548,8172,610,4019]), (1,![-2253,8986,-544,-6999,2607,5922,-6731])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,9,11,12,13,14,15,16,17,18,19,20,25,47,50]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

theorem check23_1 :
    Thirteen.Loss.Test (select ledger ![65,67]) witness23 := by
  decide +kernel

def rows23_1 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_1

def face23 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows23_0 rows23_1) 184468707374526364405 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-1152,2389,3895,-4227,-5008,-2885,-4076]), (1,![9482,588,3857,3038,1682,7483,5347]), (1,![-2830,-7122,-7259,7511,5195,-1416,5889]), (1,![842,-6571,4151,4055,-6713,-5799,4481])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,25,31]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

theorem check43_1 :
    Thirteen.Loss.Test (select ledger ![39,47,50,65,67,88]) witness43 := by
  decide +kernel

def rows43_1 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_1

def face43 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows43_0 rows43_1) 309485194290052995154442743 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-1754,6447,5997,-7001,-8869,-3976,-8056]), (1,![-8903,4541,-6184,-7085,1037,-1035,-5614]), (1,![-16,1974,-3013,836,4391,5814,1041]), (1,![-4200,-5813,-4080,43,929,-7021,1566])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,9,10,11,12,13,14,15,16,17,18,19,20,39,47,50]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

theorem check44_1 :
    Thirteen.Loss.Test (select ledger ![62]) witness44 := by
  decide +kernel

def rows44_1 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_1

def face44 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows44_0 rows44_1) 4612953205580496471 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![-2405,-6711,-7968,4089,5932,-604,6698]), (1,![6887,-5054,5952,8195,-4355,-656,5269]), (1,![6576,1336,-12,2360,6263,8656,4670]), (1,![1870,5252,1024,-3242,2565,4923,-2350])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,39]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

theorem check45_1 :
    Thirteen.Loss.Test (select ledger ![40,50]) witness45 := by
  decide +kernel

def rows45_1 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_1

def face45 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows45_0 rows45_1) 1127549176380919 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![1674,36,3793,-1692,-4227,730,1958]), (1,![-8420,-1506,-5579,-1830,599,-8251,-6283]), (1,![2901,-8868,-5652,9560,8790,-620,7508]), (1,![4226,4364,4743,-1532,-2113,5565,523])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,9,11,12,13,14,15,16,17,18,19,20,47,50]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 1266637397293942 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![2532,-307,5859,-51,-3874,-1173,337]), (1,![-8191,6691,4359,-9901,-3651,-1150,-8554]), (1,![4599,1512,6718,-1312,-3375,3888,833]), (1,![2304,7267,-1226,-450,7761,9063,-5097])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,9,11,12,13,14,15,16,17,18,19,20,21,25,31]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

theorem check72_1 :
    Thirteen.Loss.Test (select ledger ![33,39,41,47,50,56,58,61,65,66,67]) witness72 := by
  decide +kernel

def rows72_1 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_1

def face72 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows72_0 rows72_1) 260921817408286489277 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-4200,9032,926,-8378,2127,3133,-9757]), (1,![2059,2855,5941,-4190,-4434,921,-2059]), (1,![-2084,-2445,5104,-2924,-8639,-7666,384]), (1,![8587,2062,6145,1913,-1069,5524,613])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,11,12,13,14,15,16,17,18,19,20,33,39,47,50]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 1267195743041599 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![652,138,5122,-3827,-6239,-3863,-607]), (1,![2391,-5820,-2409,9068,3196,3322,7163]), (1,![-5589,2605,-7283,-1755,6080,627,-3611]), (1,![7911,7699,3857,42,3723,8579,-5937])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,8,11,12,13,14,15,16,17,18,19,20,31,33,47]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

theorem check49_1 :
    Thirteen.Loss.Test (select ledger ![50,88]) witness49 := by
  decide +kernel

def rows49_1 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_1

def face49 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows49_0 rows49_1) 309485009822611716859492767 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![1991,-4344,-1928,3944,1963,1064,4928]), (1,![7938,-2529,8844,2603,-5959,-4360,2482]), (1,![5636,2056,-1650,8448,7774,7123,-1481]), (1,![1101,8395,3910,-2501,-393,5393,-8205])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,9,11,12,13,14,15,16,17,18,19,20,39,47,50]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 1267187153107487 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-872,-8486,-701,2759,-4812,-5900,8805]), (1,![2845,-3638,-6,4771,538,-151,4494]), (1,![1093,2692,7368,-8018,-8747,1013,-821]), (1,![9482,2732,6721,2303,-40,8007,1245])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,8,11,13,14,15,16,17,18,19,20,33,39,41,44,47]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

theorem check51_1 :
    Thirteen.Loss.Test (select ledger ![50,51]) witness51 := by
  decide +kernel

def rows51_1 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_1

def face51 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows51_0 rows51_1) 3538786766022974 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![5606,-6678,838,6886,3308,3387,8044]), (1,![-4627,-4096,515,-7216,-6224,-6863,3250]), (1,![4180,-962,6482,-645,-5460,1529,2138]), (1,![5445,6138,7548,225,-4524,6249,-4487])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,8,9,10,11,12,13,14,15,16,17,18,19,20,41,44,47,50]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

theorem check52_1 :
    Thirteen.Loss.Test (select ledger ![51]) witness52 := by
  decide +kernel

def rows52_1 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_1

def face52 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows52_0 rows52_1) 3538228420280086 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-3433,-4038,-8151,2581,7222,2499,4687]), (1,![8905,1026,4743,7397,1787,7671,1932]), (1,![1572,-8781,2094,403,-3475,-5295,8204]), (1,![2531,-2345,-2577,6198,5704,2615,2636])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,9,10,11,12,13,14,15,16,17,18,19,20,41,50,51]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 3379898745880087 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-1309,3243,-6637,-680,9880,5584,-1900]), (1,![-7766,-4773,-6317,-1165,-868,-6908,2522]), (1,![5894,-4181,1944,8238,1250,2539,6618]), (1,![-1787,-7012,-3496,5500,159,-3821,6796])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,10,11,12,13,14,15,16,17,18,19,20,39,41]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

theorem check54_1 :
    Thirteen.Loss.Test (select ledger ![50,51]) witness54 := by
  decide +kernel

def rows54_1 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_1

def face54 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows54_0 rows54_1) 3380448501693886 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![2948,5668,3029,-4117,716,9126,-1821]), (1,![7007,-5443,1733,4532,-3635,1026,6653]), (1,![-5976,4837,-3476,-3018,5361,638,-5510]), (1,![-2540,3847,8700,-7305,-7583,-3901,-4692])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,11,12,13,14,15,16,17,18,19,20,25,31,39]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

theorem check55_1 :
    Thirteen.Loss.Test (select ledger ![45,47,53,62,65,67,69,88]) witness55 := by
  decide +kernel

def rows55_1 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_1

def face55 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows55_0 rows55_1) 309485789205465856007469183 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-22,7363,-1670,-3306,6507,4759,-6299]), (1,![-5772,4824,8893,-9241,-5764,-1658,-6141]), (1,![5218,-1739,4009,1723,-1623,2765,4723]), (1,![-6270,-4409,-1416,824,-4658,-8178,-522])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,21,25,31]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

theorem check71_1 :
    Thirteen.Loss.Test (select ledger ![47,52,61,65,67]) witness71 := by
  decide +kernel

def rows71_1 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_1

def face71 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows71_0 rows71_1) 186777928085609118461 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-1351,-7313,-8175,4578,2213,469,6602]), (1,![-2814,1376,-4536,456,4229,437,-1735]), (1,![9492,-2583,720,8501,2419,8494,5473]), (1,![-360,-6157,3467,-2553,-8445,-5235,4838])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,9,11,12,13,14,15,16,17,18,19,20,22,25,31]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

theorem check57_1 :
    Thirteen.Loss.Test (select ledger ![41,45,47,65,67,88]) witness57 := by
  decide +kernel

def rows57_1 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_1

def face57 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows57_0 rows57_1) 309485194288963928891325149 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![555,6069,-436,-1179,6929,6607,-4577]), (1,![2950,676,8787,213,-7173,-3042,-1572]), (1,![8637,-709,3893,5674,685,6080,3989]), (1,![4044,-7885,-2722,8145,-194,-3177,7787])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,10,11,12,13,14,15,16,17,18,19,20,21,24,34,39]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

theorem check64_1 :
    Thirteen.Loss.Test (select ledger ![54,58,59,61,65,66,67,70,71,74,81,82]) witness64 := by
  decide +kernel

def rows64_1 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_1

def face64 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows64_0 rows64_1) 7276247601447540931689533 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-182,-5479,898,2420,-6641,-7175,2979]), (1,![-6195,7933,3469,-9447,-1711,-1445,-9237]), (1,![7477,541,9063,2058,-7250,4540,2376]), (1,![-2378,-2592,-2231,795,-602,-5077,330])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,11,12,13,14,15,16,17,18,19,20,24,39,54,59]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

theorem check59_1 :
    Thirteen.Loss.Test (select ledger ![65,70]) witness59 := by
  decide +kernel

def rows59_1 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_1

def face59 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows59_0 rows59_1) 1218079584565417998462 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![3200,3925,2699,-1195,2385,6770,-519]), (1,![-2481,2951,-6108,-2783,9594,4092,-1578]), (1,![-6275,-2892,-7044,-1668,1455,-6011,-460]), (1,![6647,-8215,-2396,9381,320,1115,9848])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,19,24,54,70]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 1180609635115938610302 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![2303,-5734,-2952,6972,2951,-3245,3942]), (1,![-5421,-860,-1348,-3372,-2115,-8719,-2684]), (1,![3636,-5563,-2648,5263,1749,2771,6452]), (1,![7214,-5949,9078,3503,-9150,-2395,5965])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,10,11,12,13,14,15,16,17,18,20,21,24,39,45,59]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

theorem check65_1 :
    Thirteen.Loss.Test (select ledger ![62,65,66,68,72,74]) witness65 := by
  decide +kernel

def rows65_1 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_1

def face65 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows65_0 rows65_1) 24022848966474715364443 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![-776,6082,1151,-2697,-2252,7505,-2442]), (1,![8273,-4600,2498,9204,4219,4645,6789]), (1,![5310,-4900,8227,-795,-6719,-3009,5357]), (1,![-1644,4219,-4970,2708,5651,3600,-4380])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,10,11,13,14,15,16,17,18,20,39,47,53,62,65,69]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 631810133011052620827 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![3239,-2729,1969,2611,453,2118,2954]), (1,![-4407,7057,-9297,3069,8744,5088,-6007]), (1,![-7964,4301,-3075,-8190,-3616,-6840,-5392]), (1,![-2573,4697,439,-4080,-3197,-4627,-4847])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,10,11,12,13,14,15,16,17,18,20,31,47,62,63]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

theorem check67_1 :
    Thirteen.Loss.Test (select ledger ![65,69]) witness67 := by
  decide +kernel

def rows67_1 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_1

def face67 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows67_0 rows67_1) 641024497301044329691 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![4635,-2019,8743,-2189,-7730,-2858,2042]), (1,![4040,4454,-1426,7140,6057,6766,-2615]), (1,![4073,-7089,3080,2680,-283,2029,7084]), (1,![-6750,4621,-3463,-6083,-1853,-5659,-5751])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,10,11,13,14,15,16,17,18,20,31,45,47,63]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

def face68 : Ticket ledger :=
  PaidTree.finishCover rows68_0 9223547960864271579 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![5202,-575,8176,-1027,-4836,3776,4077]), (1,![-1933,-3444,3416,-1740,-6345,-3897,2319]), (1,![-1088,8463,596,-5774,3229,7178,-5455]), (1,![-8244,4018,4591,-7908,-5088,-4357,-6942])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,20,21,25,31]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

theorem check73_1 :
    Thirteen.Loss.Test (select ledger ![39,41,45,47,50,51,52,56,58,61,62,65,66,67]) witness73 := by
  decide +kernel

def rows73_1 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_1

def face73 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows73_0 rows73_1) 265540294001937087225 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![2208,3992,8500,-2503,-7324,-1008,-3996]), (1,![990,7456,1527,-1544,1547,7464,-4287]), (1,![-5190,3705,-5020,-3552,2956,1037,-3943]), (1,![8197,-3816,437,8866,5930,6487,7069])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,9,10,11,12,13,14,15,16,17,18,19,20,22,39,45]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

theorem check70_1 :
    Thirteen.Loss.Test (select ledger ![47]) witness70 := by
  decide +kernel

def rows70_1 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_1

def face70 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows70_0 rows70_1) 176471622549205 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-5724,-1883,-6870,2019,4037,-7429,-2023]), (1,![6003,-5360,-6638,8369,5127,2179,6273]), (1,![1479,3435,-2583,918,5870,5622,-1702]), (1,![5383,-7475,1425,4999,-4787,-2902,7322])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,11,12,13,14,15,16,17,18,20,39,59,65,66,74]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 19000722857222898972796 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-7567,5879,-9019,-1595,7382,-1344,-9084]), (1,![3260,5304,770,-2256,2483,7483,-1036]), (1,![-4860,-2078,-725,-1151,-2817,-6269,-1548]), (1,![-2902,5738,4179,-9540,-5604,1685,-3743])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,11,13,14,15,16,17,18,21,24,39,54,55,58,65,66,74]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 19000488670042293528696 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![4479,2714,-1605,1452,5749,7866,1996]), (1,![-1325,671,-7731,2430,7740,1270,-1389]), (1,![-1896,7936,0,-7114,1226,5499,-4722]), (1,![-8634,5400,-6133,-6428,2348,-2492,-8470])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,10,11,12,13,14,15,16,17,18,34,54,58,65,66,73,74]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 28445185606451970178168 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-1674,-7069,-6468,2822,-1633,-4591,4908]), (1,![2022,-3487,7552,2664,-9679,-5479,1254]), (1,![1620,1549,-1035,-2153,1226,5910,1672]), (1,![9510,-5952,-181,8959,1450,3734,8456])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,11,12,13,14,15,16,17,18,21,34,58,65,66,70,74]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

theorem check79_1 :
    Thirteen.Loss.Test (select ledger ![82,84]) witness79 := by
  decide +kernel

def rows79_1 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_1

def face79 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows79_0 rows79_1) 24198697418539615077791868 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![890,6884,-165,-4845,5733,7737,-2328]), (1,![-7842,3055,3080,-6203,-6105,-6066,-7327]), (1,![1151,-6472,-3053,2660,-4217,-1568,6323]), (1,![-6029,1164,-9007,-5562,3469,916,-932])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,10,11,12,13,14,15,16,17,18,34,58,65,66,70,74]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

theorem check80_1 :
    Thirteen.Loss.Test (select ledger ![84]) witness80 := by
  decide +kernel

def rows80_1 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_1

def face80 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows80_0 rows80_1) 19362994140081098376871036 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-520,5679,8738,-5561,-5177,1585,-4564]), (1,![2723,1364,-2409,175,3211,8290,2548]), (1,![4511,-8114,2448,3664,-6790,-1810,8193]), (1,![8481,149,3436,7456,4092,5044,2349])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,9,11,12,13,14,15,16,17,18,20,24,52,59,65,74]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 18926940383977949100636 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![6143,-115,-716,5550,8775,5346,3495]), (1,![3370,967,852,197,1065,5942,3058]), (1,![-6989,6056,-4730,-7309,4188,832,-7286]), (1,![-1429,-7896,-8739,3962,2068,-5948,5030])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,9,11,12,13,14,15,16,17,18,20,24,34,39,52,54,59]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

theorem check25_1 :
    Thirteen.Loss.Test (select ledger ![65,74,79]) witness25 := by
  decide +kernel

def rows25_1 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_1

def face25 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows25_0 rows25_1) 623389868206257981618804 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![-7833,-1164,960,-5977,-6585,-6806,-1989]), (1,![6081,-5449,5684,2437,-5999,799,7009]), (1,![-1056,7321,7088,-3521,-497,1035,-6844]), (1,![713,-3915,-4061,6775,4512,-7207,-196])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,9,11,12,13,14,15,16,17,18,20,39,58,59,65,74,76]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

theorem check82_1 :
    Thirteen.Loss.Test (select ledger ![78,79]) witness82 := by
  decide +kernel

def rows82_1 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_1

def face82 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows82_0 rows82_1) 1001179452548190416927324 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-7261,2273,4416,-8479,-7741,-3043,-3603]), (1,![3322,-5179,3508,3084,-5075,-2374,5258]), (1,![-5569,2727,-3091,-1229,3742,-4824,-6698]), (1,![-2281,-7780,-7655,4130,-529,-7861,3803])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,11,12,13,14,15,16,17,18,20,39,59,65,78]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

def face83 : Ticket ledger :=
  PaidTree.finishCover rows83_0 302268924853106773588604 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![-4851,-3377,-3391,-1190,-4213,-7184,-384]), (1,![7512,173,6444,4667,1560,5165,3205]), (1,![-3200,5241,-2420,-1500,7826,-1017,-7405]), (1,![3122,-7814,-6410,8632,4305,-4543,5891])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,11,12,13,14,15,16,17,18,20,24,34,39,59,65]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

theorem check84_1 :
    Thirteen.Loss.Test (select ledger ![79]) witness84 := by
  decide +kernel

def rows84_1 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_1

def face84 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows84_0 rows84_1) 604500379756781263911548 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-5492,-3901,-7424,-5555,-2520,3,3250]), (1,![-6875,5177,-1883,-4903,2794,-3606,-6934]), (1,![-3973,7574,-1538,-6551,3329,4416,-4471]), (1,![2599,-769,-6239,1464,8644,8212,4619])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,11,12,13,14,15,16,17,18,54,58,65,74,76,78,79]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 1001178894101286866122844 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![625,1770,-626,-4408,-1835,6710,2564]), (1,![3973,6278,3125,1145,7202,6276,-3448]), (1,![-3551,6999,6348,-7635,-4771,1281,-6413]), (1,![8436,-2901,7035,4575,-4688,3727,6354])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,11,12,13,14,15,16,17,18,20,24,39,54,58,65,76]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

theorem check87_1 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82]) witness87 := by
  decide +kernel

def rows87_1 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_1

def face87 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows87_0 rows87_1) 8235844345858133107144828 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-6193,6685,-3514,-9245,-56,3831,-4574]), (1,![-6239,-5484,-5430,-403,-4746,-7826,155]), (1,![4479,-4601,-6212,2238,463,4737,8652]), (1,![1620,2005,-4420,3051,8787,1263,-2038])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,11,12,13,14,15,16,17,18,28,52,56,57,58,59]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

theorem check89_1 :
    Thirteen.Loss.Test (select ledger ![60,65,74,75,79,87]) witness89 := by
  decide +kernel

def rows89_1 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_1

def face89 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows89_0 rows89_1) 155403675350051447183506044 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-3780,-500,4225,-2218,-7573,-8104,-3969]), (1,![7498,-4911,7006,8716,-1597,-2681,3064]), (1,![-772,8426,5333,168,3478,-2479,-8603]), (1,![-5372,-2142,-2140,-4363,-5288,-4577,-899])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,10,11,12,13,14,15,16,17,18,24,34,64,65,74,77,78]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

theorem check90_1 :
    Thirteen.Loss.Test (select ledger ![79]) witness90 := by
  decide +kernel

def rows90_1 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_1

def face90 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows90_0 rows90_1) 1076754898326517434547292 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![4407,1485,8779,-1109,-7164,3275,1428]), (1,![5383,5998,2635,2283,6365,9278,-1733]), (1,![-236,-2951,-3984,222,1120,1582,4470]), (1,![7177,-7285,275,9668,2623,813,8657])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,9,10,11,12,13,14,15,16,17,18,20,21,22,24,34,39]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![41,54,64,65,74,77]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 170060551632692849409748 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-2106,8386,6238,-6943,-2551,3257,-6432]), (1,![-7579,3673,-5294,-3931,5341,-3513,-7168]), (1,![3669,3686,-1653,-859,6540,8769,1491]), (1,![4957,1589,5501,5962,4702,-297,-2228])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,10,11,12,13,14,15,16,17,18,24,54,57,58,64,65]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

theorem check92_1 :
    Thirteen.Loss.Test (select ledger ![77,78,79,81,83,87]) witness92 := by
  decide +kernel

def rows92_1 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_1

def face92 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows92_0 rows92_1) 167889628989573810520325244 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-3982,-1919,6450,1437,-5789,-9147,-4966]), (1,![6143,3832,7545,4147,6935,3017,-2074]), (1,![5101,-4289,-729,5936,2231,381,4917]), (1,![-4512,7949,-949,-6743,3657,2655,-6843])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,10,11,12,13,14,15,16,18,28,58,60,64,65,74]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

theorem check94_1 :
    Thirteen.Loss.Test (select ledger ![79,85,87]) witness94 := by
  decide +kernel

def rows94_1 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_1

def face94 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows94_0 rows94_1) 194051540295463563277237884 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
