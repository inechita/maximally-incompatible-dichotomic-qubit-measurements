import QubitMeasurements.Seven.TenJoint1947AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-5573,-8536,7552,6485,-7908,2029,1719]), (1,![6206,-1792,-5758,7160,1486,-6588,6127]), (1,![-4207,-4656,-574,1938,2014,-4762,-4076]), (1,![3565,1494,3077,1704,-5583,5458,6548])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,20,21,22,23,24,27]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

theorem check0_1 :
    Thirteen.Loss.Test (select ledger ![28,32,55,57,58]) witness0 := by
  decide +kernel

def rows0_1 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_1

def face0 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows0_0 rows0_1) 468374365976690683 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-5563,-1791,-438,-2600,2882,-1414,-6008]), (1,![-1077,4712,-5057,-6772,7818,-2127,-5319]), (1,![162,-6242,-4042,6840,1018,-8582,3113]), (1,![-8237,-5967,7608,762,-5433,4451,-5089])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,9,10,11,12,13,67,68,71,73,74,75,76]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![77,79,83,91,100]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 1270137051766893923516341567455 (by decide +kernel)

def witness308 : List (Row 7) := [(1,![-4353,1863,-9604,-8925,8814,-4622,-9224]), (1,![-1698,-1426,-2167,707,-1705,-1879,1611]), (1,![8163,9087,1743,-4412,4375,8038,818]), (1,![3394,3450,-77,-602,-504,3237,3410])]

theorem check308_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,9,10,11,12,14,15,16,18,19,20,21,22,24,26,28]) witness308 := by
  decide +kernel

def rows308_0 : PaidTree.Certified ledger witness308 :=
  PaidTree.certify check308_0

theorem check308_1 :
    Thirteen.Loss.Test (select ledger ![29,31,35,43,44,45,53,54,60,126,127,129,130,134,142,151,170]) witness308 := by
  decide +kernel

def rows308_1 : PaidTree.Certified ledger witness308 :=
  PaidTree.certify check308_1

def face308 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows308_0 rows308_1) 1496580536721491277252647566947377212760548093845395 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![-1994,27,-2313,-3207,3141,-2902,-3619]), (1,![-8544,-7523,-1115,-656,749,-5097,-6420]), (1,![3444,6398,-343,-6607,8000,-331,-6369]), (1,![3337,-1566,9658,6753,-5055,8092,2259])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,10,11,12,13,15,16,19,20,21,22,23,24,43]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

theorem check3_1 :
    Thirteen.Loss.Test (select ledger ![44,48,68,69,73,75,76,77,80,82,83,88,91,92,94,126,127,128,129,130]) witness3 := by
  decide +kernel

def rows3_1 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_1

theorem check3_2 :
    Thirteen.Loss.Test (select ledger ![134,142,143,144,147,149,151,156,164,170]) witness3 := by
  decide +kernel

def rows3_2 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_2

def face3 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows3_0 (PaidTree.union rows3_1 rows3_2)) 1520056832252384926764103126925345473004629896314810 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![4719,9562,958,-7540,1479,6198,-752]), (1,![4912,1162,3496,2875,-8339,6063,8183]), (1,![2787,2528,-4434,-691,-117,-1050,4544]), (1,![-6769,899,-8196,-5864,5313,-4869,-3436])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,9,10,11,12,13,14,15,16,19,20,21,23,24,28]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

theorem check12_1 :
    Thirteen.Loss.Test (select ledger ![44,45,54,67,68,69,71,72,73,74,76,77,83,126,127,128,129,144]) witness12 := by
  decide +kernel

def rows12_1 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_1

def face12 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows12_0 rows12_1) 22302021257406576670708236859877832443690683 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-8728,-9281,-7966,-1887,-991,-7022,-3339]), (1,![486,-2509,-5672,5061,-7540,-704,8896]), (1,![4832,-222,1419,7977,5837,-6236,-256]), (1,![-466,-2739,1528,2678,2843,-3360,-3102])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,16,19,20,21,22,23,24,28,44,54,56]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 90089585035006464 (by decide +kernel)

def witness387 : List (Row 7) := [(1,![7777,3707,4995,8171,-3835,4109,6721]), (1,![3758,3090,6301,265,7799,1291,-5007]), (1,![4767,8424,4716,-5751,3850,9015,-1257]), (1,![-1629,-2394,3616,273,3103,-412,-5306])]

theorem check387_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,16,18,20,21,22,24,26,28,29,30,32,35,38,40,43,44,45]) witness387 := by
  decide +kernel

def rows387_0 : PaidTree.Certified ledger witness387 :=
  PaidTree.certify check387_0

theorem check387_1 :
    Thirteen.Loss.Test (select ledger ![48,53,54,55,56,58,59,60,61,189,199,208,212,216]) witness387 := by
  decide +kernel

def rows387_1 : PaidTree.Certified ledger witness387 :=
  PaidTree.certify check387_1

def face387 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows387_0 rows387_1) 112306490290832158795549513170059020447331285948242055721704051200 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-4751,-1212,-2017,-2502,4094,-2663,-4484]), (1,![-7070,-2286,1268,-2897,2866,74,-6985]), (1,![4895,5593,-9477,-3661,7653,-6417,2415]), (1,![-1860,-7874,-2121,8481,-4053,-7191,5026])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,8,9,11,12,13,14,15,17,18,20,21,22,23,24]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

theorem check90_1 :
    Thirteen.Loss.Test (select ledger ![26,28,29,30,31,32,35,36,39,43,44,46,48,53,54,55,56,57,58,60]) witness90 := by
  decide +kernel

def rows90_1 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_1

theorem check90_2 :
    Thirteen.Loss.Test (select ledger ![67,68,73,74,75,76,77,80,82,83,84,91,100,107,109,110,111,112,123,124]) witness90 := by
  decide +kernel

def rows90_2 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_2

theorem check90_3 :
    Thirteen.Loss.Test (select ledger ![127,128,129,130,133,134,136,137,138,139,146,147,149,150,151,152,155,156,163]) witness90 := by
  decide +kernel

def rows90_3 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_3

def face90 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows90_0 rows90_1) (PaidTree.union rows90_2 rows90_3)) 11840002185720097884502426751356914883014956612511 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-5590,-1144,-480,-8695,619,2292,-5498]), (1,![6201,7367,3805,567,-3129,7408,5603]), (1,![-1327,1920,-956,-4789,-4709,5292,2297]), (1,![5341,6381,9185,-1059,8224,3441,-5752])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,16,20,21,22,23,24,28,44,48,54,56,57]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 234486248087048704 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-9123,-3629,-1688,-5420,-5971,2926,-2359]), (1,![3278,6737,-1155,-4141,-1464,6249,5279]), (1,![1808,4956,3691,-3674,-1084,5805,1481]), (1,![-1655,4106,-9065,-6322,7811,-4320,-8022])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,15,16,19,20,21,22,24,27,28,29,30,31,32,33,45,58,67]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

theorem check115_1 :
    Thirteen.Loss.Test (select ledger ![68,69,72,73,74,75,77,81,83,85,90,96]) witness115 := by
  decide +kernel

def rows115_1 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_1

def face115 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows115_0 rows115_1) 80517100422504160872434881024 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![5023,5708,1671,-1737,5606,710,-803]), (1,![-6434,-6490,-5062,-473,4487,-9537,-7123]), (1,![1733,-4013,-744,9336,-5382,-2603,6714]), (1,![-5509,-3029,-8427,-3095,-4411,-1324,1876])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,16,20,21,22,24,27,28,29,31,32,45,53,55,58]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 333301564203684352 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-9300,-9178,-8506,-2651,-3207,-6051,-1559]), (1,![3077,-2571,-404,8196,5028,-7947,11]), (1,![-1122,1801,2277,-5078,7084,-183,-7271]), (1,![1660,2427,-4721,19,-3772,423,6685])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,16,20,21,22,23,24,26,27,28,30,32,35,44,57,58,60,189]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

theorem check19_1 :
    Thirteen.Loss.Test (select ledger ![199]) witness19 := by
  decide +kernel

def rows19_1 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_1

def face19 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows19_0 rows19_1) 804253659846418472866460519848482259563115876606655673225728 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-4395,-6856,-5405,3958,-1500,-9153,2890]), (1,![1255,-4946,6278,6246,-5376,1959,407]), (1,![1710,-4023,5566,5467,-3265,1138,-176]), (1,![-8727,-3512,-605,-3927,7626,-3326,-9562])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,14,15,16,18,20,21,23,24,26,27,28,29,31,32,35,37]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

theorem check95_1 :
    Thirteen.Loss.Test (select ledger ![40,44,45,48,53,59,60,67,68,69,73,74,76,77,80,82,83,84,91,95]) witness95 := by
  decide +kernel

def rows95_1 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_1

theorem check95_2 :
    Thirteen.Loss.Test (select ledger ![100,102,104,107,109,110,111,112,114,115,116,123]) witness95 := by
  decide +kernel

def rows95_2 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_2

def face95 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows95_0 (PaidTree.union rows95_1 rows95_2)) 10789132756992765191831849736556895744 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-3644,-6171,2539,3191,-9846,4453,6953]), (1,![8446,3793,9120,3676,-151,4956,5567]), (1,![2240,4590,-2306,-2762,-1599,5027,3803]), (1,![3216,-5143,2245,8286,674,-5506,2485])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,20,22,24,25,27,28,29,31,33,45]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 35196104720384 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-5760,-4023,-1144,-2029,-5586,2593,507]), (1,![-7135,-489,-4845,-8288,6380,-5265,-8982]), (1,![-2793,-5785,8607,2891,-4725,6471,-4250]), (1,![2845,7077,1060,-4337,2397,4865,-994])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![1,3,7,8,9,12,13,15,16,20,21,22,23,24,27,28,29,31,33,45]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

theorem check29_1 :
    Thirteen.Loss.Test (select ledger ![126,127,129,130,134,139,147,149]) witness29 := by
  decide +kernel

def rows29_1 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_1

def face29 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows29_0 rows29_1) 892750781206138664030891755855465715218887562 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-2662,2271,-2191,-5885,8081,-4172,-8100]), (1,![-5643,-2842,4541,-3258,-5081,8037,-4009]), (1,![7052,2281,7714,5223,2851,2425,-1390]), (1,![3363,9030,-3880,-5240,849,3479,4044])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![15,16,20,22,23,24,27,28,29,31,33,34,45]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 35213259407360 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![9316,4058,8417,6776,2549,2743,1060]), (1,![2482,2606,-754,624,-4972,4430,6896]), (1,![2569,4474,-3437,-1095,7683,-5758,-2242]), (1,![652,-7530,-4091,7244,-3119,-6298,6802])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![16,20,22,23,24,25,27,28,29,31,33,34,45]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 35213292929024 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![9403,2600,-5051,6282,3460,-5379,7341]), (1,![804,2328,1882,-1533,4441,-921,-4585]), (1,![-2133,3797,-1691,-5223,-6904,8336,4879]), (1,![2524,8566,-8250,-5558,4541,-848,1121])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![14,15,20,21,22,23,24,27,28,29,31,34,45]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 35204671520768 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-2705,3422,-4825,-6180,-7352,6808,5255]), (1,![-5324,-749,6670,-5572,-962,5984,-7456]), (1,![-6516,-3464,-5603,-4159,1430,-4192,-3949]), (1,![-4675,-8701,900,3667,-6554,-498,1083])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![14,20,21,22,23,24,25,27,28,29,31,34,45]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 35204705042432 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![6220,4238,-2652,1288,7391,-5677,1629]), (1,![6249,5453,2211,940,-4385,6497,7337]), (1,![-3724,-5018,-4841,2796,-4970,-4649,5214]), (1,![-2894,5207,-8039,-9467,-1196,1982,4038])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,21,22,23,24,26,27,28,29,31,33,35,40,45,52,53,62,65]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

theorem check67_1 :
    Thirteen.Loss.Test (select ledger ![66]) witness67 := by
  decide +kernel

def rows67_1 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_1

def face67 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows67_0 rows67_1) 115305697589585887232 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-9141,-3234,-3168,-5266,-8157,4565,1520]), (1,![-2170,3012,-7664,-4971,5146,-5119,-1483]), (1,![1696,-3693,-4159,5236,-2036,-5522,7437]), (1,![-2973,-8174,3729,4486,1682,-4738,-6337])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,22,23,24,25,27,28,29,31,33,45]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 35196112060416 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![6963,6408,957,111,-3999,3470,5697]), (1,![3791,-7542,4678,9282,-5783,-2065,2589]), (1,![-4352,-542,5544,-2934,-1378,6486,-7790]), (1,![-4264,-1324,-6815,-2281,6974,-6450,-355])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,10,11,12,13,14,15,16,17,18,20,21,23]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

theorem check37_1 :
    Thirteen.Loss.Test (select ledger ![37,67,68,69,70,71,73,74,76,77,83,95,100,102,104,107,109,116,126,127]) witness37 := by
  decide +kernel

def rows37_1 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_1

theorem check37_2 :
    Thirteen.Loss.Test (select ledger ![129]) witness37 := by
  decide +kernel

def rows37_2 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_2

def face37 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows37_0 (PaidTree.union rows37_1 rows37_2)) 935860423738988094872242738907879833311 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![-6332,827,-8361,-5877,8296,-5163,-1277]), (1,![7466,2922,-2850,3396,-513,-3759,9707]), (1,![1860,9526,-424,-7294,3233,6161,-870]), (1,![824,-129,4666,840,-4521,4608,-1837])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,14,15,16,17,18,20,21,24,28,29,35,36,40,41,50,51,59]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![60]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 rows38_1) 1732763359070640640 (by decide +kernel)

def witness257 : List (Row 7) := [(1,![-469,-917,-7176,951,2644,-9157,7318]), (1,![9758,5693,4119,2808,-131,2957,6330]), (1,![-1906,-4901,1444,3969,-4377,-2141,228]), (1,![951,-6536,5425,8686,-8592,-1673,2511])]

theorem check257_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,8,9,12,14,15,16,17,18,20,21,22,24,28,29]) witness257 := by
  decide +kernel

def rows257_0 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_0

theorem check257_1 :
    Thirteen.Loss.Test (select ledger ![38,39,40,41,47,59,67,68,69,70,73,74,75,91,95,98,104,109,114,126]) witness257 := by
  decide +kernel

def rows257_1 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_1

theorem check257_2 :
    Thirteen.Loss.Test (select ledger ![127,129,130,134,136,137,138,141,147,149,151,161,163]) witness257 := by
  decide +kernel

def rows257_2 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_2

def face257 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows257_0 (PaidTree.union rows257_1 rows257_2)) 14618766319956532563896595575734184242463079125919 (by decide +kernel)

def witness268 : List (Row 7) := [(1,![6496,9473,3028,-2847,1432,6263,3274]), (1,![-2558,-1906,-9125,-597,-2019,-7047,6686]), (1,![-5561,-2301,-1474,-4534,-6317,3059,-1610]), (1,![4507,-1146,2317,8424,-7345,-1320,6478])]

theorem check268_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,8,14,16,17,18,20,21,22,24,28,36,38,39,47,126,127]) witness268 := by
  decide +kernel

def rows268_0 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_0

theorem check268_1 :
    Thirteen.Loss.Test (select ledger ![129,130,133,134,136,138,141,149,150,151,152,158]) witness268 := by
  decide +kernel

def rows268_1 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_1

def face268 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows268_0 rows268_1) 376083025146613104914411398895964617390670954901 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![1228,-6303,2192,8189,-7477,-5306,4948]), (1,![6396,2743,-928,3301,-331,-3077,8010]), (1,![-5100,-7141,1994,2933,-5594,-1321,-3159]), (1,![5617,1317,9505,3664,-3560,7785,-1163])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,17,18,20,21,22,24,28,29,39,48]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 282025562456064 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![-901,-1599,4042,1107,-9007,5092,-137]), (1,![-3950,-9558,-518,5679,-2425,-6072,-1909]), (1,![-3701,-425,4717,-4369,2673,5836,-9808]), (1,![-8359,-2427,-7818,-6886,-2415,-1767,-343])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,14,16,17,20,21,22,24,28,29,35,36,39,40,41,48,59]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

theorem check46_1 :
    Thirteen.Loss.Test (select ledger ![126,129,131,133,136,137,138,151,152]) witness46 := by
  decide +kernel

def rows46_1 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_1

def face46 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows46_0 rows46_1) 8564110319167284017726323512147398718618026373 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-311,-6234,4045,4557,4167,-3438,-5919]), (1,![-779,2829,-8887,-3091,5118,-5951,4434]), (1,![-2015,-6934,-1817,4090,-4585,-4776,2839]), (1,![9758,2243,1157,7275,5950,-5472,6101])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,17,20,21,22,24,29,32,35,36,40,41,42,60]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 1152929309123657728 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-2037,-1247,-8046,133,-7111,-7795,7728]), (1,![-1874,-7101,1413,5276,932,-5633,-2246]), (1,![-7113,-6649,2049,30,-5931,2469,-5379]), (1,![-6460,1946,-5389,-8493,3656,1182,-2504])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,17,21,22,35,36,40,45,48,50,51,59,199,210]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 1646308026343335537292740163603521086283996967710627573736390656 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-5692,897,2602,-6457,-2905,8468,-7174]), (1,![-4037,-1503,-4915,-2757,5774,-4862,-2251]), (1,![4918,9820,-3147,-4915,5453,1906,4223]), (1,![5205,-702,7691,5151,5335,997,-5060])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,17,21,22,24,29,35,36,40,50,51,60]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 1156300407478403072 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![-4749,1777,-2250,-7670,3979,1441,-4590]), (1,![2275,7116,3481,-5713,5213,5285,-4338]), (1,![-7832,-6575,-2537,-2191,5363,-4010,-7438]), (1,![-3302,-1718,-8738,-1926,5312,-7341,2181])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![0,3,7,9,11,12,13,14,16,20,21,23,24,28,29,31,35,36,46,48]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

theorem check56_1 :
    Thirteen.Loss.Test (select ledger ![59,60,126,127,129,135,148,151,157,160]) witness56 := by
  decide +kernel

def rows56_1 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_1

def face56 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows56_0 rows56_1) 1647400693797773667624230678075039417080170510985 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-6246,-4483,1076,-382,-819,-7,-4817]), (1,![-7276,-4164,-6448,-1746,7903,-8271,-3489]), (1,![972,1614,-6744,-584,307,-4697,7238]), (1,![2659,-7742,3429,9821,-6063,-3083,3493])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,14,15,16,20,21,23,24,35,36,46]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 70471851825664 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-3633,-5779,-3336,2421,5910,-9038,-5613]), (1,![-118,3562,3610,-7737,6343,3296,-7444]), (1,![6100,2968,8350,5703,3790,2076,-2281]), (1,![7040,6715,2467,1314,3233,1766,2802])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,16,21,22,23,24,28,29,38,39,47,48,59,60,62,63]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 15564863350128071168 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![5395,6442,-369,347,-4834,3722,8808]), (1,![-6008,-7069,-5344,1413,-8112,-3143,3537]), (1,![5858,846,6635,8347,1277,554,-53]), (1,![-676,2791,5221,-5310,-3031,8714,-3144])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![14,16,21,22,23,24,28,36,38,39,47,48,59]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 576883858421661696 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![2328,3840,-1472,-2367,6638,-1335,-1139]), (1,![2089,-3514,-4194,5688,-3714,-7341,7322]), (1,![-3078,-8334,5030,5288,1007,-2489,-5498]), (1,![8985,1852,7411,5836,-6411,6173,3852])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![9,14,15,16,20,21,23,24,29,31,32,35,36,48,59,60]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 1729663841973944832 (by decide +kernel)

def witness280 : List (Row 7) := [(1,![2502,1568,-1005,327,8890,-4619,-3706]), (1,![1676,-997,7148,3772,2707,2077,-7401]), (1,![-255,4340,-72,-9186,3668,4019,-3528]), (1,![9531,8814,6919,1121,-409,7628,4362])]

theorem check280_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,9,12,13,14,16,21,22,23,24,28,29,39,40,45,63,65,66]) witness280 := by
  decide +kernel

def rows280_0 : PaidTree.Certified ledger witness280 :=
  PaidTree.certify check280_0

theorem check280_1 :
    Thirteen.Loss.Test (select ledger ![126,127,129,130,134,135,140,144,145,150,151,156,159,162,164]) witness280 := by
  decide +kernel

def rows280_1 : PaidTree.Certified ledger witness280 :=
  PaidTree.certify check280_1

def face280 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows280_0 rows280_1) 30056477524358100060776334797239735163068893721473 (by decide +kernel)

def witness300 : List (Row 7) := [(1,![-9238,-8749,-2043,2164,-5400,-2741,-883]), (1,![2064,2018,6144,339,-7407,9331,4991]), (1,![-2882,2171,-3670,-7101,2532,184,-3049]), (1,![1438,-3828,6678,6690,3089,-2317,-8062])]

theorem check300_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,12,13,14,15,16,21,22,23,24,28,29,40,45]) witness300 := by
  decide +kernel

def rows300_0 : PaidTree.Certified ledger witness300 :=
  PaidTree.certify check300_0

theorem check300_1 :
    Thirteen.Loss.Test (select ledger ![65,66,67,68,69,75,76,77,81,82,83,88,90,91,92,94,126,127,128,129]) witness300 := by
  decide +kernel

def rows300_1 : PaidTree.Certified ledger witness300 :=
  PaidTree.certify check300_1

theorem check300_2 :
    Thirteen.Loss.Test (select ledger ![130,134,135,140,145,151,160]) witness300 := by
  decide +kernel

def rows300_2 : PaidTree.Certified ledger witness300 :=
  PaidTree.certify check300_2

def face300 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows300_0 (PaidTree.union rows300_1 rows300_2)) 1464402195974689599862288195354278087424699659179 (by decide +kernel)

def witness331 : List (Row 7) := [(1,![-1168,-1133,4208,-1534,5142,1348,-8788]), (1,![-6338,-9227,-2723,6103,-1074,-8271,-2854]), (1,![-7408,-3635,-7133,-5382,-4499,-2084,2137]), (1,![-1892,590,-4897,-5605,7221,-5041,-3167])]

theorem check331_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,13,14,16,21,22,23,24,28,29,35,38,39,40,45,48,49,52]) witness331 := by
  decide +kernel

def rows331_0 : PaidTree.Certified ledger witness331 :=
  PaidTree.certify check331_0

theorem check331_1 :
    Thirteen.Loss.Test (select ledger ![60,62,63,65,66,126,127,129,130,131,134,138,144,151,152,153,158,162,165,167]) witness331 := by
  decide +kernel

def rows331_1 : PaidTree.Certified ledger witness331 :=
  PaidTree.certify check331_1

theorem check331_2 :
    Thirteen.Loss.Test (select ledger ![168,169,170]) witness331 := by
  decide +kernel

def rows331_2 : PaidTree.Certified ledger witness331 :=
  PaidTree.certify check331_2

def face331 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows331_0 (PaidTree.union rows331_1 rows331_2)) 2859082582172268295826981302124881244956741714665857 (by decide +kernel)

def witness413 : List (Row 7) := [(1,![-3576,-7425,-468,5572,-8620,-2500,4281]), (1,![-2076,-5630,6578,3791,-2864,6263,-3910]), (1,![-8492,-2290,-6585,-7231,2727,-6837,-3835]), (1,![-3282,-2812,3622,-1506,3170,2786,-7188])]

theorem check413_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,8,13,15,16,18,20,21,22,23,24,26,29,31,35,36,39]) witness413 := by
  decide +kernel

def rows413_0 : PaidTree.Certified ledger witness413 :=
  PaidTree.certify check413_0

theorem check413_1 :
    Thirteen.Loss.Test (select ledger ![40,43,45,48,49,53,60,62,63,65,68,69,70,73,74,75,76,77,80,82]) witness413 := by
  decide +kernel

def rows413_1 : PaidTree.Certified ledger witness413 :=
  PaidTree.certify check413_1

theorem check413_2 :
    Thirteen.Loss.Test (select ledger ![83,84,91,97,98,100,102,103,104,106,107,109,110,111,112,123,124,126,127,129]) witness413 := by
  decide +kernel

def rows413_2 : PaidTree.Certified ledger witness413 :=
  PaidTree.certify check413_2

theorem check413_3 :
    Thirteen.Loss.Test (select ledger ![130,131,133,134,136,138,139,147,149,151,152,153,166,168,169,199,213,214]) witness413 := by
  decide +kernel

def rows413_3 : PaidTree.Certified ledger witness413 :=
  PaidTree.certify check413_3

def face413 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows413_0 rows413_1) (PaidTree.union rows413_2 rows413_3)) 39492912844732290497093958357375928888397001914572178711639335318 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
