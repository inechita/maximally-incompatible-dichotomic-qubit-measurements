import QubitMeasurements.Seven.TenJoint279AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness107 : List (Row 7) := [(1,![8555,-3608,5340,-7953,2860,4306,6613]), (1,![-4814,-9201,-1546,-2088,-2189,-8374,5534]), (1,![-705,1513,6908,5611,-8771,-3362,4114]), (1,![1765,149,4621,939,-3174,-56,2950])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,21,23,27,38,57,67]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 147718068052774879734 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-1928,-3878,-735,-1514,-4921,-8100,7799]), (1,![-3685,-8154,-3433,-4770,6246,-1229,-970]), (1,![-8371,2943,-6211,6557,-1647,-5074,-6084]), (1,![3552,3128,-7006,-5651,5834,2666,-1093])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,16,17,23,27,38,67]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 147573952864697123318 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![8361,-2147,2170,-8139,1855,3334,6939]), (1,![2807,5844,-4917,-2661,8030,6618,-7151]), (1,![-4710,-2190,-8129,-3716,2962,-5922,738]), (1,![50,7512,-2239,3583,-4826,-3162,393])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,16,17,18,23,27,32,38,57]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 144115467391795444 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![-1269,-7382,8284,909,-3021,-1756,6619]), (1,![-2512,-1775,1439,2416,2502,4233,-3671]), (1,![9214,1517,4366,-4987,-2330,8845,6097]), (1,![-2676,-6327,-3197,-8273,8897,-863,2349])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,16,17,18,21,23,24,27,29,32]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

theorem check171_1 :
    Thirteen.Loss.Test (select ledger ![38,57,70,71,72,73,89,91,92,93,94,95,96,97,98,99,100]) witness171 := by
  decide +kernel

def rows171_1 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_1

def face171 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows171_0 rows171_1) 2533444308106549158810174832598 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![1553,8466,-5480,-803,3177,1778,-4198]), (1,![-834,-2922,-5886,-5927,1994,-4755,4824]), (1,![-2834,-1125,-4527,-1935,7266,2668,-7208]), (1,![9425,-4302,3848,-7775,5755,8191,2670])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,16,17,23,27,32,57,71]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 2361327356627336233206 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![4117,-1411,9791,2367,-2455,5266,581]), (1,![-1483,-7579,957,-2880,-3602,-6205,8251]), (1,![7315,4357,1436,-2995,-2155,1479,5596]), (1,![5227,-4644,-1068,-8781,8737,5618,506])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,16,17,23,27,32,38,71,73,74,76,78]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 408484700768503626662134 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![-376,-5584,-3911,-8332,7037,-642,2445]), (1,![9220,5829,-1759,-5474,-735,2043,5783]), (1,![1462,-5901,8392,240,-3097,1723,4623]), (1,![-3562,-4,-3341,731,-6350,-9614,6260])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,13,16,17,18,23,28,32,38,73,74,77,78]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 481681381252983261962292 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-988,-923,7554,5775,-1150,4870,-5283]), (1,![-8280,-953,-5707,3336,2039,-3638,-7218]), (1,![-2585,-9901,2550,-3378,2790,-1044,1912]), (1,![-4875,439,1959,6640,-9312,-7870,4039])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,16,17,18,23,32,38,73,74,76]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 103892062623411376422966 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![6339,8619,-4979,-2179,-1955,-346,4698]), (1,![-24,-3317,-6857,-7694,6330,-1920,1904]), (1,![-7352,946,-3379,5425,-6988,-9673,1934]), (1,![2397,-3715,4093,-2568,-2695,-1613,8399])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,16,17,18,23,32,38,74,76,78]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 396678784561329379680310 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![-3996,3691,5018,9528,-5595,988,-7047]), (1,![-5026,1748,-6999,898,611,-4517,-2611]), (1,![7400,8362,-3694,-1820,2694,4491,-1437]), (1,![-1999,3658,-3489,2256,-7813,-7644,6437])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,16,17,23,28,29,32,38,66,77]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 151189514428403471818806 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![849,-3583,2209,-2058,6001,7605,-4415]), (1,![6879,5773,109,18,46,5004,-1498]), (1,![-6506,3404,2306,9772,-6587,-4118,-3692]), (1,![3099,-6498,9475,-498,-4536,393,8038])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,16,17,23,28,57,59,77,79]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 755579357835083890491510 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![4984,4137,-6952,-4292,537,-3075,5989]), (1,![-725,-5400,-71,-4792,2818,-1520,4977]), (1,![-4881,-5665,6590,2504,-5626,-4165,6138]), (1,![7127,-4649,2867,-7233,7752,8419,1291])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,17,21,23,28,29,59,77,80,82,103,104,106,107,166,173]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

theorem check130_1 :
    Thirteen.Loss.Test (select ledger ![174,177,181,182,186,187,188]) witness130 := by
  decide +kernel

def rows130_1 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_1

def face130 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows130_0 rows130_1) 695980548896065611249889156311448132267416935055019352118 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![2486,-7390,915,-7949,5238,1008,6915]), (1,![-1472,-4229,4544,-44,-1468,-161,2772]), (1,![-8536,-1594,1048,4677,-8363,-9176,4213]), (1,![4332,4994,-8798,-3864,673,-3838,5169])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,13,21,23,28,29,62,77,82]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 4986823617596364588851318 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![6396,3002,996,-2369,4988,8817,-4370]), (1,![4323,221,-5488,-9235,7017,1772,1829]), (1,![-5949,3570,-6572,2732,3256,-2015,-8675]), (1,![-2232,-8842,5067,-1268,3906,3879,-1511])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,13,16,17,18,21,23,27,28,32,57,59,66,72,73,74,77,78]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

theorem check142_1 :
    Thirteen.Loss.Test (select ledger ![79,84]) witness142 := by
  decide +kernel

def rows142_1 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_1

def face142 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows142_0 rows142_1) 20433754278929194765721652 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-2820,-1066,-4141,-1542,-2264,-7533,6583]), (1,![-9338,-3128,3072,7029,-4346,-4339,-4600]), (1,![2184,-7559,1983,-6833,7804,4932,-452]), (1,![241,5649,-8334,-1225,3880,292,-5940])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,16,17,23,73,74,77,79,81]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 3201764475385619463479350 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![8742,5632,-7484,-6331,5428,3270,839]), (1,![-4780,6288,-6271,4776,-5285,-8200,-882]), (1,![278,1125,-2051,-630,5138,4669,-8589]), (1,![-801,5241,657,6057,-4024,493,-4972])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,16,17,21,23,27,29,57,61,74,77,79,81]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 3192322192378078135787574 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![-2181,2380,-8965,-2773,4406,-2279,-3958]), (1,![-4589,5216,-200,8198,-4711,-1781,-6195]), (1,![-7255,-1568,-429,4923,-7051,-9366,3972]), (1,![-4641,-8041,4403,919,2941,1973,-5491])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,16,17,23,27,32,42,44,45,49,66,73,74,78,79,84]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

theorem check136_1 :
    Thirteen.Loss.Test (select ledger ![88,103,104,106,107,120,123,125,133,136,137,141,156,166,173,176,177,178,179,180]) witness136 := by
  decide +kernel

def rows136_1 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_1

theorem check136_2 :
    Thirteen.Loss.Test (select ledger ![181,189]) witness136 := by
  decide +kernel

def rows136_2 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_2

def face136 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows136_0 (PaidTree.union rows136_1 rows136_2)) 790683984364359249000475766048776277777034406927423184950 (by decide +kernel)

def witness340 : List (Row 7) := [(1,![-6987,895,-1774,4180,-1094,-3671,-3302]), (1,![3196,5635,-2449,818,6526,6419,-8840]), (1,![1956,-8174,8912,-213,-827,5730,2724]), (1,![-6092,783,3377,9044,-7451,-3531,-1874])]

theorem check340_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,13,16,17,21,28,29,32,66,77,78,80,82,83,101,104,106]) witness340 := by
  decide +kernel

def rows340_0 : PaidTree.Certified ledger witness340 :=
  PaidTree.certify check340_0

theorem check340_1 :
    Thirteen.Loss.Test (select ledger ![107,108,110,164,166,167,169,170,173,174,177,178,179,180,181,184,185,187,189]) witness340 := by
  decide +kernel

def rows340_1 : PaidTree.Certified ledger witness340 :=
  PaidTree.certify check340_1

def face340 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows340_0 rows340_1) 1060333819059681403241490359193827768503725026358239371380 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![-932,-2345,8265,4904,154,6230,-7242]), (1,![5826,-3803,-1013,-8293,9851,6373,-596]), (1,![7715,6725,-495,-863,718,4503,-285]), (1,![-2377,5899,-5514,2532,1551,-519,-6863])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,17,21,28,29,32,66,77,80,82]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 6195818612501274461085750 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![8451,-6992,6265,-6183,1903,5939,7040]), (1,![3698,705,-4843,-7094,9626,6409,-5972]), (1,![2281,6342,-5445,-2344,-961,-3775,3671]), (1,![3110,3222,2762,2437,-1665,3064,-1127])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,16,17,23,27,32,57,59,73,74,101,103,104,106,107,164,165]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

theorem check144_1 :
    Thirteen.Loss.Test (select ledger ![169,170,175,178,179,181]) witness144 := by
  decide +kernel

def rows144_1 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_1

def face144 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows144_0 rows144_1) 4264568241626785537531863653867698098171752624708321334 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-5991,2188,-3533,3812,809,-1514,-9360]), (1,![2141,-2677,-4290,-7582,7647,2276,-1157]), (1,![-4566,5602,-5840,3482,-5553,-9311,3312]), (1,![-6217,-7526,5915,3980,-3164,-2413,250])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,17,21,23,27,32,62,74,84]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 19361707191451568243351606 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-7101,-2651,931,4555,-7587,-9643,3647]), (1,![6598,2039,-3612,-5628,1577,1489,5605]), (1,![-1408,6891,-8220,4288,363,1738,-7420]), (1,![-2012,-6427,-4300,-5400,6308,-1323,-462])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,21,23,24,27,29,57,72]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 4722510598058419421558 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![8205,-1503,1792,-6785,8129,9814,-1677]), (1,![3526,8626,-9317,-1727,1999,80,-2096]), (1,![-616,-4823,-3080,-5704,5409,-798,1125]), (1,![4455,-222,-697,-4292,-809,-1737,9566])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,17,21,23,27,61,73,77,81,85]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

def face154 : Ticket ledger :=
  PaidTree.finishCover rows154_0 41264040633157969235812406 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![-8200,-5155,-1271,1858,-1970,-7339,322]), (1,![2797,6208,-9392,-2852,286,-2996,3185]), (1,![-2950,1815,2725,5828,-9231,-6060,5137]), (1,![-4027,5619,-1652,7378,-3286,-646,-7959])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,17,21,23,24,27,73,77,85]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 38846186688085701689483318 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![-4719,-8027,9805,2116,-1325,293,-185]), (1,![-7973,354,-557,6370,-8576,-9724,2418]), (1,![-3325,3181,680,6021,-1035,2157,-9699]), (1,![-1753,-5030,-1752,-4321,4858,-825,191])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,13,17,21,23,24,27,29,61,77,85]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

def face156 : Ticket ledger :=
  PaidTree.finishCover rows156_0 38836744260962972149620790 (by decide +kernel)

def witness159 : List (Row 7) := [(1,![-8458,-5496,1437,4597,-4842,-8130,1211]), (1,![1732,-7547,5331,-4908,4685,3915,1477]), (1,![-3772,1095,1470,5656,2162,4002,-9405]), (1,![-3348,-3408,-8206,-4772,7065,-1594,-2805])]

theorem check159_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,8,16,17,18,23,28,38,73,76]) witness159 := by
  decide +kernel

def rows159_0 : PaidTree.Certified ledger witness159 :=
  PaidTree.certify check159_0

def face159 : Ticket ledger :=
  PaidTree.finishCover rows159_0 85002596691928769036598 (by decide +kernel)

def witness160 : List (Row 7) := [(1,![3860,6450,-3456,211,3897,5857,-6327]), (1,![1645,-2885,-7172,-8503,6275,-1672,3760]), (1,![6371,6698,-3124,-1694,-3918,-973,6754]), (1,![6464,-2278,5180,-4977,5483,7870,446])]

theorem check160_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,8,13,16,17,18,23,28,29,38,68,76,78,86,87]) witness160 := by
  decide +kernel

def rows160_0 : PaidTree.Certified ledger witness160 :=
  PaidTree.certify check160_0

def face160 : Ticket ledger :=
  PaidTree.finishCover rows160_0 232491841832543828205576502 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![-508,-7172,495,-6151,-585,-4722,9182]), (1,![-9412,-5974,3360,4494,-1503,-3634,-3043]), (1,![3021,-3068,-305,-5749,9715,6204,-2069]), (1,![-1415,1855,-9400,-2982,1734,-5098,1460])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,13,16,17,21,23,28,29,38,73,75,78]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

def face161 : Ticket ledger :=
  PaidTree.finishCover rows161_0 349455119732629439717748 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![4719,7580,-3728,1988,4657,8634,-9691]), (1,![979,-2651,6903,4604,-3152,2045,2130]), (1,![3486,2792,1149,2126,-1737,2434,-850]), (1,![-8037,-5263,-6091,-8385,8083,-3914,-900])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,40,42,43,45,46,47,48,49,50,51,88]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

def face168 : Ticket ledger :=
  PaidTree.finishCover rows168_0 309485009825827777631231488 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![-8781,-8143,2576,1077,4475,-7231,-778]), (1,![-2839,2820,-8759,991,4255,-2088,-7379]), (1,![-3563,-2428,4033,4105,-4788,-6558,1623]), (1,![1457,-4452,-592,-8999,6239,-563,6502])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![9,12,89,90,91,92,93,94,95,97,98,99,100]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 2455454067922551775262412902912 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-1138,2861,-9187,-1367,6914,8576,-7420]), (1,![-766,-7766,1232,-8173,6166,4,5731]), (1,![-9657,-5608,2929,4396,2757,-3459,-3449]), (1,![2201,192,-2341,-3461,2562,3802,432])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![9,101,102,103,104,105,106,107,108,109,110,111,112]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 10382058415869198798257999252029952 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![-8625,-1235,-6764,3413,6019,381,-8010]), (1,![-701,5301,-191,6987,-3748,352,-4079]), (1,![1669,4846,2612,5795,-6468,-2396,-237]), (1,![-4724,-6847,6882,2434,-2805,-9694,4373])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,101,103,104,105,106,107,108,109,110,111,112]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 10376987813468285880652012439215616 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![142,6194,-8654,-1138,1823,-4265,-2497]), (1,![1431,5983,3629,9057,-6789,1622,-4709]), (1,![3663,441,489,-1561,5494,7958,-4304]), (1,![-9192,-5062,3418,3771,4515,3978,-7283])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![9,41,42,43,44,45,50,88,113,115,120,121,123,124]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 35941078855087561854510634729214050816 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![-6070,-8333,-2297,-7255,7620,-1307,3229]), (1,![6316,2948,-6062,-5582,1202,-3254,3833]), (1,![1914,4228,-7351,-2902,-1584,-8185,3192]), (1,![4425,-1992,1977,-2786,-6161,-4549,8042])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![9,41,42,43,44,45,46,50,51,88,113,115,123,124,126,127,130,133,156]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

def face176 : Ticket ledger :=
  PaidTree.finishCover rows176_0 91343864870511811599951648559586047562908434944 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![-5694,-6593,-3855,-6327,7140,-1637,1138]), (1,![-7106,-692,-3739,32,6451,134,-5102]), (1,![-4131,-3514,7708,7326,2395,9516,-8213]), (1,![-39,6610,-3425,2506,-1284,-2595,-2281])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![9,42,43,44,45,50,88,113,114,115,120,121,123,124]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

def face178 : Ticket ledger :=
  PaidTree.finishCover rows178_0 35961848042521701165024754515507675648 (by decide +kernel)

def witness179 : List (Row 7) := [(1,![-6432,5354,-4678,4554,2938,-435,-8138]), (1,![-7068,-7992,3673,-492,6715,7661,-3635]), (1,![2102,2038,-627,264,2883,4693,-3634]), (1,![-2059,-1812,-8014,-8884,6161,-4369,2708])]

theorem check179_0 :
    Thirteen.Loss.Test (select ledger ![9,42,43,44,45,46,50,88,113,114,115,123,124]) witness179 := by
  decide +kernel

def rows179_0 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_0

def face179 : Ticket ledger :=
  PaidTree.finishCover rows179_0 31974164055166953546313403703410819584 (by decide +kernel)

def witness180 : List (Row 7) := [(1,![-7075,-1616,4746,7356,-3487,-564,-4898]), (1,![-1275,-1192,-6876,-6389,2903,-7229,5351]), (1,![-5802,-7644,3962,-1714,8789,6141,-4239]), (1,![3826,6125,-3805,1453,1464,3113,-5421])]

theorem check180_0 :
    Thirteen.Loss.Test (select ledger ![9,41,42,43,44,45,49,50,88,113,119,120,121,126]) witness180 := by
  decide +kernel

def rows180_0 : PaidTree.Certified ledger witness180 :=
  PaidTree.certify check180_0

def face180 : Ticket ledger :=
  PaidTree.finishCover rows180_0 89733274309508376086087139649887666688 (by decide +kernel)

def witness281 : List (Row 7) := [(1,![-254,-4312,-3759,-7374,7670,-652,3899]), (1,![2095,2577,-3771,-1866,-5936,-6969,5974]), (1,![-4613,-3437,8320,6348,423,6650,-6730]), (1,![-8617,-7932,1549,-1351,2393,-2599,1947])]

theorem check281_0 :
    Thirteen.Loss.Test (select ledger ![41,42,43,44,45,49,50,88,113,119,120,121,122,123,124,125,126,127,133,144]) witness281 := by
  decide +kernel

def rows281_0 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_0

theorem check281_1 :
    Thirteen.Loss.Test (select ledger ![147,148,153,155,156,157]) witness281 := by
  decide +kernel

def rows281_1 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_1

def face281 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows281_0 rows281_1) 331678994566409836971164128889089385477621940224 (by decide +kernel)

def witness182 : List (Row 7) := [(1,![503,2105,6794,7621,-647,7860,-8326]), (1,![-5742,-3209,-970,-1469,8586,3994,-4448]), (1,![-400,-7985,3599,-4532,3992,4596,2865]), (1,![-8160,-4636,6318,4382,-3147,1056,-1631])]

theorem check182_0 :
    Thirteen.Loss.Test (select ledger ![41,42,43,44,45,46,50,88,113,122,123,124,126,133]) witness182 := by
  decide +kernel

def rows182_0 : PaidTree.Certified ledger witness182 :=
  PaidTree.certify check182_0

def face182 : Ticket ledger :=
  PaidTree.finishCover rows182_0 11011335101676269645800217357862129631232 (by decide +kernel)

def witness295 : List (Row 7) := [(1,![-6014,-2587,1386,3994,4825,3217,-5751]), (1,![-1544,7825,-9062,8445,-4212,-6687,-6468]), (1,![-156,-1554,1205,-1922,5090,5872,-2797]), (1,![-7836,-5445,3806,3004,5748,3230,-4153])]

theorem check295_0 :
    Thirteen.Loss.Test (select ledger ![9,40,41,42,43,44,45,46,49,50,51,113,114,122,123,124,126,129,130]) witness295 := by
  decide +kernel

def rows295_0 : PaidTree.Certified ledger witness295 :=
  PaidTree.certify check295_0

def face295 : Ticket ledger :=
  PaidTree.finishCover rows295_0 2164014330918994250053173157402026967552 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![598,-5397,2419,-3693,6277,4587,385]), (1,![-4259,-1211,9432,7988,-335,7113,-9452]), (1,![-4575,-7335,216,-4138,4437,-585,2532]), (1,![-7781,-3948,2262,2326,-6385,-5291,2018])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![41,42,44,45,46,49,50,88,122,123,124,126,130,133,156]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

def face292 : Ticket ledger :=
  PaidTree.finishCover rows292_0 91343864705635617154036732043226969478900219904 (by decide +kernel)

def witness293 : List (Row 7) := [(1,![283,-5109,3342,-2901,7156,5729,-1144]), (1,![-8613,-5243,4939,3653,-4957,-3225,-476]), (1,![-4655,-3464,5728,3412,3395,4835,-6098]), (1,![-2014,-5864,-5621,-8159,3560,-5778,7827])]

theorem check293_0 :
    Thirteen.Loss.Test (select ledger ![41,42,44,45,46,49,50,88,123,124,126,130,131,133,156]) witness293 := by
  decide +kernel

def rows293_0 : PaidTree.Certified ledger witness293 :=
  PaidTree.certify check293_0

def face293 : Ticket ledger :=
  PaidTree.finishCover rows293_0 91343867422577640538404776258608600691924533248 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![7002,9559,-6229,-268,-4937,-6554,2100]), (1,![-1472,2420,76,4133,-3100,-2164,-1720]), (1,![-386,1290,6456,9026,-2779,7145,-6865]), (1,![-6974,-1041,-4415,-1166,7634,1130,-6744])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![9,41,42,43,44,45,50,51,88,113,114,120,123]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 11994205743524936831730237458664653312 (by decide +kernel)

def witness190 : List (Row 7) := [(1,![3449,-1950,-4147,-8578,139,-7142,7754]), (1,![7281,-326,4706,54,-6372,-1590,5950]), (1,![4877,9778,-4177,3169,-5452,-6595,-910]), (1,![-3360,681,-6572,-4044,5444,-1716,-1905])]

theorem check190_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,42,43,44,45,46,50,51,88,113,114,115,123,133]) witness190 := by
  decide +kernel

def rows190_0 : PaidTree.Certified ledger witness190 :=
  PaidTree.certify check190_0

def face190 : Ticket ledger :=
  PaidTree.finishCover rows190_0 10899742257592639130407842180355321761280 (by decide +kernel)

def witness198 : List (Row 7) := [(1,![-5861,-603,-9070,-5441,5785,-5796,-615]), (1,![-5566,-9428,3878,-916,6172,5641,-2806]), (1,![4408,-3253,181,-6511,-2805,-4463,9575]), (1,![3901,-394,-1625,-5209,4533,3827,229])]

theorem check198_0 :
    Thirteen.Loss.Test (select ledger ![9,10,42,43,44,45,50,51,88,113,114,116,117,119,120,121,123,124]) witness198 := by
  decide +kernel

def rows198_0 : PaidTree.Certified ledger witness198 :=
  PaidTree.certify check198_0

def face198 : Ticket ledger :=
  PaidTree.finishCover rows198_0 36834153914755552206620129698630338048 (by decide +kernel)

def witness193 : List (Row 7) := [(1,![6454,6216,5346,6681,-7315,2957,-803]), (1,![-812,6852,-7487,-742,4405,-86,-5248]), (1,![372,-3778,3876,195,4481,9056,-2984]), (1,![-7585,330,570,7399,2643,3035,-7930])]

theorem check193_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,43,44,45,46,50,88,114,118,119,133]) witness193 := by
  decide +kernel

def rows193_0 : PaidTree.Certified ledger witness193 :=
  PaidTree.certify check193_0

def face193 : Ticket ledger :=
  PaidTree.finishCover rows193_0 10890053431654613142053002018007136865792 (by decide +kernel)

def witness194 : List (Row 7) := [(1,![-1939,-2784,-7104,-9296,3002,-7609,5954]), (1,![1701,-4135,5297,936,-6667,-1762,5147]), (1,![1078,-7604,4625,-2656,2091,5457,2021]), (1,![9600,4160,258,-2372,-6492,-3032,5826])]

theorem check194_0 :
    Thirteen.Loss.Test (select ledger ![9,11,43,44,45,46,50,88,113,114,118,119,133]) witness194 := by
  decide +kernel

def rows194_0 : PaidTree.Certified ledger witness194 :=
  PaidTree.certify check194_0

def face194 : Ticket ledger :=
  PaidTree.finishCover rows194_0 10890063816248330211708259078999795304960 (by decide +kernel)

def witness197 : List (Row 7) := [(1,![2017,1616,6371,6360,-458,8585,-6121]), (1,![1320,-7951,2246,-6704,5028,4241,3572]), (1,![8306,1943,3363,-116,-8277,-2665,7054]), (1,![-5017,-5511,6560,3817,-2447,1090,18])]

theorem check197_0 :
    Thirteen.Loss.Test (select ledger ![9,42,43,44,45,46,50,88,113,116,117,119,123,124]) witness197 := by
  decide +kernel

def rows197_0 : PaidTree.Certified ledger witness197 :=
  PaidTree.certify check197_0

def face197 : Ticket ledger :=
  PaidTree.finishCover rows197_0 32825700739966665277392405101402915328 (by decide +kernel)

def witness236 : List (Row 7) := [(1,![-6577,-6867,-122,-5389,5064,-1406,2078]), (1,![-5170,5563,-7201,7393,-479,-4922,-5846]), (1,![-627,3237,-6733,-2761,-5489,-8016,5254]), (1,![-5440,-3376,1667,2942,6631,3085,-5821])]

theorem check236_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,49,50,113,119,120,121,122,123,124,125,126,129,130,133,136]) witness236 := by
  decide +kernel

def rows236_0 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_0

theorem check236_1 :
    Thirteen.Loss.Test (select ledger ![137,141,143,144,145,147,148,153,155,156,160]) witness236 := by
  decide +kernel

def rows236_1 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_1

def face236 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows236_0 rows236_1) 1610551729895506846630726892686740301199223816192 (by decide +kernel)

def witness283 : List (Row 7) := [(1,![-996,-522,-4485,-4295,-3919,-8846,6840]), (1,![-4381,4994,-1864,5155,2288,35,-6735]), (1,![-6009,-5321,-4112,-5825,8814,-491,688]), (1,![6610,6815,-7713,-4586,1305,-4634,2713])]

theorem check283_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,50,88,113,119,122,123,124,126,133,144,148,156,159]) witness283 := by
  decide +kernel

def rows283_0 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_0

def face283 : Ticket ledger :=
  PaidTree.finishCover rows283_0 822473794679007627757140929350213475497263759360 (by decide +kernel)

def witness208 : List (Row 7) := [(1,![-1139,633,7699,7674,-6099,4768,-5183]), (1,![4657,8579,-2417,4240,-2295,368,-4304]), (1,![8216,4733,-3483,-2934,2583,2202,1031]), (1,![3080,1887,-4767,-3807,-7130,-8500,7316])]

theorem check208_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,50,88,119,122,123,124,126,129,133,157]) witness208 := by
  decide +kernel

def rows208_0 : PaidTree.Certified ledger witness208 :=
  PaidTree.certify check208_0

def face208 : Ticket ledger :=
  PaidTree.finishCover rows208_0 182687716358916929697782565097697340276929986560 (by decide +kernel)

def witness209 : List (Row 7) := [(1,![-3017,-688,-754,685,160,-2160,-572]), (1,![2863,6584,4648,8637,-3248,6786,-8328]), (1,![-5753,-5387,5685,2485,7413,6994,-5364]), (1,![7042,5209,-6744,-4329,5870,588,1235])]

theorem check209_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,49,50,88,119,123,124,126,129,133,157,163]) witness209 := by
  decide +kernel

def rows209_0 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_0

def face209 : Ticket ledger :=
  PaidTree.finishCover rows209_0 11874700815000823363344121563336346278079361974272 (by decide +kernel)

def witness210 : List (Row 7) := [(1,![2786,7345,2556,6344,-6427,-1430,-1185]), (1,![7425,-5238,8523,626,-3674,5745,2828]), (1,![-2395,-4196,-3363,-5118,3912,-1225,1832]), (1,![-5600,-996,3081,5758,5466,7964,-9339])]

theorem check210_0 :
    Thirteen.Loss.Test (select ledger ![10,11,42,43,44,45,46,47,88,113,114,123,124,126,133,134,135]) witness210 := by
  decide +kernel

def rows210_0 : PaidTree.Certified ledger witness210 :=
  PaidTree.certify check210_0

def face210 : Ticket ledger :=
  PaidTree.finishCover rows210_0 76340253407700749106587039891144379993088 (by decide +kernel)

def witness211 : List (Row 7) := [(1,![3686,766,-4614,-7389,-3064,-7962,9052]), (1,![-2058,-5907,-3012,-6616,8547,2788,-1016]), (1,![8387,-2523,8067,242,-3999,5368,3844]), (1,![3439,7625,-2133,1246,-1240,-88,-1494])]

theorem check211_0 :
    Thirteen.Loss.Test (select ledger ![10,11,42,43,44,45,47,88,113,114,119,120,123,124,126,134]) witness211 := by
  decide +kernel

def rows211_0 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_0

def face211 : Ticket ledger :=
  PaidTree.finishCover rows211_0 21897068542344272326256458342283142499328 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![-164,3243,2487,5780,-1585,2787,-3885]), (1,![-6538,3536,-4906,2945,3515,-1500,-6260]), (1,![6081,4715,7061,6782,-6923,4029,-185]), (1,![4498,7398,-4458,-3451,-6099,-8587,6758])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,42,43,44,45,47,88,113,114,119,120,121,126]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

def face212 : Ticket ledger :=
  PaidTree.finishCover rows212_0 89754043496942515396599711323809385984 (by decide +kernel)

def witness213 : List (Row 7) := [(1,![-2110,-3822,-4393,-6572,-976,-7675,7030]), (1,![-3811,2008,2798,7509,-4061,-813,-3186]), (1,![-3783,7746,-8259,-536,2632,-5487,-2613]), (1,![8167,4619,2153,348,-8696,-3211,5794])]

theorem check213_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,88,113,114,119,123,124,126,133,135]) witness213 := by
  decide +kernel

def rows213_0 : PaidTree.Certified ledger witness213 :=
  PaidTree.certify check213_0

def face213 : Ticket ledger :=
  PaidTree.finishCover rows213_0 54562846538758579902867516905847215095808 (by decide +kernel)

def witness222 : List (Row 7) := [(1,![-7483,-5866,-1281,-188,3648,-1118,-2079]), (1,![-5013,-2705,-6153,-4890,8793,-432,-2613]), (1,![-2513,7220,-6733,111,-2762,-8005,1425]), (1,![3541,-2475,-3889,-8717,-1306,-5869,9316])]

theorem check222_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,47,88,113,114,119,120,121,123,124,126,135,139,141]) witness222 := by
  decide +kernel

def rows222_0 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_0

def face222 : Ticket ledger :=
  PaidTree.finishCover rows222_0 3528169235751685769684614220933343354028032 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![-6340,-680,-2815,3009,3200,-1097,-6162]), (1,![4278,683,6594,3521,217,8493,-3829]), (1,![575,-722,-6635,-8857,4896,-2984,3446]), (1,![6415,9926,-2135,289,-8107,-4212,5956])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![9,42,43,44,45,47,49,88,113,119,120,121,137]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

def face216 : Ticket ledger :=
  PaidTree.finishCover rows216_0 174229234546099767053468041505495828136448 (by decide +kernel)

def witness217 : List (Row 7) := [(1,![-9473,-1030,-5570,-765,8451,-1539,-5743]), (1,![1896,4648,4009,9036,-92,7345,-7713]), (1,![-352,-139,1730,2739,-5180,-2535,2125]), (1,![-2553,-8792,7063,3200,1309,6102,-1727])]

theorem check217_0 :
    Thirteen.Loss.Test (select ledger ![9,43,45,47,88,113,119,120,121,126,128,137,138]) witness217 := by
  decide +kernel

def rows217_0 : PaidTree.Certified ledger witness217 :=
  PaidTree.certify check217_0

def face217 : Ticket ledger :=
  PaidTree.finishCover rows217_0 523103731231791926719292857189976000954880 (by decide +kernel)

def witness218 : List (Row 7) := [(1,![1685,-2143,-710,-4372,5445,4610,-1054]), (1,![-8261,-7373,-1090,422,6932,1961,-4548]), (1,![-166,-1629,-5881,-8982,312,-7939,7096]), (1,![-5373,6195,-7982,-144,4710,-3445,-5276])]

theorem check218_0 :
    Thirteen.Loss.Test (select ledger ![9,43,44,45,47,88,113,119,120,121,126,137,138]) witness218 := by
  decide +kernel

def rows218_0 : PaidTree.Certified ledger witness218 :=
  PaidTree.certify check218_0

def face218 : Ticket ledger :=
  PaidTree.finishCover rows218_0 522763448864870988255829482600136418787840 (by decide +kernel)

def witness219 : List (Row 7) := [(1,![691,-2980,-4026,-8675,-1350,-6303,9248]), (1,![1915,-6580,8946,3343,-2665,6227,14]), (1,![-9774,-6664,-1610,-418,5415,-1518,-2569]), (1,![548,-1844,-1071,-3657,7857,4379,-2803])]

theorem check219_0 :
    Thirteen.Loss.Test (select ledger ![43,45,47,49,88,113,119,120,121,128,137,138,140]) witness219 := by
  decide +kernel

def rows219_0 : PaidTree.Certified ledger witness219 :=
  PaidTree.certify check219_0

def face219 : Ticket ledger :=
  PaidTree.finishCover rows219_0 1916815235548225638449409406141590606446592 (by decide +kernel)

def witness220 : List (Row 7) := [(1,![3491,5626,-7900,-6999,2300,-3807,4081]), (1,![-3049,5251,-3148,3776,-6744,-7270,1764]), (1,![3730,5667,4131,5936,-1536,5711,-5535]), (1,![8036,2938,3255,-1223,-6845,133,7042])]

theorem check220_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,47,49,88,113,119,120,121,137,138,140]) witness220 := by
  decide +kernel

def rows220_0 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_0

def face220 : Ticket ledger :=
  PaidTree.finishCover rows220_0 1916474953181304699985946031551751024279552 (by decide +kernel)

def witness221 : List (Row 7) := [(1,![3910,4620,4711,5698,-1783,6297,-4671]), (1,![-2951,-568,4841,8061,-4539,641,-3083]), (1,![5149,-2911,7153,343,-1519,5938,1723]), (1,![7034,8357,-1785,-1555,-8596,-4965,8105])]

theorem check221_0 :
    Thirteen.Loss.Test (select ledger ![9,43,44,45,47,49,88,113,119,120,121,137,140]) witness221 := by
  decide +kernel

def rows221_0 : PaidTree.Certified ledger witness221 :=
  PaidTree.certify check221_0

def face221 : Ticket ledger :=
  PaidTree.finishCover rows221_0 1568025809454263713399450433541620375749120 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![-9030,-3974,-154,3684,621,-2349,-3602]), (1,![3120,5839,2008,4206,-9956,-3973,4041]), (1,![-2887,6946,-6298,1274,443,-4225,-2462]), (1,![-611,-1355,-7501,-8191,523,-7799,8038])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,47,88,113,119,120,121,124,136,139]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

def face223 : Ticket ledger :=
  PaidTree.finishCover rows223_0 784036503716354052233801798373238995156992 (by decide +kernel)

def witness224 : List (Row 7) := [(1,![2947,-7048,2876,-3456,1767,3760,2189]), (1,![4779,3224,-4069,-4672,-5985,-7972,9247]), (1,![-6456,-3972,-8262,-7322,7769,-3301,1300]), (1,![5174,-4913,2624,-3549,830,3375,2825])]

theorem check224_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,47,88,113,123,124,126,135,141]) witness224 := by
  decide +kernel

def rows224_0 : PaidTree.Certified ledger witness224 :=
  PaidTree.certify check224_0

def face224 : Ticket ledger :=
  PaidTree.finishCover rows224_0 2831266275230431115166757347536754503057408 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![957,-3333,1390,-1885,7944,7824,-4771]), (1,![7022,4984,-3664,-4153,-1773,-2774,4794]), (1,![32,7509,2849,8697,-2868,2654,-6881]), (1,![7053,-2763,8747,1880,-5049,4901,2625])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,88,113,119,120,123,124,126,135,141,147,148,149,157]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

def face226 : Ticket ledger :=
  PaidTree.finishCover rows226_0 183939377665749652096179144879506924250157023232 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
