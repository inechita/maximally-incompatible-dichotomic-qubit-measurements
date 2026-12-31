import QubitMeasurements.Seven.TenJoint1640Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness141 : List (Row 7) := [(1,![-9266,4490,-3821,-1896,1609,-2066,-6651]), (1,![182,629,-9208,-9466,7882,8628,1140]), (1,![-3727,-8808,-197,1825,-5810,-4164,7378]), (1,![435,1353,-731,-1850,1217,1975,-23])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,8,9,11,12,13,14,15,16,17,41,62,65,66,73,74,77]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

theorem check141_1 :
    Thirteen.Loss.Test (select ledger ![96,98,99,100,101,103,112,134,167,171,172]) witness141 := by
  decide +kernel

def rows141_1 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_1

def face141 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows141_0 rows141_1) 9166538269361201179663722313887771880995024437246828 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![3522,7157,-4560,-5875,8803,7110,-4381]), (1,![3886,1601,-1328,-4511,3028,5825,2858]), (1,![-122,3631,688,4537,1783,-3933,-8462]), (1,![-8511,-5744,-8771,-4951,3180,152,996])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,9,11,12,13,14,15,16,17,41,74,77,97,98,99,166]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 93536104789177786766145023739047007369795549264500 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![416,4259,-5618,-8323,8004,8034,-2210]), (1,![-4041,1905,98,3981,-599,-5382,-8463]), (1,![-9120,-6727,-6343,-3724,-1153,-2449,3912]), (1,![-525,5739,5307,-997,-5847,683,2861])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,9,11,12,13,14,15,18,41,66,75,101,106]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 83664939652915859340233435052912 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![-4258,6037,1295,-2982,-1616,736,-2382]), (1,![-3895,-5496,2347,4151,-7411,-5379,5244]), (1,![2780,-2212,-4886,-8534,4521,7307,6245]), (1,![-7676,-5329,-8301,994,4690,-4132,-5272])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,11,12,13,14,15,16,18,41,65,66,73,75,86]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

def face131 : Ticket ledger :=
  PaidTree.finishCover rows131_0 77418586800631604914289009 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![-5244,2633,5829,2191,-9483,-5774,3462]), (1,![3298,-6405,3471,9032,-2703,-6910,1077]), (1,![-3858,2818,-854,1842,423,-3870,-9160]), (1,![-6834,-6638,-7294,-3192,1596,-1976,1707])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,8,9,11,12,13,14,15,16,18,41,65,66,72,73,105]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

def face136 : Ticket ledger :=
  PaidTree.finishCover rows136_0 40564819221581120763144719170401 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![1952,475,9475,9164,-7899,-9064,-4687]), (1,![-5217,9944,2915,-3235,-2480,1532,-8310]), (1,![3780,-532,1284,2340,1290,-567,-1967]), (1,![-7392,-757,185,-152,-5455,-3888,2251])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,9,11,12,13,14,18,41,66,101]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 2535301200530245781487268166520 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![8328,3421,490,-3216,4118,6924,1411]), (1,![-1535,-3700,-5223,-7693,2668,5988,6823]), (1,![-2645,-7337,-4960,944,2695,-2637,-508]), (1,![4610,-4553,6917,5436,-8284,-3033,7152])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![4,5,8,9,11,12,13,14,15,41,66,73,75,101]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 2535301247753910610183720074032 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![6027,-2262,1498,3273,2850,1902,-234]), (1,![68,-3836,-7975,-6397,8899,5532,-2315]), (1,![3411,282,5397,6153,-3429,-2650,771]), (1,![-7211,8947,-2230,3236,-938,-7663,-9693])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,8,9,11,12,13,14,15,41,65,73,74,75,86,101,103,104]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

theorem check137_1 :
    Thirteen.Loss.Test (select ledger ![175]) witness137 := by
  decide +kernel

def rows137_1 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_1

def face137 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows137_0 rows137_1) 47890485652059026823731303591490498432111300508187481 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-6391,-7817,-8789,-7332,3279,2256,2718]), (1,![2487,5214,-4659,-1601,9003,3498,-8145]), (1,![4910,-2767,971,1063,817,1756,2231]), (1,![5368,2006,-249,-6520,2739,8919,4611])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![4,6,9,11,12,13,14,15,41,66,73,75,101,104]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 22817710851405581034130971359824 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![1646,-6757,4172,8698,-4238,-7666,348]), (1,![733,-3027,-891,-3855,-681,3814,8651]), (1,![-3949,6717,6793,917,-9028,-3638,1586]), (1,![-9007,-164,-5968,-2932,-190,-3663,-4741])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,9,11,12,13,14,41,65,66,67,71,73,75,86]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

def face80 : Ticket ledger :=
  PaidTree.finishCover rows80_0 77421095557825629412948848 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![3943,3444,7000,1171,-3925,1482,4004]), (1,![-8006,5348,-1436,-4763,-3556,-523,2]), (1,![3652,-1394,-5244,-7737,6423,9476,5720]), (1,![2642,-7587,4627,4005,-5536,-2775,7156])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,9,11,12,13,14,41,65,66,67,73,86]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 77380955442721237428632440 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![-6065,-2531,81,-80,-6751,-4732,718]), (1,![-4131,1150,-1972,3971,-1659,-6153,-6273]), (1,![-5363,9363,-9494,-8392,7106,1950,-4044]), (1,![-4165,1489,-2434,3709,-1068,-5991,-6614])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,11,12,13,14,16,17,20,24,37,46,65,73,77]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

theorem check106_1 :
    Thirteen.Loss.Test (select ledger ![96,103,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126]) witness106 := by
  decide +kernel

def rows106_1 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_1

theorem check106_2 :
    Thirteen.Loss.Test (select ledger ![127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146]) witness106 := by
  decide +kernel

def rows106_2 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_2

theorem check106_3 :
    Thirteen.Loss.Test (select ledger ![147,150,151,152,153,156,158,159,160,164,171,173]) witness106 := by
  decide +kernel

def rows106_3 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_3

def face106 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows106_0 rows106_1) (PaidTree.union rows106_2 rows106_3)) 14991831529710716355885605287766615017324677061376764 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![7690,-5960,2358,-3431,-2404,8301,8169]), (1,![-4053,6296,-3400,-5043,7055,1506,-5121]), (1,![3736,4861,8865,7430,-6660,-1345,-1981]), (1,![-3203,-1047,-2042,2739,-18,-5180,-1762])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,9,11,12,13,14,15,17,24,37,46,73,74,110,111,112]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

theorem check105_1 :
    Thirteen.Loss.Test (select ledger ![134,145,146,147,150,152,154,155,156,157,158,160,161,162,163,165]) witness105 := by
  decide +kernel

def rows105_1 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_1

def face105 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows105_0 rows105_1) 69405940280808983054166934034353839835943482358684 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![-938,-1318,2879,-1779,-5612,871,6834]), (1,![773,-3857,3458,753,-5452,-165,6582]), (1,![1693,2149,-4464,-9530,6179,8545,3002]), (1,![9778,8873,7732,2324,740,5113,-963])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,9,11,12,13,14,15,17,24,65,73,74,96,111,112,114]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

theorem check126_1 :
    Thirteen.Loss.Test (select ledger ![134,148,149,174]) witness126 := by
  decide +kernel

def rows126_1 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_1

def face126 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows126_0 rows126_1) 23945243896487061041359735104732151369680472898730740 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![2086,-897,2583,2059,-2049,938,2195]), (1,![3927,-1806,-5412,-8227,9064,7434,-990]), (1,![-8510,4242,-6043,-3258,3071,-6117,-7212]), (1,![2774,8821,5239,4169,2002,2532,-6491])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,7,8,9,11,12,13,14,15,17,46,73,74,112,134,148,161,162]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

theorem check108_1 :
    Thirteen.Loss.Test (select ledger ![163,165]) witness108 := by
  decide +kernel

def rows108_1 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_1

def face108 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows108_0 rows108_1) 67229432150922787402576687101259183651673103072204 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![-2199,-4614,-8945,-9195,7051,3749,372]), (1,![-1632,-264,-273,286,-1280,-1602,-61]), (1,![9504,188,3784,-96,4353,8405,2158]), (1,![1373,-8860,2335,-3904,-5443,3543,9753])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,11,12,13,14,15,17,74,148,162,163]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 17538376459894011508414482582977224541133867252692 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![4060,-1441,5208,4693,-2038,106,1447]), (1,![-3535,1846,-7599,-7258,5558,2219,-1889]), (1,![4187,3969,-1941,2402,7567,1869,-5103]), (1,![-7311,8873,-3363,4414,-2765,-9567,-8262])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,9,11,12,13,14,46,73,165]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 46768052394588893382517914656365789665097876011996 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-1874,1631,-7554,-8992,6503,6579,1133]), (1,![4605,6914,3213,3130,1260,204,-4068]), (1,![7048,6412,-656,-2994,6083,6738,-912]), (1,![5055,-2894,5669,-586,-4368,3351,9016])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,9,11,12,13,14,16,17,65,66,73,74,77,96,103]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 10220433143900706363055945251444 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![-699,-5020,1559,-62,-4565,-766,5601]), (1,![-3241,-3458,4679,8644,-5980,-9041,-5229]), (1,![-9329,4717,-8085,-3681,2063,-912,-5526]), (1,![1392,6368,-3204,-3420,6253,4098,-3272])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,11,12,13,14,17,73,167,171]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 3180227562832044750011218196000076583737048504105596 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![-1370,-1030,4642,8366,-7400,-7494,-4746]), (1,![-2581,-6887,-5415,2436,3166,-5275,-2378]), (1,![-6837,-506,-6962,-3268,933,-3582,-5468]), (1,![-6680,7157,-774,-3646,-5858,-1758,-6462])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,11,12,13,14,65,79]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 604499803295462006488057 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![-6627,831,-4773,-4947,4334,536,-4347]), (1,![-3597,5206,654,-1447,-735,-243,-5721]), (1,![5261,5280,2262,-7129,-401,9925,6944]), (1,![3928,6655,8464,4751,-8971,-1054,-349])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,8,9,11,12,13,14,65,67,71,73,74]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 30879849579389789436721 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![-4622,41,-9550,-7778,8047,5881,-602]), (1,![-1117,323,2136,-3255,-5240,2515,7332]), (1,![-7672,8618,1172,-2257,-2331,-893,-5993]), (1,![-4300,-5058,-1675,4876,-1522,-7632,-3151])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,8,9,11,12,13,14,65,66,71,73,74]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 30806062603094951230264 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![-3013,2989,-2347,-4631,2603,3060,-1284]), (1,![3177,6169,9378,5836,-8025,-3667,-2462]), (1,![2361,6647,-882,-6562,5055,7492,-1324]), (1,![8672,-2963,2391,-1182,-1794,4585,9512])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,8,9,11,12,13,14,15,65,66,74]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 19000146395920838228793 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![5286,-2527,557,-880,2492,4763,6668]), (1,![5475,-7079,4801,9620,-1444,-5426,612]), (1,![5950,-3468,-3016,-2330,7090,6839,3502]), (1,![2575,5606,8216,1104,-6434,1032,6547])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,11,12,13,14,65,71,73]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 11842809695321532169081 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![48,882,-7889,-5149,8992,5081,-5935]), (1,![-9193,5216,-1375,-3749,-3823,-2374,-844]), (1,![1528,1882,-1093,-7274,1294,8246,7303]), (1,![3622,8273,5884,2546,-1679,707,-3270])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,9,11,12,13,14,16,65,66,73,74]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 28444879361660128688977 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![6475,-4133,3396,822,1279,3756,4191]), (1,![-6240,5763,-4928,1283,935,-5328,-8798]), (1,![-1914,-5699,6625,6804,-9663,-6881,1339]), (1,![3930,-4144,4500,7165,-2019,-3179,-1788])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,9,11,12,13,14,65,73,103]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

def face140 : Ticket ledger :=
  PaidTree.finishCover rows140_0 10141204811307461665860335205244 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![930,3968,-8124,-9199,9559,8128,-1780]), (1,![-8322,-4257,-5510,770,-609,-4255,-1056]), (1,![2659,-3290,908,-3836,-2852,3687,7723]), (1,![4770,-7434,-1662,-51,-318,1474,6002])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,11,12,13,14,15,65,66,73]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 9555413430181547800956 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
