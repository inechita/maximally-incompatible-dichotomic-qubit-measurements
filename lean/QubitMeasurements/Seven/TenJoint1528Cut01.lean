import QubitMeasurements.Seven.TenJoint1528Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness32 : List (Row 7) := [(1,![4238,7325,-5494,-4540,-732,2809,72]), (1,![-1068,4800,973,8502,-9759,-4630,3938]), (1,![5704,4156,1615,-1260,1915,7852,-3834]), (1,![-6951,2448,-8138,2342,715,-2997,-8351])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,9,12,14,16,17,18,24,33,35,40]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 1142478558180 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![3629,1350,-1920,-4800,-746,-477,5582]), (1,![8927,1393,2332,-7664,5049,9289,1105]), (1,![-1998,-9764,6529,-3021,6223,-420,854]), (1,![-1766,926,-6943,-3010,5932,3643,-8176])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,9,12,15,16,18,33,34,35,43]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 8856222929525 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-6325,1923,-1660,9169,-4799,-4621,-4334]), (1,![-7637,-8285,154,799,4242,-4817,-3551]), (1,![41,-1474,-1730,-3456,7673,7443,-7652]), (1,![-1281,5045,-9705,-1817,-250,-104,-3166])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,9,12,17,18,35,37,38,45,46,49]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 668949746684788 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![-6476,-6609,4779,6965,-1929,-6245,911]), (1,![-3077,6631,-5210,5817,-9065,-7594,2700]), (1,![-4904,2972,-5187,4022,-12,-804,-8014]), (1,![-4950,-1866,-4804,-1197,3751,-1628,-5255])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,12,17,33,35,39]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 592705622965 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![6979,7084,-3054,-5175,918,6548,-587]), (1,![2565,2934,4239,4772,-8642,-3628,7147]), (1,![6684,-6172,7458,-6382,4547,5226,5640]), (1,![72,1754,-4128,-3112,-1937,-4075,4089])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,12,16,17,18,23,24,33,35,37,40,41,44]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 21071135183796 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![434,-2966,6811,5199,-1031,2849,-881]), (1,![7078,-4936,7194,-4008,-617,1714,8892]), (1,![6081,2235,-1098,-6728,5532,9142,-2160]), (1,![3564,7862,787,3406,-8241,-2308,3931])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,10,12,17,18,21,23,24,33,37,38,40,44,48,50]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

theorem check71_1 :
    Thirteen.Loss.Test (select ledger ![52,53]) witness71 := by
  decide +kernel

def rows71_1 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_1

def face71 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows71_0 rows71_1) 14937286397794228 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-3194,-7718,6658,4224,3571,-429,-1283]), (1,![6543,3671,5233,2437,-6305,3887,5695]), (1,![3993,-5022,5286,-5845,3492,1986,7872]), (1,![5568,1305,560,-6482,5938,8984,-1980])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,9,12,14,16,17,33,35,40]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 1142461518545 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![-8003,-3913,1367,8157,-4582,-8628,2043]), (1,![4627,-1724,6227,-1102,-2836,-560,9712]), (1,![-3215,-6497,-704,-5355,5904,-1864,15]), (1,![-2043,6282,-7670,1879,-6005,-4661,1209])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,9,12,16,17,18,33,35,40]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 1142461764321 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![-1780,6544,-9450,2587,-221,2012,-7227]), (1,![1781,-2031,2305,-3038,7026,6662,-5641]), (1,![-1786,-6305,-802,-5468,6781,274,-1570]), (1,![-9510,-3642,-2169,7358,-2137,-7173,-3666])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,9,16,17,18,33,35,40,41]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 3341485015796 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![4334,7968,-6931,-5672,-747,2085,-404]), (1,![3621,711,3192,600,-7153,-4083,9208]), (1,![-948,5761,-760,7187,-5530,6,-3636]), (1,![-8195,1665,-6415,3972,-4202,-8885,-1336])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,9,12,16,17,18,33,35,40]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 1142461764273 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![7376,1462,4773,-2013,-5380,705,9473]), (1,![-1846,-3118,5622,8315,-5730,-4111,3089]), (1,![-1640,8830,-6718,1171,-5959,-6043,-406]), (1,![6281,3183,659,-5040,1635,6785,720])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,9,12,14,17,18,33,37,40,41]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 3444564185776 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-7354,1635,-6484,4863,-1600,-5296,-5873]), (1,![-305,-4216,6176,2021,-3227,-4794,6444]), (1,![-1957,2920,2542,7853,-8718,-6256,3388]), (1,![6477,8425,-3650,-3251,-3313,3130,3531])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,9,12,14,16,17,18,33,42,43]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 13202729947760 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![5796,545,-2497,-9415,5285,4991,2224]), (1,![2029,-4444,7980,1107,-4145,-3895,9127]), (1,![-5178,1969,-5241,3173,-4546,-7464,234]), (1,![5954,8720,-1604,-155,-5847,2042,3414])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,9,12,14,17,18,33,35,42,43]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 13237089620592 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-4176,-9110,2606,-2745,4196,-4556,2453]), (1,![6769,71,-884,-8912,5522,7061,1456]), (1,![-5187,-3884,-391,1627,7048,4226,-9457]), (1,![-3129,1368,-9604,-3218,1483,-3389,-1545])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,9,12,17,24,35,37,38,40]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 1546205139572 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-3178,-8072,2267,-2136,2873,-2931,2107]), (1,![-2955,4088,-3564,7347,-7934,-6453,1658]), (1,![-6504,-4205,-7800,-2537,1696,-6830,326]), (1,![-6231,-636,-4612,5915,5088,1754,-9626])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,10,14,21,23,35,38,47,49]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 703996689926132 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![2492,8493,-4703,-92,-6382,-2611,3208]), (1,![8514,1513,6497,-1822,-3034,3871,7238]), (1,![1613,2790,5896,9412,-6009,1041,219]), (1,![-4319,-4214,928,2836,-3731,-8779,6101])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,9,11,12,14,23,35,38,44,53]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 9025100686842852 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![-9700,-2596,-7726,897,3490,-8205,-6912]), (1,![479,2453,4130,8000,-2291,5509,-7153]), (1,![-124,3397,1242,5927,-7217,-1125,-225]), (1,![-2371,-8699,4655,-154,5517,-1011,982])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,10,11,12,14,23,35,38,53]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 9007508500799444 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![3708,-6157,5390,-3724,7046,7937,-1438]), (1,![5398,865,7450,2581,-6635,-1227,7978]), (1,![5136,7510,481,900,-2070,5936,-1458]), (1,![-5541,-2212,3895,8867,-1416,-474,-5667])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,12,21,35,38,44,49,53]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 9588050633954228 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![-1618,7485,-8005,-767,-301,-389,-4448]), (1,![9367,3078,1491,-6641,-925,3852,6538]), (1,![-1594,-5820,-2690,-6525,9906,4776,-4441]), (1,![-2658,-763,-5140,-3564,-943,-7884,4210])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,10,12,21,38,44,49]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 580817019475892 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![-7539,-7605,3785,4376,-120,-8305,62]), (1,![-1359,-288,2553,3236,-2005,-1494,-289]), (1,![3084,3546,7413,6075,-9726,-5356,5493]), (1,![5637,-5428,4916,-5782,1150,-259,8348])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,11,12,14,31,33,38,44,47,53]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 9165814544489844 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![6517,121,4412,-3686,-453,3897,4403]), (1,![-204,-1350,8152,6198,-8316,-8519,6368]), (1,![3789,9905,-3283,3228,-5522,3199,-2171]), (1,![6564,114,1806,-6127,-341,1402,5942])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,9,10,11,27,29,31,33,38,44,47,53]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 9165815215558516 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![-4840,267,-8984,-1849,883,-4946,-1248]), (1,![-4603,-4551,4057,4030,-4556,-8547,4746]), (1,![2115,-6539,274,-8298,6972,1260,3105]), (1,![-7132,-6035,1650,3383,5461,926,-8139])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,12,15,35,38,46,49,53,55]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

def face67 : Ticket ledger :=
  PaidTree.finishCover rows67_0 45669624208986228 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-3558,-3305,-7296,-5820,9456,2723,-5601]), (1,![7768,-5662,4523,-7306,1401,2698,7671]), (1,![-673,4396,-5121,-2344,-1134,-3970,1309]), (1,![-5148,-6136,207,2685,-2701,-8337,2832])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,20,29,31,33,38,44,46,47,48,49,50,52]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

theorem check72_1 :
    Thirteen.Loss.Test (select ledger ![53,54,55,56,60,62,65]) witness72 := by
  decide +kernel

def rows72_1 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_1

def face72 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows72_0 rows72_1) 42799906568310622134 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![-764,662,-4428,-3286,7268,7427,-6401]), (1,![4051,9171,1968,3553,-3965,4008,-1382]), (1,![4001,-3276,-18,-8061,4822,4647,1706]), (1,![8183,-2166,8745,-3399,-2856,2673,7360])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,10,11,20,29,33,44,47,51,54,55,56,60]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 1281432432789163956 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-2219,6026,-9062,-1894,2618,980,-7383]), (1,![8261,7759,3272,-2038,-2038,6962,2450]), (1,![3196,1120,2405,-1140,-2708,-4,5490]), (1,![-4072,1484,1157,9535,-9034,-7109,3052])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,11,20,33,35,44,53,57,58]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 441370398619077088 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![3499,1910,-2737,-6461,7858,7385,-4081]), (1,![-3084,-4186,4533,5957,-2177,-2323,-1277]), (1,![-3129,-8808,-417,-3496,5675,-3433,934]), (1,![8271,-1103,8471,-3243,-1124,5315,8989])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![4,6,7,8,11,20,33,35,44,53,54,57,58,61,63,64]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 30435343916906580432 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![7608,-488,8565,-1620,-5721,-365,9756]), (1,![3022,-4210,-1489,-8247,7346,5748,461]), (1,![5062,7844,-91,-1251,-818,6521,-1038]), (1,![2706,4525,-4937,-5269,3550,4925,-1870])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,10,11,20,33,38,44,53,57,58,60,62,66,67]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 227566907046686100850 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-4491,-3087,-4413,-1215,8750,4223,-9048]), (1,![6289,6610,3764,1012,-1552,7859,-1105]), (1,![5587,2633,-4689,-9684,3853,3220,3072]), (1,![-3005,6310,-6658,1918,-2478,-3162,-2728])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,11,20,35,38,44,53,57,62]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 4764826307182725488 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-5147,-4816,3839,7984,-6688,-8110,3048]), (1,![5790,-2948,3216,-5975,3478,4821,4071]), (1,![5481,5297,3393,131,-6537,-256,8169]), (1,![3147,-6326,7960,713,638,3299,2714])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,20,33,35,46,47,53,57,58]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 441563912665563568 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-3199,-3202,-5486,-4119,2842,-4808,989]), (1,![-9129,507,-2913,8205,-2911,-6802,-5134]), (1,![1317,-7200,7818,3826,-6597,-4221,7288]), (1,![-2157,-6133,-507,-1019,6316,3572,-4417])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,11,20,33,38,44,46,47,53,55,57,58,60,65,67]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

def face80 : Ticket ledger :=
  PaidTree.finishCover rows80_0 186097972784091105712 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-3666,1811,-7283,-1485,47,-4644,-778]), (1,![-4175,-9819,2569,1422,1097,-4339,1318]), (1,![-3299,438,-6205,-1773,8105,3556,-9340]), (1,![7629,-285,1347,-9622,5750,6850,3223])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,11,20,33,35,46,57,59]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 720646352074181104 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![4129,-6095,1356,-7886,6379,4226,2360]), (1,![5019,5121,-2389,-6088,2546,4524,762]), (1,![3338,6030,416,-395,2743,7844,-4629]), (1,![-6825,471,-9604,-743,6728,-340,-8508])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,10,11,20,33,44,46,57,58,59,60,67]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

def face91 : Ticket ledger :=
  PaidTree.finishCover rows91_0 149735768380335459826 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
