import QubitMeasurements.Seven.TenJoint152Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness111 : List (Row 7) := [(1,![4038,-3647,3500,5116,-14,-1326,8745]), (1,![-7485,-3358,1373,-4327,-1525,-6635,-2534]), (1,![4796,8650,-4219,-1454,-3353,1240,-230]), (1,![2151,-752,-8248,7276,9295,7256,-4126])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,9,11,14,24,32,72,78,82,87,92]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 5111645319152038681908365983 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![3800,1651,9019,-2861,-8152,-3273,8515]), (1,![1670,-6676,1612,5875,3874,1947,3367]), (1,![-2042,-6397,2840,1413,55,-3529,3300]), (1,![-8863,-3428,2818,-7434,-4300,-8544,-2287])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,9,11,14,19,21,22,24,32,37,46,72,78,80,82,87]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

theorem check127_1 :
    Thirteen.Loss.Test (select ledger ![96,98,99]) witness127 := by
  decide +kernel

def rows127_1 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_1

def face127 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows127_0 rows127_1) 1030127206773266591433747876510 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![-5263,-8781,8335,-1572,-1343,-2012,3974]), (1,![-1536,1708,2880,-6421,-8553,-6891,7550]), (1,![587,-3387,-2654,7345,4855,-498,2783]), (1,![-8340,-2908,-3893,-1524,1198,-6941,-4406])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,11,14,15,21,32,72,90]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 1237944761651863148841454223 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![-5172,775,-7513,-1391,3088,-5210,-6779]), (1,![2870,2783,-798,192,-5284,-4011,5298]), (1,![7015,3583,-6040,8210,5715,6061,1354]), (1,![-3971,-8876,2532,5530,5464,-4471,4911])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,9,11,14,15,21,24,72,79]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 609185276290184251493015 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![8932,5491,-738,4238,-1858,4485,5889]), (1,![2355,-6493,7703,4438,2143,5297,6293]), (1,![-3784,-4223,3897,-2423,-3814,-6921,4712]), (1,![-559,-3134,-4990,7512,8796,1971,-1863])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,9,11,14,15,19,21,24,72,78,79]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 911416731193841545693846 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![-2360,4455,-1987,-6624,-1800,862,-7753]), (1,![4148,6018,1952,-3894,-9193,-3131,5863]), (1,![-6451,-6368,6597,-6309,-2655,-2845,-1409]), (1,![-5964,-1829,-6977,1057,2271,-9018,-1869])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,9,11,14,15,19,21,22,32,73,78,79,82,99]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 633831051956490835980523719318 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![-3425,-3341,7772,-4802,-4866,-3416,2604]), (1,![-6950,-576,-3338,-5416,1096,-2297,-9260]), (1,![-6179,-7261,3913,-600,38,-5385,1738]), (1,![1320,-5978,3621,6871,8665,7350,-2100])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,9,11,14,15,32,85,87,92]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

def face120 : Ticket ledger :=
  PaidTree.finishCover rows120_0 5145188288279861771844504219 (by decide +kernel)

def witness209 : List (Row 7) := [(1,![1426,8831,-6566,-5800,-4229,-1006,-3321]), (1,![2974,3464,1229,-1715,-5831,-1940,4123]), (1,![-2407,-2457,3734,-4014,-6849,-7350,6218]), (1,![9126,1983,6434,6875,-1082,6416,5768])]

theorem check209_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,11,14,15,17,18,19,20,21,22,23,24,36,37]) witness209 := by
  decide +kernel

def rows209_0 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_0

theorem check209_1 :
    Thirteen.Loss.Test (select ledger ![38,43,46,49,51,65,72,73,75,78,80,82,86,90,91,92,93,94,96,97]) witness209 := by
  decide +kernel

def rows209_1 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_1

theorem check209_2 :
    Thirteen.Loss.Test (select ledger ![98,99,101,104,106,109,110,112,130,133,134,138,140,143,153,159]) witness209 := by
  decide +kernel

def rows209_2 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_2

def face209 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows209_0 (PaidTree.union rows209_1 rows209_2)) 742181726853660975343070803918872600696531635130 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![-2165,-2540,-6220,5342,8538,1994,-5196]), (1,![-4577,-9147,7238,1303,4501,1293,-1180]), (1,![-8516,-2561,-2695,-6233,-2174,-8043,-3176]), (1,![1340,-1813,-1275,5557,-1443,-5443,7841])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,9,11,14,15,18,23,24,25,27,32,33,37,43,69,73]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

theorem check124_1 :
    Thirteen.Loss.Test (select ledger ![78,81,82,84,90,92,94,96,97,101,104,109,111,113]) witness124 := by
  decide +kernel

def rows124_1 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_1

def face124 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows124_0 rows124_1) 13652860672595032955328590778780378 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![1952,3041,-7016,3152,6680,6190,-6647]), (1,![-1038,-6051,5176,4538,6813,5006,-1207]), (1,![5373,-2363,4761,8232,1360,2796,7205]), (1,![8137,6966,-1131,1294,-2660,5364,1548])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,9,11,14,15,24,38,72,82]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 4840425644941661238774427 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![-1704,795,-8065,5166,4827,-2870,-2808]), (1,![2420,9402,-3743,-4815,-4286,-1397,-1625]), (1,![8423,3161,-1844,7065,5959,9464,-2375]), (1,![-4501,-966,-4185,417,4772,463,-9154])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,7,9,11,14,15,19,21,22,32,72]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 4722366482873947048590 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![6732,1583,-2599,9146,6937,7569,-772]), (1,![-5437,-8457,974,2267,6429,1244,-4218]), (1,![-4907,5040,-9321,-3341,1645,-3350,-8210]), (1,![-1002,728,-2318,78,-2792,-5468,3764])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,11,14,15,19,32,72,93,96,97,98,101,104]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

def face153 : Ticket ledger :=
  PaidTree.finishCover rows153_0 23382211466744629115168599099578 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![-4904,2915,-8951,-3097,1990,-2188,-7968]), (1,![6217,9224,-3218,-675,-3786,1619,2446]), (1,![-3262,-1996,876,-2108,-5242,-7987,5394]), (1,![5159,-1548,-2952,9245,7361,5363,1181])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,9,14,18,32,46,65,72,82,96]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 79233002976802837500346516122 (by decide +kernel)

def witness257 : List (Row 7) := [(1,![-3013,-6124,56,3991,2049,-2914,3069]), (1,![-2596,1566,2643,-8884,-8751,-7720,5935]), (1,![-979,4879,-9030,2051,1785,-3692,-3110]), (1,![-9121,-6016,-3382,-949,4000,-4271,-6756])]

theorem check257_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,8,9,11,12,13,14,15,19,23,32,36,43,78,86,99]) witness257 := by
  decide +kernel

def rows257_0 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_0

theorem check257_1 :
    Thirteen.Loss.Test (select ledger ![137,155]) witness257 := by
  decide +kernel

def rows257_1 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_1

def face257 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows257_0 rows257_1) 45672100391162580348261417868207798971515075502 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![4932,-716,4822,1942,-3727,216,9667]), (1,![-5952,815,3507,-9432,-8722,-6203,-1181]), (1,![-6319,-7886,-389,2546,2876,-6134,1527]), (1,![-519,6049,-8016,-864,-1309,-4879,-1665])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,9,14,15,19,32,72,73,98,101]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 2852213864680615601980813394582 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![-2581,-9709,2284,4251,4552,-228,1148]), (1,![4164,2364,-5130,5255,7237,9292,-4775]), (1,![5219,-139,-2947,7113,3672,2870,3349]), (1,![-6980,-313,-7730,-1921,3658,-2307,-8039])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,9,11,14,19,20,32,72,73,99]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 633825314281214149361583803036 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![4275,842,9369,-1715,-7419,-2990,9114]), (1,![7773,6607,-2690,3535,2570,8594,-688]), (1,![-806,5872,-2000,-4142,-3001,-1329,-2167]), (1,![4541,-4595,-976,8208,5413,3925,3425])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,9,12,14,19,20,32,72,73,99]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

def face139 : Ticket ledger :=
  PaidTree.finishCover rows139_0 633825314281214149361583805084 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![-2387,5308,-7736,-3448,-4615,-7044,6]), (1,![-4076,-5460,-5523,6150,7835,-1626,-1806]), (1,![-8799,-5281,1974,-6737,519,-2945,-5040]), (1,![-467,-3754,2389,2204,-4124,-6247,8444])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,11,15,17,18,25,32,37,43,78,80,86,98,99,123,133,141]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

def face140 : Ticket ledger :=
  PaidTree.finishCover rows140_0 2798492819382715019682356903889958051678362 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![-4548,-6983,-3333,5508,5048,-4323,1141]), (1,![-2672,-6805,7122,-260,5039,4989,-3854]), (1,![5120,-190,6022,2896,-4724,-622,9154]), (1,![-6777,-2201,1367,-7821,-5175,-7483,-91])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,9,11,15,23,24,26,32,37,38,40,61,80,87,98,99]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

theorem check142_1 :
    Thirteen.Loss.Test (select ledger ![118,119]) witness142 := by
  decide +kernel

def rows142_1 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_1

def face142 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows142_0 rows142_1) 996921947732588508886038106704218842 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![-596,4469,-891,-7574,-9004,-6125,3375]), (1,![-9622,-5490,-5482,-4438,1471,-7635,-2662]), (1,![-2648,3210,-5769,-3738,3994,1949,-8263]), (1,![-8,6289,-5986,-2989,-879,-590,-3634])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,12,13,14,15,17,19,20,43,48,64,72,73,78]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

theorem check143_1 :
    Thirteen.Loss.Test (select ledger ![98,99,118]) witness143 := by
  decide +kernel

def rows143_1 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_1

def face143 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows143_0 rows143_1) 332307949684495556399389498607858618 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![9522,5357,4292,2082,-2552,8207,5627]), (1,![-1549,5893,1351,-9484,-8407,-4238,-1402]), (1,![-2569,-4552,4424,-1850,2098,3724,-4302]), (1,![-544,3977,-7755,1499,4285,889,-6915])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,9,12,14,15,32,78,99,107]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 162893102431558932995987950588598 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![-2850,2342,-9440,198,4441,72,-7091]), (1,![-2869,-2342,3102,-3564,2489,3708,-6500]), (1,![2447,8573,321,-6252,-7810,-1848,2259]), (1,![-8810,-3936,-1060,-6938,-3613,-9099,-1526])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,9,14,18,23,32,43,65,70,78,83,91,98,99,109,112]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

theorem check154_1 :
    Thirteen.Loss.Test (select ledger ![138,140,143,147,154]) witness154 := by
  decide +kernel

def rows154_1 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_1

def face154 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows154_0 rows154_1) 23027261663207345885758218380821330744781849274 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![9380,8543,-3678,3342,-3607,872,7322]), (1,![1349,-3928,-2908,9414,8595,3673,-328]), (1,![-2976,2019,-8473,269,148,-6740,-1461]), (1,![-1145,-2731,2486,310,-3613,-6347,6642])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,11,14,15,18,24,33,37,113,116]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 93461343453626897313549079971940575 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![-1471,1089,-7326,1279,-109,-6262,575]), (1,![3885,8326,-435,-6415,-8493,-820,1716]), (1,![-6669,-2363,265,-5329,2865,1710,-9658]), (1,![6182,4886,-6785,5364,4429,7560,-1847])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,11,14,18,113,114]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

def face156 : Ticket ledger :=
  PaidTree.finishCover rows156_0 31153781151208965771182977975601887 (by decide +kernel)

def witness195 : List (Row 7) := [(1,![7857,6579,6012,-3225,-8403,2001,6824]), (1,![5670,398,946,7731,2878,5702,2573]), (1,![2461,6842,-6295,4489,-3795,-7964,6355]), (1,![-124,-3116,4827,-3106,-2582,126,2529])]

theorem check195_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,11,14,15,17,19,20,23,24,28,32,37,51,96,125]) witness195 := by
  decide +kernel

def rows195_0 : PaidTree.Certified ledger witness195 :=
  PaidTree.certify check195_0

def face195 : Ticket ledger :=
  PaidTree.finishCover rows195_0 42535295944345470447188415464357939452 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![1245,-4164,786,7637,7705,7191,-2424]), (1,![2898,1417,3898,-327,777,6551,-860]), (1,![8730,8688,-3839,5143,-3441,277,8384]), (1,![3715,2267,8331,-3884,-5306,2292,4802])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,14,15,18,33,36,37,43]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 9010841698526 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![540,-893,5379,-4558,-315,7298,-4230]), (1,![2688,-2447,7652,-2689,-4121,1682,6812]), (1,![-6536,-8178,-2426,7861,8788,646,-5505]), (1,![7051,5128,-2567,3186,2377,6592,-2314])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,9,11,12,15,19,23,32,43]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 8800396942030 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-385,-2172,5927,-3077,1067,5285,-2085]), (1,![-2025,-1158,-5778,6635,8390,3940,-9262]), (1,![9726,9613,-1246,-1139,-4176,7515,2747]), (1,![1052,1222,-5468,6721,3315,144,-1511])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,9,11,13,14,15,23,74,118]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 332306998946247857691883243659389647 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![9277,6028,1268,879,-3912,5727,3202]), (1,![-2661,-6365,8743,-2932,-3749,-3712,8321]), (1,![2048,4568,-485,-6148,-7838,-5455,4001]), (1,![1613,1502,4658,-7266,-3033,4859,-2115])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,11,13,14,15,19,23,74,118]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

def face170 : Ticket ledger :=
  PaidTree.finishCover rows170_0 332306998946247857691883243659913871 (by decide +kernel)

def witness180 : List (Row 7) := [(1,![-2744,-3424,4893,-5251,-546,1548,-1657]), (1,![7107,8027,-3668,4256,-1915,3753,1180]), (1,![5071,3678,7662,-6031,-8022,4801,3242]), (1,![-4025,-3207,1967,-4230,5626,7773,-9236])]

theorem check180_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,9,11,13,14,15,23,24,37,118]) witness180 := by
  decide +kernel

def rows180_0 : PaidTree.Certified ledger witness180 :=
  PaidTree.certify check180_0

def face180 : Ticket ledger :=
  PaidTree.finishCover rows180_0 332306998946228968225951902534265565 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![-4610,-6019,5074,-5310,3149,5632,-7442]), (1,![-5100,-1563,-8452,4138,5789,-3686,-4900]), (1,![7178,4050,1480,4116,-395,5047,3548]), (1,![-1083,-6700,768,6141,7508,5401,-2826])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,11,14,15,43,47,125,127]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 212676479325586539664609279178436561118 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![2899,2930,5957,-7051,-6364,1818,1596]), (1,![8278,8240,1137,571,-7265,-1154,7764]), (1,![1129,4355,-7021,5490,-1659,-7832,5688]), (1,![-4664,2125,-3727,-4448,-1983,-5830,-2187])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,11,12,15,43,47,125,127]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 212676479325586539664609279178436548830 (by decide +kernel)

def witness193 : List (Row 7) := [(1,![1308,3101,-9476,3748,4200,2091,-2959]), (1,![1714,-4276,725,7163,8280,7358,-2695]), (1,![8134,3959,2498,5360,-2986,1190,9153]), (1,![5399,7509,1846,-2424,-2200,6327,-406])]

theorem check193_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,14,17,18,23,32,36,42,43,48,51,54,61]) witness193 := by
  decide +kernel

def rows193_0 : PaidTree.Certified ledger witness193 :=
  PaidTree.certify check193_0

theorem check193_1 :
    Thirteen.Loss.Test (select ledger ![75,83,109,125,129,147,151]) witness193 := by
  decide +kernel

def rows193_1 : PaidTree.Certified ledger witness193 :=
  PaidTree.certify check193_1

def face193 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows193_0 rows193_1) 3032902070100843491360118586019968209597645566 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![-1192,4824,2056,-8171,-5612,-1732,-1661]), (1,![-8902,-5254,-4382,-1871,5844,-786,-9261]), (1,![4205,1487,-1139,5307,5841,7866,-3339]), (1,![1267,-6846,8674,-1235,440,5870,532])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,11,14,17,20,23,28,36,43,49,51,78,86]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

theorem check216_1 :
    Thirteen.Loss.Test (select ledger ![115,125,133,134,155,157]) witness216 := by
  decide +kernel

def rows216_1 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_1

def face216 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows216_0 rows216_1) 228359663542637639619481507633744668709925046782 (by decide +kernel)

def witness202 : List (Row 7) := [(1,![-5440,-5528,1467,-2922,-384,-7349,1737]), (1,![2525,915,8496,-9173,-6461,1249,3286]), (1,![-7689,-5995,-4347,2274,7597,1458,-7255]), (1,![-2205,-5712,2594,1456,-614,-6501,5790])]

theorem check202_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,9,11,12,13,14,18,22,23,83]) witness202 := by
  decide +kernel

def rows202_0 : PaidTree.Certified ledger witness202 :=
  PaidTree.certify check202_0

def face202 : Ticket ledger :=
  PaidTree.finishCover rows202_0 9671406556917033410525934 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![-4866,-2347,-7369,2630,8849,1654,-7116]), (1,![-8709,-7217,401,-3693,2390,-7300,-2973]), (1,![546,-5834,-780,8693,3926,-4154,6323]), (1,![-381,2886,-6700,1958,722,-5165,-714])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,9,11,12,13,14,18,22,23,83]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

def face203 : Ticket ledger :=
  PaidTree.finishCover rows203_0 9671406556917033410525942 (by decide +kernel)

def witness208 : List (Row 7) := [(1,![7930,4733,3952,3253,-5269,853,8677]), (1,![-3264,-6353,-1822,4601,4475,-2544,148]), (1,![-4940,-2475,4478,-6817,-6923,-9376,3367]), (1,![-1419,5575,-7809,-4661,-2062,-2202,-3650])]

theorem check208_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,9,11,13,14,18,22,23,74,83,108,117]) witness208 := by
  decide +kernel

def rows208_0 : PaidTree.Certified ledger witness208 :=
  PaidTree.certify check208_0

def face208 : Ticket ledger :=
  PaidTree.finishCover rows208_0 166478018036463206862607550546995962 (by decide +kernel)

def witness206 : List (Row 7) := [(1,![4367,-504,2215,7078,5092,7891,-513]), (1,![-158,4732,-1765,-7013,978,5449,-7351]), (1,![-5420,-1094,-9405,802,5187,-2793,-5304]), (1,![7176,8724,-1868,179,-6795,-457,4186])]

theorem check206_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,11,12,13,18,22,23,108]) witness206 := by
  decide +kernel

def rows206_0 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_0

def face206 : Ticket ledger :=
  PaidTree.finishCover rows206_0 324518553658426726783156033435898 (by decide +kernel)

def witness210 : List (Row 7) := [(1,![5478,3988,855,2750,597,5853,-380]), (1,![672,3334,-5331,1878,6405,6915,-6952]), (1,![-7075,2999,-8333,-7871,609,-4195,-7006]), (1,![4408,7997,1174,-5189,-7629,-527,1547])]

theorem check210_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,11,13,14,17,22,23,43,72,73,78,98,99]) witness210 := by
  decide +kernel

def rows210_0 : PaidTree.Certified ledger witness210 :=
  PaidTree.certify check210_0

def face210 : Ticket ledger :=
  PaidTree.finishCover rows210_0 950738266569726412184862485434 (by decide +kernel)

def witness211 : List (Row 7) := [(1,![-1539,-6772,5017,-1413,-5363,-7442,6243]), (1,![249,-4929,-647,5160,2421,-1192,2337]), (1,![5979,5092,7184,-3135,-7672,71,5766]), (1,![-7860,1970,-4771,-7842,-2546,-6569,-4720])]

theorem check211_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,12,13,14,17,22,23,36,43,65,72,75,78]) witness211 := by
  decide +kernel

def rows211_0 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_0

theorem check211_1 :
    Thirteen.Loss.Test (select ledger ![86,109,118,120,134,135,146,153,160]) witness211 := by
  decide +kernel

def rows211_1 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_1

def face211 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows211_0 rows211_1) 1473008887189221352596818426029579608993432761278 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![-5633,4446,-4335,-7249,814,-1408,-6172]), (1,![-2205,-3745,-4364,6581,4897,-2439,155]), (1,![1311,7523,-4733,1952,6893,8813,-6393]), (1,![7852,3094,6303,538,-5272,3789,4580])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,11,12,13,14,20,36,43,65,67,72,78,99,100]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

theorem check212_1 :
    Thirteen.Loss.Test (select ledger ![120,135]) witness212 := by
  decide +kernel

def rows212_1 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_1

def face212 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows212_0 rows212_1) 43557472195777384446665486496700514204604 (by decide +kernel)

def witness213 : List (Row 7) := [(1,![-5553,-1286,-8194,1371,8102,1224,-8752]), (1,![-174,-9600,4788,964,-572,-1031,4321]), (1,![-100,-748,-2576,3256,3492,1433,-1432]), (1,![-8312,-2365,-1804,-9303,-4668,-9765,-1622])]

theorem check213_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,11,13,14,67,72,76,78]) witness213 := by
  decide +kernel

def rows213_0 : PaidTree.Certified ledger witness213 :=
  PaidTree.certify check213_0

def face213 : Ticket ledger :=
  PaidTree.finishCover rows213_0 382659259065030938749884 (by decide +kernel)

def witness214 : List (Row 7) := [(1,![-42,8883,-7483,-1363,-294,-2384,-5206]), (1,![-9852,-3799,-2463,-6602,-107,-8398,-4755]), (1,![-1661,-11,-5958,5427,9843,3353,-6053]), (1,![-214,-2569,-1529,5004,1716,-3535,3682])]

theorem check214_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,11,13,14,15,67,72,76,78]) witness214 := by
  decide +kernel

def rows214_0 : PaidTree.Certified ledger witness214 :=
  PaidTree.certify check214_0

def face214 : Ticket ledger :=
  PaidTree.finishCover rows214_0 382659259065030938782644 (by decide +kernel)

def witness261 : List (Row 7) := [(1,![948,-4192,5951,-1101,3249,7607,-3087]), (1,![-2678,-8195,1438,3062,243,-3928,4785]), (1,![1043,2220,-6624,7700,8891,3258,-3737]), (1,![-9529,-3211,-4312,-5485,3209,-4006,-7320])]

theorem check261_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,11,13,14,15,17,18,22,23,36,43,49,67,70]) witness261 := by
  decide +kernel

def rows261_0 : PaidTree.Certified ledger witness261 :=
  PaidTree.certify check261_0

theorem check261_1 :
    Thirteen.Loss.Test (select ledger ![76,78,86,99,109,133,134,136,138,153,154,158,159]) witness261 := by
  decide +kernel

def rows261_1 : PaidTree.Certified ledger witness261 :=
  PaidTree.certify check261_1

def face261 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows261_0 rows261_1) 1130380640851657758680498580744968352149252008892 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
