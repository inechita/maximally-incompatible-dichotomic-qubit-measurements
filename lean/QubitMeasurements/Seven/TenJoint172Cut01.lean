import QubitMeasurements.Seven.TenJoint172Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness87 : List (Row 7) := [(1,![-1190,-5049,7867,-2857,-3616,-2210,4289]), (1,![-6115,-578,502,-8784,-7136,-9393,-4745]), (1,![-7299,-4061,-3108,1599,4575,-1554,-7493]), (1,![2810,7593,-5308,-3478,-3879,-2111,-1709])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

theorem check87_1 :
    Thirteen.Loss.Test (select ledger ![23,24,27,32,34,35,37,64,67,68]) witness87 := by
  decide +kernel

def rows87_1 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_1

def face87 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows87_0 rows87_1) 461168602036180089838 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![393,8037,-8553,-3434,-2631,-6649,-5896]), (1,![2806,338,-1154,5586,4991,5271,2156]), (1,![8479,5400,-2063,4862,2613,4156,5592]), (1,![-4479,-2474,-4609,5775,7830,3274,-5413])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,9,12,13,14,15,16,17,18,19,20,21,22]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

theorem check57_1 :
    Thirteen.Loss.Test (select ledger ![23,24,27,32,34,35,37,70]) witness57 := by
  decide +kernel

def rows57_1 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_1

def face57 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows57_0 rows57_1) 1180591620910852600815 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![-3822,566,-5594,2261,4875,-5616,-8421]), (1,![-6392,-4366,763,-2811,-825,-4502,-4731]), (1,![-3211,-8617,8131,1420,1812,3965,2040]), (1,![-5848,-2521,1409,-9217,-8500,-5697,-1589])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,9,11,12,13,15,16,17,18,19,20,21,23,24,27]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

theorem check58_1 :
    Thirteen.Loss.Test (select ledger ![34,35]) witness58 := by
  decide +kernel

def rows58_1 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_1

def face58 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows58_0 rows58_1) 51703167723 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![100,3021,4074,-5696,-4148,2369,-2799]), (1,![-8547,1979,-5731,-6122,-3228,-8352,-7076]), (1,![4471,6359,-7101,3701,5480,4777,-4860]), (1,![-2633,-6819,-321,4045,6505,1338,-4296])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,23,27,32]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

theorem check147_1 :
    Thirteen.Loss.Test (select ledger ![34,35,37,38,40,41,55,58,59,61,63]) witness147 := by
  decide +kernel

def rows147_1 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_1

def face147 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows147_0 rows147_1) 12429938738375671276 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-6689,-5793,1853,-2360,1065,-599,-6855]), (1,![2624,2956,-5222,4748,5017,1501,-2575]), (1,![3975,-5254,8187,147,-1967,4840,6799]), (1,![5705,-5484,1502,8476,8355,8599,-374])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,8,10,12,13,14,15,16,17,18,19,20,21,22,23]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

theorem check96_1 :
    Thirteen.Loss.Test (select ledger ![26,27,32,34,35,37,38,40,70]) witness96 := by
  decide +kernel

def rows96_1 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_1

def face96 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows96_0 rows96_1) 1180591622285292467693 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![8352,3509,746,6964,4847,7566,5154]), (1,![-3983,-8044,7469,-3029,-3127,1225,3063]), (1,![-3571,2316,-6555,59,2397,-6335,-7733]), (1,![-1268,-4195,823,6504,7808,1046,-2056])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,23,27,34]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

theorem check61_1 :
    Thirteen.Loss.Test (select ledger ![35,38]) witness61 := by
  decide +kernel

def rows61_1 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_1

def face61 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows61_0 rows61_1) 326564298217 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![-4025,-6421,6284,-3109,-3334,-4042,3114]), (1,![9114,4482,3589,-1430,-3991,3821,8249]), (1,![-140,2066,81,-9099,-8487,-7959,3234]), (1,![-830,-5865,6899,2342,956,2385,3432])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,11,12,13,14,15,16,17,18,19,20,21,22]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

theorem check66_1 :
    Thirteen.Loss.Test (select ledger ![23,27,34,35,39,64,68]) witness66 := by
  decide +kernel

def rows66_1 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_1

def face66 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows66_0 rows66_1) 313594649854508792702 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![979,5921,-4547,-5340,-5672,-4571,5299]), (1,![8530,2511,4876,619,-650,8757,3668]), (1,![-5034,-7288,7369,-4928,-4112,-367,2901]), (1,![-960,-2345,-1105,6840,7105,1503,-7073])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

theorem check71_1 :
    Thirteen.Loss.Test (select ledger ![22,23,39]) witness71 := by
  decide +kernel

def rows71_1 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_1

def face71 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows71_0 rows71_1) 549772590719 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![7827,-1882,4545,6752,4866,9292,948]), (1,![-5647,-8616,4108,-1459,-744,-3329,1858]), (1,![2043,105,7902,-6391,-7822,-1171,9460]), (1,![-1632,-4712,94,3380,3817,1089,-2479])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

theorem check65_1 :
    Thirteen.Loss.Test (select ledger ![25,32,34,39,50]) witness65 := by
  decide +kernel

def rows65_1 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_1

def face65 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows65_0 rows65_1) 1126471187823996 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![-5977,332,-6402,880,2506,-6272,-7351]), (1,![5661,2361,-916,9939,9623,6888,-6586]), (1,![-2708,-186,-2192,-298,-145,-3116,-1298]), (1,![-4987,-9709,7304,-577,1041,1869,-939])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21,22,23]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

theorem check68_1 :
    Thirteen.Loss.Test (select ledger ![27,34,35,39]) witness68 := by
  decide +kernel

def rows68_1 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_1

def face68 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows68_0 rows68_1) 601446415483 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![3417,9828,-5447,-2452,-1164,1212,-2968]), (1,![-8605,-1055,-6117,-2818,634,-6043,-7129]), (1,![894,-852,-5687,6978,6270,975,-2273]), (1,![-3669,1246,741,-6110,-7675,-7813,5931])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,10,11,12,13,15,16,17,18,19,20,21,22,23,25]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

theorem check101_1 :
    Thirteen.Loss.Test (select ledger ![27,28,34,35,37,39,40,42,44,47,49,55,56,57,58,59,60,62]) witness101 := by
  decide +kernel

def rows101_1 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_1

def face101 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows101_0 rows101_1) 6882227746995420540 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![5252,5375,-4624,5774,4435,3003,-1067]), (1,![6319,-4249,8298,3928,1623,8690,3517]), (1,![-5081,-7032,-1402,5405,7751,2852,-9048]), (1,![-2577,-1895,2790,-4690,-4195,-2703,2148])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,10,12,13,14,15,16,17,18,19,20,21,22]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

theorem check69_1 :
    Thirteen.Loss.Test (select ledger ![23,39]) witness69 := by
  decide +kernel

def rows69_1 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_1

def face69 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows69_0 rows69_1) 549772588925 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![-3203,-9084,7851,2874,2904,5514,1581]), (1,![6081,3948,-1911,4592,2607,4304,1536]), (1,![5060,400,1367,5699,3621,6558,2454]), (1,![-5210,-1312,-5729,6177,8464,2838,-9439])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,9,12,13,14,15,16,17,18,19,20,21,22]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

theorem check70_1 :
    Thirteen.Loss.Test (select ledger ![23,27,34,35,39]) witness70 := by
  decide +kernel

def rows70_1 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_1

def face70 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows70_0 rows70_1) 601446413183 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![3573,-5975,9705,-1479,-3486,3715,7702]), (1,![-6578,-6352,1642,-1310,1776,-54,-5577]), (1,![3632,2027,-1571,3132,2102,2024,406]), (1,![-5545,4453,-794,-9288,-8958,-9060,3066])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,10,12,13,14,15,16,17,18,19,20,21,22,23]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

theorem check97_1 :
    Thirteen.Loss.Test (select ledger ![25,26,27,32,34,35,37,39,40,45,70]) witness97 := by
  decide +kernel

def rows97_1 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_1

def face97 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows97_0 rows97_1) 1180591657744576017789 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![1412,-57,6397,-6888,-9047,-6974,6007]), (1,![9416,3619,-93,6032,1788,2498,7127]), (1,![-3028,-5669,3564,1507,2465,3695,-420]), (1,![403,7399,-6808,-3726,-2975,-5608,-3594])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19,20,21]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

theorem check156_1 :
    Thirteen.Loss.Test (select ledger ![22,26,34,37,65,70]) witness156 := by
  decide +kernel

def rows156_1 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_1

def face156 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows156_0 rows156_1) 1217485109019524723711 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![3891,-4715,4626,2822,2148,5446,1548]), (1,![-4004,6862,-5508,-3814,-3887,-7393,-258]), (1,![8077,5420,-3254,7645,3644,2772,4000]), (1,![-1889,1130,-6136,4361,8184,2826,-9029])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,21,22,23]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

theorem check98_1 :
    Thirteen.Loss.Test (select ledger ![25,26,32,34,37,40,45,70]) witness98 := by
  decide +kernel

def rows98_1 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_1

def face98 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows98_0 rows98_1) 1180591657160326247929 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![2968,-3732,-1688,8821,9716,7634,-5121]), (1,![1026,7431,-9633,-1008,897,-696,-6388]), (1,![9397,5401,-1897,4530,1596,6411,5344]), (1,![-1348,-1287,-856,789,1491,-333,-2093])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,11,12,13,14,15,16,17,18,19,20,21,22,23,25]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![32,34,35,37,40,42,45,47,51,56,68,71]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 2656405637620769486974 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![4840,9502,-8588,1968,924,87,89]), (1,![4144,1968,809,1582,-1472,727,6471]), (1,![-5022,2002,-2702,-5176,-2325,-4138,-6419]), (1,![5844,1343,-4275,8174,9568,9073,-4111])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,23,25]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

theorem check88_1 :
    Thirteen.Loss.Test (select ledger ![32,34,37,40,45]) witness88 := by
  decide +kernel

def rows88_1 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_1

def face88 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows88_0 rows88_1) 36442847836410 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![916,7237,-788,-6754,-8130,-4863,2997]), (1,![-3319,-6272,9775,-2637,-5107,-6195,5947]), (1,![-5261,-2810,208,-2554,112,-2150,-4378]), (1,![7775,616,1942,6394,2791,5772,6038])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,34]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

theorem check78_1 :
    Thirteen.Loss.Test (select ledger ![40,45,66,68,69,71]) witness78 := by
  decide +kernel

def rows78_1 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_1

def face78 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows78_0 rows78_1) 3320413969568791263486 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-4959,6149,-1822,-8850,-6475,-5750,-3341]), (1,![5961,4140,2688,797,-3042,908,6721]), (1,![2545,4180,-9439,4314,6984,6780,-6265]), (1,![5777,5250,-583,1553,168,4485,2097])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22,34]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

theorem check80_1 :
    Thirteen.Loss.Test (select ledger ![37,40,66,68]) witness80 := by
  decide +kernel

def rows80_1 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_1

def face80 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows80_0 rows80_1) 368934882728329869820 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![2353,781,5894,-2592,-5531,-399,7414]), (1,![-5237,824,2498,-8395,-8084,-7580,706]), (1,![5112,-3300,5867,4712,1899,5746,6426]), (1,![-6394,-9370,4958,-760,653,-3058,-1797])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22,23,34]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

theorem check81_1 :
    Thirteen.Loss.Test (select ledger ![37,40]) witness81 := by
  decide +kernel

def rows81_1 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_1

def face81 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows81_0 rows81_1) 1254147226092 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![6161,-3567,7109,5161,1977,6775,6024]), (1,![-7364,-7237,3312,-2969,-1569,-5048,-1025]), (1,![-643,1764,5569,-7954,-9546,-5348,7869]), (1,![2715,5636,-2732,-1126,-1572,58,848])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,11,12,13,14,15,16,17,18,19,20,21,22,23,34]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

theorem check82_1 :
    Thirteen.Loss.Test (select ledger ![37,40]) witness82 := by
  decide +kernel

def rows82_1 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_1

def face82 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows82_0 rows82_1) 1254147225980 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-817,-3330,-3000,5279,8432,5208,-7007]), (1,![-5628,2119,-3525,-6659,-4089,-6412,-3369]), (1,![8218,6363,-1638,5217,2126,5621,3699]), (1,![313,6626,-8710,745,2763,388,-5085])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22,23,34]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

theorem check83_1 :
    Thirteen.Loss.Test (select ledger ![37,40]) witness83 := by
  decide +kernel

def rows83_1 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_1

def face83 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows83_0 rows83_1) 1254147226104 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![7984,8388,-6086,3171,1939,6128,1020]), (1,![-4453,3273,-840,-7251,-6029,-5848,-1466]), (1,![1358,1548,6046,-3264,-7415,-4435,8328]), (1,![3817,-4063,5067,5167,2213,2925,5238])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,34,35]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

theorem check84_1 :
    Thirteen.Loss.Test (select ledger ![37,40,44,45,47,53]) witness84 := by
  decide +kernel

def rows84_1 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_1

def face84 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows84_0 rows84_1) 9202001799805180 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![2998,-2193,-3769,7078,9366,8335,-5919]), (1,![-8921,-2166,939,-6908,-2635,-4972,-7203]), (1,![-2661,-7110,6622,1096,2290,1433,-1359]), (1,![2081,6319,-6407,-976,265,1932,-3348])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,12,13,14,15,16,17,18,19,20,21,22,25,37,45]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

theorem check85_1 :
    Thirteen.Loss.Test (select ledger ![47,48]) witness85 := by
  decide +kernel

def rows85_1 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_1

def face85 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows85_0 rows85_1) 457534318047484 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-6848,1359,-2155,-7143,-5011,-7384,-3835]), (1,![-3515,1568,-754,-4777,-2070,-1591,-4975]), (1,![5893,7800,-9707,3082,3694,5348,-2912]), (1,![2450,5902,741,-4080,-7546,-3781,7214])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,37,45]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

theorem check86_1 :
    Thirteen.Loss.Test (select ledger ![47,48]) witness86 := by
  decide +kernel

def rows86_1 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_1

def face86 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows86_0 rows86_1) 457534284495100 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![2007,279,-2872,3559,3797,2504,-1177]), (1,![187,1426,4672,-4400,-7323,-3485,7738]), (1,![-9605,-2652,1255,-7533,-4897,-8850,-5572]), (1,![1916,9531,-8266,-3347,-2822,-1798,-2768])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,23,32]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

theorem check89_1 :
    Thirteen.Loss.Test (select ledger ![34,37,40,68,69,71]) witness89 := by
  decide +kernel

def rows89_1 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_1

def face89 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows89_0 rows89_1) 3246626958231323277550 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-7186,-9375,7721,-5970,-5586,-1816,1906]), (1,![-1155,2056,-1169,-5226,-7649,-4126,5480]), (1,![6,2785,-4331,1425,440,-3307,1128]), (1,![6856,-323,4500,5915,3175,8290,8065])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,11,12,13,14,15,16,17,18,19,20,21,23,25,32]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

theorem check90_1 :
    Thirteen.Loss.Test (select ledger ![34,37]) witness90 := by
  decide +kernel

def rows90_1 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_1

def face90 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows90_0 rows90_1) 158959925483 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![7274,4913,283,3882,246,4366,5046]), (1,![-2697,5006,-9250,-1097,1505,-6104,-7599]), (1,![-5340,-4416,1958,-8426,-7581,-5749,1301]), (1,![3359,5593,-3241,-3564,-6338,-3258,3884])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,23,25,32]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![34,35]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 55880710627 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-2847,2372,-3253,-6499,-7747,-6088,2642]), (1,![6070,4690,-3624,5215,5080,4327,-1276]), (1,![-6789,-7080,3156,-172,2558,-2767,-5091]), (1,![-2991,4714,-8143,-5525,-2760,-6044,-8091])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,11,12,13,15,16,17,18,19,20,21,22,23,25,32]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

theorem check92_1 :
    Thirteen.Loss.Test (select ledger ![34,35]) witness92 := by
  decide +kernel

def rows92_1 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_1

def face92 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows92_0 rows92_1) 55884888295 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![8546,-330,-1142,8923,5841,6465,2837]), (1,![4251,-971,7096,-1953,-6116,-1255,8984]), (1,![-2433,6661,-6558,-417,25,-3998,-1889]), (1,![-1719,7386,-2305,-4046,-5335,-6374,2767])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,21,34]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

theorem check94_1 :
    Thirteen.Loss.Test (select ledger ![37,40,45]) witness94 := by
  decide +kernel

def rows94_1 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_1

def face94 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows94_0 rows94_1) 36438506731005 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![9259,-871,5571,6210,3086,6688,4368]), (1,![-3306,-5280,4122,-2130,-6333,-7091,6136]), (1,![-1032,-3901,-6761,5666,7067,283,-2096]), (1,![1499,-7492,2498,4978,639,-2211,6234])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,34,35]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

theorem check108_1 :
    Thirteen.Loss.Test (select ledger ![37,47,50,52]) witness108 := by
  decide +kernel

def rows108_1 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_1

def face108 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows108_0 rows108_1) 5770426005306876 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-1476,596,7322,-6784,-4216,1328,-1956]), (1,![-2856,3238,-17,-5716,-8892,-8026,4718]), (1,![-8415,-1086,-6642,-4376,1768,-3282,-8310]), (1,![-4340,-9379,1499,1459,-51,-4799,2202])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,35,37]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

theorem check103_1 :
    Thirteen.Loss.Test (select ledger ![40,50]) witness103 := by
  decide +kernel

def rows103_1 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_1

def face103 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows103_0 rows103_1) 1127171221339644 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![240,-6925,5753,900,-3108,-1209,6936]), (1,![-8198,-4517,-4426,-2078,-359,-6913,-2480]), (1,![5004,-1614,-1130,8379,9495,6233,-1892]), (1,![-2771,-5386,6784,-4965,178,3446,-6492])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,10,11,12,13,15,16,17,18,19,20,21,23,25,26,28]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

theorem check110_1 :
    Thirteen.Loss.Test (select ledger ![35,37,40,42,44,47,49,50,55,56,58,59,60,62]) witness110 := by
  decide +kernel

def rows110_1 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_1

def face110 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows110_0 rows110_1) 6739237891819420920 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-9635,-552,-3156,-7391,-5226,-9425,-3910]), (1,![1338,59,659,958,-3530,-3221,7774]), (1,![-2162,-9311,1588,5104,4560,-729,1648]), (1,![825,3603,-9331,4287,6278,489,-4641])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,10,11,12,13,15,16,17,18,19,20,21,23,34,35,37]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

theorem check107_1 :
    Thirteen.Loss.Test (select ledger ![40,42,44,47,55,56]) witness107 := by
  decide +kernel

def rows107_1 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_1

def face107 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows107_0 rows107_1) 108250407280557292 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
