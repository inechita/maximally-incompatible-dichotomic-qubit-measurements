import QubitMeasurements.Seven.TenJoint152Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness152 : List (Row 7) := [(1,![246,1581,2083,-4463,-7824,-6455,5783]), (1,![-1308,-5189,8727,-3157,2065,5917,-2560]), (1,![5687,8004,1876,-4932,-5648,3193,1650]), (1,![8115,2545,3993,6764,-1604,3617,7566])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,10,11,14,15,17,18,19,23,24,27,32,33,34,37]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

theorem check152_1 :
    Thirteen.Loss.Test (select ledger ![42,43,45,47,48,51,52,54,56,61,80,81,86,96,101,104,111,125,128,129]) witness152 := by
  decide +kernel

def rows152_1 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_1

theorem check152_2 :
    Thirteen.Loss.Test (select ledger ![133,137]) witness152 := by
  decide +kernel

def rows152_2 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_2

def face152 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows152_0 (PaidTree.union rows152_1 rows152_2)) 186176992620663906054467357242203097189626 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-160,-4989,6594,-628,2846,5749,-2659]), (1,![2750,1303,-5142,7590,-34,-4234,6664]), (1,![9557,8208,5061,-7,-5748,4704,6066]), (1,![-1014,2449,2104,-6477,-7670,-5183,3419])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,10,15,17,18,20,34,45,48,51,52,53,54,59]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 610554426038846686 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![8274,6717,3293,535,-3840,3733,5608]), (1,![5347,1347,-1905,8170,2242,1163,5203]), (1,![1444,-5844,9070,-1432,463,6624,-113]), (1,![-913,-4345,-1793,5557,8943,6387,-6436])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,10,15,20,34,48,51,55]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 38562088990311678 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![-9021,-6245,1089,-5522,5345,470,-8268]), (1,![3415,7126,6319,-8104,-7678,2575,-84]), (1,![2071,3172,-594,-704,3468,7705,-5393]), (1,![-1625,346,-7648,1816,-641,-5809,1582])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,10,13,18,19,22,23,34,36,50,51,61,62,118]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 332306998946228975146858578344420574 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![2232,5366,-493,-3210,-5577,-2302,2205]), (1,![-9488,-6719,-6761,-412,6709,-6046,-7716]), (1,![380,-1574,-6456,9446,2864,-6200,4872]), (1,![2192,4852,-3511,510,-3956,-4434,3439])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,10,12,13,15,18,34,43,48,50,61,109,133,138,140]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

theorem check40_1 :
    Thirteen.Loss.Test (select ledger ![143,148,149]) witness40 := by
  decide +kernel

def rows40_1 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_1

def face40 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows40_0 rows40_1) 1083339276883760934435562497961759512277071094 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![1099,595,7161,-6951,1300,8378,-6393]), (1,![6449,6820,4861,-3391,-8170,889,5270]), (1,![-7516,-3757,-2615,-5684,2083,-3183,-5308]), (1,![821,6243,-4268,-2800,-5213,-4341,1774])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,10,12,15,18,34,48,50,61,63]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 11530622438132192474 (by decide +kernel)

def witness191 : List (Row 7) := [(1,![5843,-1972,6878,7708,358,4548,5469]), (1,![3865,3324,5673,-6327,-1416,7538,-2647]), (1,![4238,7310,-4346,16,-1567,1892,-1364]), (1,![5737,5620,1256,-719,-9766,-4345,7822])]

theorem check191_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,10,11,12,14,15,17,18,19,20,22,23,34,42]) witness191 := by
  decide +kernel

def rows191_0 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_0

theorem check191_1 :
    Thirteen.Loss.Test (select ledger ![46,48,49,50,51,63,64,110,118,125]) witness191 := by
  decide +kernel

def rows191_1 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_1

def face191 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows191_0 rows191_1) 42868900938278170635729323337323568634 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![7257,-361,4935,8858,3379,8212,2619]), (1,![-6250,-7495,-2543,3762,7268,-1697,-2295]), (1,![1856,-3122,6253,2643,-5813,-5443,9251]), (1,![2186,5822,-5481,-602,-1390,114,-1501])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,9,10,11,12,13,14,18,19,22,34,48,50,63,64,72]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![74,108]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 324518553682066230721006879407802 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-2018,-6780,2854,3924,1598,-3034,2420]), (1,![1468,3025,7263,-5297,123,7287,-4276]), (1,![4674,407,-2239,7397,6434,6112,-400]), (1,![-8476,-6685,-5819,-1338,7483,-549,-8698])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,13,18,34,51,62]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 4613937835421214462 (by decide +kernel)

def witness207 : List (Row 7) := [(1,![-1082,-5202,6267,-1075,-6078,-8310,6837]), (1,![-3357,-2350,1226,-4343,2023,2003,-3986]), (1,![1964,6078,4260,-8174,-6014,2232,-757]), (1,![-9147,-5517,-6405,-3622,4770,-4681,-6063])]

theorem check207_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,12,13,14,17,18,22,23,34,43,48,51]) witness207 := by
  decide +kernel

def rows207_0 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_0

theorem check207_1 :
    Thirteen.Loss.Test (select ledger ![60,62,75,83]) witness207 := by
  decide +kernel

def rows207_1 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_1

def face207 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows207_0 rows207_1) 9709191255929601669889788 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![3993,8311,-3842,2509,-2982,-1764,2542]), (1,![3329,2299,-4162,9260,1936,-777,3720]), (1,![1680,-1463,1824,2565,5896,8893,-5003]), (1,![8373,4843,8035,-1159,-7250,4141,7392])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,10,11,13,15,18,34,43,45,51,60]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 1155217302065818844 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![-8332,-5972,-4988,-1075,3091,-7356,-2799]), (1,![-375,4388,-1122,-4878,-4572,-3637,251]), (1,![3747,1838,5972,-3615,-7972,-1719,7185]), (1,![-4043,-6454,6177,-7870,2440,5447,-6359])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,13,15,16,17,20,23,34,43,45,49,50]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

theorem check58_1 :
    Thirteen.Loss.Test (select ledger ![51,60]) witness58 := by
  decide +kernel

def rows58_1 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_1

def face58 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows58_0 rows58_1) 1156906151935454716 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![6392,9859,-1075,-828,-8899,-5562,8975]), (1,![-2279,845,-9405,7524,4307,-5612,-225]), (1,![-6249,-1402,-3109,-3910,-573,-5652,-2993]), (1,![-3855,274,-826,-5233,-1373,-2363,-3224])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,10,11,15,20,33,45,47,51,125,128,129]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 1063382396627932698323048075954540809470 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-2112,-7389,267,6761,8271,3521,-2086]), (1,![2848,5106,-3752,1996,501,1366,-1310]), (1,![-7269,-2210,-9053,1933,2976,-8149,-1706]), (1,![5878,3795,-1963,6821,-4736,-4391,9539])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,10,11,12,15,16,23,34,42,69]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 590295814773940526298 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![-3670,2981,1274,-9725,-3971,-2563,-3465]), (1,![8074,8882,5104,-341,-6942,1560,5563]), (1,![-2697,3282,-8091,243,4945,2068,-7073]), (1,![3744,1186,2612,2280,3399,9310,-2642])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,12,13,17,20,22,36,42,43,48,49]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

theorem check275_1 :
    Thirteen.Loss.Test (select ledger ![67,70,74,75,109,118]) witness275 := by
  decide +kernel

def rows275_1 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_1

def face275 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows275_0 rows275_1) 332956036053603818243743507736049662 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![6389,6968,-2290,7178,-1289,756,3898]), (1,![-3878,2435,-4851,-3084,4872,3309,-8617]), (1,![-6595,-5770,-8436,4270,5656,-6303,-1594]), (1,![779,-3492,66,4549,6525,6979,-2825])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,13,20,36,43,49,67,75,109,118]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 332956036053583748185905438716346364 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![5971,3923,1056,4145,-5278,-3814,8486]), (1,![-7968,-8360,-4705,1569,6587,-3378,-3867]), (1,![620,-510,8632,-7359,-1136,7862,-3332]), (1,![-666,-3797,-1485,5115,5236,3491,-1375])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,13,17,20,22,42,49,50,53]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

def face67 : Ticket ledger :=
  PaidTree.finishCover rows67_0 10700447166901758 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![1343,-211,-3830,6518,1397,-2668,3743]), (1,![-9534,-9822,-2472,724,9261,-51,-8195]), (1,![-330,1206,-8448,6859,647,-7315,4208]), (1,![2672,-1411,2797,3148,3439,6272,-1042])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,10,11,15,17,20,49,53,71]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 2361192811584031985118 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![-4495,-2123,-6818,1423,4200,-2760,-3294]), (1,![6715,3693,-2763,7393,84,1488,4783]), (1,![5838,9006,1947,-4055,-8751,-328,3943]), (1,![762,847,6485,-5181,2392,9488,-7120])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,18,20,36,42,48,49,118]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

def face69 : Ticket ledger :=
  PaidTree.finishCover rows69_0 332306998946228968226800656767518686 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![6074,6151,-4887,3842,2250,7474,-2122]), (1,![-2273,-7676,5912,7398,7843,4777,-382]), (1,![6492,1632,4024,5448,-1327,4077,5907]), (1,![3969,732,4994,889,-5624,-2158,7773])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,9,10,11,15,64,72,74]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 23630279158421935656699 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![1635,-5134,9329,4672,1039,2236,5581]), (1,![3736,6830,-1257,-5376,-8204,-1992,2456]), (1,![9071,4871,-925,6948,128,6215,3878]), (1,![1018,1797,-3239,977,5618,7236,-6909])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,9,10,11,14,15,24,38,64,72,74,78,85,87,92]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 5145514150013924121673518747 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![7532,2191,6050,3425,-343,7895,1897]), (1,![810,-2797,262,7243,7282,5149,-1684]), (1,![-4332,-9341,6354,3719,3039,-1775,3251]), (1,![4878,-292,4787,4684,-6130,-2823,9108])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,9,10,11,14,15,19,21,22,24,38,64,72,74]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 23630279158696837172922 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![-1608,5030,-1828,-6484,-3458,-1654,-4017]), (1,![-3993,-3111,6949,-6386,-5375,-9022,2516]), (1,![8913,5902,4521,-74,-7674,743,5575]), (1,![1411,-5491,5281,4139,-478,-3909,6813])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,10,11,12,13,14,17,19,20,21,22,24,25,36]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

theorem check100_1 :
    Thirteen.Loss.Test (select ledger ![64,65,67,72,73,74,78,90,98,99,102,103,105,106]) witness100 := by
  decide +kernel

def rows100_1 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_1

def face100 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows100_0 rows100_1) 137858241050350167261665765785278 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![5513,9881,-3400,-2807,-5356,571,-302]), (1,![6210,-836,8786,3419,-6034,386,9711]), (1,![-5557,546,-3340,-8888,-5868,-9813,1242]), (1,![349,1152,-228,-1178,652,1787,-2007])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,10,11,12,15,18,19,22,72,74]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 23611832414348231089338 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-6504,-9539,2826,1759,2870,-4442,2190]), (1,![3109,-228,4140,2373,-4464,-1687,6436]), (1,![-6596,2180,-8190,-9147,-2631,-7595,-3852]), (1,![2117,2041,2786,-2746,-8055,-4436,6237])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,10,14,15,20,22,36,43,64,72,73,74]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 33075012133026043840442 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-6504,-2793,-7687,140,9355,2699,-8278]), (1,![-6491,-5980,-695,-2363,-810,-8244,1991]), (1,![2898,-6846,6320,9701,3434,2843,4978]), (1,![-2672,-3088,-670,531,-76,-4078,1640])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,10,12,13,14,20,22,36,43,64,70,72,73,74]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 34255603753743455123386 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-4936,-4596,-1471,-936,9341,4162,-7111]), (1,![-5733,-6188,-956,-637,1150,-6363,2024]), (1,![4090,4815,-3696,8818,3039,4060,-1950]), (1,![-5099,4165,-9122,-4575,1468,-5066,-6442])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,8,9,10,11,13,14,15,36,72,73]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 14167099448677655179192 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-564,-7249,4970,7707,5777,2384,1502]), (1,![-8136,-5409,-2633,-3521,7400,991,-9576]), (1,![-3352,-1396,-8029,3759,1085,-6765,659]), (1,![4712,4025,-1965,3747,3262,6894,-2359])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,14,15,17,20,36,48,64,74,118]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

def face80 : Ticket ledger :=
  PaidTree.finishCover rows80_0 332306998946247876138908861057910778 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![-9713,-8291,-4628,-2521,7177,-3170,-7327]), (1,![-865,-1,-2555,2108,5153,3095,-4569]), (1,![-1314,-5385,4787,-1926,4457,5519,-3628]), (1,![-1771,-1487,-7007,9244,1426,-7062,3498])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,11,13,15,20,36,43]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

def face82 : Ticket ledger :=
  PaidTree.finishCover rows82_0 8864813592568 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![-3558,3328,-7718,-3846,1423,-2570,-9164]), (1,![-5657,-6672,356,2161,7691,-712,-2744]), (1,![-6381,-6611,2275,-584,1199,-9190,1950]), (1,![3819,812,-5924,8953,6111,2896,2158])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,9,10,11,13,14,15,23,24,64,72,74,118,124]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 21599954931504906564966023151516446359 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-2188,-7904,7756,-1043,437,2288,3784]), (1,![873,-4638,-2033,9528,6690,489,4176]), (1,![9478,3984,4316,2549,-4455,8726,5525]), (1,![-2140,333,-4129,1267,5931,4284,-6138])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

theorem check85_1 :
    Thirteen.Loss.Test (select ledger ![36,43,49,64,72,73,74,75,78,82,91,98,99,101,109,112,118,124,133,134]) witness85 := by
  decide +kernel

def rows85_1 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_1

theorem check85_2 :
    Thirteen.Loss.Test (select ledger ![138,140,143]) witness85 := by
  decide +kernel

def rows85_2 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_2

def face85 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows85_0 (PaidTree.union rows85_1 rows85_2)) 12925307030924680587166931737185594580598710 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-9123,-5413,-4873,1458,7344,-6941,-7774]), (1,![2447,2060,-3348,6622,4628,1025,581]), (1,![-3188,2121,-1895,-7315,-4954,-6911,-3914]), (1,![-767,-7869,7837,693,-260,-1723,4885])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,13,15,72,74,75]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 61390764277305387821046 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![6569,5991,2000,-8273,-8801,924,5688]), (1,![6362,3313,1725,3478,348,9132,2654]), (1,![-3159,-2461,-302,300,2773,-19,-3033]), (1,![2523,6859,-9639,4396,3834,3966,-7167])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,9,10,11,13,14,15,72,74,76]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 99169696140262549548743 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![6087,2615,6790,-9441,-9250,-2530,8659]), (1,![5089,5633,-3103,1168,-38,6078,-722]), (1,![-4563,-3887,-260,2141,3246,-1294,-2594]), (1,![-4023,-6804,6646,-2209,-1965,-7412,4211])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,9,10,11,13,14,72,74,76]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

def face91 : Ticket ledger :=
  PaidTree.finishCover rows91_0 99169696140262549515983 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![1465,2017,-2983,2791,4553,6362,-6869]), (1,![7739,7836,-4471,3839,-139,6271,-680]), (1,![2952,5178,-2959,-3788,-4827,-2512,2167]), (1,![5404,2771,7895,-7942,-7478,3720,6902])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,9,10,11,13,14,15,74,76]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 94447329657392904335055 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-14,3950,-958,-7136,-5115,-3966,713]), (1,![7367,967,7569,-2733,-3411,7007,3194]), (1,![-3489,-6882,6314,-4355,-4856,-5927,9032]), (1,![5788,6005,1368,-4754,-6212,82,2767])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,8,9,10,11,12,13,14,15,17,19,23,43,72,74,78]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

theorem check97_1 :
    Thirteen.Loss.Test (select ledger ![98,99]) witness97 := by
  decide +kernel

def rows97_1 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_1

def face97 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows97_0 rows97_1) 950738276014459377924149280686 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![2294,4583,-8679,6551,6481,5388,-9881]), (1,![-6987,-6633,-770,5939,5973,-3101,-369]), (1,![-2815,-4559,3505,823,3289,3516,-1337]), (1,![6159,3762,3426,-4594,-3387,6996,-616])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,10,11,13,14,15,19,21,72,74,90]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 1237963651117794623127875215 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-7013,-409,-733,-6656,-304,-3454,-5812]), (1,![4327,5116,4138,-4795,-9717,-4886,4141]), (1,![-577,5706,-4810,-4490,-1294,2401,-6330]), (1,![-5632,-6408,7692,-3536,-1942,-7642,2994])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,9,10,11,14,19,21,23,24,64,72,74,82,118]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 332306998951088301783568703732338335 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![3964,2586,5236,-3314,-8868,-2236,7585]), (1,![-8356,-6222,3657,-8109,-1290,-4681,-3371]), (1,![-3785,-395,-725,-4344,-4397,-8174,1639]), (1,![308,-7375,7658,2088,574,2498,5327])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,9,11,14,15,21,24,72,78]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

def face104 : Ticket ledger :=
  PaidTree.finishCover rows104_0 306953821386526957816477 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![9096,7049,680,4814,-139,6804,2465]), (1,![2513,-1748,6299,-1362,-7905,-3685,9524]), (1,![-895,6610,-7540,-304,-1293,-5097,-1178]), (1,![3178,-1878,-1724,8651,5982,3756,1339])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,11,13,14,15,17,21,22,24,25,67,72,77,78,90]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

theorem check151_1 :
    Thirteen.Loss.Test (select ledger ![99,102,103,105]) witness151 := by
  decide +kernel

def rows151_1 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_1

def face151 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows151_0 rows151_1) 56411690108412616537823510719164 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-4618,-6422,-3903,4817,6624,-2274,-1722]), (1,![1472,2486,-908,-25,-6795,-7199,8108]), (1,![3754,-3974,8021,2430,-664,4259,5167]), (1,![-7898,-6062,4423,-8417,-3078,-4984,-2136])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,9,11,14,15,17,21,22,24,25,32,78,90,99,102,106]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 86835304357904454286460714142364 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
