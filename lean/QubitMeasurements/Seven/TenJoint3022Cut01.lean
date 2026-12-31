import QubitMeasurements.Seven.TenJoint3022Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness66 : List (Row 7) := [(1,![3907,1347,-7657,3238,-7742,6392,-4197]), (1,![-4017,-8437,1735,-2188,4520,-6687,-5526]), (1,![2530,-4885,-2109,-2472,-3350,-2247,-4750]), (1,![-7884,-1762,-5821,8865,2893,3055,-5408])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,10,11,12,13,14,15,16,17,18,31,38,41]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

theorem check66_1 :
    Thirteen.Loss.Test (select ledger ![49,65]) witness66 := by
  decide +kernel

def rows66_1 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_1

def face66 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows66_0 rows66_1) 36894053573421694431 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-7198,-2789,-302,4142,8762,3193,-5732]), (1,![-3436,-5322,9628,-4796,432,-9013,2743]), (1,![4141,-2272,1441,-6797,-616,2397,-4477]), (1,![-4382,-7662,2257,-3688,4755,-1668,-6288])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,27,29,31,38]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

theorem check74_1 :
    Thirteen.Loss.Test (select ledger ![41,59,66,67]) witness74 := by
  decide +kernel

def rows74_1 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_1

def face74 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows74_0 rows74_1) 221937392113538301818 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![2422,-247,-2998,-2643,3177,8018,-8258]), (1,![815,8585,-9026,8588,-1944,5959,2847]), (1,![-7545,-4569,-1194,2433,7956,-289,-4398]), (1,![6042,2309,2843,-3647,-4774,294,2076])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,31,38,41,60]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

theorem check57_1 :
    Thirteen.Loss.Test (select ledger ![64]) witness57 := by
  decide +kernel

def rows57_1 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_1

def face57 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows57_0 rows57_1) 19599668054365568889 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![3139,1147,766,-2461,-1521,703,396]), (1,![-5366,-8622,6283,-3182,8325,-1055,-7236]), (1,![447,-4923,6862,-5598,2236,-8106,3404]), (1,![7817,254,3577,-7241,-4830,-5714,5989])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,10,11,13,14,15,16,17,18,31,38,41]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 2476049165695 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![8569,2353,-691,-4082,-8427,-1722,4837]), (1,![2402,5575,-9526,6214,917,9416,-3170]), (1,![-411,5227,-2667,6122,120,2878,3501]), (1,![-4538,-6002,1273,-2684,5299,-218,-7366])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,11,12,13,14,15,16,17,18,27,31,38,60,64]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 19599665855476530042 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![4859,-660,8296,-9403,370,-4100,4760]), (1,![-8616,-8892,4619,44,9052,-3021,-5718]), (1,![-992,4520,-1498,3221,2756,8455,-6382]), (1,![1060,-144,-2750,1076,-3209,-1595,1970])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,11,12,13,14,15,16,17,18,31,60,64]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 19599665580464404863 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![7215,4543,1463,-2341,-4642,829,4573]), (1,![2926,-3581,6956,-7744,-3303,-9397,6358]), (1,![-2338,-134,9,1420,1802,457,-658]), (1,![5820,8153,-7031,5700,-8016,3280,6180])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,11,12,13,14,15,16,17,18,38,60,64,66]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 93386642148033034622 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![-3513,1127,-4262,5589,2626,3822,-3558]), (1,![-5185,-6748,4280,-2477,7313,-8027,357]), (1,![-7537,-1863,-6369,7905,6057,2728,-6888]), (1,![1991,7045,4780,277,1700,3668,6298])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,11,12,13,14,15,16,17,18,31,64,66,67]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 239807672960372177369 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![-3271,-4016,6990,-4079,8113,-7640,1422]), (1,![-4296,1978,1311,2862,4722,-166,2917]), (1,![-4216,3793,-5075,7603,299,6139,-326]), (1,![-7283,-8095,-4862,4163,3429,-1968,-9451])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,11,12,13,14,15,16,17,18,31,38,49,64,65]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 55340795448107989469 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![1678,-3679,1626,-5843,3184,4284,-6077]), (1,![3047,7165,-6152,5450,-4823,4185,3403]), (1,![5649,4635,7708,-4084,-7066,-4517,7062]), (1,![-7480,-3688,225,4409,4078,-6610,1253])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,12,13,14,15,16,17,18,29,31,38,39,51,60]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

theorem check67_1 :
    Thirteen.Loss.Test (select ledger ![61,64]) witness67 := by
  decide +kernel

def rows67_1 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_1

def face67 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows67_0 rows67_1) 21907761214662374265 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![-646,-1163,-374,-1200,5742,5902,-5507]), (1,![2567,-5160,-8250,-2505,-5222,1224,-5126]), (1,![8933,7270,3898,-9120,-2739,6940,476]), (1,![3630,4373,4070,-3013,-5675,-3931,6565])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,12,13,14,15,16,17,18,29,31,51,64,66,72]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

def face68 : Ticket ledger :=
  PaidTree.finishCover rows68_0 4814602455040691532281 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![-8375,-7017,-4788,2982,5040,-5830,-2480]), (1,![2856,-1816,-3623,-5088,4358,7584,-6630]), (1,![-3203,-6544,-5976,-2556,4803,1720,-7050]), (1,![-3378,2147,-5310,7658,5666,2346,393])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,12,13,14,15,16,17,29,31,51,64]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

def face69 : Ticket ledger :=
  PaidTree.finishCover rows69_0 18448995876207850489 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![-3180,4454,3916,2021,5920,2619,2671]), (1,![-7466,6691,-4535,8937,4301,7118,2179]), (1,![-5806,-5587,-6825,2686,4704,6395,-9010]), (1,![-285,-2040,4142,-2920,4919,1180,-2615])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,11,13,14,15,16,17,18,29,31,49,51,57]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

theorem check70_1 :
    Thirteen.Loss.Test (select ledger ![64,66]) witness70 := by
  decide +kernel

def rows70_1 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_1

def face70 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows70_0 rows70_1) 92380650309075594233 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-7501,-7257,-1815,1316,8079,-4755,-4767]), (1,![817,319,9786,-4553,1102,-8120,5404]), (1,![6530,-1454,880,-7324,-5447,2914,-3357]), (1,![-624,-6714,-337,-4885,1951,-1712,-6063])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,12,13,14,15,16,17,18,29,31,51,64]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 18448995876208112601 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-4654,-9603,-2572,-2616,6893,336,-8704]), (1,![1613,-610,5068,-4448,5236,7310,-4375]), (1,![-5665,-2162,-8225,6822,2955,-1295,-1144]), (1,![-6604,-1640,146,5177,4038,-6688,1939])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,12,13,14,15,16,17,18,29,31,51,64]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 18448995876208112625 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![1451,-861,-9050,3345,62,6943,-6350]), (1,![-6761,-3221,-2084,7046,844,-5901,1915]), (1,![-1255,6194,2404,6099,3363,3976,2267]), (1,![7111,7105,-2817,1385,-9378,-1065,7130])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,12,13,14,15,16,17,18,31,51,61,66,67,68,70]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![71]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 4060591791027276738938 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-9494,2190,6205,5603,9073,362,1239]), (1,![-1299,-8798,-3219,-2787,2206,2588,-8095]), (1,![-2791,3994,-5136,6918,3422,7903,-4220]), (1,![584,-1345,4972,-3598,-1033,-5539,3883])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,13,14,15,16,17,18,29,31,51,66,72]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 4796155710966981976570 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![9128,4324,-2556,-5530,-8566,-274,4810]), (1,![-2774,4479,4441,6679,77,-3778,8361]), (1,![-336,458,-4077,4483,531,3202,-2628]), (1,![2972,7811,7555,-2158,5128,8681,-176])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,12,13,14,15,16,17,18,24,29,31,51,61,63,64]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

theorem check78_1 :
    Thirteen.Loss.Test (select ledger ![66,72]) witness78 := by
  decide +kernel

def rows78_1 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_1

def face78 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows78_0 rows78_1) 4826131670086776779250 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-6176,-402,324,8463,6212,1373,-1484]), (1,![-4763,1080,9595,1004,4584,-3159,3548]), (1,![-6072,-9910,-2619,-3575,2570,-4229,-5509]), (1,![1505,-644,-963,-3814,5809,8379,-7404])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,12,13,14,15,16,17,29,31,51,59,66,72]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 4796732171719285142522 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-4204,-2363,-5238,6436,3326,3031,-4990]), (1,![-2150,-6247,830,-7221,5663,2500,-8518]), (1,![5485,7330,2683,232,1977,9189,-244]), (1,![6898,-1274,-8040,-2519,-7274,294,-1566])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,12,13,14,15,16,17,24,29,51,63,66]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

def face80 : Ticket ledger :=
  PaidTree.finishCover rows80_0 83012600132060574706 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-315,6273,9694,202,6863,5368,784]), (1,![-6643,-6588,-228,558,6222,-458,-6092]), (1,![-948,-3816,-1255,-1567,-3622,-5994,2294]), (1,![7395,-1572,-2077,-9856,-975,5908,-7541])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,9,12,13,14,15,16,17,24,29,31,51,63,66]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 83012600134208058338 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![3065,5459,1387,360,-1093,4276,3023]), (1,![-3028,-8334,-3146,-1720,123,-5491,-5763]), (1,![8780,-813,-1153,-9223,-9486,-614,-513]), (1,![2074,199,-9317,3436,-2959,7152,-7573])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,12,13,14,15,16,17,18,29,31,41,50,51,56,61]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

theorem check83_1 :
    Thirteen.Loss.Test (select ledger ![64,66]) witness83 := by
  decide +kernel

def rows83_1 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_1

def face83 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows83_0 rows83_1) 94615000873228038618 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![-7632,-3635,-4026,8451,213,-7256,2651]), (1,![2653,-1273,2269,-4176,-3999,-4445,2400]), (1,![-2502,-1041,8530,-3332,5678,-4599,2742]), (1,![-5331,-9168,-2417,-42,7190,2531,-8926])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,12,13,14,15,16,17,18,31,51,60,64]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 19601917380278088185 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![2228,907,-6882,2572,-1267,8095,-4980]), (1,![-933,-4173,4189,-5491,5716,4552,-6485]), (1,![348,-1418,5897,-5661,1275,-3163,1105]), (1,![-9696,-8928,-528,5581,8004,-1924,-5646])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,12,13,14,15,16,17,18,31,39,60,61,68,71]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 2659789911679899791738 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-6254,-6453,-6384,9015,2853,40,-5408]), (1,![2039,-4784,-3955,-4248,-256,3355,-7021]), (1,![-4790,251,5531,799,9382,4440,-3828]), (1,![-5809,-5948,3601,-31,1933,-8306,2600])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,12,13,14,15,16,17,18,29,31,39,61,64,68]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

theorem check86_1 :
    Thirteen.Loss.Test (select ledger ![70]) witness86 := by
  decide +kernel

def rows86_1 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_1

def face86 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows86_0 rows86_1) 1496492113532128063994 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-5571,1826,2845,7863,-345,-8490,7680]), (1,![4666,6428,6186,-3146,-2313,1251,3971]), (1,![3050,5981,-6699,5087,-2845,4696,1101]), (1,![6152,4420,-2953,-1537,-9295,-2063,4899])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,12,13,14,15,16,17,18,31,38,51,60,69]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 591450983940152095098 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![-2426,877,1072,2345,6472,5581,-3665]), (1,![-1528,-3920,-6806,551,3568,5379,-7865]), (1,![-9576,-5991,3682,3194,6262,-6078,-550]), (1,![-193,-6923,6240,-9163,2474,-1712,-4936])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,12,13,14,15,16,17,18,31,60,67,68,71]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 2805058020710606696826 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-6756,-5067,-370,5008,7924,5340,-8299]), (1,![-2672,-893,5951,-2870,2364,-6794,4416]), (1,![1679,4455,7988,-7646,3325,2127,2111]), (1,![6660,7324,-771,-2861,-4530,4557,2671])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,12,13,14,15,16,17,18,21,31,41,61,64]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 20752589284096602619 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-5948,-9106,-3441,4612,2557,-4542,-5042]), (1,![-5043,-2735,8458,-1649,7877,-5472,3461]), (1,![-3593,2918,-3800,6710,382,343,3054]), (1,![5123,-1018,1466,-5563,-5588,-7019,7296])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,8,12,13,14,15,16,17,18,31,39,60,61,64]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 21905509139433910619 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-1095,1214,-6309,9432,2110,8884,-7238]), (1,![1903,1188,417,-1090,742,2404,-1110]), (1,![2690,7973,6751,-2004,2648,3891,4172]), (1,![-9376,-5789,3797,-2409,9378,-348,-5378])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,41,49,64]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

def face96 : Ticket ledger :=
  PaidTree.finishCover rows96_0 18447309222686749182 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![498,-5835,1822,-7343,-3281,-8865,1754]), (1,![-6432,-2478,7371,-3294,8841,714,-2750]), (1,![-6105,2077,3027,5723,1656,-4227,5134]), (1,![-4590,-7447,-5757,1564,2878,1731,-7935])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,13,14,15,16,17,18,29,38,49,55,66]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 73823568317225886714 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![-1840,-4240,1124,-3316,5468,4592,-7291]), (1,![-9435,-7563,2676,-539,7808,-2951,-4917]), (1,![2742,-2879,7481,-9367,-1132,-8357,3344]), (1,![205,-4061,-5963,967,-2797,-569,-3383])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,13,14,15,16,17,18,29,38,41,49,51,55,61]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

theorem check104_1 :
    Thirteen.Loss.Test (select ledger ![66,67,70]) witness104 := by
  decide +kernel

def rows104_1 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_1

def face104 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows104_0 rows104_1) 1404297238632364237182 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![8254,2148,-1426,-2697,-8815,-5158,7100]), (1,![5587,7268,809,269,-3677,2072,5754]), (1,![562,-4767,9862,-9369,2893,-8118,2599]), (1,![537,4450,155,2202,-606,1779,3112])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,13,14,15,16,17,18,21,38,41,61,64,66,67]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

theorem check105_1 :
    Thirteen.Loss.Test (select ledger ![70]) witness105 := by
  decide +kernel

def rows105_1 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_1

def face105 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows105_0 rows105_1) 1422705139158752944510 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![-5771,-3591,-7139,7292,2421,6107,-6571]), (1,![-50,3366,3996,-373,940,-3891,5190]), (1,![-7661,-7722,-4290,4835,906,-6535,-2846]), (1,![2825,4011,-3822,4823,-9612,-2199,4662])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,13,14,15,16,17,18,21,41,50,51,56,61]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

theorem check111_1 :
    Thirteen.Loss.Test (select ledger ![64,66,67]) witness111 := by
  decide +kernel

def rows111_1 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_1

def face111 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows111_0 rows111_1) 242188953460222190077 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![5225,2171,-7478,2845,-6009,2927,-664]), (1,![-275,-7906,-4267,-3214,137,174,-8356]), (1,![671,5174,4085,-518,6241,9490,-4040]), (1,![8493,2442,3024,-9015,-4988,-1138,3657])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,13,14,15,16,17,18,41,50,51,56,64,66]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 92309157861329986034 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-4887,-4323,100,-1447,5919,2961,-7981]), (1,![-7156,-6580,2572,-5332,4155,-5141,-3650]), (1,![-4000,-4071,-8177,7656,-1083,-496,-4599]), (1,![-2977,4626,5145,3289,6818,8033,-1338])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,11,12,13,14,15,16,17,18,27,41,50,51,52]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

theorem check107_1 :
    Thirteen.Loss.Test (select ledger ![65,66]) witness107 := by
  decide +kernel

def rows107_1 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_1

def face107 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows107_0 rows107_1) 110688347940763204086 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-5864,-7118,554,-290,4410,-1885,-4671]), (1,![7711,1438,-2438,-2360,-7757,-3347,4538]), (1,![-202,-6793,-4491,1013,-4268,-6079,-400]), (1,![-2406,-981,-8555,9652,-1369,6942,-7565])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,13,14,15,16,17,18,21,41,50,61,62,64]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 25365401200283345406 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![1318,890,8104,-8901,2667,-6272,6498]), (1,![-9794,-669,1211,4028,8270,5303,-5405]), (1,![1070,942,-1728,2004,-3454,-2487,3105]), (1,![-1078,-9890,-5460,716,-3538,-5131,-4347])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,13,14,15,16,17,18,50,51,61,62,64]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 25367650801071677950 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![5876,7761,-290,1185,-4840,1117,6999]), (1,![-4769,4189,2669,3525,7437,9456,-3957]), (1,![-395,3672,9197,-6709,4454,-2299,5801]), (1,![-6522,-2948,-2859,6412,1182,-2005,-1296])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,13,14,15,16,17,18,41,50,51,61,62,64]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 25367653000094933494 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![-2417,-2619,-6604,4825,93,6210,-5751]), (1,![-5756,-9119,5413,-2938,9275,1684,-7808]), (1,![4503,2815,-2915,-801,-2956,7472,-2434]), (1,![6381,-1422,4306,-8210,-2277,-1652,6])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,13,14,15,16,17,18,38,41,51,67]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 147576206863391777151 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![-8997,-862,-54,7957,8312,6361,-7072]), (1,![-2352,-4789,4420,-2286,2505,-7514,2920]), (1,![-3604,-7994,-4029,3758,644,-1590,-5898]), (1,![699,-3519,-8011,4159,-4917,-712,-2576])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,13,14,15,16,17,18,21,41,61,64,67]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 168326541871625527675 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![1675,-3516,8240,-6435,-7668,-8522,3881]), (1,![937,6268,1272,6143,-3580,557,6674]), (1,![4511,5747,4399,1833,-4984,271,6343]), (1,![-8708,-3904,-3315,4173,961,-5185,345])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,11,12,13,14,15,16,17,28,49,53,64]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 18456314223186410489 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![100,1012,-6864,8669,-1065,4679,-2463]), (1,![-3032,-8154,-6658,-2357,-2953,-7400,-3754]), (1,![-7751,-4049,1016,-794,8438,4453,-8311]), (1,![5538,4006,-2738,4316,-4350,1865,3275])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,11,12,13,14,15,16,17,27,49,50,52,54]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

theorem check119_1 :
    Thirteen.Loss.Test (select ledger ![66]) witness119 := by
  decide +kernel

def rows119_1 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_1

def face119 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows119_0 rows119_1) 73811183142969801718 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![3356,-3276,-9163,-4851,-1936,2578,-5909]), (1,![7026,3141,140,-4278,-9698,-4584,7626]), (1,![6144,8638,-1989,6830,372,8505,1282]), (1,![-1253,2185,3467,3392,1372,45,2286])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,11,12,13,14,15,16,17,27,31,64]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 18446744075991514106 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![7497,4607,-5974,3030,-2719,7411,-1801]), (1,![-3924,-3720,669,-431,7839,5425,-8554]), (1,![1539,-7382,-7976,-7672,-4486,-3875,-4103]), (1,![5096,3224,453,-5612,-3307,764,2591])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,12,13,14,15,16,17,24,27,29,31,66]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 73786976297673815026 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![7117,-7844,3878,-9474,-452,-5306,-2755]), (1,![-1474,-5230,-6859,3084,-1222,5754,-8099]), (1,![-5060,-1642,2020,-77,6770,5659,-5137]), (1,![4641,-2896,-5812,817,-7240,-2580,-604])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,9,11,13,14,15,16,17,18,31,49]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

def face123 : Ticket ledger :=
  PaidTree.finishCover rows123_0 562952101424127 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![2492,-707,2557,-3562,-601,-2757,2840]), (1,![3617,810,5818,-6281,402,-3322,5226]), (1,![7343,-2717,1620,-6904,-5235,-7568,6862]), (1,![-5174,9562,7549,378,8488,4898,4153])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,11,13,14,15,16,17,18,21,31,57,64]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 18590859263935506939 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![-4539,7761,1324,4987,4237,4498,2213]), (1,![4862,-138,8626,-7901,1091,-5718,5137]), (1,![-5287,4441,3214,2460,7635,4654,-651]), (1,![5273,4458,3644,-2571,-4750,-5014,8256])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,11,13,14,15,16,17,18,21,57,64,66]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 92377835556626229753 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
