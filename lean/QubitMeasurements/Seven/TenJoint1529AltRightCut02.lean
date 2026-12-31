import QubitMeasurements.Seven.TenJoint1529AltRightBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness337 : List (Row 7) := [(1,![-8565,320,140,295,7132,-5809,615]), (1,![-4405,-7621,2203,3634,-4683,-1975,-716]), (1,![-882,-5609,6793,-9087,1350,2829,-5788]), (1,![-2537,-3214,-6997,2029,-5036,7371,-8098])]

theorem check337_0 :
    Thirteen.Loss.Test (select ledger ![43,45,46,47,48,50,52,58,64,70,73,74,81,83,85,103,104,109,116,122]) witness337 := by
  decide +kernel

def rows337_0 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_0

theorem check337_1 :
    Thirteen.Loss.Test (select ledger ![123,152]) witness337 := by
  decide +kernel

def rows337_1 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_1

def face337 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows337_0 rows337_1) 5708990786858331684161218343614828314770800640 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-1885,5628,-5854,-1916,5489,2067,-3925]), (1,![-3540,-3007,4309,1861,3330,-9392,4257]), (1,![8805,6688,4684,-2014,-4623,2710,7796]), (1,![2522,3813,5020,-9423,6115,398,-2384])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,42,44,45,46,48,49,51,55,61,68,69,71,77,83,101]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 2535311026227715224402657302528 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![-6286,1505,-4022,-3130,7456,-1787,-8513]), (1,![-7413,-8421,-708,3106,1148,-5352,-2992]), (1,![-1393,-176,-7910,5141,-3301,7406,-4288]), (1,![-1891,-5173,-4552,7356,-5672,3645,-406])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,42,43,44,45,46,48,49,51,61,68,69,101]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

def face175 : Ticket ledger :=
  PaidTree.finishCover rows175_0 2535301201344211594104864266240 (by decide +kernel)

def witness195 : List (Row 7) := [(1,![-7912,-8772,-1745,896,3188,-1929,-6467]), (1,![-1155,-1855,5717,2764,928,-9515,6488]), (1,![154,1516,1851,-8375,6820,560,-3832]), (1,![-6001,4158,-7799,4625,6515,-2327,-1174])]

theorem check195_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,44,45,46,47,48,49,51,52,55,58,63,64,65,68,69,70]) witness195 := by
  decide +kernel

def rows195_0 : PaidTree.Certified ledger witness195 :=
  PaidTree.certify check195_0

theorem check195_1 :
    Thirteen.Loss.Test (select ledger ![71,73,74,77,81,82,83,116,119,120,123,134]) witness195 := by
  decide +kernel

def rows195_1 : PaidTree.Certified ledger witness195 :=
  PaidTree.certify check195_1

def face195 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows195_0 rows195_1) 21790782225649772028594132789330668712960 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![-2840,-940,-3444,-5015,5006,3228,-8383]), (1,![-7918,-1010,-5011,2052,7788,-6194,-3743]), (1,![3273,2538,7494,-5934,2374,-4146,3797]), (1,![-4301,-9573,2617,5950,-2938,-5832,1129])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,42,44,45,46,48,51,52,55,63,65,67,68,69,71,73]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

theorem check296_1 :
    Thirteen.Loss.Test (select ledger ![83,119]) witness296 := by
  decide +kernel

def rows296_1 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_1

def face296 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows296_0 rows296_1) 664613997902142228102749264445209600 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![-2515,-6055,-3025,1013,-1687,3680,-5193]), (1,![6272,642,8073,-6527,-2908,1851,2040]), (1,![-5210,-7916,2882,5678,199,-9107,2672]), (1,![5213,489,4166,4910,-9415,277,7856])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,44,45,46,47,48,51,65,68,71,83]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

def face178 : Ticket ledger :=
  PaidTree.finishCover rows178_0 9674099784348952573279232 (by decide +kernel)

def witness194 : List (Row 7) := [(1,![5244,5724,-2811,-3031,-1179,8284,-1704]), (1,![1650,2378,5059,-8159,5681,-4020,640]), (1,![-7232,3788,-8067,2335,7812,-1494,-4386]), (1,![4179,6871,1186,4332,-2300,-3600,8800])]

theorem check194_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,44,45,46,48,49,51,52,58,59,63,69,73,119]) witness194 := by
  decide +kernel

def rows194_0 : PaidTree.Certified ledger witness194 :=
  PaidTree.certify check194_0

def face194 : Ticket ledger :=
  PaidTree.finishCover rows194_0 664613997892467981576465763119690752 (by decide +kernel)

def witness196 : List (Row 7) := [(1,![-5700,3319,-7023,5384,4775,-3202,-756]), (1,![5407,3420,-2083,3426,-6862,6892,2798]), (1,![-3140,109,-6555,-3460,4226,6404,-9313]), (1,![-5329,-8790,-1830,6876,-3498,-1100,-2203])]

theorem check196_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,44,45,46,48,51,52,59,63,73,119]) witness196 := by
  decide +kernel

def rows196_0 : PaidTree.Certified ledger witness196 :=
  PaidTree.certify check196_0

def face196 : Ticket ledger :=
  PaidTree.finishCover rows196_0 664613997892467390991862078308908032 (by decide +kernel)

def witness197 : List (Row 7) := [(1,![3161,653,4234,2269,-3770,-4849,6714]), (1,![-1724,-1384,2283,5610,-341,-7446,4875]), (1,![8558,-663,6855,-6082,-9220,2434,3917]), (1,![-3711,-9859,5463,-5135,797,-3887,-3973])]

theorem check197_0 :
    Thirteen.Loss.Test (select ledger ![10,13,14,41,44,45,46,47,48,49,51,63,69,70,74,119]) witness197 := by
  decide +kernel

def rows197_0 : PaidTree.Certified ledger witness197 :=
  PaidTree.certify check197_0

def face197 : Ticket ledger :=
  PaidTree.finishCover rows197_0 664613997892478606032000428250522624 (by decide +kernel)

def witness198 : List (Row 7) := [(1,![3747,-5409,9676,-5335,-4596,-5719,4740]), (1,![6040,-1846,2296,-742,-8344,7023,1006]), (1,![-3310,-5748,-439,-7598,2910,3402,-8135]), (1,![6205,5854,939,-3637,-876,2525,3213])]

theorem check198_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,41,44,45,46,48,49,51,63,69,70,74,119]) witness198 := by
  decide +kernel

def rows198_0 : PaidTree.Certified ledger witness198 :=
  PaidTree.certify check198_0

def face198 : Ticket ledger :=
  PaidTree.finishCover rows198_0 664613997892478606031859690762171392 (by decide +kernel)

def witness202 : List (Row 7) := [(1,![-7390,-5969,-2204,8233,-13,-4260,-2155]), (1,![-4605,2271,-736,-2422,8419,-7143,-495]), (1,![2218,-6695,9011,-3517,-4535,-3248,2514]), (1,![-4387,-3792,-3657,-3737,2920,4502,-9422])]

theorem check202_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,41,44,45,46,48,51,58,59,63,64,65,69,70,73,74]) witness202 := by
  decide +kernel

def rows202_0 : PaidTree.Certified ledger witness202 :=
  PaidTree.certify check202_0

theorem check202_1 :
    Thirteen.Loss.Test (select ledger ![119,120,121,154]) witness202 := by
  decide +kernel

def rows202_1 : PaidTree.Certified ledger witness202 :=
  PaidTree.certify check202_1

def face202 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows202_0 rows202_1) 22835963087947656082179811236872529192647949312 (by decide +kernel)

def witness673 : List (Row 7) := [(1,![3639,6649,-3279,5977,-312,-2372,6177]), (1,![5548,7150,-8464,535,-60,9648,-2058]), (1,![5445,-2133,3973,5723,-7733,-207,5914]), (1,![5129,-296,1343,5588,-6331,1106,4755])]

theorem check673_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,41,45,46,47,48,49,50,51,58,59,63,64,69,70,73,74]) witness673 := by
  decide +kernel

def rows673_0 : PaidTree.Certified ledger witness673 :=
  PaidTree.certify check673_0

theorem check673_1 :
    Thirteen.Loss.Test (select ledger ![81,83,87,102,103,118,119,120,121,128,129,134,136,137,138,142,144,146,154,156]) witness673 := by
  decide +kernel

def rows673_1 : PaidTree.Certified ledger witness673 :=
  PaidTree.certify check673_1

theorem check673_2 :
    Thirteen.Loss.Test (select ledger ![162,164,169,170,192,196,234,241,242,244,248,251,252,254,255,256,283,287,288,289]) witness673 := by
  decide +kernel

def rows673_2 : PaidTree.Certified ledger witness673 :=
  PaidTree.certify check673_2

theorem check673_3 :
    Thirteen.Loss.Test (select ledger ![290,291,292,294,300,313,325,352,359]) witness673 := by
  decide +kernel

def rows673_3 : PaidTree.Certified ledger witness673 :=
  PaidTree.certify check673_3

def face673 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows673_0 rows673_1) (PaidTree.union rows673_2 rows673_3)) 1183445285919245174623916723485508766458006996020093876667234519162277101961682059884171254751751021866808320 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![4566,7561,-1654,6369,-2796,-654,6970]), (1,![-3507,5781,-7865,-631,7956,2467,-4457]), (1,![-2066,2049,2493,1760,4466,-9276,4880]), (1,![-7910,-2280,-5402,7478,2985,-2723,-2778])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,41,44,45,46,47,48,51,55,58,63,69,70,73,74,120,128]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

theorem check201_1 :
    Thirteen.Loss.Test (select ledger ![154]) witness201 := by
  decide +kernel

def rows201_1 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_1

def face201 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows201_0 rows201_1) 22835963424906953013655984962107095534790538240 (by decide +kernel)

def witness205 : List (Row 7) := [(1,![-6477,3746,-8974,1728,9306,17,-5181]), (1,![-5001,-8213,-695,-1741,43,2174,-7998]), (1,![-5200,-4132,2863,4985,2510,-9740,2876]), (1,![-2445,-1192,-3280,8313,-2661,-622,948])]

theorem check205_0 :
    Thirteen.Loss.Test (select ledger ![10,13,14,41,44,45,46,47,48,51,55,63,70,73,120,121]) witness205 := by
  decide +kernel

def rows205_0 : PaidTree.Certified ledger witness205 :=
  PaidTree.certify check205_0

def face205 : Ticket ledger :=
  PaidTree.finishCover rows205_0 3987683987354758253298207828020847616 (by decide +kernel)

def witness206 : List (Row 7) := [(1,![-1691,36,3065,-5997,5283,-5431,-260]), (1,![-2319,2679,-76,6675,1841,-7922,5702]), (1,![-9577,-4406,-6576,3902,5037,-1084,-7960]), (1,![124,-8566,6880,2057,-6580,-2557,2006])]

theorem check206_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,41,44,45,46,48,51,55,63,64,65,69,70,73,120,121]) witness206 := by
  decide +kernel

def rows206_0 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_0

theorem check206_1 :
    Thirteen.Loss.Test (select ledger ![154]) witness206 := by
  decide +kernel

def rows206_1 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_1

def face206 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows206_0 rows206_1) 22835963087283042084287334410126031852490750976 (by decide +kernel)

def witness251 : List (Row 7) := [(1,![-4191,-1919,7175,-5514,8289,-7058,2229]), (1,![2971,6982,-2244,-1111,4551,333,1612]), (1,![-5502,5197,-6078,7717,3171,-4572,3435]), (1,![6582,4532,2553,2965,-717,-5400,8978])]

theorem check251_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,9,17,45,46,47,48,49,50,51,52,58,64,69,70,72]) witness251 := by
  decide +kernel

def rows251_0 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_0

theorem check251_1 :
    Thirteen.Loss.Test (select ledger ![73,74,81,82,83,96,116,120,123,124,126,128,129,134,426,427,428,429,431,432]) witness251 := by
  decide +kernel

def rows251_1 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_1

theorem check251_2 :
    Thirteen.Loss.Test (select ledger ![433,435,437,438,440,441,442]) witness251 := by
  decide +kernel

def rows251_2 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_2

def face251 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows251_0 (PaidTree.union rows251_1 rows251_2)) 21069343713768189567007645734416784119682020558463619166184526178116718904183211257879325513607892448190601441389319184319400370111460 (by decide +kernel)

def witness215 : List (Row 7) := [(1,![2816,6657,4003,-2031,7384,-6006,6527]), (1,![7251,-2709,3759,-7338,-2944,6662,-4576]), (1,![-186,-4960,8350,-5495,4304,-4294,1145]), (1,![-6280,-4870,325,-3437,4274,1041,-5927])]

theorem check215_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,49,52,56,64,70,83,96,103,116,123]) witness215 := by
  decide +kernel

def rows215_0 : PaidTree.Certified ledger witness215 :=
  PaidTree.certify check215_0

def face215 : Ticket ledger :=
  PaidTree.finishCover rows215_0 10716910936458521171059445316584472576 (by decide +kernel)

def witness217 : List (Row 7) := [(1,![-6754,1736,-8011,7536,-1721,1426,-1839]), (1,![-634,866,4649,78,5824,-8449,6158]), (1,![-7290,-5083,1669,-3872,6073,-925,-4685]), (1,![-901,8389,-3379,5309,5119,-5069,6060])]

theorem check217_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,49,56,58,64,70,74,81,83,96,103,116,123,124,135,142]) witness217 := by
  decide +kernel

def rows217_0 : PaidTree.Certified ledger witness217 :=
  PaidTree.certify check217_0

def face217 : Ticket ledger :=
  PaidTree.finishCover rows217_0 5618774427157404928319120427159151232155648 (by decide +kernel)

def witness234 : List (Row 7) := [(1,![2224,5313,5001,-3374,8229,-6362,6114]), (1,![-737,8045,-8128,9244,-1000,-2312,4481]), (1,![-2264,1604,2660,1770,3774,-7195,5848]), (1,![-9453,-2113,-1352,96,4126,-1547,-2883])]

theorem check234_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,49,50,56,58,64,70,74,83,96,123,124,126,129,133]) witness234 := by
  decide +kernel

def rows234_0 : PaidTree.Certified ledger witness234 :=
  PaidTree.certify check234_0

def face234 : Ticket ledger :=
  PaidTree.finishCover rows234_0 11686572539020218208579959747059250102272 (by decide +kernel)

def witness222 : List (Row 7) := [(1,![2045,9186,-2029,6807,1745,-5028,7234]), (1,![8007,-376,5621,926,-9442,630,6102]), (1,![3095,-3355,7946,-6372,-1145,-4547,2754]), (1,![4701,2050,-1061,-3491,-2544,7323,-1679])]

theorem check222_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,8,9,10,12,13,14,17,41,44,45,46,47,48,49,51,58]) witness222 := by
  decide +kernel

def rows222_0 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_0

theorem check222_1 :
    Thirteen.Loss.Test (select ledger ![64,69,70,74,120,128,129,134,137,411,425,426,427,429,432,433,435,436,438,440]) witness222 := by
  decide +kernel

def rows222_1 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_1

theorem check222_2 :
    Thirteen.Loss.Test (select ledger ![444,445,447]) witness222 := by
  decide +kernel

def rows222_2 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_2

def face222 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows222_0 (PaidTree.union rows222_1 rows222_2)) 503552081350300525363757267587403892854172223390927963681738791131058362074455512274842882589787922910938111539117879585230458884093928 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![6178,-6379,6303,-5892,-8657,4719,-109]), (1,![2353,2016,-3487,4665,-3678,5801,-366]), (1,![7359,6332,2281,4526,-3045,-4482,9657]), (1,![-1455,3890,-6549,4797,1494,4895,-2566])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,41,44,45,46,48,49,51,58,69,70,74,118,120,128]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

def face223 : Ticket ledger :=
  PaidTree.finishCover rows223_0 341943901915669628965149180757037576192 (by decide +kernel)

def witness225 : List (Row 7) := [(1,![7219,2594,-1833,3087,-6739,5906,1513]), (1,![3868,2862,2893,-1594,1057,-3477,4695]), (1,![4943,-7031,9377,-6783,-7181,-519,1650]), (1,![2911,5969,566,6473,1370,-7262,8540])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![13,14,41,45,46,47,48,51,58,69,70,74,116,118,127,128,129]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

def face225 : Ticket ledger :=
  PaidTree.finishCover rows225_0 1191403667971967428992737940412794167296 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![4662,-418,1833,-4316,-3022,3848,-632]), (1,![-4156,-8599,820,-6363,-2231,6373,-9099]), (1,![-7800,2970,-6039,2268,9037,-1308,-3368]), (1,![-381,-4128,7712,-5977,2050,-6546,2334])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![13,14,41,44,45,46,47,48,51,58,69,70,74,116,127,128,129]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

def face226 : Ticket ledger :=
  PaidTree.finishCover rows226_0 1191071360973021200024512006239910125568 (by decide +kernel)

def witness228 : List (Row 7) := [(1,![2728,-2169,8072,-8274,2765,-5592,3149]), (1,![-2791,6847,-5840,3367,5716,-845,214]), (1,![7700,6239,643,4397,-2635,-3217,9160]), (1,![5046,-3078,542,-924,-7260,7592,-2474])]

theorem check228_0 :
    Thirteen.Loss.Test (select ledger ![12,14,44,45,46,48,49,50,51,58,69,70,74,118,120]) witness228 := by
  decide +kernel

def rows228_0 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_0

def face228 : Ticket ledger :=
  PaidTree.finishCover rows228_0 1661534994731165501775697026152943616 (by decide +kernel)

def witness668 : List (Row 7) := [(1,![-8219,-513,-5912,8384,-1147,-2477,-13]), (1,![4877,2905,-2842,4383,-5661,1374,3578]), (1,![355,-4859,-1498,-2089,-8102,8545,-9327]), (1,![2920,8226,-7397,2472,988,4351,432])]

theorem check668_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,49,50,51,58,64,69,70,74,81,83,103,104,116,120,123,129,134]) witness668 := by
  decide +kernel

def rows668_0 : PaidTree.Certified ledger witness668 :=
  PaidTree.certify check668_0

theorem check668_1 :
    Thirteen.Loss.Test (select ledger ![229]) witness668 := by
  decide +kernel

def rows668_1 : PaidTree.Certified ledger witness668 :=
  PaidTree.certify check668_1

def face668 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows668_0 rows668_1) 862718293348820473429344482807098863932305987425394028490676924055552 (by decide +kernel)

def witness235 : List (Row 7) := [(1,![4012,6785,-5497,6990,-2731,-1044,4618]), (1,![524,5519,-4750,3745,661,-14,1531]), (1,![3313,-4517,-3196,-1087,-9195,9918,-8180]), (1,![-8523,-1754,-6082,5993,-2744,717,-3065])]

theorem check235_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,49,50,64,70,74,83,88,103,129,133]) witness235 := by
  decide +kernel

def rows235_0 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_0

def face235 : Ticket ledger :=
  PaidTree.finishCover rows235_0 11569600485453431736085456657233196613632 (by decide +kernel)

def witness264 : List (Row 7) := [(1,![-4014,-1206,-7182,7101,-5936,3241,-3373]), (1,![4229,1408,3798,483,441,-4505,5947]), (1,![2258,-8779,4123,-6574,-6589,7115,-7276]), (1,![-7802,-4413,4119,-2469,4597,-4307,-538])]

theorem check264_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,8,44,45,46,47,48,50,58,64,70,74,83,88,103,129,132]) witness264 := by
  decide +kernel

def rows264_0 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_0

theorem check264_1 :
    Thirteen.Loss.Test (select ledger ![133,135,140,143,426,427,428,429,432,435,436,444,445,447,449]) witness264 := by
  decide +kernel

def rows264_1 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_1

def face264 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows264_0 rows264_1) 1953658937891693838101196429880724128586726772214463033492061180580636375143013549275464046222460458468709026329785423085565266320425448 (by decide +kernel)

def witness1278 : List (Row 7) := [(1,![8797,-3571,5372,-5976,-5813,3169,-593]), (1,![-2225,-4242,-2303,-2488,-4507,7422,-9857]), (1,![779,1511,2725,-7025,6737,-148,-768]), (1,![4128,8182,-7642,2954,-699,5902,-1371])]

theorem check1278_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,17,44,45,46,47,50,51,58,64,69,70,73,74,82,83,103]) witness1278 := by
  decide +kernel

def rows1278_0 : PaidTree.Certified ledger witness1278 :=
  PaidTree.certify check1278_0

theorem check1278_1 :
    Thirteen.Loss.Test (select ledger ![104,118,123,128,129,134,139,174,192,213,216,231,250,254,264,265,426,427,428,429]) witness1278 := by
  decide +kernel

def rows1278_1 : PaidTree.Certified ledger witness1278 :=
  PaidTree.certify check1278_1

theorem check1278_2 :
    Thirteen.Loss.Test (select ledger ![432,433,435,439,440,444]) witness1278 := by
  decide +kernel

def rows1278_2 : PaidTree.Certified ledger witness1278 :=
  PaidTree.certify check1278_2

def face1278 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1278_0 (PaidTree.union rows1278_1 rows1278_2)) 49810837763024556401397487167243989789504127281809333873360799322181375230337915142109988760528073303618232888528237680914587367637224 (by decide +kernel)

def witness241 : List (Row 7) := [(1,![-6384,2093,-8189,8746,-1343,-98,-607]), (1,![-288,-5173,4162,442,-3867,-2601,1191]), (1,![-7212,-3186,3886,-2419,7361,-6198,-64]), (1,![-2668,-7661,702,-4176,-5390,7402,-9909])]

theorem check241_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,50,58,64,69,70,74,81,83,103,116,120,123,129,134,135,136]) witness241 := by
  decide +kernel

def rows241_0 : PaidTree.Certified ledger witness241 :=
  PaidTree.certify check241_0

theorem check241_1 :
    Thirteen.Loss.Test (select ledger ![140,142]) witness241 := by
  decide +kernel

def rows241_1 : PaidTree.Certified ledger witness241 :=
  PaidTree.certify check241_1

def face241 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows241_0 rows241_1) 7122121985794095058000291845594551318216704 (by decide +kernel)

def witness680 : List (Row 7) := [(1,![-141,8489,-8232,2806,4896,1565,434]), (1,![-3441,1427,-355,6168,2317,-7788,5312]), (1,![-1661,3132,3012,-6977,8053,-6023,1926]), (1,![-9239,-4008,-4797,2319,2406,783,-8238])]

theorem check680_0 :
    Thirteen.Loss.Test (select ledger ![12,41,44,45,46,48,50,51,58,59,64,69,70,73,74,75,82,83,87,99]) witness680 := by
  decide +kernel

def rows680_0 : PaidTree.Certified ledger witness680 :=
  PaidTree.certify check680_0

theorem check680_1 :
    Thirteen.Loss.Test (select ledger ![102,103,118,120,123,125,127,128,129,134,135,136,140,141,142,162,164,169,172,181]) witness680 := by
  decide +kernel

def rows680_1 : PaidTree.Certified ledger witness680 :=
  PaidTree.certify check680_1

theorem check680_2 :
    Thirteen.Loss.Test (select ledger ![182,185,188,190,192,194,196,198,200,203,213,238,239,241,245,246,247,248,249,250]) witness680 := by
  decide +kernel

def rows680_2 : PaidTree.Certified ledger witness680 :=
  PaidTree.certify check680_2

theorem check680_3 :
    Thirteen.Loss.Test (select ledger ![251,253,254,257,261,263,264,266]) witness680 := by
  decide +kernel

def rows680_3 : PaidTree.Certified ledger witness680 :=
  PaidTree.certify check680_3

def face680 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows680_0 rows680_1) (PaidTree.union rows680_2 rows680_3)) 167022800038974648047580006828391175767284700293609143193356711922585089819545600 (by decide +kernel)

def witness1161 : List (Row 7) := [(1,![-3369,1671,-6210,9519,-1132,-6042,6713]), (1,![3315,7596,-6871,-622,1955,6079,724]), (1,![-7302,1159,-3302,-765,8871,-4761,-3462]), (1,![-4932,-6176,-1818,2898,-4022,1963,-6511])]

theorem check1161_0 :
    Thirteen.Loss.Test (select ledger ![41,44,45,47,48,50,58,59,64,70,73,74,75,78,79,83,87,102,116,118]) witness1161 := by
  decide +kernel

def rows1161_0 : PaidTree.Certified ledger witness1161 :=
  PaidTree.certify check1161_0

theorem check1161_1 :
    Thirteen.Loss.Test (select ledger ![123,129,132,133,135,136,142,146,147,163,169,171,172,182,186,188,189,192,194,196]) witness1161 := by
  decide +kernel

def rows1161_1 : PaidTree.Certified ledger witness1161 :=
  PaidTree.certify check1161_1

theorem check1161_2 :
    Thirteen.Loss.Test (select ledger ![197,200,203,205,210,212,213,215,230,231,233,234,236,238,239,241,242,248,251,258]) witness1161 := by
  decide +kernel

def rows1161_2 : PaidTree.Certified ledger witness1161 :=
  PaidTree.certify check1161_2

theorem check1161_3 :
    Thirteen.Loss.Test (select ledger ![259,261,283,286,288,289,290,295,296,312,313,322,330,342,359,368,369]) witness1161 := by
  decide +kernel

def rows1161_3 : PaidTree.Certified ledger witness1161 :=
  PaidTree.certify check1161_3

def face1161 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows1161_0 rows1161_1) (PaidTree.union rows1161_2 rows1161_3)) 1804854983822865624048502046882843303956993242383912566609364168654173635118380545289103352426399460483160604672 (by decide +kernel)

def witness250 : List (Row 7) := [(1,![1858,-7773,7625,-3618,-4134,-1605,10]), (1,![-4791,-3821,-6084,4813,-7313,5989,-5924]), (1,![-4562,-4974,1848,-6386,4006,3231,-7590]), (1,![-7264,-461,-1188,4790,3657,-7148,2698])]

theorem check250_0 :
    Thirteen.Loss.Test (select ledger ![44,46,47,48,50,51,56,58,64,69,70,72,73,74,83,103,120,128,129,134]) witness250 := by
  decide +kernel

def rows250_0 : PaidTree.Certified ledger witness250 :=
  PaidTree.certify check250_0

theorem check250_1 :
    Thirteen.Loss.Test (select ledger ![137,174,212,213,241]) witness250 := by
  decide +kernel

def rows250_1 : PaidTree.Certified ledger witness250 :=
  PaidTree.certify check250_1

def face250 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows250_0 rows250_1) 3533694149302823347045012750171693760574708386213061130297583703299194880 (by decide +kernel)

def witness697 : List (Row 7) := [(1,![-9648,-3599,-1734,3389,5289,-5159,-2088]), (1,![-2197,-4379,-2805,-4225,-1965,8116,-9755]), (1,![1426,-7108,9349,-6460,-1609,-2026,-424]), (1,![160,4163,1304,-5377,8097,-1842,520])]

theorem check697_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,51,58,64,69,70,72,73,74,81,120,123,128,129,134,137]) witness697 := by
  decide +kernel

def rows697_0 : PaidTree.Certified ledger witness697 :=
  PaidTree.certify check697_0

theorem check697_1 :
    Thirteen.Loss.Test (select ledger ![174]) witness697 := by
  decide +kernel

def rows697_1 : PaidTree.Certified ledger witness697 :=
  PaidTree.certify check697_1

def face697 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows697_0 rows697_1) 23945242826226548865348357736264428855821364526841856 (by decide +kernel)

def witness253 : List (Row 7) := [(1,![1966,-6454,8672,-9624,-746,66,-3226]), (1,![-7071,-657,696,2679,8051,-8324,2618]), (1,![809,5715,-4258,-392,5086,2633,-149]), (1,![-6742,-5023,-2482,-135,-2956,4874,-9094])]

theorem check253_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,51,56,58,69,70,74,81,103,116,118,128,129,134]) witness253 := by
  decide +kernel

def rows253_0 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_0

def face253 : Ticket ledger :=
  PaidTree.finishCover rows253_0 22799333977592767078594571956180507164672 (by decide +kernel)

def witness255 : List (Row 7) := [(1,![8190,-1899,2339,-4200,-7416,6596,-2312]), (1,![2054,3762,-822,-3660,4593,1687,-403]), (1,![-3659,-913,-7040,3512,-4649,7187,-7249]), (1,![3911,9021,-6654,7524,1508,-1406,6475])]

theorem check255_0 :
    Thirteen.Loss.Test (select ledger ![5,7,8,45,47,48,50,56,58,69,70,74,81,103,116,118,128,129,134,137]) witness255 := by
  decide +kernel

def rows255_0 : PaidTree.Certified ledger witness255 :=
  PaidTree.certify check255_0

theorem check255_1 :
    Thirteen.Loss.Test (select ledger ![426,427,428,429,432,433,434,435,439,440,443,444]) witness255 := by
  decide +kernel

def rows255_1 : PaidTree.Certified ledger witness255 :=
  PaidTree.certify check255_1

def face255 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows255_0 rows255_1) 72568910612368204768817110790690420827310402796494036233401013908452695075364901580223810132760287574660502337913972967574255060386208 (by decide +kernel)

def witness288 : List (Row 7) := [(1,![8536,5975,-325,1295,-718,-459,6322]), (1,![-816,2220,4571,-4475,8716,-6173,4478]), (1,![2903,1719,-2762,-4509,-540,7672,-5940]), (1,![-4245,7510,-8447,7612,4817,-1672,2162])]

theorem check288_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,45,46,47,50,56,58,64,69,70,73,74,82,83,103,118,125,127]) witness288 := by
  decide +kernel

def rows288_0 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_0

theorem check288_1 :
    Thirteen.Loss.Test (select ledger ![128,129,134,140,241,245,250,253,264,265,267,426,427,428,429,432,433,435,439,443]) witness288 := by
  decide +kernel

def rows288_1 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_1

theorem check288_2 :
    Thirteen.Loss.Test (select ledger ![444,446,448]) witness288 := by
  decide +kernel

def rows288_2 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_2

def face288 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows288_0 (PaidTree.union rows288_1 rows288_2)) 978233739499991170501510319899187281717788209097250762673173330748044205424818994376348070654915905005329514611955895614757863142981856 (by decide +kernel)

def witness289 : List (Row 7) := [(1,![3715,2547,-892,6894,-3208,-3126,5727]), (1,![5396,-3166,9389,-6471,-1301,-2719,3603]), (1,![-5010,-8601,2865,-3252,-3480,2815,-5898]), (1,![-5653,3080,1680,0,8712,-8654,4407])]

theorem check289_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,45,46,47,48,50,58,64,69,70,73,74,83,99,103,116,118]) witness289 := by
  decide +kernel

def rows289_0 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_0

theorem check289_1 :
    Thirteen.Loss.Test (select ledger ![125,128,129,134,135,140,142,143,241,246,250,251,253,267,426,427,428,429,432,433]) witness289 := by
  decide +kernel

def rows289_1 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_1

theorem check289_2 :
    Thirteen.Loss.Test (select ledger ![435,436,439,440,444,446,447,448,449,450]) witness289 := by
  decide +kernel

def rows289_2 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_2

def face289 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows289_0 (PaidTree.union rows289_1 rows289_2)) 5682988401914401690309670016807064288387244604581348353463923888989149209345357348342643154169385791514533356562410731419169021832987104 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![-5245,-9468,4254,-2358,-3657,6,-4989]), (1,![-425,707,-7431,2674,-5934,8646,-7528]), (1,![6997,-2983,5145,-8924,-2500,4970,-3661]), (1,![4830,-969,426,2762,-6719,724,2240])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,44,45,46,47,50,58,69,70,74,103,127,129,134,136,140,426]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

theorem check259_1 :
    Thirteen.Loss.Test (select ledger ![427,428,429,432,435,436,443,448,449,450]) witness259 := by
  decide +kernel

def rows259_1 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_1

def face259 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows259_0 rows259_1) 5110864646550736268924821720394243824685356432700000857839784233271538282885585778723606422749269744576025993275050887449328609795244264 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![-2136,-8083,4634,-7387,-1371,2392,-6310]), (1,![2601,-2912,7755,-1408,-2304,-6466,6166]), (1,![-4594,-4794,-3533,6588,-4104,3138,-4449]), (1,![-8218,1782,-2423,-163,8715,-6527,-1531])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![12,14,41,44,45,46,48,50,51,58,59,69,70,73,74,120]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

def face267 : Ticket ledger :=
  PaidTree.finishCover rows267_0 1329227995784945978858611001746542592 (by decide +kernel)

def witness269 : List (Row 7) := [(1,![-5244,4450,-5328,-3252,9009,-749,-3450]), (1,![657,-5581,111,-6244,-3876,8817,-7642]), (1,![-4354,-6198,6989,-5990,1711,-4510,-1166]), (1,![7286,3258,4768,-3812,-929,-1157,5322])]

theorem check269_0 :
    Thirteen.Loss.Test (select ledger ![14,41,45,46,47,48,51,58,69,70,73,74,116,118,128]) witness269 := by
  decide +kernel

def rows269_0 : PaidTree.Certified ledger witness269 :=
  PaidTree.certify check269_0

def face269 : Ticket ledger :=
  PaidTree.finishCover rows269_0 340697750669621279779034387572664057856 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
