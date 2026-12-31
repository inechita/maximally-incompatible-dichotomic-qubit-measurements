import QubitMeasurements.Seven.TenJoint1529AltRightBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness841 : List (Row 7) := [(1,![2231,5574,3786,-9055,7943,1288,-5002]), (1,![930,-5544,8018,427,-605,-6878,8481]), (1,![8999,3603,3151,-3988,-4642,5710,1068]), (1,![3627,5019,-3381,1381,-3869,4291,1375])]

theorem check841_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,9,12,14,15,17,18,20,40,42,43,44,45]) witness841 := by
  decide +kernel

def rows841_0 : PaidTree.Certified ledger witness841 :=
  PaidTree.certify check841_0

theorem check841_1 :
    Thirteen.Loss.Test (select ledger ![46,47,49,51,61,62,64,68,282,284,285,286,287,288,289,291,294,298,302,303]) witness841 := by
  decide +kernel

def rows841_1 : PaidTree.Certified ledger witness841 :=
  PaidTree.certify check841_1

theorem check841_2 :
    Thirteen.Loss.Test (select ledger ![306,311]) witness841 := by
  decide +kernel

def rows841_2 : PaidTree.Certified ledger witness841 :=
  PaidTree.certify check841_2

def face841 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows841_0 (PaidTree.union rows841_1 rows841_2)) 4327211445982472505831800711620937835115202490203443610214672569781539439597704799391034299135 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-3933,-2132,-5209,-319,2334,1629,-5805]), (1,![2809,4814,8481,-6009,5849,-2737,2036]), (1,![3161,5685,-925,-7957,3248,7176,-7026]), (1,![-8162,-6319,-249,671,7055,-6192,-3573])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,12,14,15,16,17,18,20,42,43,44,45]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![46,47,48,49,51,55,60,61,62,63,65,66,68,71,74,77,84,88,90,91]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

theorem check1_2 :
    Thirteen.Loss.Test (select ledger ![94,95,102]) witness1 := by
  decide +kernel

def rows1_2 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_2

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 (PaidTree.union rows1_1 rows1_2)) 5134066343528945398173645919230 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![8191,5837,5727,-3978,-4030,2737,5776]), (1,![-3927,-8114,2337,7713,-2931,-7252,4849]), (1,![2186,140,7751,-2321,1380,-5094,5215]), (1,![3561,243,-1283,4392,-8558,3735,3988])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,9,10,11,12,14,15,16,17,18,19,20,22,284]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

theorem check2_1 :
    Thirteen.Loss.Test (select ledger ![286,287,288,290,291,294,295,301,304,309,311,333,345,346,347]) witness2 := by
  decide +kernel

def rows2_1 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_1

def face2 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows2_0 rows2_1) 501720320258877988362590949584761800859499740352763480211091284414007724562277486086881207518822334979963 (by decide +kernel)

def witness847 : List (Row 7) := [(1,![-5016,-8283,335,7355,-3017,-6323,5306]), (1,![-744,1408,-7431,6469,-5861,3712,552]), (1,![3049,-4661,6484,1020,-3843,-3839,8074]), (1,![8060,2768,1615,-1730,-6462,5611,2516])]

theorem check847_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,9,10,12,14,15,16,17,18,19,20,21,22,40]) witness847 := by
  decide +kernel

def rows847_0 : PaidTree.Certified ledger witness847 :=
  PaidTree.certify check847_0

theorem check847_1 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,49,51,58,59,61,62,63,64,68,77,80,282,284,286,287]) witness847 := by
  decide +kernel

def rows847_1 : PaidTree.Certified ledger witness847 :=
  PaidTree.certify check847_1

theorem check847_2 :
    Thirteen.Loss.Test (select ledger ![288,289,291,294,298,300,302,303,304,306,311,318,320]) witness847 := by
  decide +kernel

def rows847_2 : PaidTree.Certified ledger witness847 :=
  PaidTree.certify check847_2

def face847 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows847_0 (PaidTree.union rows847_1 rows847_2)) 2674345635896552357211852166730841259498881125386154708110609032055137225395901067046359134099195 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-3556,-3129,-6250,1140,223,2383,-5283]), (1,![-6692,-2910,-2067,-2823,8780,-2696,-6794]), (1,![-4637,-6027,3533,5212,1291,-9244,5079]), (1,![4589,6738,6646,-7971,4601,1257,-346])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,12,14,15,16,17,19,20,21,22,42,44,45]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

theorem check4_1 :
    Thirteen.Loss.Test (select ledger ![46,47,48,51,54,61,63,77,84,88]) witness4 := by
  decide +kernel

def rows4_1 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_1

def face4 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows4_0 rows4_1) 328978950212661964380558330 (by decide +kernel)

def witness290 : List (Row 7) := [(1,![-2342,-1687,2779,-2851,5005,-4240,-1662]), (1,![-4776,299,-6711,6032,189,137,-1596]), (1,![7903,10,5087,-1567,-7530,3355,6083]), (1,![3039,9851,-4619,-7281,4266,8410,-7594])]

theorem check290_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,10,11,12,13,14,15,17,21,22,40,41,42,44]) witness290 := by
  decide +kernel

def rows290_0 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_0

theorem check290_1 :
    Thirteen.Loss.Test (select ledger ![45,46,47,51,52,58,59,61,62,63,64,70,77,282,283,284,286,287,288,289]) witness290 := by
  decide +kernel

def rows290_1 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_1

theorem check290_2 :
    Thirteen.Loss.Test (select ledger ![294,295,296,298,300,305,306,307,312,313,316,323,326,330,333,334,336,338,347,348]) witness290 := by
  decide +kernel

def rows290_2 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_2

theorem check290_3 :
    Thirteen.Loss.Test (select ledger ![353,358,363,364,369,390,391,393,394,395,397,398,399,400,401,403,404,405,406]) witness290 := by
  decide +kernel

def rows290_3 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_3

def face290 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows290_0 rows290_1) (PaidTree.union rows290_2 rows290_3)) 320024985624672812265950685522701962244499177300155595021160258364591484369486969558674056701791990154880600717636508253435 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-965,5866,-4236,-6561,7676,3161,-6437]), (1,![-1172,-538,-6691,4604,-3215,4517,-1945]), (1,![9487,7503,5924,-3872,-5542,4914,6331]), (1,![2770,2998,-1473,-4555,-111,6740,-3831])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,10,11,12,13,14,15,17,19,22,42,44,45,46,48]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

theorem check44_1 :
    Thirteen.Loss.Test (select ledger ![51,54,61,63,77,84,88]) witness44 := by
  decide +kernel

def rows44_1 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_1

def face44 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows44_0 rows44_1) 328978950212521226889002362 (by decide +kernel)

def witness946 : List (Row 7) := [(1,![6334,6547,868,-725,-4343,4106,4485]), (1,![2140,3167,-4426,-5332,96,8959,-6883]), (1,![2932,-3854,2842,4943,-9003,532,4799]), (1,![6833,5677,8460,-6825,253,1607,3076])]

theorem check946_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,12,13,14,15,17,19,21,22,42,44,45,46]) witness946 := by
  decide +kernel

def rows946_0 : PaidTree.Certified ledger witness946 :=
  PaidTree.certify check946_0

theorem check946_1 :
    Thirteen.Loss.Test (select ledger ![47,48,51,52,63,67,68,71,77,90,93,120,284,286,287,288,289,290,294,295]) witness946 := by
  decide +kernel

def rows946_1 : PaidTree.Certified ledger witness946 :=
  PaidTree.certify check946_1

theorem check946_2 :
    Thirteen.Loss.Test (select ledger ![302,304,309,311,312,330,333,350]) witness946 := by
  decide +kernel

def rows946_2 : PaidTree.Certified ledger witness946 :=
  PaidTree.certify check946_2

def face946 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows946_0 (PaidTree.union rows946_1 rows946_2)) 2293518301260193910267548452064552578476989634132977878218025092926669559606082761505134932853783341496826 (by decide +kernel)

def witness374 : List (Row 7) := [(1,![2972,-2234,-1025,429,-4530,7448,-2299]), (1,![9089,5664,-1447,4664,-5003,3572,7655]), (1,![2597,5461,-4554,-3718,2530,3494,-574]), (1,![1341,-5752,8723,8014,-6930,-4420,5980])]

theorem check374_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,14,23,24,25,27,28,29,30,31,32,36,38,41,42,45,46,47]) witness374 := by
  decide +kernel

def rows374_0 : PaidTree.Certified ledger witness374 :=
  PaidTree.certify check374_0

theorem check374_1 :
    Thirteen.Loss.Test (select ledger ![48,51,57,59,64,69,70,119,120]) witness374 := by
  decide +kernel

def rows374_1 : PaidTree.Certified ledger witness374 :=
  PaidTree.certify check374_1

def face374 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows374_0 rows374_1) 1993841993677375599413248195202935808 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![-3795,-6227,5639,-3766,1685,-6069,-1702]), (1,![2002,7440,-4963,-8485,5749,5210,-4195]), (1,![1306,1329,3960,-188,31,-4864,4063]), (1,![8936,2020,5278,3712,-8005,3512,7936])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,23,24,25,27,28,29,31,32,36,38,41,42,45,46,48]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![51,60,64,65,69,70,87,102,119,120,144,146,159]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 730862322393437959281984614004071971324958899200 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![8067,3882,-4018,5894,-5624,6605,5139]), (1,![-5700,-4579,-1055,-1086,1052,757,-6199]), (1,![1018,4118,-8042,-1107,1577,7430,-4249]), (1,![-1171,6855,-4248,-7927,8047,757,-4135])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,14,23,24,25,27,28,29,31,32,35,36,37,38]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 522836794368 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![1587,-3315,5714,6875,-5220,-5399,6992]), (1,![1661,7976,-3661,-1345,5191,-2634,3495]), (1,![4831,778,301,6172,-4942,-672,5978]), (1,![-8448,-4977,7338,-3580,4622,-7965,-1771])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![10,14,23,24,25,27,28,29,30,31,32,35,36,37,38]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 523910530048 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![6273,252,-358,3995,-7922,5653,3388]), (1,![-1692,-6785,6858,7803,-4826,-8068,6644]), (1,![1814,2809,-5463,4752,-3000,1551,2640]), (1,![7381,6782,4792,-747,-2222,729,6114])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,23,25,27,28,29,30,31,32,33,34,38,39]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 858901216256 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![4770,-1856,-1675,9482,-9097,-963,8000]), (1,![1650,3871,3644,-492,2092,-4498,4510]), (1,![8161,9030,-9125,-496,-1544,8840,-4]), (1,![-2811,-81,-791,-3095,3234,827,-3953])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,23,25,26,27,28,29,30,31,32,33,34,37,38,39,42,43,45]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

theorem check20_1 :
    Thirteen.Loss.Test (select ledger ![46,47,48,49,50,51,52,57,58,59,64,69,70,73,74,75,81,83,86,87]) witness20 := by
  decide +kernel

def rows20_1 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_1

theorem check20_2 :
    Thirteen.Loss.Test (select ledger ![102,103,104,105,109,117,119,120,123,142,146,149,164,169,170,192,202,212,215,229]) witness20 := by
  decide +kernel

def rows20_2 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_2

theorem check20_3 :
    Thirteen.Loss.Test (select ledger ![232,234,241,242,248,251,284,285,287,288,289,290,291,292,294,296,298,299,300,312]) witness20 := by
  decide +kernel

def rows20_3 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_3

theorem check20_4 :
    Thirteen.Loss.Test (select ledger ![313,317,319,325,326,328,338,340,343,344,349,352,362,364,366,369,381,383,384,385]) witness20 := by
  decide +kernel

def rows20_4 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_4

theorem check20_5 :
    Thirteen.Loss.Test (select ledger ![386,387,388]) witness20 := by
  decide +kernel

def rows20_5 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_5

def face20 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows20_0 (PaidTree.union rows20_1 rows20_2)) (PaidTree.union rows20_3 (PaidTree.union rows20_4 rows20_5))) 1246089845702732036372851240035446182736752982720425599534439748767087226845675931147846331235739386869759205682729984 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![-6794,2226,-3349,3741,3598,-3835,1045]), (1,![5446,2867,1689,-6641,2227,5029,-4877]), (1,![3528,7054,-6191,6460,-8179,5351,2987]), (1,![3422,-6086,6898,390,-3896,-5599,8135])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![10,12,40,43,44,45,46,47,49,50,51,52,61,62,64]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

def face25 : Ticket ledger :=
  PaidTree.finishCover rows25_0 25372991129047274496 (by decide +kernel)

def witness843 : List (Row 7) := [(1,![5993,7744,-4421,-1742,-2881,9693,-4827]), (1,![-2840,897,1375,-4976,6927,-2004,-5250]), (1,![-7470,1700,-8846,5860,1122,1199,-5426]), (1,![454,6026,537,-6152,6514,754,-4436])]

theorem check843_0 :
    Thirteen.Loss.Test (select ledger ![10,12,40,42,43,44,45,46,49,50,51,52,57,58,59,61,62,63,64,70]) witness843 := by
  decide +kernel

def rows843_0 : PaidTree.Certified ledger witness843 :=
  PaidTree.certify check843_0

theorem check843_1 :
    Thirteen.Loss.Test (select ledger ![80,119,282,284,285,286,287,288,291,292,294,295,298,299,300,303,306,312,313,323]) witness843 := by
  decide +kernel

def rows843_1 : PaidTree.Certified ledger witness843 :=
  PaidTree.certify check843_1

theorem check843_2 :
    Thirteen.Loss.Test (select ledger ![328,347,358,380]) witness843 := by
  decide +kernel

def rows843_2 : PaidTree.Certified ledger witness843 :=
  PaidTree.certify check843_2

def face843 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows843_0 (PaidTree.union rows843_1 rows843_2)) 2462625974696988535150264838574345768353940044197047706194203961646762243912660468022500344445245741952842363573248 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![5802,9048,-1318,-7839,3139,6923,-7920]), (1,![1145,2762,-8265,5714,-7535,7060,-3909]), (1,![-7982,3226,-5452,1936,5775,-973,-4393]), (1,![1142,-282,448,-1464,-82,1119,-1638])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![10,40,42,43,44,45,46,47,50,51,52,61,62,64,70]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 1205964053294551663616 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![6180,2056,4040,-3828,-719,424,3420]), (1,![-4809,1338,-3735,8483,-1217,-4780,6074]), (1,![2747,-8536,7047,1299,-6080,-4940,7149]), (1,![-5578,-4593,4478,-3419,7811,-7249,-530])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![10,12,40,44,45,46,47,49,50,51,52,59,61,62,64]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 25949443085257675776 (by decide +kernel)

def witness850 : List (Row 7) := [(1,![-1791,3273,910,-4971,7262,-1368,-3089]), (1,![-5362,2504,-2431,-1303,6797,-1543,-4538]), (1,![6140,-1652,8390,-7263,832,-1299,2865]), (1,![5506,8960,-4780,-4563,-586,9697,-7851])]

theorem check850_0 :
    Thirteen.Loss.Test (select ledger ![10,40,42,44,45,46,47,50,51,52,58,59,61,62,63,64,70,119,282,284]) witness850 := by
  decide +kernel

def rows850_0 : PaidTree.Certified ledger witness850 :=
  PaidTree.certify check850_0

theorem check850_1 :
    Thirteen.Loss.Test (select ledger ![286,287,288,289,292,294,295,298,300,303,306,312,347]) witness850 := by
  decide +kernel

def rows850_1 : PaidTree.Certified ledger witness850 :=
  PaidTree.certify check850_1

def face850 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows850_0 rows850_1) 286687327007251956542733855644771642606551706769782244471928377755752711136812603023244692820261188142080 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-5313,-1740,3204,-4049,9210,-5446,-3164]), (1,![6879,-1057,8111,-5042,-1567,-195,4139]), (1,![3839,4754,2233,-5881,2929,2536,-2179]), (1,![3114,8557,-4351,-4855,2031,7991,-8252])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![10,12,40,42,44,45,46,47,49,51,57,58,61,63,80]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 1208937784259369586660352 (by decide +kernel)

def witness192 : List (Row 7) := [(1,![3301,596,-384,3143,-5645,1706,3312]), (1,![-4045,4527,-5545,-2825,7152,5053,-9139]), (1,![2972,-8350,8312,-8178,-167,-2014,-1367]), (1,![7993,3065,-26,-3904,-4115,8215,-1905])]

theorem check192_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,9,10,12,13,14,15,17,20,40,41,44,45,46,47,49]) witness192 := by
  decide +kernel

def rows192_0 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_0

theorem check192_1 :
    Thirteen.Loss.Test (select ledger ![50,51,52,58,59,61,63,80,282,283,286,287,288,289,291,292,294,295,300,411]) witness192 := by
  decide +kernel

def rows192_1 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_1

theorem check192_2 :
    Thirteen.Loss.Test (select ledger ![413,414,415,417,418,419,420,422,423,424,425,426,428,429,433,451,452,453]) witness192 := by
  decide +kernel

def rows192_2 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_2

def face192 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows192_0 (PaidTree.union rows192_1 rows192_2)) 40702993162397055025403025869833511704018147949588956931624408711973475466532148540730496939598332892014126361095889402764135394079602409 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![-6075,-5738,5598,-1286,7017,-8902,3293]), (1,![-1077,-6090,1907,3494,-3644,-3169,4188]), (1,![-6770,3782,-7377,3103,3213,1359,-6217]), (1,![-4009,-3958,-3254,8746,-5210,-2975,5739])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![10,40,44,45,46,47,49,50,51,57,58,61,63,70,80,282,285,286,287,288]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

theorem check39_1 :
    Thirteen.Loss.Test (select ledger ![289,291,292,294,295,298,299,300,303,306,312]) witness39 := by
  decide +kernel

def rows39_1 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_1

def face39 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows39_0 rows39_1) 8494040119038004528958711607594663496570653048854321604127976945719601657206573003793858823168 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![6812,-2584,4935,132,-7402,1820,6845]), (1,![-5521,3198,-7422,5707,2639,891,-3987]), (1,![-4774,-7606,4531,3400,458,-9781,4915]), (1,![-555,-5023,-91,7472,-6166,-453,3616])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,40,41,42,44,45,46,50,51,58,59,61,63,64,70,119,282]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![283,284,286,287,288,292,294,298,300,306,312,347]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 rows42_1) 286687327007235595618443797621623847408707867912372770918618701322961470922915271140018592450758049807360 (by decide +kernel)

def witness299 : List (Row 7) := [(1,![-429,7753,-2925,-2142,5932,-1764,504]), (1,![-9147,-5860,-2723,3578,5207,-7597,-3349]), (1,![2521,2276,5900,-8322,4136,-1832,-129]), (1,![3125,-593,7014,3651,-4536,-5984,9407])]

theorem check299_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,42,44,45,46,48,51,52,55,58,59,60,61,62,63,65,66]) witness299 := by
  decide +kernel

def rows299_0 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_0

theorem check299_1 :
    Thirteen.Loss.Test (select ledger ![67,68,69,70,71,73,74,77,83,84,85,87,88,90,91,97,102,104,119,120]) witness299 := by
  decide +kernel

def rows299_1 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_1

theorem check299_2 :
    Thirteen.Loss.Test (select ledger ![146,156,165,166,169,170,172,174,178]) witness299 := by
  decide +kernel

def rows299_2 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_2

def face299 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows299_0 (PaidTree.union rows299_1 rows299_2)) 415440700854188455886329025496679698453642989684160512 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-3403,-957,3663,-568,6165,-7612,1580]), (1,![-1643,4134,-6149,-3518,5185,3657,-5784]), (1,![-7050,-8030,-5379,9177,-1569,-5353,494]), (1,![-6000,-4183,-4453,-1751,5711,-72,-7987])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,42,44,45,46,47,48,51,61,62,63,66,88,90,91,93]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 13926825531891207007576815616 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![528,-7023,6822,3676,-5807,-4691,4635]), (1,![9521,4944,6733,-6760,-4384,4657,3651]), (1,![900,4955,2216,3344,956,-6718,7356]), (1,![-2869,-1289,1784,-5439,6791,-3341,-3324])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,44,45,46,47,48,51,58,60,61,63,65,68,71,77,83,84]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

theorem check49_1 :
    Thirteen.Loss.Test (select ledger ![85,88,90,91]) witness49 := by
  decide +kernel

def rows49_1 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_1

def face49 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows49_0 rows49_1) 4091158795501155801855195136 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![2834,8796,-4899,-3448,3483,3651,-363]), (1,![1867,1729,2772,-9334,3848,4185,-5108]), (1,![2097,3876,6846,-984,2761,-6639,7002]), (1,![9169,2145,4629,-20,-8088,5006,4973])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,42,45,46,47,48,51,52,55,58,61,62,63,65,66,67,68]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

theorem check55_1 :
    Thirteen.Loss.Test (select ledger ![70,71,73,74,77,83,84,85,88,90,93,97,102,119,120,146,156,157,159,165]) witness55 := by
  decide +kernel

def rows55_1 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_1

theorem check55_2 :
    Thirteen.Loss.Test (select ledger ![173,284,287,288,289,290,294,295,301,302,303,304,309,311,317,318,326,329,330,333]) witness55 := by
  decide +kernel

def rows55_2 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_2

theorem check55_3 :
    Thirteen.Loss.Test (select ledger ![335,338,345,346,347]) witness55 := by
  decide +kernel

def rows55_3 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_3

def face55 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows55_0 rows55_1) (PaidTree.union rows55_2 rows55_3)) 502353666847892549046729129430903394786808722072413070934225996084944692226528868191338881003495859714048 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![4002,7281,6228,-5502,5981,-2600,4788]), (1,![5585,1597,3843,-7318,-1559,6703,-4027]), (1,![-6056,-6436,4211,359,4417,-6444,-1450]), (1,![-4012,1729,-5356,-4004,6501,2600,-7664])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![12,42,44,45,46,47,48,51,55,61,65,84,85,88,91]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 2843393566971769328188264448 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-4203,1053,-9392,932,3186,2675,-5576]), (1,![-7989,-5186,-630,3908,5866,-9028,-196]), (1,![762,4718,799,-9034,7350,2920,-5493]), (1,![-4231,-7051,-3276,1492,-1180,1673,-6219])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,42,44,45,46,47,48,51,61,65,85,88,91]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 2824050753821906464374011904 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![-2132,-148,702,-6474,6401,1030,-6351]), (1,![-8436,-3159,-4712,4349,6417,-7039,-1604]), (1,![-3038,-1866,-8660,811,-666,5638,-7531]), (1,![3878,9300,-1515,-6205,4170,4193,-604])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,42,44,45,46,47,48,51,52,61,62,63,65,67,68,70,71,73]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

theorem check187_1 :
    Thirteen.Loss.Test (select ledger ![77,83,85,90,91,95,102,120,158,165,166,167]) witness187 := by
  decide +kernel

def rows187_1 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_1

def face187 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows187_0 rows187_1) 327741742171456308640286087476418060297534793857024 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![8186,2176,8091,-6404,-28,-667,5735]), (1,![2089,7171,-2863,-5267,4793,4326,-3494]), (1,![4165,-2030,-3537,3395,-8546,8966,-2822]), (1,![-3356,-6300,3715,-4437,1990,-638,-6850])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![12,14,42,43,44,45,46,48,49,50,51,52,57,58,59,61,62,63,64,65]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

theorem check118_1 :
    Thirteen.Loss.Test (select ledger ![66,68,69,70,73,74,75,76,78,79,81,83,85,87,88,90,93,95,96,98]) witness118 := by
  decide +kernel

def rows118_1 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_1


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
