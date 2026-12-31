import QubitMeasurements.Seven.TenJoint152Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness217 : List (Row 7) := [(1,![-4967,-7983,3753,-471,-727,-3920,2269]), (1,![-6928,1737,-3377,-6815,-4486,-6913,-2684]), (1,![3796,3963,-4785,4130,-3931,-5860,8833]), (1,![3588,4184,7181,-6019,-7991,1569,3096])]

theorem check217_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,17,18,36,43,49,78,91,109,115,133,134,138,140,143,148]) witness217 := by
  decide +kernel

def rows217_0 : PaidTree.Certified ledger witness217 :=
  PaidTree.certify check217_0

def face217 : Ticket ledger :=
  PaidTree.finishCover rows217_0 369737208643802311312542097959108372372783262 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![-3488,97,4948,-9800,-5916,-1451,-2247]), (1,![8219,3735,5817,1584,-5849,2728,7957]), (1,![-2861,-9139,6159,159,2164,1317,533]), (1,![3471,1576,1926,1181,5105,9417,-5596])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,9,11,15,17,18,32,36,43,67,78,86,99,123,133,141]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

def face259 : Ticket ledger :=
  PaidTree.finishCover rows259_0 2798492819382398105823521600877475624553116 (by decide +kernel)

def witness220 : List (Row 7) := [(1,![-6376,815,-7193,-1841,-1743,-9005,-354]), (1,![4149,1549,707,2512,-5002,-3976,9776]), (1,![-4986,-3265,6901,-8332,-5277,-1714,-1437]), (1,![-4151,-9286,313,4565,6637,355,-1484])]

theorem check220_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,15,17,36,43,78,86,123,133,142]) witness220 := by
  decide +kernel

def rows220_0 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_0

def face220 : Ticket ledger :=
  PaidTree.finishCover rows220_0 5586085969198092173215224696305178489553054 (by decide +kernel)

def witness221 : List (Row 7) := [(1,![-2895,1243,-3197,-1769,4352,3119,-8800]), (1,![7057,-476,215,8655,6130,7655,1224]), (1,![6438,9169,1593,-2407,-6508,670,4250]), (1,![-566,3757,-9336,4015,1048,-5585,1722])]

theorem check221_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,17,36,43,78,86,123,133,141,142]) witness221 := by
  decide +kernel

def rows221_0 : PaidTree.Certified ledger witness221 :=
  PaidTree.certify check221_0

def face221 : Ticket ledger :=
  PaidTree.finishCover rows221_0 8373679119014420065907189480386223677767838 (by decide +kernel)

def witness222 : List (Row 7) := [(1,![-1187,-1584,8504,-6962,-1357,5524,-4767]), (1,![1341,7303,-3786,-3469,-3389,-1127,-1324]), (1,![-9086,-4407,-1895,-5246,-1001,-7273,-3387]), (1,![3768,4970,3116,-3455,-9254,-3910,8001])]

theorem check222_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,15,17,18,36,43,86,133,141,144]) witness222 := by
  decide +kernel

def rows222_0 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_0

def face222 : Ticket ledger :=
  PaidTree.finishCover rows222_0 25099227384088421142429763499512355271114910 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![7755,8898,1152,760,-6754,-1361,9089]), (1,![-870,-2773,-5170,6033,3504,-2593,1041]), (1,![-5977,-279,-759,-7924,-6144,-9410,229]), (1,![-1828,3609,-8446,439,2077,-1683,-4028])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,14,17,23,32,43,86,137,139,145]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

def face223 : Ticket ledger :=
  PaidTree.finishCover rows223_0 45472613256378848826908927995667117211009182 (by decide +kernel)

def witness224 : List (Row 7) := [(1,![1706,-2117,-4661,8721,4442,-434,2396]), (1,![-9213,-9106,1042,-2815,2921,-4609,-5632]), (1,![104,-3538,1720,3998,7779,8771,-5443]), (1,![3487,-186,8614,-10,-3344,1262,5733])]

theorem check224_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,14,17,18,23,32,43,86,139,145]) witness224 := by
  decide +kernel

def rows224_0 : PaidTree.Certified ledger witness224 :=
  PaidTree.certify check224_0

def face224 : Ticket ledger :=
  PaidTree.finishCover rows224_0 45298388684515328333615680196662051887005854 (by decide +kernel)

def witness225 : List (Row 7) := [(1,![2223,-162,2319,865,4593,7321,-4856]), (1,![3287,-7256,3970,6435,3002,2769,4567]), (1,![8934,6782,53,6158,1822,6079,3313]), (1,![2099,-1140,8878,-4460,-8157,-1319,6675])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,14,18,23,43,78,91,109,112,133,138,140,143]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

def face225 : Ticket ledger :=
  PaidTree.finishCover rows225_0 12903507359483322976565156221582462142399164 (by decide +kernel)

def witness253 : List (Row 7) := [(1,![7744,3907,466,5036,-3158,498,9019]), (1,![2153,5891,-6766,2910,3804,2305,-4254]), (1,![-5933,-2936,-7341,2813,3299,-8903,-420]), (1,![-393,6432,273,-7630,-8040,-3890,-592])]

theorem check253_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,11,12,13,15,17,18,22,23,32,36,43,61,70]) witness253 := by
  decide +kernel

def rows253_0 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_0

theorem check253_1 :
    Thirteen.Loss.Test (select ledger ![78,83,86,91,109,112,133,137,138,140,143,154,155]) witness253 := by
  decide +kernel

def rows253_1 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_1

def face253 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows253_0 rows253_1) 68520966981817421134354628779506071174061145014 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![-770,1661,7229,-7255,-9111,-3232,3239]), (1,![-4537,5618,-6808,-5910,-605,-1759,-6819]), (1,![-5359,-3980,131,-3111,2918,466,-6011]), (1,![-7075,-7057,-1149,-1647,-2840,-9284,2611])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,18,43,83,91,109,112,138,140,143]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

def face226 : Ticket ledger :=
  PaidTree.finishCover rows226_0 12892618323741852955103503336158021655199932 (by decide +kernel)

def witness237 : List (Row 7) := [(1,![1424,5948,721,-3728,696,5734,-5273]), (1,![-8004,-7154,-3491,-1927,2509,-4634,-3702]), (1,![-4900,3514,-520,-9012,-6809,-6383,-1100]), (1,![3140,-1027,9326,-1061,-6842,-2205,7566])]

theorem check237_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,12,13,17,22,23,43,70,78,83,91,109,112]) witness237 := by
  decide +kernel

def rows237_0 : PaidTree.Certified ledger witness237 :=
  PaidTree.certify check237_0

theorem check237_1 :
    Thirteen.Loss.Test (select ledger ![138,140,143,154,160]) witness237 := by
  decide +kernel

def rows237_1 : PaidTree.Certified ledger witness237 :=
  PaidTree.certify check237_1

def face237 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows237_0 rows237_1) 1484350493032522018153572815142857624234429133758 (by decide +kernel)

def witness228 : List (Row 7) := [(1,![32,2677,-7497,4312,1978,-3241,942]), (1,![-4978,-2699,-6175,730,6894,2160,-9544]), (1,![-2910,-9162,932,3406,4289,738,-2018]), (1,![8168,1253,2182,8321,5488,9179,1977])]

theorem check228_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,14,23,43,91,109,110,133,138,140,143]) witness228 := by
  decide +kernel

def rows228_0 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_0

def face228 : Ticket ledger :=
  PaidTree.finishCover rows228_0 12903507355589100332361804045280932601544894 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![-6644,-5885,-4587,2219,8719,355,-8461]), (1,![-1329,-5692,1289,4833,1834,-1641,3087]), (1,![7196,3048,447,8454,2569,5245,3122]), (1,![-1503,4861,-8779,451,-3737,-8345,3014])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,18,43,109,133,138,140,143,148,149]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

def face229 : Ticket ledger :=
  PaidTree.finishCover rows229_0 1083339276883760934435562495654509110999908538 (by decide +kernel)

def witness231 : List (Row 7) := [(1,![7063,3543,8423,843,-3274,5209,5425]), (1,![1709,-1343,-806,5186,7623,8137,-4657]), (1,![4151,2247,-5321,8164,358,-2402,5958]), (1,![5470,8975,243,-2388,-5567,918,3653])]

theorem check231_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,18,43,109,138,140,143,148,149]) witness231 := by
  decide +kernel

def rows231_0 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_0

def face231 : Ticket ledger :=
  PaidTree.finishCover rows231_0 1083328387848019464404731667667071294417141950 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![2111,1888,7344,-9138,-8095,-1122,5942]), (1,![-5395,-6818,166,797,4232,-597,-4240]), (1,![-7823,-4007,-3930,-3440,617,-7503,-3593]), (1,![-2283,-5819,5527,-1997,4018,6484,-5812])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,43,109,133,138,140,143,148,149,150]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 2510586969589720815493848465104004247382393006 (by decide +kernel)

def witness233 : List (Row 7) := [(1,![5933,4707,8544,-2449,-6469,1692,7214]), (1,![7765,4627,-3094,8499,2688,4552,4744]), (1,![33,-5332,3924,4023,7129,7781,-4475]), (1,![2113,5288,-1409,-2354,-239,3978,-2322])]

theorem check233_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,14,18,23,43,83,109,110,134,138,143,151,152]) witness233 := by
  decide +kernel

def rows233_0 : PaidTree.Certified ledger witness233 :=
  PaidTree.certify check233_0

def face233 : Ticket ledger :=
  PaidTree.finishCover rows233_0 8575006756052181690300353794323805528486331070 (by decide +kernel)

def witness243 : List (Row 7) := [(1,![7474,1533,3252,5385,-3640,192,9320]), (1,![5842,6413,-2079,4045,5200,7785,-3542]), (1,![-2332,-4587,-6586,7120,7077,-1582,-701]), (1,![2128,-5954,6456,1975,3096,6067,-271])]

theorem check243_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,18,23,36,43,70,78,83,86,109,133,137,138,147]) witness243 := by
  decide +kernel

def rows243_0 : PaidTree.Certified ledger witness243 :=
  PaidTree.certify check243_0

theorem check243_1 :
    Thirteen.Loss.Test (select ledger ![151,152,154,155]) witness243 := by
  decide +kernel

def rows243_1 : PaidTree.Certified ledger witness243 :=
  PaidTree.certify check243_1

def face243 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows243_0 rows243_1) 77250314930462059630985101592350730121417851836 (by decide +kernel)

def witness234 : List (Row 7) := [(1,![-8333,-9452,-1443,-823,2406,-4902,-4292]), (1,![5177,-2048,8144,3996,117,3972,4931]), (1,![1778,-874,-1355,4709,-1908,-5306,6284]), (1,![-745,2379,5451,-7819,-9514,-5656,4212])]

theorem check234_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,14,23,43,83,109,138,147]) witness234 := by
  decide +kernel

def rows234_0 : PaidTree.Certified ledger witness234 :=
  PaidTree.certify check234_0

def face234 : Ticket ledger :=
  PaidTree.finishCover rows234_0 178754410732621063235860501789689164236604094 (by decide +kernel)

def witness235 : List (Row 7) := [(1,![1706,-6939,4220,8058,4827,3185,3337]), (1,![7319,2128,7906,743,-5041,3633,6934]), (1,![-5153,-2851,914,-5339,-6146,-8341,4214]), (1,![-4115,-6257,4337,-2445,3672,2654,-4794])]

theorem check235_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,18,23,36,43,78,109,133,137,138]) witness235 := by
  decide +kernel

def rows235_0 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_0

def face235 : Ticket ledger :=
  PaidTree.finishCover rows235_0 533562751981068618329656292931846711541946 (by decide +kernel)

def witness247 : List (Row 7) := [(1,![-5622,2211,-1345,-7896,-6044,-6242,-1660]), (1,![6548,5123,7026,-2650,-7633,1840,5635]), (1,![3839,7951,-3733,-1062,1167,5603,-4567]), (1,![-3276,-2369,5904,-5427,1948,5121,-6678])]

theorem check247_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,9,17,18,22,23,36,43,61,78,109,137,138,154]) witness247 := by
  decide +kernel

def rows247_0 : PaidTree.Certified ledger witness247 :=
  PaidTree.certify check247_0

def face247 : Ticket ledger :=
  PaidTree.finishCover rows247_0 22836485757011597695520074341803259221470741150 (by decide +kernel)

def witness239 : List (Row 7) := [(1,![940,-6110,5361,3463,1277,1513,2770]), (1,![-8838,247,-6939,-7701,-635,-6146,-5518]), (1,![-3289,-5963,94,1451,-2995,-7235,5743]), (1,![3186,5197,4803,-5153,-9432,-2750,5371])]

theorem check239_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,23,43,78,86,133,155,156,157]) witness239 := by
  decide +kernel

def rows239_0 : PaidTree.Certified ledger witness239 :=
  PaidTree.certify check239_0

def face239 : Ticket ledger :=
  PaidTree.finishCover rows239_0 319703494055170754827164561468584597086894293434 (by decide +kernel)

def witness240 : List (Row 7) := [(1,![7453,7554,5155,-2085,-4870,5049,2003]), (1,![433,1081,1151,-1541,-8002,-7477,7635]), (1,![6150,1114,-1450,8695,3481,3819,3118]), (1,![2532,-6363,8364,4199,311,1995,5285])]

theorem check240_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,23,36,43,78,86,133,156]) witness240 := by
  decide +kernel

def rows240_0 : PaidTree.Certified ledger witness240 :=
  PaidTree.certify check240_0

def face240 : Ticket ledger :=
  PaidTree.finishCover rows240_0 91343863222217173857838806356665375334374310842 (by decide +kernel)

def witness242 : List (Row 7) := [(1,![4001,-1979,8796,274,-1297,4560,2595]), (1,![3159,6371,4566,-4423,-9141,-3343,6270]), (1,![4447,7433,-1162,307,2730,7409,-4422]), (1,![7362,-460,626,8957,2697,3620,5861])]

theorem check242_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,23,43,78,86,137,146]) witness242 := by
  decide +kernel

def rows242_0 : PaidTree.Certified ledger witness242 :=
  PaidTree.certify check242_0

def face242 : Ticket ledger :=
  PaidTree.finishCover rows242_0 89377205365986013137109604799847231924470718 (by decide +kernel)

def witness244 : List (Row 7) := [(1,![8122,4317,7376,1220,-5782,2356,8127]), (1,![-3825,-4409,6331,-6164,-1470,835,-3337]), (1,![-3909,2037,-1666,-5722,-7603,-9054,3474]), (1,![-2020,-7598,-1645,5267,2560,-3425,3272])]

theorem check244_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,23,43,86,133,134,158]) witness244 := by
  decide +kernel

def rows244_0 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_0

def face244 : Ticket ledger :=
  PaidTree.finishCover rows244_0 365375441999832953961091071915488413427014042558 (by decide +kernel)

def witness245 : List (Row 7) := [(1,![-7852,-6448,-5611,514,6704,-1697,-6541]), (1,![844,5508,-8106,2285,1957,-770,-1528]), (1,![-5214,-1251,-1373,-4010,-6488,-9768,3835]), (1,![-3227,5146,941,-8854,-3015,1038,-6335])]

theorem check245_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,8,17,22,23,43,61,70,78,138]) witness245 := by
  decide +kernel

def rows245_0 : PaidTree.Certified ledger witness245 :=
  PaidTree.certify check245_0

def face245 : Ticket ledger :=
  PaidTree.finishCover rows245_0 348449143727040986889909950386310672941470 (by decide +kernel)

def witness260 : List (Row 7) := [(1,![3602,2346,3387,-603,3469,8970,-5392]), (1,![-7524,-350,-6889,-3306,3791,-3085,-8131]), (1,![4438,9708,-3218,-409,-4100,-895,2181]), (1,![3266,285,-5538,9407,7533,3031,-115])]

theorem check260_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,9,11,17,18,22,23,32,36,43,61,67,70,78,99,133]) witness260 := by
  decide +kernel

def rows260_0 : PaidTree.Certified ledger witness260 :=
  PaidTree.certify check260_0

theorem check260_1 :
    Thirteen.Loss.Test (select ledger ![138]) witness260 := by
  decide +kernel

def rows260_1 : PaidTree.Certified ledger witness260 :=
  PaidTree.certify check260_1

def face260 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows260_0 rows260_1) 359338179469144843020999626477538298432412 (by decide +kernel)

def witness249 : List (Row 7) := [(1,![567,-7641,6883,778,-909,1235,4255]), (1,![-4853,-4646,-6255,4807,7767,-1687,-4103]), (1,![-8331,-4268,1645,-8642,-1712,-3027,-5632]), (1,![-2584,1332,-3280,-1249,-5990,-9297,5770])]

theorem check249_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,8,11,15,17,18,23,43,61,78,159]) witness249 := by
  decide +kernel

def rows249_0 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_0

def face249 : Ticket ledger :=
  PaidTree.finishCover rows249_0 730750818665451459101842718591902265290575481244 (by decide +kernel)

def witness251 : List (Row 7) := [(1,![5649,3791,-4680,7904,4883,4594,-331]), (1,![-6890,-597,-7378,-1656,625,-7479,-2671]), (1,![-2676,-9005,2478,4748,8071,4538,-3514]), (1,![3663,-2034,4180,3493,-3254,-1527,8965])]

theorem check251_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,8,11,15,17,23,43,61,78,89,159]) witness251 := by
  decide +kernel

def rows251_0 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_0

def face251 : Ticket ledger :=
  PaidTree.finishCover rows251_0 730750818665451459102461688611544955428024781210 (by decide +kernel)

def witness252 : List (Row 7) := [(1,![661,-94,-3401,4611,-2281,-6259,6947]), (1,![-333,-8192,6058,4997,6084,5141,-5]), (1,![-9869,-5616,-4108,-3117,3946,-5029,-6271]), (1,![1419,1144,-5900,6634,6494,3010,-3517])]

theorem check252_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,8,11,15,17,18,23,43,61,89,159]) witness252 := by
  decide +kernel

def rows252_0 : PaidTree.Certified ledger witness252 :=
  PaidTree.certify check252_0

def face252 : Ticket ledger :=
  PaidTree.finishCover rows252_0 730750818665451459102461386380090051770731366810 (by decide +kernel)

def witness254 : List (Row 7) := [(1,![-809,-6486,5953,-189,1743,3132,-807]), (1,![1816,6494,1681,-4476,2,6169,-5735]), (1,![-9325,-1938,-2813,-7478,-1868,-6513,-4789]), (1,![3009,3460,7334,-4896,-9666,-3110,6594])]

theorem check254_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,12,13,32,43,65,78,83]) witness254 := by
  decide +kernel

def rows254_0 : PaidTree.Certified ledger witness254 :=
  PaidTree.certify check254_0

def face254 : Ticket ledger :=
  PaidTree.finishCover rows254_0 9973674905317638498431422 (by decide +kernel)

def witness255 : List (Row 7) := [(1,![-1999,5144,-8896,-890,4554,4013,-8112]), (1,![2069,-6361,-1197,9256,7622,3721,1917]), (1,![-5608,-4553,1683,-2934,-2653,-8015,1953]), (1,![-7761,-3508,-4069,-2209,3753,-2401,-5164])]

theorem check255_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,12,13,43,65,78,100,135]) witness255 := by
  decide +kernel

def rows255_0 : PaidTree.Certified ledger witness255 :=
  PaidTree.certify check255_0

def face255 : Ticket ledger :=
  PaidTree.finishCover rows255_0 43556142967147774225808527553363840086718 (by decide +kernel)

def witness256 : List (Row 7) := [(1,![-9426,-1523,-4335,-6472,806,-5666,-5679]), (1,![2146,6051,4800,-7363,-8323,-2778,2444]), (1,![2510,-5585,5491,1737,1145,4928,1869]), (1,![-451,5462,-5288,917,5359,5988,-7632])]

theorem check256_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,11,12,13,43,65,78,100]) witness256 := by
  decide +kernel

def rows256_0 : PaidTree.Certified ledger witness256 :=
  PaidTree.certify check256_0

def face256 : Ticket ledger :=
  PaidTree.finishCover rows256_0 1267650902496577802097509022142 (by decide +kernel)

def witness258 : List (Row 7) := [(1,![879,-6669,7088,3558,-109,-73,5755]), (1,![-1986,3025,179,-6302,-9546,-7200,4433]), (1,![7703,4841,-2364,6310,-1428,783,6857]), (1,![5992,4785,6641,-2787,-2606,6892,-409])]

theorem check258_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,8,9,15,17,32,43,65,78,101,106]) witness258 := by
  decide +kernel

def rows258_0 : PaidTree.Certified ledger witness258 :=
  PaidTree.certify check258_0

def face258 : Ticket ledger :=
  PaidTree.finishCover rows258_0 83664939917331488899387512488858 (by decide +kernel)

def witness262 : List (Row 7) := [(1,![-4503,-8090,4369,-2404,1824,362,-3071]), (1,![5448,1305,243,5777,6905,9730,-3482]), (1,![3407,5360,7030,-5638,-6836,1620,2519]), (1,![-6196,2017,-5602,-5388,1489,-1591,-8489])]

theorem check262_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,20,32,43,65,67,78,99]) witness262 := by
  decide +kernel

def rows262_0 : PaidTree.Certified ledger witness262 :=
  PaidTree.certify check262_0

def face262 : Ticket ledger :=
  PaidTree.finishCover rows262_0 633825602530037053943129834428 (by decide +kernel)

def witness263 : List (Row 7) := [(1,![-738,-1796,2408,-1182,5022,7510,-6379]), (1,![-5799,-7775,-6804,5053,6665,-3827,-1532]), (1,![-1062,5993,-6909,-478,4033,2496,-6354]), (1,![8041,601,-356,8532,3750,4763,4068])]

theorem check263_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,12,13,20,32,43,65,78,137]) witness263 := by
  decide +kernel

def rows263_0 : PaidTree.Certified ledger witness263 :=
  PaidTree.certify check263_0

def face263 : Ticket ledger :=
  PaidTree.finishCover rows263_0 174224571863520493595516147405670426096316 (by decide +kernel)

def witness264 : List (Row 7) := [(1,![-1551,-4615,-186,1847,6836,5695,-6135]), (1,![4399,5863,-4904,5059,5105,5966,-3001]), (1,![6887,5111,8074,-1506,-4748,4725,3865]), (1,![5547,-4262,3268,8287,2153,3100,6194])]

theorem check264_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,12,13,20,43,65,78,137]) witness264 := by
  decide +kernel

def rows264_0 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_0

def face264 : Ticket ledger :=
  PaidTree.finishCover rows264_0 174224571863520493595516147405666131129276 (by decide +kernel)

def witness269 : List (Row 7) := [(1,![5304,6398,6356,-2404,-5174,1999,4867]), (1,![4278,3417,7505,-1077,-3701,2188,4609]), (1,![6459,3679,471,9369,1837,6367,3777]), (1,![3436,5815,1734,-2291,-7491,-7116,6384])]

theorem check269_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,12,13,14,75,118]) witness269 := by
  decide +kernel

def rows269_0 : PaidTree.Certified ledger witness269 :=
  PaidTree.certify check269_0

def face269 : Ticket ledger :=
  PaidTree.finishCover rows269_0 332306998946266747157814722231825406 (by decide +kernel)

def witness276 : List (Row 7) := [(1,![8637,7822,-5411,5088,-4512,-5662,9255]), (1,![-1519,-5981,393,7052,7194,4619,-824]), (1,![1471,-1379,4668,-1770,-902,4761,604]), (1,![-4571,-1049,-6981,4605,5200,-4888,-3642])]

theorem check276_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,10,11,14,15,19,161,162]) witness276 := by
  decide +kernel

def rows276_0 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_0

def face276 : Ticket ledger :=
  PaidTree.finishCover rows276_0 8769009823985417509222108996297698117935595834591 (by decide +kernel)

def witness309 : List (Row 7) := [(1,![2425,6511,-4110,1095,-4118,-6039,4670]), (1,![-4469,-4451,-6215,7768,8724,-728,-4210]), (1,![3635,-3637,6619,556,1365,7913,335]), (1,![-7803,-4953,795,-6174,2243,590,-7766])]

theorem check309_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,12,14,15,19,161,162,163,164]) witness309 := by
  decide +kernel

def rows309_0 : PaidTree.Certified ledger witness309 :=
  PaidTree.certify check309_0

def face309 : Ticket ledger :=
  PaidTree.finishCover rows309_0 43845049119927087546110544981488490589677976870398 (by decide +kernel)

def witness282 : List (Row 7) := [(1,![7547,-934,4551,8288,-469,3577,7473]), (1,![1813,-2596,5484,715,-2408,-163,6056]), (1,![260,2258,-1753,-3186,-3929,-4866,1401]), (1,![6297,9341,-6789,-4539,-8860,-7966,2339])]

theorem check282_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,10,11,15,20,72,161,162]) witness282 := by
  decide +kernel

def rows282_0 : PaidTree.Certified ledger witness282 :=
  PaidTree.certify check282_0

def face282 : Ticket ledger :=
  PaidTree.finishCover rows282_0 8769009823985417509222109001020064600805241556219 (by decide +kernel)

def witness283 : List (Row 7) := [(1,![3635,4476,-656,-3992,-5512,-4030,1754]), (1,![-5196,-1695,-4562,2533,6561,4059,-7178]), (1,![-7383,-5828,5644,-3561,3135,4581,-3012]), (1,![2287,-6563,6846,8058,4086,6802,6024])]

theorem check283_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,10,11,12,20,72,161,162]) witness283 := by
  decide +kernel

def rows283_0 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_0

def face283 : Ticket ledger :=
  PaidTree.finishCover rows283_0 8769009823985417509222109001020064600805241527547 (by decide +kernel)

def witness284 : List (Row 7) := [(1,![-1415,-1678,2991,-4577,-4963,-4521,5042]), (1,![1598,-9063,8465,7400,6103,8832,2100]), (1,![6959,1643,4395,1184,-5018,1186,6399]), (1,![6854,3507,223,4780,-3593,-353,5404])]

theorem check284_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,10,11,12,14,15,19,24,72,78,161,162]) witness284 := by
  decide +kernel

def rows284_0 : PaidTree.Certified ledger witness284 :=
  PaidTree.certify check284_0

def face284 : Ticket ledger :=
  PaidTree.finishCover rows284_0 8769009823985417509222109303251519504462551506362 (by decide +kernel)

def witness286 : List (Row 7) := [(1,![1424,201,-4995,9339,8597,1381,-597]), (1,![7823,9264,-4374,-482,-5037,-5070,2579]), (1,![-3888,-996,-717,-2529,214,-53,-4011]), (1,![-4649,3620,-7440,-2471,792,-8506,-8767])]

theorem check286_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,10,11,15,72,74,161,162]) witness286 := by
  decide +kernel

def rows286_0 : PaidTree.Certified ledger witness286 :=
  PaidTree.certify check286_0

def face286 : Ticket ledger :=
  PaidTree.finishCover rows286_0 8769009823985417509222109019909530532283821362423 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![-2815,1349,-4141,455,1287,-5884,-2973]), (1,![-8997,-8231,4619,-1628,4956,5107,-3988]), (1,![-3064,4559,-7156,-825,1788,-5178,-8494]), (1,![1307,-3101,-3207,9820,8399,3528,1755])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,10,11,14,15,19,72,74,161,162]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

def face287 : Ticket ledger :=
  PaidTree.finishCover rows287_0 8769009823985417509222109019909530532283821902999 (by decide +kernel)

def witness310 : List (Row 7) := [(1,![-676,-764,-2506,5093,5222,1793,-1205]), (1,![1517,-3013,276,8405,6523,4495,2282]), (1,![-8494,-8383,971,-1818,4217,2464,-4931]), (1,![5006,-4474,9626,-284,-3515,8394,8306])]

theorem check310_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,11,12,14,15,19,24,72,74,78,161,162]) witness310 := by
  decide +kernel

def rows310_0 : PaidTree.Certified ledger witness310 :=
  PaidTree.certify check310_0

def face310 : Ticket ledger :=
  PaidTree.finishCover rows310_0 8769009823985417509222109322140985435941132361206 (by decide +kernel)

def witness290 : List (Row 7) := [(1,![7594,2686,4021,-6578,-8255,-625,8396]), (1,![-3159,99,-2337,109,2794,381,-5031]), (1,![-3416,990,-1159,-7206,-4328,-7341,566]), (1,![4545,9579,-8774,2178,-2292,-6748,-1961])]

theorem check290_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,10,11,14,15,25,68,72,161,162]) witness290 := by
  decide +kernel

def rows290_0 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_0

def face290 : Ticket ledger :=
  PaidTree.finishCover rows290_0 8769009823985417509222109001315212505984626904303 (by decide +kernel)

def witness295 : List (Row 7) := [(1,![-389,-4223,558,7197,3675,1381,1668]), (1,![-8723,122,-6691,-1516,1480,-8095,-3261]), (1,![-2009,891,-5406,6757,8190,4195,-9282]), (1,![4438,9018,-5066,457,-4147,-3863,629])]

theorem check295_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,8,10,11,12,14,15,19,20,24,25,72,78,161,162]) witness295 := by
  decide +kernel

def rows295_0 : PaidTree.Certified ledger witness295 :=
  PaidTree.certify check295_0

def face295 : Ticket ledger :=
  PaidTree.finishCover rows295_0 8769009823985417509222109303251519504462586109358 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![-5449,-4777,-4731,8950,8983,415,-5893]), (1,![972,-4664,6213,1653,1020,5597,4134]), (1,![985,3431,-5025,1756,-1999,-7916,3079]), (1,![8267,6604,-3705,3746,-3772,-2408,6218])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,10,11,14,15,20,68,161,162]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

def face292 : Ticket ledger :=
  PaidTree.finishCover rows292_0 8769009823985417509222108996592846023114949184719 (by decide +kernel)

def witness293 : List (Row 7) := [(1,![5481,594,5618,-3477,-6032,-2131,8010]), (1,![-4476,-8446,2997,6904,7824,9324,-627]), (1,![-2440,2873,-5427,-138,1468,-2121,-5825]), (1,![-6628,-4473,5474,-6339,-459,1996,-1214])]

theorem check293_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,10,11,19,20,72,161,162]) witness293 := by
  decide +kernel

def rows293_0 : PaidTree.Certified ledger witness293 :=
  PaidTree.certify check293_0

def face293 : Ticket ledger :=
  PaidTree.finishCover rows293_0 8769009823985417509222109001020064600805242047727 (by decide +kernel)

def witness294 : List (Row 7) := [(1,![1678,699,4169,-9811,-6262,-2465,2815]), (1,![717,-4196,4574,970,847,4954,2925]), (1,![-9749,-6087,-2350,985,7717,5781,-7448]), (1,![-1258,6694,-7492,-1335,-687,-5993,-5292])]

theorem check294_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,10,11,12,19,20,72,161,162]) witness294 := by
  decide +kernel

def rows294_0 : PaidTree.Certified ledger witness294 :=
  PaidTree.certify check294_0

def face294 : Ticket ledger :=
  PaidTree.finishCover rows294_0 8769009823985417509222109001020064600805242051822 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![6375,9140,-7643,2413,-1129,-8291,380]), (1,![7210,-51,4338,2988,-2171,-1703,8601]), (1,![2704,-918,4637,-1741,-4145,-2859,5063]), (1,![-153,-3947,-1106,9065,8763,4488,444])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,10,11,72,74,161,162]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

def face296 : Ticket ledger :=
  PaidTree.finishCover rows296_0 8769009823985417509222109019909530532283821329663 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
