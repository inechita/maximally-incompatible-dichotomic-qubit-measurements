import QubitMeasurements.Seven.TenJoint1529AltLeftBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness91 : List (Row 7) := [(1,![6394,7949,-5591,-8369,-553,7582,-1652]), (1,![-7208,391,-6777,1181,6168,1033,-7660]), (1,![2220,-5121,4762,-3364,1694,-453,6002]), (1,![-1487,-3227,-342,-4150,7666,6420,-1598])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,56,57,59,63,87,95,96]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

def face91 : Ticket ledger :=
  PaidTree.finishCover rows91_0 118996986286349080193807709184 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![1374,-7123,8532,3267,-2367,-6342,8878]), (1,![-3643,906,-4541,911,-1459,-6329,-267]), (1,![4771,6351,-2008,1192,-9602,-2814,1542]), (1,![-7878,-2843,1588,9330,206,-3431,-4326])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![10,13,14,50,51,52,54,56,58,59,62,63,87,91,95,97,102,103]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 15412508231622692797504091612160 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-5329,782,25,7078,-921,354,-6021]), (1,![6949,372,6036,318,-7348,-2206,6522]), (1,![2103,6122,-3338,1419,-6554,-887,-1631]), (1,![4343,7858,-7239,-6911,1476,9706,-4305])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![10,13,50,51,52,54,58,59,62,63,74,87,91,95,97]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 200701047773333853428196058112 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![1536,5864,-6743,-9186,4994,1396,-1087]), (1,![-5737,-2849,-3709,25,1975,-6257,-353]), (1,![2230,3579,451,967,-8380,-7159,5784]), (1,![7729,-6683,6368,-3829,-957,2761,8076])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,47,49,51,52,54,55,56,57,59,62,65,66,73,74,75,77]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

theorem check153_1 :
    Thirteen.Loss.Test (select ledger ![80,84,91,96,99,100,102,108,116,121,127,130]) witness153 := by
  decide +kernel

def rows153_1 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_1

def face153 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows153_0 rows153_1) 1534012515457886245931811372013178614784 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![9158,-353,1955,-6856,-539,1904,7479]), (1,![-3930,-786,-6214,-4092,5104,-2613,-1514]), (1,![-694,-9921,6669,1632,838,-3215,5181]), (1,![-426,-906,-3614,-5793,8541,8899,-3860])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,51,52,54,56,57,58,59,62,74,85,91,99]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 636339884714096380637268177920 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![-6226,-506,-1799,7936,871,-1457,-6472]), (1,![-7407,-2086,-7529,-4,5410,-3861,-4086]), (1,![-1979,-7909,5690,5723,-2728,-7137,6143]), (1,![-1564,-5729,2773,-2062,7906,5657,-1912])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,56,57,59,62,63,65,66,71,91,98,99,100]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

theorem check98_1 :
    Thirteen.Loss.Test (select ledger ![101,102,103,104,106]) witness98 := by
  decide +kernel

def rows98_1 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_1

def face98 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows98_0 rows98_1) 121380020854418053247023766860800 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![3982,-3901,7662,1658,-6727,-7360,9116]), (1,![-1609,-4147,5866,5050,-710,-508,94]), (1,![-8804,-7269,-2607,3809,4816,-6214,-2173]), (1,![2004,-3837,-269,-7565,5570,2636,3485])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,59,62,63,85,91,99,100,101,103]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 14580496468343873960400918705152 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![7318,358,7121,-2234,-887,8542,2028]), (1,![-1478,6929,-6876,-3039,3936,4081,-7717]), (1,![-5004,-2179,936,8885,1529,852,-5320]), (1,![4383,6863,1058,2607,-9020,-3104,2832])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,52,54,55,56,57,59,62,63,65,66,67,75,77,84,90]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

theorem check139_1 :
    Thirteen.Loss.Test (select ledger ![91,98,99,100,101,102,103,108,109,111,112,113,116,121,123,125]) witness139 := by
  decide +kernel

def rows139_1 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_1

def face139 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows139_0 rows139_1) 55929819136599176774080735245328479232 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![-1937,-8941,5130,-2353,8179,2883,1605]), (1,![2034,279,6236,6695,-1977,6099,-2549]), (1,![-9423,-1321,-2157,6422,2494,-1662,-5669]), (1,![1814,-4269,5488,2895,-4792,-7191,7666])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![10,13,14,50,52,54,56,58,59,62,63,91,99,101,103]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 13312807182489774926941000852480 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![-6188,5645,-8156,1252,2444,2998,-8752]), (1,![4402,6801,468,4592,-9577,-1412,398]), (1,![-935,-624,5038,5603,1448,7806,-4819]), (1,![6437,4634,-2803,-6778,426,5297,-103])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![10,13,14,50,52,54,58,59,62,63,85,91,99,101,103]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 13312845868115930537480553522176 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-11,6352,-9105,-6978,4396,6275,-6624]), (1,![3125,-4370,3076,-5651,4428,4139,4622]), (1,![1202,3403,-2414,222,-4943,-5973,2155]), (1,![9422,5380,1336,-4393,-6051,2793,5486])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,47,50,51,52,54,56,57,58,62,75,85,91,102,103,108,116]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 83416482612021896408506310315766784 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![4351,-8173,8853,-1022,4884,3593,3937]), (1,![4086,1293,-3992,-9535,-1812,-4813,6178]), (1,![-6108,-2824,-1868,-2101,8404,2866,-4980]), (1,![5201,4851,1479,1897,-1488,7462,-4638])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![10,14,50,52,54,56,58,59,62,63,65,66,91,99,105]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 41201120387621502224310728672256 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![4556,-2216,2525,-1932,-4401,-7863,9139]), (1,![2924,5911,2142,7140,-8742,-1183,-639]), (1,![-5223,-6889,5837,5949,1174,-3231,831]), (1,![6588,-3560,7412,-3143,1675,5129,3918])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![10,14,51,52,54,56,58,59,60,62,63,66,71,98,99]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 950737952622091766932520846336 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![-8158,3182,-5673,5866,26,-1948,-8010]), (1,![1703,-38,7702,8052,-5892,-989,1175]), (1,![3826,7297,-2859,787,-8055,-6240,4108]), (1,![3986,6050,557,-339,-613,7501,-4190])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![10,14,50,51,52,54,56,60,62,63,66,71,98,99,106]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 82080376367227909897492977697792 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![3679,4814,3063,5127,-9434,-6742,6368]), (1,![-4975,-2679,-3940,-1289,3150,-3405,-1679]), (1,![-1774,-7668,6756,6782,1015,4076,-2062]), (1,![7651,-3292,5424,-5103,138,5130,7236])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,56,57,58,66,74,87,95,107]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

def face120 : Ticket ledger :=
  PaidTree.finishCover rows120_0 162299045671939225468335705576448 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![-1606,-4206,3169,5726,-4125,-5875,4134]), (1,![-7250,-1206,-7575,-2959,6378,-2806,-5606]), (1,![6696,3989,-874,-7644,-657,2316,6845]), (1,![-25,8057,-5638,-82,-6470,-7227,2144])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,57,58,66,74,87,91,95]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

def face119 : Ticket ledger :=
  PaidTree.finishCover rows119_0 42244722804360779713455608832 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![-1112,5700,-7897,-7263,4875,2074,-4570]), (1,![1979,1712,-2802,-5076,-355,-2439,5145]), (1,![-6274,-8013,-618,488,8524,2526,-6466]), (1,![7448,-601,5421,-4608,1850,9130,3287])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,57,66,74,87,91,95,107]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 162301521552017435940915314185216 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![-2538,-821,-643,-50,6066,6652,-8005]), (1,![-2189,-4050,-3042,-6307,7755,2396,-1293]), (1,![9034,5037,2081,-7108,-1700,5818,4696]), (1,![2672,-7585,9273,3111,401,4017,3489])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,56,57,66,87,88,91,107]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 162262216936880731243302724064256 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![4120,3841,4394,5393,-9336,-3213,4523]), (1,![680,8925,-7701,-4822,-1407,-1973,-1511]), (1,![3785,2171,2534,-2359,2479,8822,-3178]), (1,![-8260,-932,-3866,6487,2168,-2817,-8194])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,56,57,66,68,88,91,107]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

def face123 : Ticket ledger :=
  PaidTree.finishCover rows123_0 162262062194670968475947714499584 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![510,-1883,-3115,-7658,1500,-3943,4581]), (1,![6853,1281,3998,-6010,1675,8709,1019]), (1,![3046,-6927,8402,2266,-3271,-1404,7227]), (1,![-6594,-6842,-1921,262,9177,2572,-5072])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,52,54,55,56,57,66,68,88,91,107]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 162262062194670966224147900822528 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![-3032,2536,-4994,1923,-985,-3988,-2765]), (1,![6089,7390,-1144,-9709,1460,8583,-1553]), (1,![6248,4486,2949,-1157,-9605,-2608,7353]), (1,![3831,-4338,8064,830,-2150,1900,5988])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,55,56,57,65,91,109,111]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 3245188012464383010177534413272064 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![3387,9690,-6119,-6095,-3908,223,-767]), (1,![-1516,-1334,-624,203,1884,-196,-986]), (1,![4233,-764,5361,3169,-9000,-4586,9151]), (1,![8263,1929,5780,-7263,398,8880,3831])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,57,62,65,91,109,110,112]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 7139410656365508271203831049638912 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![345,4589,-5694,-7021,4363,3524,-3586]), (1,![-9355,-3294,-6828,4773,6992,-2934,-8642]), (1,![-314,5489,-4447,1283,-5398,-5262,46]), (1,![-3499,-6160,1074,5125,-1706,-7160,3527])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,55,57,65,91,109,110,112]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 7139410656365503659517812622259200 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![3463,-516,6831,6189,-8466,-3157,5111]), (1,![8726,3592,5639,-2874,-3118,6912,2778]), (1,![3160,-3995,630,-7051,-1298,-4861,8126]), (1,![1363,8417,-4595,-1922,-4111,-4313,328])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,52,54,55,57,62,65,91,96,99,108,109,112]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 6166568048852856467640905069786112 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![4060,-2105,-2388,-7802,777,-3714,7618]), (1,![-1770,2032,-5796,-5805,8027,5624,-5761]), (1,![-5869,-7339,-1988,-547,5264,-1924,-1432]), (1,![-6777,6128,-7532,2261,-2689,-7131,-2591])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,51,52,54,55,56,62,65,74,78,91,96,108]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 324600258022182120746790091248640 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![2174,-3201,20,-7030,2365,-266,5211]), (1,![-3530,-6557,2477,6962,-3966,-8672,4439]), (1,![-8554,-1067,-9420,1209,5784,-3354,-6686]), (1,![-3103,-6753,2259,792,6723,3669,-2902])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,55,56,59,65,66,75,94,98,99,102,108,111]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

theorem check157_1 :
    Thirteen.Loss.Test (select ledger ![112,113,114,119]) witness157 := by
  decide +kernel

def rows157_1 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_1

def face157 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows157_0 rows157_1) 703886784032557173371177156992857088 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-1066,-3279,4947,4607,3660,8098,-6102]), (1,![-2912,-9007,3853,1909,3082,-1114,2129]), (1,![9236,-1318,6457,-3931,-1818,4544,7074]), (1,![-2248,-2525,-4354,-7724,8589,3538,-2859])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,52,54,55,56,58,62,66,85,91,96,98,99,103,108]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 335692239138721615435507624334336 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![-2703,7447,-4558,2626,-889,877,-6777]), (1,![-1402,-3580,-2865,-6693,9416,6825,-4181]), (1,![-6159,-5189,2428,6896,2265,903,-5989]), (1,![-7264,-2187,-8069,-853,2324,-7199,-835])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,56,62,66,85,96,98,99,108]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 325548558456816923484407862416384 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![-202,-7686,5244,3383,-1490,-2490,3934]), (1,![-1734,-5622,-2792,-6505,9749,4676,-2643]), (1,![7684,-2512,7868,-104,10,7981,1904]), (1,![-6155,-1728,1668,6798,1650,2868,-8596])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,51,52,54,55,56,58,62,66,74,85,91,99,108]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

def face142 : Ticket ledger :=
  PaidTree.finishCover rows142_0 325154893543213925592944766637056 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![8998,4699,2687,-3860,-7709,-175,7074]), (1,![3666,-2012,7947,2757,1781,8270,-2116]), (1,![1250,6920,-5144,-5144,2521,5170,-5617]), (1,![2004,-5095,1772,-7142,5571,2197,3730])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![10,14,50,52,54,55,56,62,63,65,66,91,98,99,104]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 21235623434026060488406217016320 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![8392,5727,-431,-3234,-7582,-1356,5452]), (1,![-1693,967,867,7102,-5503,-3823,917]), (1,![1256,4238,2245,6163,-738,7259,-7919]), (1,![5012,-6950,9696,1048,3416,5553,2589])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![10,14,50,52,54,55,56,58,62,63,65,66,91,99,104]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 20918710783969291368408192926720 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-8712,-5924,-4466,961,6648,-3063,-3571]), (1,![3511,-6278,6627,-5092,5582,7066,2376]), (1,![2114,4236,-5345,-8490,1943,1694,-395]), (1,![2698,-2744,2747,-1022,-4566,-6149,9024])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,51,52,54,55,56,62,63,65,66,71,98,99]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 950737952657004797143803778048 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![4917,-4387,812,-9408,5450,3848,4497]), (1,![4853,7992,-3130,-985,-7308,-4953,4856]), (1,![-612,4057,-2164,-484,2496,6140,-7046]), (1,![-7202,639,-9211,-3204,3261,-4790,-2554])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![10,14,51,52,54,55,56,58,60,62,63,66,71,98,99]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

def face148 : Ticket ledger :=
  PaidTree.finishCover rows148_0 950737952621551334977236386816 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![5961,-1641,2286,-8138,4672,7273,2006]), (1,![7322,4680,6471,4053,-7621,1106,3435]), (1,![-984,8267,-6385,-231,-1489,349,-4945]), (1,![-3143,-2653,3482,4156,4225,6763,-7727])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![10,14,50,51,52,54,55,56,60,62,63,66,71,98,99]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 950737952621264230500991517696 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-2349,-7673,721,-4171,9018,8133,-4869]), (1,![-2765,-1817,2020,5823,-2143,-2709,-526]), (1,![7877,248,3176,-3409,-935,4604,5523]), (1,![-4977,6143,-9235,-6087,3631,-2304,-6745])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,51,54,55,56,57,74,75,78,85,102,108]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 329589195103865997363884404528128 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![1977,-2670,4032,218,5167,9548,-4724]), (1,![-1154,-9411,3693,872,3041,-375,2261]), (1,![264,-1857,6858,9084,-7521,-1707,1152]), (1,![9730,-907,4801,-4081,-2734,2402,8439])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,49,51,52,54,55,56,57,74,75,78,102,108,115]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

def face152 : Ticket ledger :=
  PaidTree.finishCover rows152_0 41867964024696860803006271028483072 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![4164,9781,-2969,-2394,-4159,2906,-2603]), (1,![532,1615,-3714,-3254,-4143,-7091,5168]), (1,![-6195,-722,-2388,8905,-2549,-6407,-2663]), (1,![6631,-1083,8466,2086,-7682,-454,7707])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,52,54,55,56,57,59,67,75,89,90,94,101,102,108,116]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

theorem check156_1 :
    Thirteen.Loss.Test (select ledger ![117,120]) witness156 := by
  decide +kernel

def rows156_1 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_1

def face156 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows156_0 rows156_1) 1578790391115836010028739607375410176 (by decide +kernel)

def witness160 : List (Row 7) := [(1,![6447,-2251,8550,-1056,280,7666,3010]), (1,![670,7025,-4154,-2213,415,3672,-5940]), (1,![-91,-150,-3051,-7624,7667,5248,-2848]), (1,![7613,6749,-561,-5987,-6398,-437,6894])]

theorem check160_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,50,52,54,55,56,57,67,75,89,90,101,108,116,117,120]) witness160 := by
  decide +kernel

def rows160_0 : PaidTree.Certified ledger witness160 :=
  PaidTree.certify check160_0

def face160 : Ticket ledger :=
  PaidTree.finishCover rows160_0 1578785300706394467968729207361524736 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![-2883,-3920,-822,1958,-3137,-8932,4989]), (1,![-3892,-6095,-3486,-5127,9058,1626,-2076]), (1,![1754,-6725,8944,5067,-446,4044,924]), (1,![8570,1496,2674,-6647,-2810,1098,8362])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,50,52,54,55,57,75,85,89,101,102,108,116]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 83408874851510463165689188847735808 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![109,7755,-8717,-6659,542,-1883,-494]), (1,![-1998,3452,-64,6600,-5688,-3655,-2623]), (1,![-1068,-1287,-688,2285,-5249,-8585,6253]), (1,![-9738,-5126,-4850,2616,6307,-3063,-7331])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,50,52,54,55,57,75,85,89,101,108,116]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

def face163 : Ticket ledger :=
  PaidTree.finishCover rows163_0 83403804249109550248223939523269632 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![-7864,-6653,-2691,2433,8074,293,-7997]), (1,![3056,5206,-2929,-6489,1287,3657,-414]), (1,![-418,-3361,4357,6798,-5444,-5412,4498]), (1,![-5350,4160,-8073,2395,-1871,-7565,-3953])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,50,51,52,54,55,56,57,67,75,108,116]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

def face164 : Ticket ledger :=
  PaidTree.finishCover rows164_0 83401268290253595567324658604725248 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![-116,-1464,2797,6140,-7789,-8638,5775]), (1,![-1751,-9241,3950,858,2849,-556,3087]), (1,![6445,506,8334,676,-4605,4379,4357]), (1,![-7440,-3490,-2664,7816,3161,-2427,-6174])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,51,52,54,55,56,57,67,75,108,116]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 83401268290253595567183921116378112 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![-6669,55,-112,8002,-4298,-6673,-3324]), (1,![-528,4991,-1382,1362,-1390,948,-3745]), (1,![6507,-1750,9158,5332,-6095,2554,4873]), (1,![-3590,-8485,3767,2380,6513,6930,-7152])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,49,51,52,54,55,57,74,75,85,108,115]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 41862893460679342586107166474654720 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![239,-3614,4463,4220,-6107,-7642,5907]), (1,![-5512,-7589,-6155,-3806,7868,-235,-2402]), (1,![8275,572,6495,-6759,-767,5386,5325]), (1,![-1037,5384,-66,4689,-440,3538,-5562])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,49,50,51,52,54,55,59,70,75,79,80,83,84,102,108,116,122]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

theorem check174_1 :
    Thirteen.Loss.Test (select ledger ![128]) witness174 := by
  decide +kernel

def rows174_1 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_1

def face174 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows174_0 rows174_1) 345682685243001610105253317672651747328 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![-6050,3136,-6981,2905,3961,-633,-7938]), (1,![4296,4777,5903,3336,-3252,6667,-1740]), (1,![3223,5471,-3475,-8601,5299,7272,-2431]), (1,![5876,6115,2077,-2537,-6755,-1500,5295])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,49,50,52,54,55,57,59,70,77,79,82,83,84,102,116,121,122]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

theorem check183_1 :
    Thirteen.Loss.Test (select ledger ![124,125,126]) witness183 := by
  decide +kernel

def rows183_1 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_1

def face183 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows183_0 rows183_1) 156931985322993637840582228104093659136 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![-1425,108,-4404,-6304,8202,5637,-4651]), (1,![9550,5750,4556,-4580,-5662,4001,4754]), (1,![-585,421,-4832,-5887,-798,-7223,3995]), (1,![-2529,8169,-6040,2147,-132,-150,-6307])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,50,52,54,55,57,59,75,80,83,84,102]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

def face178 : Ticket ledger :=
  PaidTree.finishCover rows178_0 5070632661838120083308784153600 (by decide +kernel)

def witness185 : List (Row 7) := [(1,![394,7714,-4428,-2951,3414,5979,-6874]), (1,![-1588,3231,-7204,-4975,136,-5763,1164]), (1,![-78,-609,-2306,-5627,6591,4021,-1857]), (1,![-9864,-5446,-4812,5904,6698,-3853,-6922])]

theorem check185_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,47,50,52,54,55,57,59,77,82,84,102,103,121,123,124,125,126]) witness185 := by
  decide +kernel

def rows185_0 : PaidTree.Certified ledger witness185 :=
  PaidTree.certify check185_0

def face185 : Ticket ledger :=
  PaidTree.finishCover rows185_0 162165830697591268865917413099711771648 (by decide +kernel)

def witness186 : List (Row 7) := [(1,![5146,-2932,9632,3937,-8571,-246,6822]), (1,![-1007,-3237,-2344,-2956,814,-4732,3833]), (1,![-1822,-908,886,2317,4753,5300,-5730]), (1,![8316,8949,962,-8389,-1805,7031,2433])]

theorem check186_0 :
    Thirteen.Loss.Test (select ledger ![13,47,49,50,52,54,55,57,59,77,82,102,103,120,125,126]) witness186 := by
  decide +kernel

def rows186_0 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_0

def face186 : Ticket ledger :=
  PaidTree.finishCover rows186_0 128935130802949029230208965475861274624 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![5314,4749,4636,-1014,-1844,7819,-630]), (1,![1068,-6060,6547,5263,-7430,-5587,6939]), (1,![8312,5421,4176,-5601,-6327,2476,6954]), (1,![-1231,-3363,4266,6315,-1161,1225,-1754])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![12,13,47,49,50,52,54,55,57,59,77,82,103,120,125,126]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

def face187 : Ticket ledger :=
  PaidTree.finishCover rows187_0 128935125732346628317291359489048457216 (by decide +kernel)

def witness253 : List (Row 7) := [(1,![1280,-8015,7768,1336,2778,3748,4743]), (1,![6918,5262,592,-7993,1117,9042,-3408]), (1,![5437,2836,3649,3847,-7012,-807,4475]), (1,![4574,-68,5096,4417,-6468,-1878,6771])]

theorem check253_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,47,49,50,51,54,57,59,65,73,77,84,116,121,127,130,137]) witness253 := by
  decide +kernel

def rows253_0 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_0

theorem check253_1 :
    Thirteen.Loss.Test (select ledger ![138,140,141,142,143,144,145,147,149,150]) witness253 := by
  decide +kernel

def rows253_1 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_1

def face253 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows253_0 rows253_1) 2407610892594173582368369318711244729012483072 (by decide +kernel)

def witness191 : List (Row 7) := [(1,![-3036,-7933,6110,8893,-3908,-7162,3121]), (1,![-3401,2794,-3961,2339,4082,3828,-7769]), (1,![7056,4346,4658,-3928,-4120,5776,3468]), (1,![5423,3216,5026,4,-7146,815,4225])]

theorem check191_0 :
    Thirteen.Loss.Test (select ledger ![12,13,47,49,50,52,54,57,59,65,67,77,84,103,116,121,127,129,131]) witness191 := by
  decide +kernel

def rows191_0 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_0

def face191 : Ticket ledger :=
  PaidTree.finishCover rows191_0 3575706395552384551293186342227422490624 (by decide +kernel)

def witness196 : List (Row 7) := [(1,![-3751,2058,-7234,-2124,7457,5089,-7553]), (1,![-2389,-3953,3862,7508,-3938,-5877,1554]), (1,![6341,-386,5012,-6163,-1873,2822,6365]), (1,![-6324,-8943,-2761,1057,5036,-5619,95])]

theorem check196_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,49,50,51,52,54,57,59,65,77,80,84,116,121,127]) witness196 := by
  decide +kernel

def rows196_0 : PaidTree.Certified ledger witness196 :=
  PaidTree.certify check196_0

def face196 : Ticket ledger :=
  PaidTree.finishCover rows196_0 172882716201796323611852829037938372608 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![-5348,-7620,-311,1319,6416,-3080,660]), (1,![7665,4455,1779,-8712,140,8935,5199]), (1,![3195,-4022,9063,4712,-7547,-3264,7490]), (1,![-1553,2426,-3819,-372,1358,78,-4051])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![12,13,47,49,50,51,52,57,59,65,73,77,84,116,121,127,130]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

def face203 : Ticket ledger :=
  PaidTree.finishCover rows203_0 1534012183885548977984246736214105796608 (by decide +kernel)

def witness197 : List (Row 7) := [(1,![9950,5447,7120,-5382,-4758,5651,6339]), (1,![-817,3133,-4281,-4320,7629,8221,-7119]), (1,![330,3613,3501,6929,-4364,673,-2280]), (1,![453,6888,-4324,-2085,-299,-73,-1980])]

theorem check197_0 :
    Thirteen.Loss.Test (select ledger ![12,14,49,50,51,52,54,55,65,77,80,84,116,122,128]) witness197 := by
  decide +kernel

def rows197_0 : PaidTree.Certified ledger witness197 :=
  PaidTree.certify check197_0

def face197 : Ticket ledger :=
  PaidTree.finishCover rows197_0 345682355653835387088663199731022843904 (by decide +kernel)

def witness199 : List (Row 7) := [(1,![-5132,110,-3742,5699,572,-3722,-4812]), (1,![5796,3724,7969,2427,-7064,2446,3945]), (1,![1193,6969,-4248,-5597,6119,8705,-6398]), (1,![-6215,-6126,-2103,5503,3507,-2088,-4509])]

theorem check199_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,49,50,51,52,54,55,57,65,73,77,84,116,121,122,128,130]) witness199 := by
  decide +kernel

def rows199_0 : PaidTree.Certified ledger witness199 :=
  PaidTree.certify check199_0

def face199 : Ticket ledger :=
  PaidTree.finishCover rows199_0 1709470279329157873207026709876847964160 (by decide +kernel)

def witness207 : List (Row 7) := [(1,![-1109,6826,-8114,-664,-3148,-2637,-4012]), (1,![-3009,-5139,2310,6925,-3230,-7149,3364]), (1,![6952,4990,1844,-7145,-1642,6110,2155]), (1,![-6432,-1439,-5040,726,8771,2142,-8242])]

theorem check207_0 :
    Thirteen.Loss.Test (select ledger ![12,13,47,50,51,52,54,57,65,73,77,84,116,121,124,130]) witness207 := by
  decide +kernel

def rows207_0 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_0

def face207 : Ticket ledger :=
  PaidTree.finishCover rows207_0 1385138648357638400218461336158959841280 (by decide +kernel)

def witness206 : List (Row 7) := [(1,![-7718,-2038,-6527,2959,8454,13,-8948]), (1,![-2779,-191,-2805,821,3129,126,-3517]), (1,![-5685,-8524,-847,5332,-357,-9853,2461]), (1,![-607,-4809,6985,7882,-4311,-1697,1215])]

theorem check206_0 :
    Thirteen.Loss.Test (select ledger ![12,13,47,49,50,52,54,57,65,73,77,84,116,124,130]) witness206 := by
  decide +kernel

def rows206_0 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_0

def face206 : Ticket ledger :=
  PaidTree.finishCover rows206_0 1382480192366068568472652033188538888192 (by decide +kernel)

def witness209 : List (Row 7) := [(1,![-3901,-7387,2180,4971,2615,-1032,-616]), (1,![-3385,-5791,1961,8580,-4500,-8395,4721]), (1,![-6619,-3167,-5562,-1204,8284,645,-7737]), (1,![-5431,1360,-7775,-458,2064,-5294,-4177])]

theorem check209_0 :
    Thirteen.Loss.Test (select ledger ![12,47,49,50,51,54,55,57,67,73,77,84,116,121,129]) witness209 := by
  decide +kernel

def rows209_0 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_0

def face209 : Ticket ledger :=
  PaidTree.finishCover rows209_0 683306266583202819435963760920540221440 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![6427,1666,8697,3528,-6191,5432,2485]), (1,![1457,3307,-2027,-5004,6569,8391,-4954]), (1,![5181,9125,-2981,-6415,-3421,-39,2952]), (1,![-5450,1730,-3370,4621,2606,262,-7781])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![10,12,47,49,50,52,54,55,57,67,77,84,102,103,121,124,129,131,132,133]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

def face223 : Ticket ledger :=
  PaidTree.finishCover rows223_0 19760303400550386063403368306143739778048 (by decide +kernel)

def witness213 : List (Row 7) := [(1,![4787,2771,5960,96,-1660,7502,-370]), (1,![3450,-3834,7968,4335,-9372,-4526,8588]), (1,![-2216,-1501,548,3826,588,37,-2943]), (1,![7762,8680,812,-8157,-3006,4817,4176])]

theorem check213_0 :
    Thirteen.Loss.Test (select ledger ![12,47,49,50,52,54,55,57,67,73,77,84,124,129,131]) witness213 := by
  decide +kernel

def rows213_0 : PaidTree.Certified ledger witness213 :=
  PaidTree.certify check213_0

def face213 : Ticket ledger :=
  PaidTree.finishCover rows213_0 3424091317141962792121559683077156900864 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![3249,4726,2262,-1229,309,6843,-2035]), (1,![8442,2257,9104,-2154,-8524,920,9667]), (1,![-4168,-7965,3139,9241,-3570,-7116,1502]), (1,![887,3019,1455,2904,-3804,-1292,362])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![12,13,49,50,51,52,54,55,57,67,73,77,84,116,121,129]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

def face216 : Ticket ledger :=
  PaidTree.finishCover rows216_0 683306266583202819435968123782679244800 (by decide +kernel)

def witness215 : List (Row 7) := [(1,![2704,-3996,8252,5636,-7379,-2901,7116]), (1,![3016,6782,-2724,-3837,-2009,2379,-899]), (1,![-1928,-1909,-1506,-2198,6000,2356,-1884]), (1,![8936,5863,4710,-6976,-2346,8964,6707])]

theorem check215_0 :
    Thirteen.Loss.Test (select ledger ![12,47,49,50,51,52,55,57,67,73,77,84,116,121,129]) witness215 := by
  decide +kernel

def rows215_0 : PaidTree.Certified ledger witness215 :=
  PaidTree.certify check215_0

def face215 : Ticket ledger :=
  PaidTree.finishCover rows215_0 683306266583202819435950250121658109952 (by decide +kernel)

def witness224 : List (Row 7) := [(1,![-5605,-4259,-503,7076,-2880,-8065,187]), (1,![6219,5978,5872,2698,-7502,3048,2221]), (1,![5152,-4035,6211,-1202,-5732,-2716,9193]), (1,![-1829,-5461,5165,6418,1598,4274,-3240])]

theorem check224_0 :
    Thirteen.Loss.Test (select ledger ![10,12,49,50,52,54,55,57,77,82,84,102,124,132,133]) witness224 := by
  decide +kernel

def rows224_0 : PaidTree.Certified ledger witness224 :=
  PaidTree.certify check224_0

def face224 : Ticket ledger :=
  PaidTree.finishCover rows224_0 16354821265208231630753683770921405387776 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
