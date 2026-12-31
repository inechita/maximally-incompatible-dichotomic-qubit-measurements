import QubitMeasurements.Seven.TenJoint1529AltRightBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness803 : List (Row 7) := [(1,![-8829,-2967,-4716,6562,-1083,-1432,-3390]), (1,![-898,-5430,5954,659,-2657,-5378,2582]), (1,![4455,3948,-5605,5281,-6031,4142,2181]), (1,![1169,-6790,3297,-5347,-7442,7201,-8779])]

theorem check803_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,50,56,58,64,69,70,73,81,83,116,118,128,136,138,140,142]) witness803 := by
  decide +kernel

def rows803_0 : PaidTree.Certified ledger witness803 :=
  PaidTree.certify check803_0

theorem check803_1 :
    Thirteen.Loss.Test (select ledger ![169,192,200,231,239,241,244,248,249,250,254,255]) witness803 := by
  decide +kernel

def rows803_1 : PaidTree.Certified ledger witness803 :=
  PaidTree.certify check803_1

def face803 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows803_0 rows803_1) 90042946989641586404885839341654718025476052155025718840705628844185949831168 (by decide +kernel)

def witness714 : List (Row 7) := [(1,![4430,-755,3943,-7632,824,3519,-2369]), (1,![-6126,108,-7533,3136,203,3399,-5327]), (1,![2410,9970,-2475,4043,5965,-6252,7927]), (1,![6085,0,-4643,3945,-7980,6080,-1776])]

theorem check714_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,64,70,73,83,102,116,140,141,142,215,216,234,235]) witness714 := by
  decide +kernel

def rows714_0 : PaidTree.Certified ledger witness714 :=
  PaidTree.certify check714_0

theorem check714_1 :
    Thirteen.Loss.Test (select ledger ![243,246,252,253,254,256,265]) witness714 := by
  decide +kernel

def rows714_1 : PaidTree.Certified ledger witness714 :=
  PaidTree.certify check714_1

def face714 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows714_0 rows714_1) 59452128113594312261385725897815368412668854373106156125323809866853346594258944 (by decide +kernel)

def witness821 : List (Row 7) := [(1,![-6545,-9037,5889,-4551,-2256,233,-5487]), (1,![4039,-3522,-2981,-82,-8469,9480,-6708]), (1,![5609,-2063,6907,-852,-4001,-2198,4829]), (1,![3061,1284,2951,-8862,2676,2285,-1248])]

theorem check821_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,64,69,70,73,82,83,103,118,128,140,141,241,245,250]) witness821 := by
  decide +kernel

def rows821_0 : PaidTree.Certified ledger witness821 :=
  PaidTree.certify check821_0

theorem check821_1 :
    Thirteen.Loss.Test (select ledger ![253,262,265]) witness821 := by
  decide +kernel

def rows821_1 : PaidTree.Certified ledger witness821 :=
  PaidTree.certify check821_1

def face821 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows821_0 rows821_1) 66712586736043328619025532866886106923936645732863617305140742050213138505138176 (by decide +kernel)

def witness738 : List (Row 7) := [(1,![-4587,-247,-8992,7695,-3428,3618,-3743]), (1,![4646,4504,-2894,-2777,-154,5447,-1751]), (1,![7565,912,2120,1576,-6867,1403,4054]), (1,![-357,8877,-2499,5529,6407,-7433,8153])]

theorem check738_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,56,58,64,70,73,83,103,140,212,213,241,242,253,254,255]) witness738 := by
  decide +kernel

def rows738_0 : PaidTree.Certified ledger witness738 :=
  PaidTree.certify check738_0

theorem check738_1 :
    Thirteen.Loss.Test (select ledger ![267]) witness738 := by
  decide +kernel

def rows738_1 : PaidTree.Certified ledger witness738 :=
  PaidTree.certify check738_1

def face738 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows738_0 rows738_1) 237243527437188628314829667263932947521403622059842056853717652683141969415766016 (by decide +kernel)

def witness749 : List (Row 7) := [(1,![-319,-5311,-4226,2035,-6400,8167,-7345]), (1,![-2358,4961,-7390,6945,3301,-3232,2512]), (1,![5231,6805,-4493,-4837,2631,4759,-589]), (1,![-8183,-926,-2704,-4921,6419,-432,-6275])]

theorem check749_0 :
    Thirteen.Loss.Test (select ledger ![41,45,46,47,48,58,59,64,69,70,162,164,192,194,206]) witness749 := by
  decide +kernel

def rows749_0 : PaidTree.Certified ledger witness749 :=
  PaidTree.certify check749_0

def face749 : Ticket ledger :=
  PaidTree.finishCover rows749_0 102875420341281541071251370915314518590157619239110423168942080 (by decide +kernel)

def witness750 : List (Row 7) := [(1,![-8084,-5619,-2146,-1088,-205,2719,-8100]), (1,![-1836,-5639,6365,4923,-4215,-4476,3126]), (1,![5128,-1666,-4799,6130,-7688,6556,-2065]), (1,![-2229,5817,-5642,6081,4803,-5438,4510])]

theorem check750_0 :
    Thirteen.Loss.Test (select ledger ![41,45,46,47,48,50,58,59,64,69,70,162,164,192,206]) witness750 := by
  decide +kernel

def rows750_0 : PaidTree.Certified ledger witness750 :=
  PaidTree.certify check750_0

def face750 : Ticket ledger :=
  PaidTree.finishCover rows750_0 102850311934339994348196027757621687924493209818458466937733120 (by decide +kernel)

def witness751 : List (Row 7) := [(1,![-1214,-1886,-3517,-5576,-208,7593,-8027]), (1,![7836,1493,-519,1014,-6227,5328,1321]), (1,![-2139,-9507,2902,296,-7462,3723,-5204]), (1,![5703,-1953,8884,-8232,-2342,-289,2591])]

theorem check751_0 :
    Thirteen.Loss.Test (select ledger ![41,44,45,46,47,48,58,69,70,73,102,118,192,196,239]) witness751 := by
  decide +kernel

def rows751_0 : PaidTree.Certified ledger witness751 :=
  PaidTree.certify check751_0

def face751 : Ticket ledger :=
  PaidTree.finishCover rows751_0 883423532389298875521150323944444466666248548315524316156091489465663488 (by decide +kernel)

def witness753 : List (Row 7) := [(1,![9251,2216,2139,-2850,-6403,6731,1986]), (1,![3234,4201,5363,1367,1908,-7086,9601]), (1,![-1952,-4818,-250,9335,-5588,-2088,1688]), (1,![-354,7362,-8159,1686,4911,309,1002])]

theorem check753_0 :
    Thirteen.Loss.Test (select ledger ![41,45,46,47,48,58,59,69,70,164,169,185,192,196,238]) witness753 := by
  decide +kernel

def rows753_0 : PaidTree.Certified ledger witness753 :=
  PaidTree.certify check753_0

def face753 : Ticket ledger :=
  PaidTree.finishCover rows753_0 441711766194702842165954929331669021584981918949548324559639850344513536 (by decide +kernel)

def witness755 : List (Row 7) := [(1,![-6303,-1802,343,7842,2047,-7993,2964]), (1,![-2130,7529,-3426,-4172,9685,-4190,2015]), (1,![-2727,-5256,6937,-4562,-280,-1844,-1710]), (1,![-6948,-3524,-6325,-509,1381,3889,-9177])]

theorem check755_0 :
    Thirteen.Loss.Test (select ledger ![41,45,46,47,48,58,59,69,70,73,83,102,118,164,186,192,194,196,200,206]) witness755 := by
  decide +kernel

def rows755_0 : PaidTree.Certified ledger witness755 :=
  PaidTree.certify check755_0

theorem check755_1 :
    Thirteen.Loss.Test (select ledger ![208,213,238,239,241,261,264]) witness755 := by
  decide +kernel

def rows755_1 : PaidTree.Certified ledger witness755 :=
  PaidTree.certify check755_1

def face755 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows755_0 rows755_1) 33348126559176506102540838029535579932615747500702861252991870879656194955280384 (by decide +kernel)

def witness760 : List (Row 7) := [(1,![481,5178,-7566,6275,1699,1132,657]), (1,![3832,-2710,6002,3341,-5862,-2131,4790]), (1,![9064,5122,2541,-6402,-555,2321,4133]), (1,![-1704,6291,503,2907,7901,-9422,7715])]

theorem check760_0 :
    Thirteen.Loss.Test (select ledger ![41,44,45,46,47,48,58,70,73,83,118,186,188,192,239]) witness760 := by
  decide +kernel

def rows760_0 : PaidTree.Certified ledger witness760 :=
  PaidTree.certify check760_0

def face760 : Ticket ledger :=
  PaidTree.finishCover rows760_0 883423532389198932291957214136657768706520843159075339808999851545329664 (by decide +kernel)

def witness762 : List (Row 7) := [(1,![4147,-1333,-2242,8693,-7699,1238,3033]), (1,![3058,8659,-1163,1972,5484,-6076,8640]), (1,![6700,4364,-5067,-2740,-1491,7832,-2574]), (1,![5342,-2045,8242,-3608,-2900,-425,3082])]

theorem check762_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,59,69,70,118,164,192,196,206,208]) witness762 := by
  decide +kernel

def rows762_0 : PaidTree.Certified ledger witness762 :=
  PaidTree.certify check762_0

def face762 : Ticket ledger :=
  PaidTree.finishCover rows762_0 514326884892401845772610372748364821039732898561091725934198784 (by decide +kernel)

def witness478 : List (Row 7) := [(1,![2500,8743,-7339,2901,2809,2731,3421]), (1,![-730,3886,-137,2578,4233,-8118,6205]), (1,![-5605,1435,-4591,-3761,8545,346,-6900]), (1,![-7860,-2526,-5002,8412,1072,-5148,-1473])]

theorem check478_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,58,69,70,73,102,169,171,185,192,210,238]) witness478 := by
  decide +kernel

def rows478_0 : PaidTree.Certified ledger witness478 :=
  PaidTree.certify check478_0

def face478 : Ticket ledger :=
  PaidTree.finishCover rows478_0 441711767840106965862364555921473226241356059452116396676105142286680064 (by decide +kernel)

def witness766 : List (Row 7) := [(1,![6594,4475,1857,3163,-2963,-1407,7657]), (1,![-5713,-3628,-5808,8415,-2147,383,-3340]), (1,![2523,-8114,6955,-1287,-8676,2768,-1526]), (1,![4182,972,-3798,-4184,-3366,9497,-5279])]

theorem check766_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,69,70,73,102,171,185,192,210,239]) witness766 := by
  decide +kernel

def rows766_0 : PaidTree.Certified ledger witness766 :=
  PaidTree.certify check766_0

def face766 : Ticket ledger :=
  PaidTree.finishCover rows766_0 883423534034703048257440642268889432904106747036670399300513223892008960 (by decide +kernel)

def witness1110 : List (Row 7) := [(1,![5084,-5475,7577,-6504,-5002,5470,-3870]), (1,![-3091,-4875,5477,1539,221,-8191,3118]), (1,![-5754,-2610,1220,-5531,7172,-771,-7268]), (1,![-5610,-6279,-3328,4971,-4845,1542,-4738])]

theorem check1110_0 :
    Thirteen.Loss.Test (select ledger ![12,14,44,45,47,48,50,58,59,64,69,70,169,171,185,210,238,286,288,289]) witness1110 := by
  decide +kernel

def rows1110_0 : PaidTree.Certified ledger witness1110 :=
  PaidTree.certify check1110_0

theorem check1110_1 :
    Thirteen.Loss.Test (select ledger ![290,291,292,298,300,313,343,364,381,385,387]) witness1110 := by
  decide +kernel

def rows1110_1 : PaidTree.Certified ledger witness1110 :=
  PaidTree.certify check1110_1

def face1110 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1110_0 rows1110_1) 398945350315193344363611039639882551610001497630312426442379154188107504749873400788952935783242267973941812944457728 (by decide +kernel)

def witness775 : List (Row 7) := [(1,![5310,-5003,-1068,-2133,-8864,9290,-6664]), (1,![-5476,-2501,-2280,-2439,998,3469,-6135]), (1,![-5348,-8179,3180,-1129,-3329,835,-4068]), (1,![3632,-1340,9139,-9392,3054,-967,1172])]

theorem check775_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,70,73,83,102,141,213,215,222,246,253,260,265]) witness775 := by
  decide +kernel

def rows775_0 : PaidTree.Certified ledger witness775 :=
  PaidTree.certify check775_0

def face775 : Ticket ledger :=
  PaidTree.finishCover rows775_0 61152810206676567331519600296943701837119873962020830023267026696382970092060672 (by decide +kernel)

def witness777 : List (Row 7) := [(1,![-1295,-2533,5350,-9482,2362,2375,-4268]), (1,![-5217,-6772,5733,1368,-2071,-3549,56]), (1,![-8017,2488,-3768,2202,6551,-4690,418]), (1,![2609,6443,4928,-1831,6871,-7729,9033])]

theorem check777_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,70,73,83,102,194,210,212,213,258]) witness777 := by
  decide +kernel

def rows777_0 : PaidTree.Certified ledger witness777 :=
  PaidTree.certify check777_0

def face777 : Ticket ledger :=
  PaidTree.finishCover rows777_0 463168356949286173278637522654846369067796341917028309471438083341250740617216 (by decide +kernel)

def witness789 : List (Row 7) := [(1,![3573,6031,-4342,-4018,3836,3565,-1214]), (1,![-1863,-4302,-6215,3414,-6469,7348,-7960]), (1,![6153,5545,-4560,6741,-1560,-638,5368]), (1,![-6774,3788,-4660,5171,6402,-5733,2515])]

theorem check789_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,70,73,83,102,118,140,213,241,246,257,261,265,266]) witness789 := by
  decide +kernel

def rows789_0 : PaidTree.Certified ledger witness789 :=
  PaidTree.certify check789_0

def face789 : Ticket ledger :=
  PaidTree.finishCover rows789_0 181793696714492715352408657530923401603403177905017152699344463694057611852775424 (by decide +kernel)

def witness792 : List (Row 7) := [(1,![1474,-1946,6706,-1475,93,-4112,4071]), (1,![3033,-7791,3386,-6463,-6854,8330,-7642]), (1,![8097,3807,-3120,3361,-3925,2248,2417]), (1,![-4800,-4583,-5814,6689,-6131,2936,-4378])]

theorem check792_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,70,73,83,102,140,213,246,266]) witness792 := by
  decide +kernel

def rows792_0 : PaidTree.Certified ledger witness792 :=
  PaidTree.certify check792_0

def face792 : Ticket ledger :=
  PaidTree.finishCover rows792_0 118571212457223943094370240549584802429680734290302612036333738356590467600089088 (by decide +kernel)

def witness794 : List (Row 7) := [(1,![-1861,-6050,2426,5483,-5805,-1151,187]), (1,![-646,-754,9250,-6175,3565,-5032,3714]), (1,![-5635,-7404,759,-4557,-2583,5422,-9025]), (1,![8021,-2826,2821,-3320,-6849,6629,-2166])]

theorem check794_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,70,73,83,102,118,140,194,241,261,266]) witness794 := by
  decide +kernel

def rows794_0 : PaidTree.Certified ledger witness794 :=
  PaidTree.certify check794_0

def face794 : Ticket ledger :=
  PaidTree.finishCover rows794_0 122276449768300031924084727742710978903339275526797293547227430084332329839362048 (by decide +kernel)

def witness798 : List (Row 7) := [(1,![-3197,-4464,7890,-5445,2281,-3069,271]), (1,![-8763,-4023,-5441,2785,-1137,2689,-6365]), (1,![-2974,7217,12,-448,9600,-6928,5242]), (1,![2032,-3433,2851,-7898,-1150,5945,-5649])]

theorem check798_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,70,73,83,102,140,222,246,257,266]) witness798 := by
  decide +kernel

def rows798_0 : PaidTree.Certified ledger witness798 :=
  PaidTree.certify check798_0

def face798 : Ticket ledger :=
  PaidTree.finishCover rows798_0 118802796635705302307847711609902507759405568708498262588631363599087662973059072 (by decide +kernel)

def witness799 : List (Row 7) := [(1,![-6247,3110,-2118,6204,4924,-7971,5053]), (1,![-2931,-2522,-8782,5019,-4342,5578,-6384]), (1,![-307,7104,-2530,-2938,7468,-1992,1813]), (1,![-7230,-5786,3458,-5261,1055,1167,-5514])]

theorem check799_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,70,73,83,102,140,194,222,257,266]) witness799 := by
  decide +kernel

def rows799_0 : PaidTree.Certified ledger witness799 :=
  PaidTree.certify check799_0

def face799 : Ticket ledger :=
  PaidTree.finishCover rows799_0 118802683557493156491275726685804006935675898907221693214682453238051044197400576 (by decide +kernel)

def witness800 : List (Row 7) := [(1,![2047,6293,1963,2927,5184,-8218,9516]), (1,![6401,6255,-2682,-4984,1084,5050,532]), (1,![2438,-4263,8387,-8158,-2305,-926,613]), (1,![6991,-1754,4313,160,-8162,2467,2960])]

theorem check800_0 :
    Thirteen.Loss.Test (select ledger ![41,44,45,46,47,48,51,58,69,70,73,102,118,192,239]) witness800 := by
  decide +kernel

def rows800_0 : PaidTree.Certified ledger witness800 :=
  PaidTree.certify check800_0

def face800 : Ticket ledger :=
  PaidTree.finishCover rows800_0 883423532389198441893384137052223094035477225652866678471231864727142400 (by decide +kernel)

def witness804 : List (Row 7) := [(1,![6750,2406,4464,155,-1462,-3722,7898]), (1,![6287,6758,-3956,-1823,519,5414,547]), (1,![-173,-663,-5313,6093,-6669,4457,-2332]), (1,![3856,-6934,6014,-7714,-7287,6079,-5644])]

theorem check804_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,56,58,64,69,70,73,81,103,118,192,244]) witness804 := by
  decide +kernel

def rows804_0 : PaidTree.Certified ledger witness804 :=
  PaidTree.certify check804_0

def face804 : Ticket ledger :=
  PaidTree.finishCover rows804_0 28269553036454155550434495398567460089361482697829779312429440530091343872 (by decide +kernel)

def witness807 : List (Row 7) := [(1,![3386,4865,-3652,6596,-3231,-854,6237]), (1,![-4526,2523,411,3588,8214,-9418,6136]), (1,![-6624,-7571,-147,4473,-4054,-1659,-3504]), (1,![-4914,3553,-9298,4857,2374,2791,-3339])]

theorem check807_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,56,58,64,69,70,73,103,169,171,200,238]) witness807 := by
  decide +kernel

def rows807_0 : PaidTree.Certified ledger witness807 :=
  PaidTree.certify check807_0

def face807 : Ticket ledger :=
  PaidTree.finishCover rows807_0 441711766196203020443824809652838702519823711197993687317619352423890944 (by decide +kernel)

def witness808 : List (Row 7) := [(1,![-5217,-8970,2053,1128,-5552,450,-5066]), (1,![4335,-3964,6361,-9541,-1221,4915,-5192]), (1,![-5995,-1952,4444,-2684,8226,-6999,1085]), (1,![-4247,71,-5962,691,21,5161,-6796])]

theorem check808_0 :
    Thirteen.Loss.Test (select ledger ![45,47,48,50,56,58,64,69,70,73,103,169,171,200,238]) witness808 := by
  decide +kernel

def rows808_0 : PaidTree.Certified ledger witness808 :=
  PaidTree.certify check808_0

def face808 : Ticket ledger :=
  PaidTree.finishCover rows808_0 441711766196203020443824809652838702519823711197993687318727660144689152 (by decide +kernel)

def witness810 : List (Row 7) := [(1,![993,-6786,-1895,-709,-8961,8901,-8548]), (1,![9289,2270,4130,-3766,-1810,1475,3327]), (1,![-2110,-4602,3648,3998,-3178,-4234,2820]), (1,![-2875,-5253,8126,-8325,2513,-812,-2809])]

theorem check810_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,64,70,72,73,83,103,212,213,241]) witness810 := by
  decide +kernel

def rows810_0 : PaidTree.Certified ledger witness810 :=
  PaidTree.certify check810_0

def face810 : Ticket ledger :=
  PaidTree.finishCover rows810_0 3533694149302823347021067507345467222343183994758556902665997211488223232 (by decide +kernel)

def witness811 : List (Row 7) := [(1,![-5087,2058,-6665,8971,2508,-2428,283]), (1,![-7231,-8063,5471,-437,-196,-4509,-2476]), (1,![-1687,5543,677,-972,8955,-7201,5650]), (1,![-4355,-12,-5017,-4285,3669,4679,-7864])]

theorem check811_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,58,64,69,70,73,103,118,192,200,213,239]) witness811 := by
  decide +kernel

def rows811_0 : PaidTree.Certified ledger witness811 :=
  PaidTree.certify check811_0

def face811 : Ticket ledger :=
  PaidTree.finishCover rows811_0 883423545554841838507291464567518516586627498719676737895732033850703872 (by decide +kernel)

def witness819 : List (Row 7) := [(1,![2281,-7038,-1191,-2720,-8815,9894,-8808]), (1,![-1916,-4700,1902,2408,-3844,-1033,1]), (1,![643,-3861,9429,-9269,2406,-977,-318]), (1,![9523,3668,2457,-930,-1306,-236,4722])]

theorem check819_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,70,73,83,102,213,246,253,267]) witness819 := by
  decide +kernel

def rows819_0 : PaidTree.Certified ledger witness819 :=
  PaidTree.certify check819_0

def face819 : Ticket ledger :=
  PaidTree.finishCover rows819_0 237156785847390391732534875571607306058517060761093590736897254186653978898464768 (by decide +kernel)

def witness830 : List (Row 7) := [(1,![-1188,6438,1825,2701,8404,-9838,9343]), (1,![-6674,-3471,-3356,5569,-3132,-528,-1908]), (1,![5265,5947,-6548,6648,-3713,1691,2670]), (1,![-5129,3334,-6520,4180,2398,240,-1387])]

theorem check830_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,64,70,83,103,116,141,235,253]) witness830 := by
  decide +kernel

def rows830_0 : PaidTree.Certified ledger witness830 :=
  PaidTree.certify check830_0

def face830 : Ticket ledger :=
  PaidTree.finishCover rows830_0 14474066368635298752456672604132889485455600595295691591663200265601357447168 (by decide +kernel)

def witness836 : List (Row 7) := [(1,![879,2414,647,-8851,9736,5888,-7439]), (1,![-755,-6909,7464,-3009,718,-6532,-307]), (1,![4916,6024,-617,-2185,1633,3559,1372]), (1,![-8630,-3183,-6593,2796,1416,3157,-6532])]

theorem check836_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,268,270,271,272,273,274,275,276,277,278,279,280,281]) witness836 := by
  decide +kernel

def rows836_0 : PaidTree.Certified ledger witness836 :=
  PaidTree.certify check836_0

def face836 : Ticket ledger :=
  PaidTree.finishCover rows836_0 7769252715710368142268482787030288869557926374636986693756332784163327904283818480640 (by decide +kernel)

def witness838 : List (Row 7) := [(1,![-5177,-7435,1383,5664,-5404,-7173,614]), (1,![-7782,-4397,-3169,738,3710,-978,-7001]), (1,![-3240,4775,-9107,5891,1158,3653,11]), (1,![-1457,1602,-2256,-5713,7461,5851,-7113])]

theorem check838_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,268,269,270,272,273,274,275,276,278,279,280,281]) witness838 := by
  decide +kernel

def rows838_0 : PaidTree.Certified ledger witness838 :=
  PaidTree.certify check838_0

def face838 : Ticket ledger :=
  PaidTree.finishCover rows838_0 7523573397797055725584820368149775492204223556612326471098022523361386395559136351232 (by decide +kernel)

def witness839 : List (Row 7) := [(1,![-1404,4596,-6140,-5189,7553,7642,-7874]), (1,![8017,8385,987,-671,-4662,6038,5266]), (1,![-5006,-1489,-7095,5104,-723,1231,-1703]), (1,![-2945,-2514,-3312,6822,-4546,-1901,2710])]

theorem check839_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,268,270,272,273,274,275,276,277,278,279,281]) witness839 := by
  decide +kernel

def rows839_0 : PaidTree.Certified ledger witness839 :=
  PaidTree.certify check839_0

def face839 : Ticket ledger :=
  PaidTree.finishCover rows839_0 5822789548304510694257381306170005277550983584727323462502075428311652321646568569856 (by decide +kernel)

def witness840 : List (Row 7) := [(1,![6017,8123,-1875,-717,551,4947,4237]), (1,![-5257,3717,-9537,2066,5880,5632,-5562]), (1,![-1909,-2368,-1125,9526,-7992,-6111,6193]), (1,![5701,3818,2062,-2111,-1110,2537,3570])]

theorem check840_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,268,269,270,272,273,274,275,276,278,279,281,283,284,286,287]) witness840 := by
  decide +kernel

def rows840_0 : PaidTree.Certified ledger witness840 :=
  PaidTree.certify check840_0

theorem check840_1 :
    Thirteen.Loss.Test (select ledger ![289,307,309,312,325,333,339,348,375,376,391]) witness840 := by
  decide +kernel

def rows840_1 : PaidTree.Certified ledger witness840 :=
  PaidTree.certify check840_1

def face840 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows840_0 rows840_1) 5043687664269124850166087217916345611583120552661664189978233832516865752146145750593934380188323720756075834571258880 (by decide +kernel)

def witness1255 : List (Row 7) := [(1,![3165,6480,-4732,-480,-1229,7953,-4670]), (1,![-3566,2095,-1655,5702,-530,-5406,6074]), (1,![-7205,6359,-8168,5310,2411,1782,-2951]), (1,![5034,3628,-2850,6248,-9611,2080,5707])]

theorem check1255_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,9,10,12,14,15,17,20,40,43,44,45,47,49,50]) witness1255 := by
  decide +kernel

def rows1255_0 : PaidTree.Certified ledger witness1255 :=
  PaidTree.certify check1255_0

theorem check1255_1 :
    Thirteen.Loss.Test (select ledger ![51,61,282,285,286,287,288,289,291,292,294,295,298,303,306,312,411,413,415,416]) witness1255 := by
  decide +kernel

def rows1255_1 : PaidTree.Certified ledger witness1255 :=
  PaidTree.certify check1255_1

theorem check1255_2 :
    Thirteen.Loss.Test (select ledger ![417,418,419,420,422,423,424,426,428,429,433,451,452,453]) witness1255 := by
  decide +kernel

def rows1255_2 : PaidTree.Certified ledger witness1255 :=
  PaidTree.certify check1255_2

def face1255 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1255_0 (PaidTree.union rows1255_1 rows1255_2)) 40702993075878049830135289239006836188689082745685571029199839151676638232084823989907490920134546744468987495785247809484566861198841581 (by decide +kernel)

def witness845 : List (Row 7) := [(1,![2570,-5669,4251,1855,-4659,-2373,6188]), (1,![399,-2957,8852,-5971,6319,-6528,3531]), (1,![-7345,-865,-1884,1145,5741,-3671,-1813]), (1,![-6266,-7638,-86,7719,-2321,-6186,6777])]

theorem check845_0 :
    Thirteen.Loss.Test (select ledger ![10,282,284,285,286,287,288,289,294,295,298,299,303,306,312]) witness845 := by
  decide +kernel

def rows845_0 : PaidTree.Certified ledger witness845 :=
  PaidTree.certify check845_0

def face845 : Ticket ledger :=
  PaidTree.finishCover rows845_0 8491991178386698483604696567443689103885741675791545956366354574163799185782972927981140313088 (by decide +kernel)

def witness853 : List (Row 7) := [(1,![-7994,-3512,-4023,5455,3688,-5740,-632]), (1,![-5321,996,-4341,-2253,7302,-82,-7763]), (1,![2744,7691,-198,-7737,5322,3987,-4877]), (1,![487,5245,-8056,2296,-2177,7150,-3942])]

theorem check853_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,282,284,286,287,288,289,294,298,300,302,303,304,318,320]) witness853 := by
  decide +kernel

def rows853_0 : PaidTree.Certified ledger witness853 :=
  PaidTree.certify check853_0

def face853 : Ticket ledger :=
  PaidTree.finishCover rows853_0 2670043411935948031319360072193862667648173703335083044370483763902388955585152773430598835403776 (by decide +kernel)

def witness881 : List (Row 7) := [(1,![-4374,-3421,-7618,4290,-2769,4760,-6772]), (1,![5088,-3766,3281,2865,-8852,2746,4219]), (1,![-6117,-5129,-1717,7768,-1652,-7304,3445]), (1,![-4188,-6913,5314,-3608,3351,-4055,-4946])]

theorem check881_0 :
    Thirteen.Loss.Test (select ledger ![12,14,284,285,286,287,288,290,291,294,298,300,302,303,311,313,317,322,326,338]) witness881 := by
  decide +kernel

def rows881_0 : PaidTree.Certified ledger witness881 :=
  PaidTree.certify check881_0

def face881 : Ticket ledger :=
  PaidTree.finishCover rows881_0 560081720547551049120030882774207610055640256204441567351463547573215935017868214899420184604949106688 (by decide +kernel)

def witness861 : List (Row 7) := [(1,![3431,7592,-2617,-6289,4783,5563,-3268]), (1,![-6099,-2778,5204,-4064,8656,-6399,-2208]), (1,![6903,1177,8096,-5408,-822,1140,2441]), (1,![1836,5766,-712,3831,1221,-5175,8858])]

theorem check861_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,287,288,289,290,291,294,296,298,302,303,304,317,318,326,327,330,333]) witness861 := by
  decide +kernel

def rows861_0 : PaidTree.Certified ledger witness861 :=
  PaidTree.certify check861_0

theorem check861_1 :
    Thirteen.Loss.Test (select ledger ![335,338]) witness861 := by
  decide +kernel

def rows861_1 : PaidTree.Certified ledger witness861 :=
  PaidTree.certify check861_1

def face861 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows861_0 rows861_1) 650024375824303007058403170333514903962537226051935152411746491141197763698467738297693174371165687808 (by decide +kernel)

def witness864 : List (Row 7) := [(1,![4532,4876,-6186,-742,-4975,8504,-2647]), (1,![-8045,-7276,-7035,3286,1260,-564,-7239]), (1,![1823,-3897,-112,5604,-8309,-223,4269]), (1,![-3376,-2842,-3494,7565,-2145,-5224,4727])]

theorem check864_0 :
    Thirteen.Loss.Test (select ledger ![12,14,284,285,286,287,288,289,290,291,294,295,296,301,302,303,304,305,311,318]) witness864 := by
  decide +kernel

def rows864_0 : PaidTree.Certified ledger witness864 :=
  PaidTree.certify check864_0

theorem check864_1 :
    Thirteen.Loss.Test (select ledger ![330,332,333,335,338,347,350]) witness864 := by
  decide +kernel

def rows864_1 : PaidTree.Certified ledger witness864 :=
  PaidTree.certify check864_1

def face864 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows864_0 rows864_1) 2580844305995285272768601908491382354334690482999203354153325379782926949791253377089506072923165738160128 (by decide +kernel)

def witness865 : List (Row 7) := [(1,![3846,-2629,5183,3083,-6516,-1410,6027]), (1,![-7922,-6868,-4826,8726,-1190,-6862,1835]), (1,![-4099,-3271,6328,-3785,6935,-5424,-2389]), (1,![-2371,-5932,-3128,-100,-2830,4634,-7388])]

theorem check865_0 :
    Thirteen.Loss.Test (select ledger ![12,14,284,285,286,287,288,289,290,291,302,303,327,332,333,335,338]) witness865 := by
  decide +kernel

def rows865_0 : PaidTree.Certified ledger witness865 :=
  PaidTree.certify check865_0

def face865 : Ticket ledger :=
  PaidTree.finishCover rows865_0 656448623799953811607391344923506811942112353336582104226178970985667536671597009284100569978917376000 (by decide +kernel)

def witness866 : List (Row 7) := [(1,![9061,5085,4070,-6374,-2276,7086,1659]), (1,![-3440,-4876,-3033,-238,-631,4159,-8283]), (1,![-353,6628,-8407,828,2109,5012,-2440]), (1,![-2433,2534,1882,-7656,9484,-2711,-4761])]

theorem check866_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,284,286,287,288,290,291,294,298,300,301,302,303,304,311,313,317,318]) witness866 := by
  decide +kernel

def rows866_0 : PaidTree.Certified ledger witness866 :=
  PaidTree.certify check866_0

theorem check866_1 :
    Thirteen.Loss.Test (select ledger ![324,325,326,327,329,330,333,335,345,346,362,364,366,381,386,387]) witness866 := by
  decide +kernel

def rows866_1 : PaidTree.Certified ledger witness866 :=
  PaidTree.certify check866_1

def face866 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows866_0 rows866_1) 477749522409075120230487458333778474587732584729712834828994401439123090865787570524382592491498484225702990956222464 (by decide +kernel)

def witness868 : List (Row 7) := [(1,![-2999,-9408,4138,4209,-4115,-4673,765]), (1,![-2757,608,3797,-2796,6850,-7769,1324]), (1,![5541,1826,6104,-8513,639,4196,-1607]), (1,![-7258,-2787,-5585,-1408,5977,433,-9750])]

theorem check868_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,284,286,287,288,290,294,295,296,298,301,302,303,304,311,313,318,324]) witness868 := by
  decide +kernel

def rows868_0 : PaidTree.Certified ledger witness868 :=
  PaidTree.certify check868_0

theorem check868_1 :
    Thirteen.Loss.Test (select ledger ![326,332,333,335,338,347,350]) witness868 := by
  decide +kernel

def rows868_1 : PaidTree.Certified ledger witness868 :=
  PaidTree.certify check868_1

def face868 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows868_0 rows868_1) 2580842289640146081219969849027274062383091663698293488415404479241757091632978564122980712351688311199744 (by decide +kernel)

def witness871 : List (Row 7) := [(1,![-1492,-285,-3783,-5270,3019,6537,-9481]), (1,![-4860,-6252,-5384,8203,-4923,-1263,-554]), (1,![-8610,-4186,-1861,1639,8003,-6989,-3114]), (1,![-29,-6579,7295,-1495,-1609,-2608,-299])]

theorem check871_0 :
    Thirteen.Loss.Test (select ledger ![12,14,286,287,288,289,290,291,294,296,302,303,304,318,327,330,333]) witness871 := by
  decide +kernel

def rows871_0 : PaidTree.Certified ledger witness871 :=
  PaidTree.certify check871_0

def face871 : Ticket ledger :=
  PaidTree.finishCover rows871_0 19959196917607947651409877858494986212154205339535995820854068057835345034790305154047449334827470848 (by decide +kernel)

def witness874 : List (Row 7) := [(1,![-5969,-4966,304,-4191,6844,-3568,-7444]), (1,![-5888,-6238,-721,8462,-1790,-7876,2468]), (1,![-1599,-4316,-3041,2525,-3541,4900,-4085]), (1,![-5208,4217,-9493,2105,6115,1098,-4668])]

theorem check874_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,286,287,288,290,291,294,296,298,301,302,304,309,311,313,326]) witness874 := by
  decide +kernel

def rows874_0 : PaidTree.Certified ledger witness874 :=
  PaidTree.certify check874_0

def face874 : Ticket ledger :=
  PaidTree.finishCover rows874_0 136725117999787897261762658815168505396226253597693472818873880032613371180771952459909184117307392 (by decide +kernel)

def witness875 : List (Row 7) := [(1,![5212,8320,948,-3791,2368,855,3942]), (1,![-8450,-860,-4876,-642,8985,-5213,-5349]), (1,![-587,4123,-7273,6364,-1029,549,2562]), (1,![-1035,-3608,4734,6685,-3549,-8472,7019])]

theorem check875_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,287,288,289,290,291,294,298,302,326,327,330]) witness875 := by
  decide +kernel

def rows875_0 : PaidTree.Certified ledger witness875 :=
  PaidTree.certify check875_0

def face875 : Ticket ledger :=
  PaidTree.finishCover rows875_0 2597360244376766756908490299394422435824418140442416705324220803851932982468385612834599302349223936 (by decide +kernel)

def witness876 : List (Row 7) := [(1,![-5531,162,-142,-1378,7295,-6795,-1349]), (1,![-7966,-8995,-1552,4472,20,-4856,-4046]), (1,![-2273,3369,-6094,-6916,6775,5454,-8707]), (1,![870,-2771,7773,-5500,919,689,-2447])]

theorem check876_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,284,287,288,289,290,291,294,298,302,326,330]) witness876 := by
  decide +kernel

def rows876_0 : PaidTree.Certified ledger witness876 :=
  PaidTree.certify check876_0

def face876 : Ticket ledger :=
  PaidTree.finishCover rows876_0 2323953903778921349064203132669854476545781137883271429280424312283028886567019444900223438557313024 (by decide +kernel)

def witness877 : List (Row 7) := [(1,![7181,2142,2140,1655,-9516,4535,5370]), (1,![4497,9042,-2848,-6495,3060,7292,-2483]), (1,![1558,3638,1736,3263,-144,-5122,7906]), (1,![5076,628,9180,-6664,220,48,1573])]

theorem check877_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,286,287,288,289,290,291,294,296,301,302,304,309,311,326,327,330,333]) witness877 := by
  decide +kernel

def rows877_0 : PaidTree.Certified ledger witness877 :=
  PaidTree.certify check877_0

def face877 : Ticket ledger :=
  PaidTree.finishCover rows877_0 20095371293737789227440024821873583357011951078286509857739376085036719193398660584673360760266584064 (by decide +kernel)

def witness896 : List (Row 7) := [(1,![5002,196,-2621,1704,-7363,7996,-468]), (1,![8265,3777,8194,-5205,-2295,1548,4644]), (1,![1621,924,1605,7918,-4457,-5394,8839]), (1,![2005,9210,-4836,-2699,4541,2133,251])]

theorem check896_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,287,288,289,290,294,298,302,303,304,317,318,326,327,330,333,335]) witness896 := by
  decide +kernel

def rows896_0 : PaidTree.Certified ledger witness896 :=
  PaidTree.certify check896_0

def face896 : Ticket ledger :=
  PaidTree.finishCover rows896_0 90088190279720598919225865294544544095834072688881235705919866434380833355530596200325365675451250688 (by decide +kernel)

def witness879 : List (Row 7) := [(1,![8439,7455,3757,-959,-5321,2898,7207]), (1,![3917,3885,-100,-9109,2065,8177,-5695]), (1,![-1967,388,-7926,3649,-1471,4654,-3333]), (1,![3091,-5400,4800,1664,-8077,1752,2119])]

theorem check879_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,286,287,288,289,290,294,302,304,327,330,333]) witness879 := by
  decide +kernel

def rows879_0 : PaidTree.Certified ledger witness879 :=
  PaidTree.certify check879_0

def face879 : Ticket ledger :=
  PaidTree.finishCover rows879_0 19958662904421386278801206739391857403339768673207139084523591494939983395124015488591941133697841152 (by decide +kernel)

def witness889 : List (Row 7) := [(1,![-3291,-8822,205,2695,-5020,1445,-4785]), (1,![4436,-1343,6741,3554,-5313,-3468,8107]), (1,![-2374,-1575,7210,-6396,6294,-3126,-2787]), (1,![7990,4226,1584,-6259,-2634,8723,-1895])]

theorem check889_0 :
    Thirteen.Loss.Test (select ledger ![12,14,284,287,288,289,290,291,294,303,304,318,326,331,333]) witness889 := by
  decide +kernel

def rows889_0 : PaidTree.Certified ledger witness889 :=
  PaidTree.certify check889_0

def face889 : Ticket ledger :=
  PaidTree.finishCover rows889_0 22009744463816469428543422135956791498838175372819273295207087480438335309041878584375247719408619520 (by decide +kernel)

def witness890 : List (Row 7) := [(1,![3605,-3466,7609,2999,-5567,-3620,7103]), (1,![16,1814,6244,-8130,7126,-1571,-2123]), (1,![-6996,-1896,-888,4862,4182,-9050,3081]), (1,![6168,9005,-1519,-1116,845,1583,5961])]

theorem check890_0 :
    Thirteen.Loss.Test (select ledger ![12,14,284,287,288,289,291,294,303,304,318,326,327,331,333]) witness890 := by
  decide +kernel

def rows890_0 : PaidTree.Certified ledger witness890 :=
  PaidTree.certify check890_0

def face890 : Ticket ledger :=
  PaidTree.finishCover rows890_0 22283150804412356626144345767777872640514734268320523025157119415369817578034227936790136733034369024 (by decide +kernel)

def witness892 : List (Row 7) := [(1,![-6441,466,-954,1900,6452,-8751,1376]), (1,![-5310,-9961,2316,4062,-2966,-2975,-2263]), (1,![898,586,6435,-7821,4205,-402,-1943]), (1,![-5431,-446,-7232,-4326,5645,3794,-9444])]

theorem check892_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,284,287,288,289,290,294,298,303,304,317,318,326,329,330]) witness892 := by
  decide +kernel

def rows892_0 : PaidTree.Certified ledger witness892 :=
  PaidTree.certify check892_0

def face892 : Ticket ledger :=
  PaidTree.finishCover rows892_0 3418380302045638593329795811600149451467730521834325616394385987074223993836355866008872494515116032 (by decide +kernel)

def witness894 : List (Row 7) := [(1,![-5215,1067,-3063,-5178,9743,-1211,-7238]), (1,![833,3843,-7330,-1083,-107,6775,-3774]), (1,![8490,7834,5983,-8157,171,5724,1666]), (1,![-86,-4764,1038,-2336,-2240,4455,-5529])]

theorem check894_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,284,286,287,288,289,290,303,304,318,327,332,333,335]) witness894 := by
  decide +kernel

def rows894_0 : PaidTree.Certified ledger witness894 :=
  PaidTree.certify check894_0

def face894 : Ticket ledger :=
  PaidTree.finishCover rows894_0 96512972276702130160269377055576120579875974717342114182140189062551006053928536775265516042061895680 (by decide +kernel)

def witness900 : List (Row 7) := [(1,![-7179,-1598,4823,-8135,9256,-3036,-7029]), (1,![6391,4367,2250,-4780,43,5651,-728]), (1,![-2748,-8680,2959,1842,-3628,285,-2269]), (1,![-228,1736,-7931,-2748,1070,7665,-6700])]

theorem check900_0 :
    Thirteen.Loss.Test (select ledger ![12,14,284,285,287,288,289,290,291,298,299,300,313,338,368]) witness900 := by
  decide +kernel

def rows900_0 : PaidTree.Certified ledger witness900 :=
  PaidTree.certify check900_0

def face900 : Ticket ledger :=
  PaidTree.finishCover rows900_0 601226901750037508575129418266397397040311474014301371577127098943373572712480883497846466307169681701618077696 (by decide +kernel)

def witness901 : List (Row 7) := [(1,![6175,1847,-5627,3453,-7082,7221,1175]), (1,![-6246,-8154,-2572,7129,-5055,-2547,-1387]), (1,![-992,-4152,2460,-6094,425,6405,-9479]), (1,![-4675,3583,-7460,326,4909,-573,-2612])]

theorem check901_0 :
    Thirteen.Loss.Test (select ledger ![12,284,285,287,288,289,290,291,298,299,300,313,322,338,368]) witness901 := by
  decide +kernel

def rows901_0 : PaidTree.Certified ledger witness901 :=
  PaidTree.certify check901_0

def face901 : Ticket ledger :=
  PaidTree.finishCover rows901_0 601226901750046052523273101906726977127136152222759782395216525554453360878912172376749588869369773549965807616 (by decide +kernel)

def witness907 : List (Row 7) := [(1,![-218,3047,-285,-6833,5974,4365,-7274]), (1,![-3796,2487,1540,71,7435,-7966,3986]), (1,![-7201,-3741,-8380,7122,-1973,-2179,-1288]), (1,![5802,8398,-5225,1598,-2261,3567,5434])]

theorem check907_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,289,290,291,298,307,317,322,326,338]) witness907 := by
  decide +kernel

def rows907_0 : PaidTree.Certified ledger witness907 :=
  PaidTree.certify check907_0

def face907 : Ticket ledger :=
  PaidTree.finishCover rows907_0 560081699922530923609999576922716246499910763489935346924000149489580236509191623084352694145431654400 (by decide +kernel)

def witness908 : List (Row 7) := [(1,![-4317,-4153,-4246,-1220,317,4234,-9148]), (1,![-5212,2141,498,-3103,9611,-5421,-1755]), (1,![-643,-5273,8412,-3784,1028,-1500,-2906]), (1,![7332,7096,3308,-8634,2540,7100,-2182])]

theorem check908_0 :
    Thirteen.Loss.Test (select ledger ![12,284,285,286,287,288,289,290,291,295,296,298,307,312,317,322,326,334,338,347]) witness908 := by
  decide +kernel

def rows908_0 : PaidTree.Certified ledger witness908 :=
  PaidTree.certify check908_0

theorem check908_1 :
    Thirteen.Loss.Test (select ledger ![391]) witness908 := by
  decide +kernel

def rows908_1 : PaidTree.Certified ledger witness908 :=
  PaidTree.certify check908_1

def face908 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows908_0 rows908_1) 5043456793138780621576435754706810591160374981891706309174338020826287388259534479120780389279248710219816753006907392 (by decide +kernel)

def witness909 : List (Row 7) := [(1,![-2139,-9146,4913,2634,-4474,-4482,1055]), (1,![-2581,1946,-2010,5139,808,-6373,6320]), (1,![9175,3484,5853,-3294,-2907,1526,7296]), (1,![2136,629,-6127,7469,-8418,6078,2387])]

theorem check909_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,290,291,292,294,298,299,300,313,317,325,326]) witness909 := by
  decide +kernel

def rows909_0 : PaidTree.Certified ledger witness909 :=
  PaidTree.certify check909_0

def face909 : Ticket ledger :=
  PaidTree.finishCover rows909_0 205338444838114791183559544614744109903274894045114168932414041402441324433284356493145091447214080 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
