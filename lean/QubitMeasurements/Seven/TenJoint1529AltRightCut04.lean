import QubitMeasurements.Seven.TenJoint1529AltRightBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness402 : List (Row 7) := [(1,![-8357,-1191,-2807,2247,8066,-6687,-1777]), (1,![-5444,-5886,-6076,5815,-3288,2401,-5965]), (1,![-634,-7977,7124,-171,-4345,-1820,-630]), (1,![323,528,-2106,-7816,2287,6796,-7800])]

theorem check402_0 :
    Thirteen.Loss.Test (select ledger ![13,44,45,46,47,48,51,70,83,102,156,165,169,173,175]) witness402 := by
  decide +kernel

def rows402_0 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_0

def face402 : Ticket ledger :=
  PaidTree.finishCover rows402_0 60658255299634127898563193639432155284429447962304512 (by decide +kernel)

def witness405 : List (Row 7) := [(1,![-5265,-6621,-2071,8533,-4530,-4558,951]), (1,![1705,-6194,8983,-3990,-2663,-1299,-1459]), (1,![5795,2807,-1367,-2346,-6712,8562,-1293]), (1,![-5981,-3146,-3624,-2395,5226,2052,-9761])]

theorem check405_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,51,55,70,83,102,146,148,156,165,169,173]) witness405 := by
  decide +kernel

def rows405_0 : PaidTree.Certified ledger witness405 :=
  PaidTree.certify check405_0

def face405 : Ticket ledger :=
  PaidTree.finishCover rows405_0 12767770093590005045477311871699358785269508788453376 (by decide +kernel)

def witness407 : List (Row 7) := [(1,![7568,8522,4332,-6499,1937,1357,5090]), (1,![5894,-3304,6242,827,-9372,2321,3466]), (1,![-835,1386,-761,7543,-984,-5888,7351]), (1,![-2696,-3810,6455,401,2726,-7621,2832])]

theorem check407_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,51,55,70,83,102,148,156,165,172,173]) witness407 := by
  decide +kernel

def rows407_0 : PaidTree.Certified ledger witness407 :=
  PaidTree.certify check407_0

def face407 : Ticket ledger :=
  PaidTree.finishCover rows407_0 18005791872580980310196825746011644037193293742735360 (by decide +kernel)

def witness436 : List (Row 7) := [(1,![1394,-4284,1282,7113,-8469,-1200,4436]), (1,![-8936,-8347,-2492,3563,1441,-2900,-5629]), (1,![3991,-2862,1886,-5299,-4915,7919,-5702]), (1,![-1499,1941,-9411,2936,-1424,5236,-4013])]

theorem check436_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,51,55,70,83,87,102,104,146,157,165,170,172,173,176]) witness436 := by
  decide +kernel

def rows436_0 : PaidTree.Certified ledger witness436 :=
  PaidTree.certify check436_0

def face436 : Ticket ledger :=
  PaidTree.finishCover rows436_0 115283431929569269344919280807827023902497035840913408 (by decide +kernel)

def witness410 : List (Row 7) := [(1,![-9227,-5603,-6536,4101,2327,-1823,-6313]), (1,![1834,6673,-6990,341,982,3243,722]), (1,![2533,2842,-50,-8743,2586,6803,-6929]), (1,![2250,-3997,-2898,2569,-9323,6313,-3406])]

theorem check410_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,48,51,55,70,83,87,102,104,146,165,167,173,174,176,178]) witness410 := by
  decide +kernel

def rows410_0 : PaidTree.Certified ledger witness410 :=
  PaidTree.certify check410_0

def face410 : Ticket ledger :=
  PaidTree.finishCover rows410_0 515056561110810463615817639749104126431729140971339776 (by decide +kernel)

def witness412 : List (Row 7) := [(1,![-2047,-820,-913,9298,-2415,-5596,5245]), (1,![140,3401,-6544,-931,1135,7107,-4374]), (1,![-5931,3735,-7190,1211,9502,-3353,-3176]), (1,![7784,8590,2150,-3345,-1599,2629,6576])]

theorem check412_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,44,45,47,48,51,69,70,144,156,159,168,177]) witness412 := by
  decide +kernel

def rows412_0 : PaidTree.Certified ledger witness412 :=
  PaidTree.certify check412_0

def face412 : Ticket ledger :=
  PaidTree.finishCover rows412_0 191936909144364562273275634425219908477381290949093376 (by decide +kernel)

def witness998 : List (Row 7) := [(1,![-6949,-5899,-2916,1229,4995,-4270,-6355]), (1,![7034,3430,4492,-6842,-3391,6384,1608]), (1,![-1264,6329,-6694,2069,4123,1579,-14]), (1,![-786,3655,-5146,-6884,6821,6205,-7551])]

theorem check998_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,14,41,44,45,47,48,51,70,83,156,159,160,168,177,283,286,287]) witness998 := by
  decide +kernel

def rows998_0 : PaidTree.Certified ledger witness998 :=
  PaidTree.certify check998_0

theorem check998_1 :
    Thirteen.Loss.Test (select ledger ![288,289,290,293,294,307,309,312,325,333,347,348,369,372,373,376,392]) witness998 := by
  decide +kernel

def rows998_1 : PaidTree.Certified ledger witness998 :=
  PaidTree.certify check998_1

def face998 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows998_0 rows998_1) 10087097561709610928890537523673210546312944286163469502259192925372890933886438976836997049628256624594705699292867584 (by decide +kernel)

def witness418 : List (Row 7) := [(1,![5071,-1292,4871,-7422,-3053,4872,-1181]), (1,![-2485,-3043,5678,433,1615,-8631,3504]), (1,![-3332,-9397,627,6579,-6336,1312,-3459]), (1,![7549,869,6605,1193,-6922,147,8622])]

theorem check418_0 :
    Thirteen.Loss.Test (select ledger ![11,12,41,42,44,45,46,48,51,69,70,87,146,159,179]) witness418 := by
  decide +kernel

def rows418_0 : PaidTree.Certified ledger witness418 :=
  PaidTree.certify check418_0

def face418 : Ticket ledger :=
  PaidTree.finishCover rows418_0 766248501272966075424755108138458098842239462723819520 (by decide +kernel)

def witness423 : List (Row 7) := [(1,![4777,9261,-2895,-4683,2743,4242,1163]), (1,![-7726,549,-4876,712,9091,-5301,-2826]), (1,![-2188,-2480,-5907,-2718,-411,7173,-9484]), (1,![3562,2787,5739,-8376,3105,1556,-837])]

theorem check423_0 :
    Thirteen.Loss.Test (select ledger ![11,13,42,44,45,46,47,48,70,83,87,102,165,172,174]) witness423 := by
  decide +kernel

def rows423_0 : PaidTree.Certified ledger witness423 :=
  PaidTree.certify check423_0

def face423 : Ticket ledger :=
  PaidTree.finishCover rows423_0 29978321584931480658199054055492402276548516119586816 (by decide +kernel)

def witness425 : List (Row 7) := [(1,![-1694,1214,-7507,-2789,1184,6580,-8098]), (1,![-9500,-4509,-4076,6594,3564,-6867,-539]), (1,![2081,8837,-988,-1828,6199,-2440,5240]), (1,![1591,-280,-5102,6737,-6888,1890,2580])]

theorem check425_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,48,55,70,83,87,102,146,165,172,174]) witness425 := by
  decide +kernel

def rows425_0 : PaidTree.Certified ledger witness425 :=
  PaidTree.certify check425_0

def face425 : Ticket ledger :=
  PaidTree.finishCover rows425_0 29978321674134461452321546621635275403170759162462208 (by decide +kernel)

def witness432 : List (Row 7) := [(1,![-9403,-6010,-2688,6909,3600,-6731,-2933]), (1,![-39,2982,-387,-7005,5470,1217,-2716]), (1,![3396,-2506,9480,788,-4173,-4674,6874]), (1,![183,-6977,1653,-1596,-6299,5599,-6063])]

theorem check432_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,44,45,46,47,48,51,70,83,87,104,159,160,171,172,175]) witness432 := by
  decide +kernel

def rows432_0 : PaidTree.Certified ledger witness432 :=
  PaidTree.certify check432_0

def face432 : Ticket ledger :=
  PaidTree.finishCover rows432_0 56872143964276090707539372311923823017814720038053888 (by decide +kernel)

def witness1198 : List (Row 7) := [(1,![6254,-2135,9919,-1125,-7513,-654,6228]), (1,![-5235,-8812,-99,7360,-4347,-3232,-2426]), (1,![-5707,-3879,1164,1731,4908,-6892,-1324]), (1,![951,-1653,479,-6446,-742,6450,-7318])]

theorem check1198_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,44,45,47,48,51,70,83,87,159,160,169,171,175,283,286,288,289]) witness1198 := by
  decide +kernel

def rows1198_0 : PaidTree.Certified ledger witness1198 :=
  PaidTree.certify check1198_0

theorem check1198_1 :
    Thirteen.Loss.Test (select ledger ![290,294,307,312,326,338,348,353,369]) witness1198 := by
  decide +kernel

def rows1198_1 : PaidTree.Certified ledger witness1198 :=
  PaidTree.certify check1198_1

def face1198 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1198_0 rows1198_1) 1202472724303857428088610259571975215266917683750055427373959561641699677139945581139792052905221122485884299264 (by decide +kernel)

def witness1191 : List (Row 7) := [(1,![-42,-4113,3146,-4457,-1197,4929,-7215]), (1,![658,1595,-4867,2592,-2320,3215,703]), (1,![9407,2430,7674,-2416,-7167,5260,6421]), (1,![3326,8638,-2740,-8220,6465,6139,-2491])]

theorem check1191_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,42,44,45,47,48,70,83,87,160,169,171,174,283,284,286,287,288]) witness1191 := by
  decide +kernel

def rows1191_0 : PaidTree.Certified ledger witness1191 :=
  PaidTree.certify check1191_0

theorem check1191_1 :
    Thirteen.Loss.Test (select ledger ![289,290,307,312,326,330,334,354,363,391]) witness1191 := by
  decide +kernel

def rows1191_1 : PaidTree.Certified ledger witness1191 :=
  PaidTree.certify check1191_1

def face1191 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1191_0 rows1191_1) 5043456811963530016538198196174006351300373148761191271651340341391739723320990236066432955648924169958366091581335552 (by decide +kernel)

def witness440 : List (Row 7) := [(1,![532,816,-4010,6578,-3213,-893,4084]), (1,![-8709,-7876,-2065,7067,-617,-5576,-3307]), (1,![-1292,4589,324,1648,5836,-8221,6904]), (1,![-4709,4028,-8918,-2012,7431,710,-4970])]

theorem check440_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,44,45,47,48,59,70,75,79,83,87,102,104,146,148,152,159,160]) witness440 := by
  decide +kernel

def rows440_0 : PaidTree.Certified ledger witness440 :=
  PaidTree.certify check440_0

theorem check440_1 :
    Thirteen.Loss.Test (select ledger ![161,169,171,174,182,191,192,196]) witness440 := by
  decide +kernel

def rows440_1 : PaidTree.Certified ledger witness440 :=
  PaidTree.certify check440_1

def face440 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows440_0 rows440_1) 109855438043238805255517585435901372330440526965996227921920 (by decide +kernel)

def witness1184 : List (Row 7) := [(1,![-4514,-8903,634,7585,-6032,-3595,-662]), (1,![-3801,-3887,4120,-3046,3841,-5767,-3450]), (1,![-8043,1455,-9084,2989,6877,-4100,-4732]), (1,![675,1867,279,4923,-1246,-6082,8077])]

theorem check1184_0 :
    Thirteen.Loss.Test (select ledger ![11,12,41,42,44,45,48,69,70,79,83,87,102,104,146,148,283,284,286,288]) witness1184 := by
  decide +kernel

def rows1184_0 : PaidTree.Certified ledger witness1184 :=
  PaidTree.certify check1184_0

theorem check1184_1 :
    Thirteen.Loss.Test (select ledger ![290,295,296,307,312,313,322,326,330,334,338,342,368,391]) witness1184 := by
  decide +kernel

def rows1184_1 : PaidTree.Certified ledger witness1184 :=
  PaidTree.certify check1184_1

def face1184 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1184_0 rows1184_1) 5043457394365404085516712459979446676990747364679936363833657328269765962717839274670019697268157914264351680313169920 (by decide +kernel)

def witness441 : List (Row 7) := [(1,![-6688,-2879,2952,2370,3867,-7767,2045]), (1,![5347,2262,4129,4112,-3397,-3542,8590]), (1,![3600,-5175,6375,-4200,-4596,4663,-3223]), (1,![-3702,-7733,-5793,7734,-7236,2318,-3409])]

theorem check441_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,48,70,79,83,87,102,104,145,148,184,187,188,189]) witness441 := by
  decide +kernel

def rows441_0 : PaidTree.Certified ledger witness441 :=
  PaidTree.certify check441_0

def face441 : Ticket ledger :=
  PaidTree.finishCover rows441_0 1397635933270092052236386065330806642508755347228189523968 (by decide +kernel)

def witness442 : List (Row 7) := [(1,![5643,6622,5702,123,363,-4395,9440]), (1,![4560,874,6902,-8126,681,3077,-1478]), (1,![-5057,-5699,3416,4486,488,-7489,2279]), (1,![4666,-4783,2858,3715,-9957,3887,1869])]

theorem check442_0 :
    Thirteen.Loss.Test (select ledger ![11,42,44,45,46,47,48,70,83,87,102,104,145,148,184,187]) witness442 := by
  decide +kernel

def rows442_0 : PaidTree.Certified ledger witness442 :=
  PaidTree.certify check442_0

def face442 : Ticket ledger :=
  PaidTree.finishCover rows442_0 220679357885089409017175548479368585026653894076595701760 (by decide +kernel)

def witness445 : List (Row 7) := [(1,![-7936,1856,-3556,3546,7624,-8021,1931]), (1,![-645,-5457,6541,4282,-4022,-3828,3071]), (1,![-4012,-5567,-1018,-3290,-853,4238,-8347]), (1,![-4527,-5980,-6596,7632,-4996,1741,-4140])]

theorem check445_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,48,70,79,83,87,104,145,182,187,188,189]) witness445 := by
  decide +kernel

def rows445_0 : PaidTree.Certified ledger witness445 :=
  PaidTree.certify check445_0

def face445 : Ticket ledger :=
  PaidTree.finishCover rows445_0 1379245986779344574012909405964135959900050497991077789696 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![-573,2046,4841,-7477,6950,-5021,526]), (1,![4087,-6101,7063,-1385,-6923,2099,934]), (1,![-8880,-7218,-3701,3455,1704,-1731,-7540]), (1,![2023,2545,-3601,-5497,920,8207,-6479])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![11,42,44,45,46,48,69,70,83,87,102,104,145,148,182]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 6129982163864968847006964678325299910326086592108693504 (by decide +kernel)

def witness447 : List (Row 7) := [(1,![4828,-779,-2479,685,-5936,9756,-2800]), (1,![-6479,-3563,-3015,-4282,3946,1900,-9153]), (1,![5216,-1905,8529,-6259,-2740,81,2801]), (1,![2736,9113,-3464,-6480,6455,1089,716])]

theorem check447_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,45,46,48,69,70,87,102,104,148,152,159,182]) witness447 := by
  decide +kernel

def rows447_0 : PaidTree.Certified ledger witness447 :=
  PaidTree.certify check447_0

def face447 : Ticket ledger :=
  PaidTree.finishCover rows447_0 6129982900280176792885202058108117303163347816033552384 (by decide +kernel)

def witness559 : List (Row 7) := [(1,![-3372,-549,-4855,4053,-697,2020,-5308]), (1,![-5238,-6496,5273,7087,-2171,-9169,5506]), (1,![7663,-4371,3804,5016,-9459,3424,4492]), (1,![1566,6194,-5842,2858,2306,323,4617])]

theorem check559_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,45,46,47,50,51,57,58,59,64,69,70,75,78,83,87,102,104]) witness559 := by
  decide +kernel

def rows559_0 : PaidTree.Certified ledger witness559 :=
  PaidTree.certify check559_0

theorem check559_1 :
    Thirteen.Loss.Test (select ledger ![119,146,152,159,162,182,185,186,193,194,196,201]) witness559 := by
  decide +kernel

def rows559_1 : PaidTree.Certified ledger witness559 :=
  PaidTree.certify check559_1

def face559 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows559_0 rows559_1) 3352125576257156672335888732428893347369207084320156213577728 (by decide +kernel)

def witness450 : List (Row 7) := [(1,![2432,992,4210,6793,-2693,-6066,8886]), (1,![4966,-5873,5584,71,-9385,5576,-789]), (1,![-3074,-2199,-6992,5681,-2154,2725,-3676]), (1,![-7743,-7724,1478,4643,-40,-4967,-2623])]

theorem check450_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,45,46,47,48,69,70,87,102,104,152,159,186]) witness450 := by
  decide +kernel

def rows450_0 : PaidTree.Certified ledger witness450 :=
  PaidTree.certify check450_0

def face450 : Ticket ledger :=
  PaidTree.finishCover rows450_0 98079715351876696371209533716862096827925462100442351616 (by decide +kernel)

def witness452 : List (Row 7) := [(1,![7192,5596,6477,-6628,1323,-223,5684]), (1,![1868,-7774,7258,3138,-8569,1212,247]), (1,![3338,2793,1296,5317,-1762,-3401,7325]), (1,![5799,654,-1914,-4234,-4658,9322,-3736])]

theorem check452_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,45,46,47,48,70,83,87,104,152,161,182,191]) witness452 := by
  decide +kernel

def rows452_0 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_0

def face452 : Ticket ledger :=
  PaidTree.finishCover rows452_0 3144680852785516202783957795926611272839746867173221468160 (by decide +kernel)

def witness453 : List (Row 7) := [(1,![8035,1150,4235,-2177,-6809,4866,3116]), (1,![2679,2705,-2588,-8618,1374,7701,-5742]), (1,![4661,-295,8644,-3813,-2193,-1637,4383]), (1,![-2554,-9553,797,2535,-6850,3783,-6172])]

theorem check453_0 :
    Thirteen.Loss.Test (select ledger ![11,41,44,45,46,47,48,70,83,87,104,159,160,182,191]) witness453 := by
  decide +kernel

def rows453_0 : PaidTree.Certified ledger witness453 :=
  PaidTree.certify check453_0

def face453 : Ticket ledger :=
  PaidTree.finishCover rows453_0 3144680852049056393347682497300535712603807389993863743488 (by decide +kernel)

def witness454 : List (Row 7) := [(1,![-1934,-2796,4509,7672,-1126,-8492,6701]), (1,![7330,2291,7579,-4055,-3691,1603,5286]), (1,![-4031,-8909,-550,4771,-5223,1109,-5204]), (1,![-5125,2747,-4681,1387,7603,-4906,-227])]

theorem check454_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,44,45,46,47,48,70,83,87,104,160,182,191]) witness454 := by
  decide +kernel

def rows454_0 : PaidTree.Certified ledger witness454 :=
  PaidTree.certify check454_0

def face454 : Ticket ledger :=
  PaidTree.finishCover rows454_0 3144680851318305574682231038198693296245665884563943983104 (by decide +kernel)

def witness465 : List (Row 7) := [(1,![-380,3629,-5175,4715,1743,-3333,4042]), (1,![6615,4996,6085,-477,-149,-2782,8758]), (1,![6506,5238,-4870,-5459,-837,8596,-2045]), (1,![-3709,5867,-3529,-6908,9809,-2689,-1659])]

theorem check465_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,45,46,47,48,51,57,69,70,75,87,102,104,146,193,194]) witness465 := by
  decide +kernel

def rows465_0 : PaidTree.Certified ledger witness465 :=
  PaidTree.certify check465_0

def face465 : Ticket ledger :=
  PaidTree.finishCover rows465_0 37662610412320173785995530687091731426106688158082476804096 (by decide +kernel)

def witness456 : List (Row 7) := [(1,![545,1300,-3842,6957,-3822,-2436,5199]), (1,![-4417,-6102,3004,5857,-4400,-8556,2870]), (1,![-6544,2994,-8135,519,6330,-636,-4516]), (1,![-6111,-7217,-3163,4125,-5094,4521,-6658])]

theorem check456_0 :
    Thirteen.Loss.Test (select ledger ![11,41,42,46,47,48,50,57,58,69,70,73,78,79,87,93,102,104,146,188]) witness456 := by
  decide +kernel

def rows456_0 : PaidTree.Certified ledger witness456 :=
  PaidTree.certify check456_0

theorem check456_1 :
    Thirteen.Loss.Test (select ledger ![194,205,211]) witness456 := by
  decide +kernel

def rows456_1 : PaidTree.Certified ledger witness456 :=
  PaidTree.certify check456_1

def face456 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows456_0 rows456_1) 3342456632784499781607087215758297850028325810178618775912318976 (by decide +kernel)

def witness459 : List (Row 7) := [(1,![1476,-1740,-7120,-270,-4680,8692,-6993]), (1,![3309,9179,-1994,-6717,6959,816,1526]), (1,![-1293,2754,-5871,7371,434,-4066,4776]), (1,![9229,2260,3293,671,-5428,2690,5094])]

theorem check459_0 :
    Thirteen.Loss.Test (select ledger ![42,45,46,47,48,57,70,75,78,83,87,102,104,146,194]) witness459 := by
  decide +kernel

def rows459_0 : PaidTree.Certified ledger witness459 :=
  PaidTree.certify check459_0

def face459 : Ticket ledger :=
  PaidTree.finishCover rows459_0 25108406941546812258323951840676408566949691025487556509696 (by decide +kernel)

def witness462 : List (Row 7) := [(1,![9004,144,3566,-3598,-6371,7115,175]), (1,![-96,-240,6460,-7223,3381,-1240,-654]), (1,![-3030,-1559,-6276,-4221,1068,6743,-9183]), (1,![3116,9873,-2476,-4129,6842,-1530,3897])]

theorem check462_0 :
    Thirteen.Loss.Test (select ledger ![42,45,46,47,48,70,75,78,83,87,102,104,185,193,195]) witness462 := by
  decide +kernel

def rows462_0 : PaidTree.Certified ledger witness462 :=
  PaidTree.certify check462_0

def face462 : Ticket ledger :=
  PaidTree.finishCover rows462_0 62820057211174516081825361362298650814566388635547539079168 (by decide +kernel)

def witness466 : List (Row 7) := [(1,![-1867,-6736,9434,1671,-2438,-7081,3150]), (1,![-196,-3421,2654,7855,-5073,-4700,5372]), (1,![-9369,-5833,863,-5639,6469,-3575,-7801]), (1,![2946,-2982,1786,1920,-5143,3868,590])]

theorem check466_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,41,45,46,47,48,51,59,64,69,75,87,120,162,169]) witness466 := by
  decide +kernel

def rows466_0 : PaidTree.Certified ledger witness466 :=
  PaidTree.certify check466_0

def face466 : Ticket ledger :=
  PaidTree.finishCover rows466_0 754134844862747235021097313378368106281962133534720 (by decide +kernel)

def witness1002 : List (Row 7) := [(1,![1816,6034,-4721,-8806,5977,6846,-4706]), (1,![3513,-5209,8460,-1036,-6739,2080,611]), (1,![-2019,277,-1649,4046,775,-4233,2415]), (1,![8959,6030,-1846,2234,-4270,5555,8463])]

theorem check1002_0 :
    Thirteen.Loss.Test (select ledger ![11,13,14,41,45,47,48,51,59,70,83,162,169,171,182,188,283,287,288,289]) witness1002 := by
  decide +kernel

def rows1002_0 : PaidTree.Certified ledger witness1002 :=
  PaidTree.certify check1002_0

theorem check1002_1 :
    Thirteen.Loss.Test (select ledger ![290,291,294,300,312,313,319,325,356,358]) witness1002 := by
  decide +kernel

def rows1002_1 : PaidTree.Certified ledger witness1002 :=
  PaidTree.certify check1002_1

def face1002 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1002_0 rows1002_1) 733919557186267495557558177319736023318396347529586261459536722889999409037707603325498516024826297879390208 (by decide +kernel)

def witness472 : List (Row 7) := [(1,![-870,-4290,-4024,3982,-5159,5043,-4679]), (1,![7840,5244,3671,-39,-2104,-342,7871]), (1,![-4072,-4687,3453,9044,-1837,-7509,3978]), (1,![4602,-5666,7641,-1526,-8097,4249,-561])]

theorem check472_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,45,46,47,48,58,59,70,83,87,162,171,172,182,188,192,197,198]) witness472 := by
  decide +kernel

def rows472_0 : PaidTree.Certified ledger witness472 :=
  PaidTree.certify check472_0

def face472 : Ticket ledger :=
  PaidTree.finishCover rows472_0 609277326158445231505635885394457238704470279560830589609984 (by decide +kernel)

def witness474 : List (Row 7) := [(1,![-381,2451,-6418,7371,-2372,2527,200]), (1,![9161,3274,2400,-5723,-4769,6468,1466]), (1,![-3679,2587,-7166,-3099,5894,4616,-7023]), (1,![-1543,-8750,1295,-1813,-6072,5519,-6962])]

theorem check474_0 :
    Thirteen.Loss.Test (select ledger ![13,41,44,45,46,47,48,51,55,58,64,69,70,73,83,102,103,128,134,139]) witness474 := by
  decide +kernel

def rows474_0 : PaidTree.Certified ledger witness474 :=
  PaidTree.certify check474_0

theorem check474_1 :
    Thirteen.Loss.Test (select ledger ![140,142,171,180,181,192,196,200,212,213,231,239,240,241,246,247,249,250,251,252]) witness474 := by
  decide +kernel

def rows474_1 : PaidTree.Certified ledger witness474 :=
  PaidTree.certify check474_1

theorem check474_2 :
    Thirteen.Loss.Test (select ledger ![254,261,262,263]) witness474 := by
  decide +kernel

def rows474_2 : PaidTree.Certified ledger witness474 :=
  PaidTree.certify check474_2

def face474 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows474_0 (PaidTree.union rows474_1 rows474_2)) 25980290818977711910687049770095589788771331105049250143708474530404171394326528 (by decide +kernel)

def witness489 : List (Row 7) := [(1,![4046,2888,-3088,-6364,-1051,9406,-5576]), (1,![7958,4621,2476,1579,-5490,909,7439]), (1,![-3734,-3662,-6051,7092,-4402,2550,-3338]), (1,![-2516,7542,-6906,2586,7026,-2045,1553])]

theorem check489_0 :
    Thirteen.Loss.Test (select ledger ![13,44,45,46,47,48,51,55,58,64,69,70,73,120,169,180,192]) witness489 := by
  decide +kernel

def rows489_0 : PaidTree.Certified ledger witness489 :=
  PaidTree.certify check489_0

def face489 : Ticket ledger :=
  PaidTree.finishCover rows489_0 6278634979216384966117771118517236003130178251703829143552 (by decide +kernel)

def witness1156 : List (Row 7) := [(1,![-6412,-4195,-4401,9130,-2132,-5493,870]), (1,![7355,-93,4553,1516,-9433,2997,6488]), (1,![-386,-3335,323,-3651,-1412,6163,-7313]), (1,![2150,8441,-7731,1002,2110,4778,1910])]

theorem check1156_0 :
    Thirteen.Loss.Test (select ledger ![13,14,41,44,45,47,48,55,58,59,64,69,70,73,102,134,169,171,187,190]) witness1156 := by
  decide +kernel

def rows1156_0 : PaidTree.Certified ledger witness1156 :=
  PaidTree.certify check1156_0

theorem check1156_1 :
    Thirteen.Loss.Test (select ledger ![192,196,199,238,283,286,288,289,290,295,296,307,312,313,320,330,336,342,359,368]) witness1156 := by
  decide +kernel

def rows1156_1 : PaidTree.Certified ledger witness1156 :=
  PaidTree.certify check1156_1

theorem check1156_2 :
    Thirteen.Loss.Test (select ledger ![389,390,391]) witness1156 := by
  decide +kernel

def rows1156_2 : PaidTree.Certified ledger witness1156 :=
  PaidTree.certify check1156_2

def face1156 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1156_0 (PaidTree.union rows1156_1 rows1156_2)) 8826049990393544926191155037265756219442685115614744352574523094608672825339132578941784814160202387099645251204177920 (by decide +kernel)

def witness477 : List (Row 7) := [(1,![-6267,-4489,-2656,8472,-1301,-3203,-826]), (1,![4005,-6463,3149,-2305,-8914,7389,-3384]), (1,![-6539,-4874,-2006,-4330,3986,1833,-8316]), (1,![1381,-3782,8887,-2035,-1715,-5636,4324])]

theorem check477_0 :
    Thirteen.Loss.Test (select ledger ![13,41,44,45,46,47,48,55,64,69,70,73,171,180,187,192,196,199]) witness477 := by
  decide +kernel

def rows477_0 : PaidTree.Certified ledger witness477 :=
  PaidTree.certify check477_0

def face477 : Ticket ledger :=
  PaidTree.finishCover rows477_0 910377446548995763672606869612760557633710084766639463604224 (by decide +kernel)

def witness482 : List (Row 7) := [(1,![6697,-4197,5285,-3031,-8769,5891,-773]), (1,![5416,5290,6254,-6445,3670,-2811,5144]), (1,![4451,7098,-5444,-616,-234,5500,213]), (1,![2447,1999,1817,6991,-3092,-5208,8537])]

theorem check482_0 :
    Thirteen.Loss.Test (select ledger ![13,44,45,46,47,48,64,69,70,169,180,187,192,196,199]) witness482 := by
  decide +kernel

def rows482_0 : PaidTree.Certified ledger witness482 :=
  PaidTree.certify check482_0

def face482 : Ticket ledger :=
  PaidTree.finishCover rows482_0 910377444304129248732339987251900654572054597578391744946176 (by decide +kernel)

def witness1005 : List (Row 7) := [(1,![-5955,2259,-5769,-1627,9923,-1418,-5896]), (1,![-2123,-8160,7225,-4415,-544,-1771,-6202]), (1,![-5302,-4079,-570,7855,-1038,-9596,3573]), (1,![5647,3412,3765,-4016,-362,1659,3738])]

theorem check1005_0 :
    Thirteen.Loss.Test (select ledger ![13,14,41,44,45,47,48,59,70,169,171,182,187,190,192,196,283,286,287,288]) witness1005 := by
  decide +kernel

def rows1005_0 : PaidTree.Certified ledger witness1005 :=
  PaidTree.certify check1005_0

theorem check1005_1 :
    Thirteen.Loss.Test (select ledger ![289,290,291,296,298,300,312,313,327,352,358,359,379]) witness1005 := by
  decide +kernel

def rows1005_1 : PaidTree.Certified ledger witness1005 :=
  PaidTree.certify check1005_1

def face1005 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1005_0 rows1005_1) 1231314464218259293150301344095009079815638871321654095259926060550033438317445632753770359068457154644412960104448 (by decide +kernel)

def witness679 : List (Row 7) := [(1,![-3960,-9024,3249,3668,-5053,-506,-2680]), (1,![8038,1145,9270,-3134,-3630,-1404,6859]), (1,![-3976,2752,1310,-2594,7554,-6442,1864]), (1,![1971,-3107,1336,-8365,-2052,7500,-6502])]

theorem check679_0 :
    Thirteen.Loss.Test (select ledger ![13,41,44,45,46,47,48,58,59,70,73,83,87,171,172,180,182,186,187,188]) witness679 := by
  decide +kernel

def rows679_0 : PaidTree.Certified ledger witness679 :=
  PaidTree.certify check679_0

theorem check679_1 :
    Thirteen.Loss.Test (select ledger ![190,192,194,196,198,206,212,213,218,237,239]) witness679 := by
  decide +kernel

def rows679_1 : PaidTree.Certified ledger witness679 :=
  PaidTree.certify check679_1

def face679 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows679_0 rows679_1) 1104279856585091420057756805973281476580922369910561115848149662059995136 (by decide +kernel)

def witness488 : List (Row 7) := [(1,![-7213,3461,-4103,3192,8588,-7784,1008]), (1,![-1118,-1181,522,-8638,3361,3190,-5632]), (1,![-5918,-9263,-92,3646,-3420,624,-5091]), (1,![3419,-899,9103,-1372,-1800,-5369,6429])]

theorem check488_0 :
    Thirteen.Loss.Test (select ledger ![13,41,44,45,46,47,48,59,69,70,171,187,190,192,196]) witness488 := by
  decide +kernel

def rows488_0 : PaidTree.Certified ledger witness488 :=
  PaidTree.certify check488_0

def face488 : Ticket ledger :=
  PaidTree.finishCover rows488_0 108476167357806430203726412450954022657987918719379155460096 (by decide +kernel)

def witness681 : List (Row 7) := [(1,![-3406,-5038,5623,-2144,2891,-6549,288]), (1,![-699,6508,-2034,5228,5030,-6351,6722]), (1,![-8389,-343,-8006,2018,7344,636,-7336]), (1,![-4185,-5668,367,7998,-3518,-4043,945])]

theorem check681_0 :
    Thirteen.Loss.Test (select ledger ![13,41,44,45,46,47,48,51,55,58,64,69,70,73,120,128,171,174,180,229]) witness681 := by
  decide +kernel

def rows681_0 : PaidTree.Certified ledger witness681 :=
  PaidTree.certify check681_0

def face681 : Ticket ledger :=
  PaidTree.finishCover rows681_0 862718293348822032863283527957030739828651331847581229046497284202496 (by decide +kernel)

def witness494 : List (Row 7) := [(1,![6807,-3169,6167,2472,-9378,3006,3703]), (1,![3304,6893,-1121,3085,2139,-3938,8046]), (1,![6488,6505,-1492,-8721,1537,6796,-1047]), (1,![798,315,7647,-2881,2256,-5408,4520])]

theorem check494_0 :
    Thirteen.Loss.Test (select ledger ![11,45,46,47,48,59,69,70,87,162,169,188,192,197,198]) witness494 := by
  decide +kernel

def rows494_0 : PaidTree.Certified ledger witness494 :=
  PaidTree.certify check494_0

def face494 : Ticket ledger :=
  PaidTree.finishCover rows494_0 609271187945104546502557216683195649938813288562879906187264 (by decide +kernel)

def witness542 : List (Row 7) := [(1,![7100,-1605,2771,-786,-9344,6255,661]), (1,![5149,5214,2244,-9475,3391,4211,-1460]), (1,![395,-5234,8924,-2247,-1011,-4601,2323]), (1,![4785,6544,2761,2131,379,-4685,9592])]

theorem check542_0 :
    Thirteen.Loss.Test (select ledger ![12,13,44,45,46,47,48,51,55,58,64,69,70,73,81,82,83,87,102,103]) witness542 := by
  decide +kernel

def rows542_0 : PaidTree.Certified ledger witness542 :=
  PaidTree.certify check542_0

theorem check542_1 :
    Thirteen.Loss.Test (select ledger ![104,105,116,120,139,141,142,145,149,166,169,172,174,175,181,188,192,196,200,202]) witness542 := by
  decide +kernel

def rows542_1 : PaidTree.Certified ledger witness542 :=
  PaidTree.certify check542_1

theorem check542_2 :
    Thirteen.Loss.Test (select ledger ![211,212,213,214,215,217,220,222,228,229,231,232,233,241,242,243,246,250,251,252]) witness542 := by
  decide +kernel

def rows542_2 : PaidTree.Certified ledger witness542 :=
  PaidTree.certify check542_2

theorem check542_3 :
    Thirteen.Loss.Test (select ledger ![254,256,259,264]) witness542 := by
  decide +kernel

def rows542_3 : PaidTree.Certified ledger witness542 :=
  PaidTree.certify check542_3

def face542 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows542_0 rows542_1) (PaidTree.union rows542_2 rows542_3)) 30726654269488432300085740330804289119155470172126380758965650266161056957083648 (by decide +kernel)

def witness498 : List (Row 7) := [(1,![6898,2318,9045,-5484,-1060,-1263,5509]), (1,![-6296,599,10,3715,5550,-8953,2862]), (1,![2442,-2947,3559,7482,-6589,-2164,5192]), (1,![-2605,-9250,2346,-350,-4963,3681,-5872])]

theorem check498_0 :
    Thirteen.Loss.Test (select ledger ![11,13,44,45,46,47,48,59,70,75,83,87,171,172,182,192,196]) witness498 := by
  decide +kernel

def rows498_0 : PaidTree.Certified ledger witness498 :=
  PaidTree.certify check498_0

def face498 : Ticket ledger :=
  PaidTree.finishCover rows498_0 106716868463203096301709383026078706972188958357779269036032 (by decide +kernel)

def witness499 : List (Row 7) := [(1,![1197,-2713,-207,3592,-5877,4080,-12]), (1,![-3251,-8038,5914,7115,-7866,-9004,3849]), (1,![9345,3147,5397,-2216,-1879,-676,8100]), (1,![802,4256,-5987,5616,-173,-1344,4422])]

theorem check499_0 :
    Thirteen.Loss.Test (select ledger ![11,46,47,48,51,59,64,69,70,75,87,162,169,182,185]) witness499 := by
  decide +kernel

def rows499_0 : PaidTree.Certified ledger witness499 :=
  PaidTree.certify check499_0

def face499 : Ticket ledger :=
  PaidTree.finishCover rows499_0 55170593606016861646806286078939594286068666634478815232 (by decide +kernel)

def witness507 : List (Row 7) := [(1,![8884,1823,2658,1652,-7018,4210,5857]), (1,![-1249,2658,1944,3454,2841,-8514,7504]), (1,![-2965,967,-9108,6354,-849,2826,-2856]), (1,![3271,9416,-2488,-6705,6476,1335,1096])]

theorem check507_0 :
    Thirteen.Loss.Test (select ledger ![11,12,45,46,48,51,57,58,59,64,69,70,75,87,102,120,162,169,172,182]) witness507 := by
  decide +kernel

def rows507_0 : PaidTree.Certified ledger witness507 :=
  PaidTree.certify check507_0

theorem check507_1 :
    Thirteen.Loss.Test (select ledger ![185,188,190,192,196,203]) witness507 := by
  decide +kernel

def rows507_1 : PaidTree.Certified ledger witness507 :=
  PaidTree.certify check507_1

def face507 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows507_0 rows507_1) 12964231854445720838428630331600021946723363549725018659231744 (by decide +kernel)

def witness501 : List (Row 7) := [(1,![-4208,639,1835,5707,3901,-9913,5830]), (1,![-7306,-9024,-362,3897,-2341,-377,-6477]), (1,![-5091,4108,-9631,-915,7208,379,-4475]), (1,![-1726,1126,1930,-7168,5227,-1198,-2004])]

theorem check501_0 :
    Thirteen.Loss.Test (select ledger ![11,45,46,47,48,51,59,69,70,75,87,102,162,172,185]) witness501 := by
  decide +kernel

def rows501_0 : PaidTree.Certified ledger witness501 :=
  PaidTree.certify check501_0

def face501 : Ticket ledger :=
  PaidTree.finishCover rows501_0 49045849464421500169431745047381213604407054105453791232 (by decide +kernel)

def witness503 : List (Row 7) := [(1,![-6159,-5421,1366,-157,4264,-4441,-3689]), (1,![5696,4637,8323,-3687,1017,-3200,7509]), (1,![721,6828,-3859,-7697,6970,4241,-4510]), (1,![5392,-1571,3734,-5207,-5673,7213,-3106])]

theorem check503_0 :
    Thirteen.Loss.Test (select ledger ![11,44,45,46,47,48,51,70,73,75,83,87,102,166,192]) witness503 := by
  decide +kernel

def rows503_0 : PaidTree.Certified ledger witness503 :=
  PaidTree.certify check503_0

def face503 : Ticket ledger :=
  PaidTree.finishCover rows503_0 6277101828922785553013576193314262573173113144569734629376 (by decide +kernel)

def witness504 : List (Row 7) := [(1,![-9168,-2190,-5863,1697,8259,-4018,-5596]), (1,![393,514,6189,1842,1370,-8477,7459]), (1,![-2819,-9706,3421,3232,-4895,-1640,-1736]), (1,![2796,845,3949,-9125,2434,3048,-3163])]

theorem check504_0 :
    Thirteen.Loss.Test (select ledger ![11,12,44,45,46,47,48,51,73,83,87,102,120,166,175,192]) witness504 := by
  decide +kernel

def rows504_0 : PaidTree.Certified ledger witness504 :=
  PaidTree.certify check504_0

def face504 : Ticket ledger :=
  PaidTree.finishCover rows504_0 6277149719408437612041729119654645897248481553553010202624 (by decide +kernel)

def witness505 : List (Row 7) := [(1,![-8500,-4677,-8041,4942,1522,680,-6778]), (1,![2995,-7604,4036,1477,-9424,4807,-1372]), (1,![2862,3746,-2684,5718,-2974,15,4678]), (1,![-3252,-2500,3440,6378,-30,-8741,5501])]

theorem check505_0 :
    Thirteen.Loss.Test (select ledger ![11,12,44,45,46,47,48,59,73,75,83,87,102,166,175,192,196]) witness505 := by
  decide +kernel

def rows505_0 : PaidTree.Certified ledger witness505 :=
  PaidTree.certify check505_0

def face505 : Ticket ledger :=
  PaidTree.finishCover rows505_0 106710777485595329833413030662981523676792770929826933512192 (by decide +kernel)

def witness506 : List (Row 7) := [(1,![2304,1620,428,-9394,2631,5997,-5586]), (1,![-1806,-4556,7241,-1798,952,-5078,1269]), (1,![570,8433,161,-1572,7714,-5840,5644]), (1,![-9544,-2342,-6881,2454,5713,-2033,-5943])]

theorem check506_0 :
    Thirteen.Loss.Test (select ledger ![12,13,44,45,46,47,48,58,59,69,70,73,75,83,87,93,102,104,145,163]) witness506 := by
  decide +kernel

def rows506_0 : PaidTree.Certified ledger witness506 :=
  PaidTree.certify check506_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
