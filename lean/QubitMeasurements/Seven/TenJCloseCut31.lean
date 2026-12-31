import QubitMeasurements.Seven.TenJLastBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness410 : List (Row 7) := [(1,![2353,4702,-2210,2556,-1881,-6226,6910]), (1,![-2769,-5583,6408,3082,5210,6498,-6383]), (1,![-2561,-5429,-3037,-8742,-7002,723,-3371]), (1,![8955,-4148,6692,-2741,-4501,4295,-328])]

theorem check410_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,12,13,337,356,359,362,369]) witness410 := by
  decide +kernel

def rows410_0 : PaidTree.Certified ledger witness410 :=
  PaidTree.certify check410_0

def face410 : Ticket ledger :=
  PaidTree.finishCover rows410_0 1213169028194076319553885347098672193274806551435659670366566184344605362156238907974237132025741769818884813176 (by decide +kernel)

def witness411 : List (Row 7) := [(1,![2184,-8700,3696,-7585,-5839,6402,-6060]), (1,![4145,2884,-1705,-318,-5490,-5768,6837]), (1,![3486,3986,-5086,-5079,-5633,-3564,3871]), (1,![-8115,273,-7584,-4065,-2000,-3605,-1225])]

theorem check411_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,106,337,356,358,362,369]) witness411 := by
  decide +kernel

def rows411_0 : PaidTree.Certified ledger witness411 :=
  PaidTree.certify check411_0

def face411 : Ticket ledger :=
  PaidTree.finishCover rows411_0 1212581892548382861246912976949474859017962630798432590398889361601722309899960336993009621882827273432131973488 (by decide +kernel)

def witness413 : List (Row 7) := [(1,![-6588,3049,-260,6139,6905,-1661,252]), (1,![5568,928,1725,-64,-6563,-4700,6911]), (1,![1320,-8512,1424,-4779,-1191,7039,-7060]), (1,![4880,-4165,9741,6280,2791,5056,1508])]

theorem check413_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,8,10,12,19,31,36,322,335]) witness413 := by
  decide +kernel

def rows413_0 : PaidTree.Certified ledger witness413 :=
  PaidTree.certify check413_0

def face413 : Ticket ledger :=
  PaidTree.finishCover rows413_0 70000567141200065220249651354588561899759832606672224576704447571549784853283152105352513583952958780 (by decide +kernel)

def witness429 : List (Row 7) := [(1,![7064,1970,4171,4549,-2911,-3439,7625]), (1,![-150,6562,-411,7191,8496,-1128,2490]), (1,![6730,2534,0,-4563,-2390,2932,321]), (1,![-2180,6826,-9077,-2597,-3686,-8847,5959])]

theorem check429_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,36,58,119,139,355,364,368,370,379,382,390,431,442,444]) witness429 := by
  decide +kernel

def rows429_0 : PaidTree.Certified ledger witness429 :=
  PaidTree.certify check429_0

theorem check429_1 :
    Thirteen.Loss.Test (select ledger ![448,467,468,470,473]) witness429 := by
  decide +kernel

def rows429_1 : PaidTree.Certified ledger witness429 :=
  PaidTree.certify check429_1

def face429 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows429_0 rows429_1) 28580462364890680878013714080271100902225166359686590280086562928469638751948207981724569357414383147172681103361869906003331914653827554350448 (by decide +kernel)

def witness417 : List (Row 7) := [(1,![-5619,4969,886,8523,7517,-3649,2949]), (1,![-7744,3152,-8109,-4594,3227,1034,-7698]), (1,![2519,4181,-429,-1167,-268,733,619]), (1,![1441,-6917,5765,2203,5742,9222,-5623])]

theorem check417_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,10,12,31,36,325,335]) witness417 := by
  decide +kernel

def rows417_0 : PaidTree.Certified ledger witness417 :=
  PaidTree.certify check417_0

def face417 : Ticket ledger :=
  PaidTree.finishCover rows417_0 70060374778205850702556711962361309358968708333298210854262964736568807005605010040753156522386658748 (by decide +kernel)

def witness419 : List (Row 7) := [(1,![-974,-1316,5416,5198,8112,7439,-4066]), (1,![-6656,7874,-2811,6357,5261,-6234,3941]), (1,![7253,4035,6104,4531,-745,-817,7073]), (1,![-1445,4466,-5045,-3464,2433,2252,-4226])]

theorem check419_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,10,12,36,106,281,322,393]) witness419 := by
  decide +kernel

def rows419_0 : PaidTree.Certified ledger witness419 :=
  PaidTree.certify check419_0

def face419 : Ticket ledger :=
  PaidTree.finishCover rows419_0 20173827172553973356695412479417217793868191044761128741371750688101049442900038103754516834667433454783351647526458804 (by decide +kernel)

def witness420 : List (Row 7) := [(1,![5959,6927,645,4961,-1223,-6438,9832]), (1,![-2755,-2564,-4094,-5057,-8589,-5604,1668]), (1,![4223,-6730,9035,3965,-1316,3588,232]), (1,![-6247,346,-1067,5835,4793,-3773,678])]

theorem check420_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,12,36,140,281,325,393]) witness420 := by
  decide +kernel

def rows420_0 : PaidTree.Certified ledger witness420 :=
  PaidTree.certify check420_0

def face420 : Ticket ledger :=
  PaidTree.finishCover rows420_0 20173827172553973356755220116423003276175251652533876200580626414727035720459949065348366021297222765894339319549662580 (by decide +kernel)

def witness421 : List (Row 7) := [(1,![-4192,2178,-7565,-5211,-5734,-7600,1461]), (1,![-5004,-8692,-132,-1568,-5455,-2750,-1957]), (1,![-7414,1500,-6218,-3212,5452,2402,-7084]), (1,![1540,4172,2012,7748,2758,-5373,6619])]

theorem check421_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,12,36,281,325,393]) witness421 := by
  decide +kernel

def rows421_0 : PaidTree.Certified ledger witness421 :=
  PaidTree.certify check421_0

def face421 : Ticket ledger :=
  PaidTree.finishCover rows421_0 20173827172553973356755220116423003276175251652533876200580626414727035720458555268773457857350876783502298796955538932 (by decide +kernel)

def witness423 : List (Row 7) := [(1,![4924,2805,7787,6442,1242,-2276,6829]), (1,![-4309,-5997,4391,4246,7484,7125,-6025]), (1,![7381,-4327,4074,-5068,-6282,3371,727]), (1,![-1637,6116,-1854,3840,1713,-5714,4061])]

theorem check423_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,36,106,247,322,393]) witness423 := by
  decide +kernel

def rows423_0 : PaidTree.Certified ledger witness423 :=
  PaidTree.certify check423_0

def face423 : Ticket ledger :=
  PaidTree.finishCover rows423_0 20173827172553973356695412479417213908530406819459411194081131227725316253179930025393413131121840616540375002564789500 (by decide +kernel)

def witness424 : List (Row 7) := [(1,![-6703,3973,-4432,4150,4653,-4407,183]), (1,![-4263,3169,-1243,5237,4858,-2932,1027]), (1,![-2240,-7800,4934,2715,7280,8325,-6929]), (1,![5642,3646,7378,6924,1310,-1624,7131])]

theorem check424_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,36,247,322,393]) witness424 := by
  decide +kernel

def rows424_0 : PaidTree.Certified ledger witness424 :=
  PaidTree.certify check424_0

def face424 : Ticket ledger :=
  PaidTree.finishCover rows424_0 20173827172553973356695412479417213908530406819459411194081131227725316253179930025393332001483426009858679213559645692 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness426 : List (Row 7) := [(1,![2264,-4949,505,-7395,-8425,2398,-2503]), (1,![-9674,-3137,-5291,-2717,-840,-2828,-3870]), (1,![115,7319,-8136,-5746,-1366,-2743,1410]), (1,![-1109,-3471,2348,-2207,5140,8871,-8759])]

theorem check426_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,58,140,189,197,199,200,201,205,343,370,381,389,429,430]) witness426 := by
  decide +kernel

def rows426_0 : PaidTree.Certified ledger witness426 :=
  PaidTree.certify check426_0

theorem check426_1 :
    Thirteen.Loss.Test (select ledger ![431,494,516,519,539,540,543]) witness426 := by
  decide +kernel

def rows426_1 : PaidTree.Certified ledger witness426 :=
  PaidTree.certify check426_1

def face426 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows426_0 rows426_1) 34191746769252685567822323374289790529484482811477798340318797990780738157473647627771602997894779182191874779659553817012103996750887496618659467145013015097644400 (by decide +kernel)

def witness432 : List (Row 7) := [(1,![-8851,1547,-8296,-2782,240,-4666,-1387]), (1,![2442,1488,-4158,-7761,-5912,-984,699]), (1,![-2621,-9458,3559,-5262,-1414,7886,-8933]), (1,![-2964,2430,-1086,2072,7934,3877,-4213])]

theorem check432_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,36,119,144,151,223,331,381,428,455,554,575]) witness432 := by
  decide +kernel

def rows432_0 : PaidTree.Certified ledger witness432 :=
  PaidTree.certify check432_0

def face432 : Ticket ledger :=
  PaidTree.finishCover rows432_0 123665259704715154866834889284113923052302452530505094484435308979714729638456527319148536736807132105102866972134856636301472251881416370607889234676619603249411001283515760 (by decide +kernel)

def witness437 : List (Row 7) := [(1,![-4142,-6093,-2993,-7495,-8209,-4451,-1741]), (1,![-3643,-2643,882,4319,-1777,-5775,2709]), (1,![8249,514,6970,5005,-5087,-2637,8656]), (1,![-1219,7456,-6453,277,1883,-6312,3830])]

theorem check437_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,25,153,322,334,344,346,456,458,463,465]) witness437 := by
  decide +kernel

def rows437_0 : PaidTree.Certified ledger witness437 :=
  PaidTree.certify check437_0

def face437 : Ticket ledger :=
  PaidTree.finishCover rows437_0 120015610155690609767504347158467308891687845406458966832705333749903408123070014000105009911461078121907095477954106355944805146417233401328 (by decide +kernel)

def witness436 : List (Row 7) := [(1,![-7486,1564,-8032,-5464,5516,2062,-7819]), (1,![2223,-2475,-7,-7129,-3791,3996,-3262]), (1,![-2965,-8768,4161,-669,-1807,4020,-5243]), (1,![-5494,-3809,-4259,-4340,-7205,-7973,834])]

theorem check436_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,25,154,344,348,458,459,463,465,466]) witness436 := by
  decide +kernel

def rows436_0 : PaidTree.Certified ledger witness436 :=
  PaidTree.certify check436_0

def face436 : Ticket ledger :=
  PaidTree.finishCover rows436_0 311854515691375910031530675717195674100846517523420682943759359214265214049869634638466900947864411810473208789398850958560492128426182841712 (by decide +kernel)

def witness441 : List (Row 7) := [(1,![6983,2738,-110,-2391,-7157,-2243,5746]), (1,![3551,7519,-4239,-3491,2899,1623,223]), (1,![6174,-2833,9053,4624,5034,7260,-2076]), (1,![692,5282,-160,7789,3872,-6292,7911])]

theorem check441_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,12,13,17,32,192,195,327,488,489,536,560]) witness441 := by
  decide +kernel

def rows441_0 : PaidTree.Certified ledger witness441 :=
  PaidTree.certify check441_0

def face441 : Ticket ledger :=
  PaidTree.finishCover rows441_0 3773962649767231079403771224401836957249715230573777495194852878656969764234228316082003073187885042434934296816634915679700767969287241746654020414091750429350552547700 (by decide +kernel)

def witness442 : List (Row 7) := [(1,![-5192,-3466,-4178,-3948,-6669,-4351,166]), (1,![4121,1728,4125,6473,21,-3787,7082]), (1,![3208,-8444,7401,-1796,-1107,8057,-6200]), (1,![6763,3695,-3273,-6265,-7366,-1329,3367])]

theorem check442_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,12,32,119,327,364,365,495,496,498,501,502,503,504,505]) witness442 := by
  decide +kernel

def rows442_0 : PaidTree.Certified ledger witness442 :=
  PaidTree.certify check442_0

theorem check442_1 :
    Thirteen.Loss.Test (select ledger ![510]) witness442 := by
  decide +kernel

def rows442_1 : PaidTree.Certified ledger witness442 :=
  PaidTree.certify check442_1

def face442 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows442_0 rows442_1) 3556027428196674369602141044713057166515847845436139638317640586453129485322730765903937462628668917031501744359453617857482768090701034283517289739326836 (by decide +kernel)

def witness445 : List (Row 7) := [(1,![-2083,-8538,4774,1670,-3844,101,-1208]), (1,![-5208,-3129,-5440,-8687,-3524,2241,-7334]), (1,![8258,63,2887,-3805,-4205,4464,46]), (1,![-547,4156,-6265,-2688,-7422,-8660,6687])]

theorem check445_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,17,58,327,343,488,489,516,537]) witness445 := by
  decide +kernel

def rows445_0 : PaidTree.Certified ledger witness445 :=
  PaidTree.certify check445_0

def face445 : Ticket ledger :=
  PaidTree.finishCover rows445_0 449891593979248914865494086635031858247180232651767607711761085767354480479479210578958436964301752613658142923626425709209777642111504851576330065543711850370416 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness446 : List (Row 7) := [(1,![-5960,-8044,2812,-1209,3026,6374,-9236]), (1,![-5799,5647,-7779,-967,3612,-3432,-161]), (1,![3156,1815,5603,6862,8403,4206,-438]), (1,![4567,-261,-378,-7104,-2676,5464,-3799])]

theorem check446_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,58,119,327,343,494,495,496,497,501,519,520,521,523,524]) witness446 := by
  decide +kernel

def rows446_0 : PaidTree.Certified ledger witness446 :=
  PaidTree.certify check446_0

theorem check446_1 :
    Thirteen.Loss.Test (select ledger ![541,542,544]) witness446 := by
  decide +kernel

def rows446_1 : PaidTree.Certified ledger witness446 :=
  PaidTree.certify check446_1

def face446 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows446_0 rows446_1) 79180977174935397115488576678400078805992255903704843772594322642961250713219108984421981781276033131284403713133314153931140046838523454517939976914238643887936880 (by decide +kernel)

def witness451 : List (Row 7) := [(1,![1806,8161,-942,7680,6042,-4020,6126]), (1,![-6800,1240,-5287,-2339,5099,1791,-5594]), (1,![1661,-5047,8432,3990,5652,8491,-5562]), (1,![-6906,-2517,-164,4426,2346,-2914,-453])]

theorem check451_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,119,144,190,217,223,318,325,327,337,343,364,365,373,390]) witness451 := by
  decide +kernel

def rows451_0 : PaidTree.Certified ledger witness451 :=
  PaidTree.certify check451_0

theorem check451_1 :
    Thirteen.Loss.Test (select ledger ![498,501,503,510,512,523,524,529,530,547,551,552,554,564,567,576,577,578]) witness451 := by
  decide +kernel

def rows451_1 : PaidTree.Certified ledger witness451 :=
  PaidTree.certify check451_1

def face451 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows451_0 rows451_1) 1731856342442824138273734444203377852784353925934568437331421445365582455842126120539251647663985803253177727171348870831805024763383570005913924655333106690219786256768832880 (by decide +kernel)

def witness455 : List (Row 7) := [(1,![-2340,-4238,-299,-5328,-781,5167,-7640]), (1,![-2060,-3850,2701,857,8073,5660,-6364]), (1,![687,8158,-8077,-7990,-2238,-1171,134]), (1,![-9475,-793,-5229,2645,5401,-6313,-1032])]

theorem check455_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,10,17,28,29,178,249,321,324,330,481,482]) witness455 := by
  decide +kernel

def rows455_0 : PaidTree.Certified ledger witness455 :=
  PaidTree.certify check455_0

def face455 : Ticket ledger :=
  PaidTree.finishCover rows455_0 18730491301895953388289583378758997834491588858215525396584530063607843955372964190670631477708028278834531260340534648740599161366716049598317944 (by decide +kernel)

def witness450 : List (Row 7) := [(1,![-7831,3166,-7209,733,2120,-5563,578]), (1,![-5826,-1634,-2721,-3016,4392,4948,-7482]), (1,![-2116,-9329,3800,-4564,-3168,5392,-6402]), (1,![-465,479,5114,8336,8133,3932,-1632])]

theorem check450_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,119,149,151,223,331,575]) witness450 := by
  decide +kernel

def rows450_0 : PaidTree.Certified ledger witness450 :=
  PaidTree.certify check450_0

def face450 : Ticket ledger :=
  PaidTree.finishCover rows450_0 123665200736552267030251260509823595017565674550605919957031528046448612557640435034724224379366526949034091923687742106782004727080579560048529595060082560767211663022626160 (by decide +kernel)

def witness453 : List (Row 7) := [(1,![591,7458,-504,7447,8429,1498,1737]), (1,![3114,5769,-4419,-4918,-1374,-2191,2328]), (1,![-7474,-1531,-5476,-4376,5195,4067,-9426]), (1,![5835,-2952,7085,1079,197,8739,-1633])]

theorem check453_0 :
    Thirteen.Loss.Test (select ledger ![4,6,8,10,12,25,101,109,140,181,226,236,243,548,549]) witness453 := by
  decide +kernel

def rows453_0 : PaidTree.Certified ledger witness453 :=
  PaidTree.certify check453_0

def face453 : Ticket ledger :=
  PaidTree.finishCover rows453_0 2764132635367339857598794859122267254089541909484697579377104223812713009564562147524018597556475854932473799756124743813232458790169734986719681398810819157399967056 (by decide +kernel)

def witness454 : List (Row 7) := [(1,![-2977,-9705,5481,-115,-1138,5180,-6369]), (1,![8459,-1079,6901,2985,-5023,59,5842]), (1,![4420,1256,3130,-435,5487,8501,-4128]), (1,![-31,1744,3534,9532,6582,-923,2870])]

theorem check454_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,42,109,167,226,243,549]) witness454 := by
  decide +kernel

def rows454_0 : PaidTree.Certified ledger witness454 :=
  PaidTree.certify check454_0

def face454 : Ticket ledger :=
  PaidTree.finishCover rows454_0 1842755090244893238399196572748178169393027939656465052918069482541808673043041431682679065042288579446621348234715904388679380337047209984966434183025231809298306416 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
