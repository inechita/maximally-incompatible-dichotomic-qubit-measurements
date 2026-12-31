import QubitMeasurements.Seven.TenJLastBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness301 : List (Row 7) := [(1,![8703,-1399,4114,-4706,-9349,-1387,5827]), (1,![4506,-1201,7845,7827,2428,5597,1439]), (1,![350,-389,-434,-3053,1683,4774,-3960]), (1,![1949,9819,-4615,2689,1959,-6628,6946])]

theorem check301_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,10,12,13,20,21,23,24,26,29,30,36,39,42,45,48,49]) witness301 := by
  decide +kernel

def rows301_0 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_0

theorem check301_1 :
    Thirteen.Loss.Test (select ledger ![54,75,83,101,102,103,107,108,109,111,122,123,124,140,141,142,143,149,154,155]) witness301 := by
  decide +kernel

def rows301_1 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_1

theorem check301_2 :
    Thirteen.Loss.Test (select ledger ![156,157,158,168,169,170,173,178,179,180,181,182,184,185,187,206,207,208,209,211]) witness301 := by
  decide +kernel

def rows301_2 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_2

theorem check301_3 :
    Thirteen.Loss.Test (select ledger ![212,213,214,218,219,220,221,225,226,227,228,229,232,233,234,235,236,237,238,239]) witness301 := by
  decide +kernel

def rows301_3 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_3

theorem check301_4 :
    Thirteen.Loss.Test (select ledger ![240,243,244,245,246,248,250,251,252,253,255,256,259,265,269,273,275,283,284,296]) witness301 := by
  decide +kernel

def rows301_4 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_4

theorem check301_5 :
    Thirteen.Loss.Test (select ledger ![297,305,307,309,310,312,319,320,481,532,568]) witness301 := by
  decide +kernel

def rows301_5 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_5

def face301 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows301_0 (PaidTree.union rows301_1 rows301_2)) (PaidTree.union rows301_3 (PaidTree.union rows301_4 rows301_5))) 966134380768373691781785467672776869543234988498771012745334913838515932069960179740208001468590661114717155949032197955908244894160604747736493637925283627317591270241624 (by decide +kernel)

def witness439 : List (Row 7) := [(1,![5585,4447,4195,8378,2088,-3112,7241]), (1,![-2962,3736,-7107,-1668,-4445,-9093,5478]), (1,![-6522,4886,-4282,4854,8652,-1260,-1337]), (1,![-4178,-6508,3676,1852,989,2452,-3967])]

theorem check439_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,13,23,36,66,117,118,119,120,121,126,127,129,135,138]) witness439 := by
  decide +kernel

def rows439_0 : PaidTree.Certified ledger witness439 :=
  PaidTree.certify check439_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check439_1 :
    Thirteen.Loss.Test (select ledger ![139,144,145,146,147,148,150,151,152,159,163,176,325,328,331,332,337,347,357,364]) witness439 := by
  decide +kernel

def rows439_1 : PaidTree.Certified ledger witness439 :=
  PaidTree.certify check439_1

theorem check439_2 :
    Thirteen.Loss.Test (select ledger ![366,367,368,369,370,373,378,379,381,382,383,386,389,390,398,401,402,403,405,406]) witness439 := by
  decide +kernel

def rows439_2 : PaidTree.Certified ledger witness439 :=
  PaidTree.certify check439_2

theorem check439_3 :
    Thirteen.Loss.Test (select ledger ![411,412,413,418,419,422,429,431,432,433,434,435,436,437,441,442,443,444,447,448]) witness439 := by
  decide +kernel

def rows439_3 : PaidTree.Certified ledger witness439 :=
  PaidTree.certify check439_3

theorem check439_4 :
    Thirteen.Loss.Test (select ledger ![449,452,453,467,468,469,471,472,474,475,476,477,479,480]) witness439 := by
  decide +kernel

def rows439_4 : PaidTree.Certified ledger witness439 :=
  PaidTree.certify check439_4

def face439 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows439_0 rows439_1) (PaidTree.union rows439_2 (PaidTree.union rows439_3 rows439_4))) 5435241684631967630864344312074097769746983046727956689552703265525632404343007970501840100931530506716005498923898374648905533113257014165779824 (by decide +kernel)

def witness431 : List (Row 7) := [(1,![-1173,3100,-6717,-4795,-6220,-8146,4379]), (1,![-3216,5678,-5634,-815,6058,1021,-2624]), (1,![3703,-4964,2689,-6616,-4956,5239,-3234]), (1,![-8633,-5785,-3983,-5703,-70,2259,-7965])]

theorem check431_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,36,66,75,93,125,129,138,140,281,322,325,328,331]) witness431 := by
  decide +kernel

def rows431_0 : PaidTree.Certified ledger witness431 :=
  PaidTree.certify check431_0

theorem check431_1 :
    Thirteen.Loss.Test (select ledger ![353,363,377,385,393,414,428,447]) witness431 := by
  decide +kernel

def rows431_1 : PaidTree.Certified ledger witness431 :=
  PaidTree.certify check431_1

def face431 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows431_0 rows431_1) 363420055357534577733891740807331185758912486740210461217689219153449117511151483533756121198467513835529102303540599693617631047194096 (by decide +kernel)

def witness305 : List (Row 7) := [(1,![974,-1112,7389,8148,2274,-1416,3936]), (1,![-2376,8800,-5031,4824,5649,-6884,3624]), (1,![3289,4399,-3250,-2472,-2566,-4666,3604]), (1,![9086,1391,3081,-2046,-7503,-5367,7638])]

theorem check305_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,10,12,13,14,21,23,24,36,40,45,103,111,119,123,124]) witness305 := by
  decide +kernel

def rows305_0 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check305_1 :
    Thirteen.Loss.Test (select ledger ![140,141,142,143,144,149,155,156,157,159,164,165,166,169,174,239,243,244,246,265]) witness305 := by
  decide +kernel

def rows305_1 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_1

theorem check305_2 :
    Thirteen.Loss.Test (select ledger ![272,273,274,275,288,291,292,293,297,298,299,300,302,304,305,307,310,312,313,314]) witness305 := by
  decide +kernel

def rows305_2 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_2

theorem check305_3 :
    Thirteen.Loss.Test (select ledger ![320,322,393,414]) witness305 := by
  decide +kernel

def rows305_3 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_3

def face305 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows305_0 rows305_1) (PaidTree.union rows305_2 rows305_3)) 42307602176403082886895936411706675336771681418889329389737224085096745163371370926168455475830755470864687256756594388530424 (by decide +kernel)

def witness354 : List (Row 7) := [(1,![6059,4826,1322,4261,-1508,-4900,7614]), (1,![5967,-6384,4606,-6152,-8725,1965,234]), (1,![-4336,2141,-8603,-5937,-4615,-6572,1807]), (1,![-2973,-5598,1730,-2953,519,5375,-6219])]

theorem check354_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,23,36,119,145,146,149,150,151,152,159,162,163,168,171]) witness354 := by
  decide +kernel

def rows354_0 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_0

theorem check354_1 :
    Thirteen.Loss.Test (select ledger ![172,174,175,177,273,278,280,286,287,294,303,331]) witness354 := by
  decide +kernel

def rows354_1 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_1

def face354 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows354_0 rows354_1) 4374501465894515782491642832137216254434550476324820880269382957526360079243000519457849519087031664 (by decide +kernel)

def witness304 : List (Row 7) := [(1,![3103,-8803,3448,-7019,-2880,8664,-6780]), (1,![1060,2069,-5707,-6910,-5682,-4260,1925]), (1,![9295,-4121,7444,-1708,-7469,-732,6366]), (1,![1678,1102,297,138,-1895,-2492,3123])]

theorem check304_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,8,10,12,23,36,106,119,164,165,265,322,393,414]) witness304 := by
  decide +kernel

def rows304_0 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_0

def face304 : Ticket ledger :=
  PaidTree.finishCover rows304_0 42307602176403082886895936409509825966231808299406141026710317402367356026878445118638225097111852825490415593281269327205816 (by decide +kernel)

def witness440 : List (Row 7) := [(1,![-4057,1331,-2905,2731,-55,-6126,2703]), (1,![1881,6312,1897,8907,8322,561,2611]), (1,![-8942,-44,-6389,-3323,5311,2433,-7538]), (1,![60,7638,-6862,-1457,-1580,-7497,5386])]

theorem check440_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,23,36,140,157,164,165,167,169,274,291,322,414]) witness440 := by
  decide +kernel

def rows440_0 : PaidTree.Certified ledger witness440 :=
  PaidTree.certify check440_0

def face440 : Ticket ledger :=
  PaidTree.finishCover rows440_0 42307582002575910332922579722641294696680156284773819023155522457739649567842798522168041974131463079941452561114396517996016 (by decide +kernel)

def witness308 : List (Row 7) := [(1,![-3655,1376,-404,6807,5155,-1914,426]), (1,![4171,-969,7365,3369,-1029,912,3527]), (1,![-6153,-7317,124,1642,7065,6781,-9041]), (1,![-5599,6603,-6748,6291,4734,-7034,2366])]

theorem check308_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,10,23,36,106,164,165,322,393,414]) witness308 := by
  decide +kernel

def rows308_0 : PaidTree.Certified ledger witness308 :=
  PaidTree.certify check308_0

def face308 : Ticket ledger :=
  PaidTree.finishCover rows308_0 42307602176403082886895936409509825966231808240120591337204425345499011702430236297763992283689886144830196129326216811382264 (by decide +kernel)

def witness311 : List (Row 7) := [(1,![1814,-4373,147,-8772,-7509,3762,-4040]), (1,![660,-5849,6239,4296,-2781,-547,1352]), (1,![-9723,-4501,-2596,-989,1088,-641,-5175]), (1,![1301,-5135,7367,1891,5887,9225,-7418])]

theorem check311_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,32,40,140,199,200,201,543]) witness311 := by
  decide +kernel

def rows311_0 : PaidTree.Certified ledger witness311 :=
  PaidTree.certify check311_0

def face311 : Ticket ledger :=
  PaidTree.finishCover rows311_0 28793048285076456849987446449190283896766061557132266451844835664715760516297522370041860391064901485765118111209440194754323566653265751064828190027818449997148528 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness337 : List (Row 7) := [(1,![6800,-5716,9164,325,-4023,5614,-766]), (1,![-4408,-4095,3843,6243,5238,2582,-3903]), (1,![438,798,193,-2322,6055,7587,-6361]), (1,![5839,7063,1084,7449,4436,-2052,6609])]

theorem check337_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,23,40,124,125,140,146,156,189,190,199,200,202,203,205]) witness337 := by
  decide +kernel

def rows337_0 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_0

theorem check337_1 :
    Thirteen.Loss.Test (select ledger ![209,210,216,217,223,240,257,258,265,275,276,310,314]) witness337 := by
  decide +kernel

def rows337_1 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_1

def face337 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows337_0 rows337_1) 35460722276212918978711256434881613958900384693680825779825593931163415158024442778728886448496 (by decide +kernel)

def witness318 : List (Row 7) := [(1,![-6301,-8045,370,-2597,-3984,-337,-4291]), (1,![7148,-3495,8685,4094,-3733,1536,3781]), (1,![-1327,-3388,4875,3426,7386,7922,-6558]), (1,![2721,-3397,793,-8045,-3948,5893,-4924])]

theorem check318_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,29,42,93,124,125,136,140,142,143,146,149,190,202,205]) witness318 := by
  decide +kernel

def rows318_0 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_0

theorem check318_1 :
    Thirteen.Loss.Test (select ledger ![208,209,211,214,215,219,220,221,223,229,230,233,234,239,240,245,248,256,263,264]) witness318 := by
  decide +kernel

def rows318_1 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_1

theorem check318_2 :
    Thirteen.Loss.Test (select ledger ![310,319,324,331,341,380,387,388,389,391,423,424,425,427,445,446,455,526,550,553]) witness318 := by
  decide +kernel

def rows318_2 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_2

theorem check318_3 :
    Thirteen.Loss.Test (select ledger ![555,556,557,559,563,565,566,572,574]) witness318 := by
  decide +kernel

def rows318_3 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_3

def face318 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows318_0 rows318_1) (PaidTree.union rows318_2 rows318_3)) 77685988257611291758990498477466801150239794346927670776410078677200759801201925175549815060630738876284524351738420542865526944213980060588522785165754734499252847410943344 (by decide +kernel)

def witness396 : List (Row 7) := [(1,![-2538,-9292,4952,290,-3863,1625,-3087]), (1,![-7844,1264,-3530,4270,5808,-3511,-839]), (1,![419,-2865,4620,1162,6720,9158,-7074]), (1,![-5640,-1952,-6452,-8960,-2480,1060,-6300])]

theorem check396_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,61,140,144,158,189,190,192,194,196,197,198,203,204,205]) witness396 := by
  decide +kernel

def rows396_0 : PaidTree.Certified ledger witness396 :=
  PaidTree.certify check396_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check396_1 :
    Thirteen.Loss.Test (select ledger ![216,217,222,324,325,331,332,334,342,343,345,363,370,381,385,387,389,391,411,422]) witness396 := by
  decide +kernel

def rows396_1 : PaidTree.Certified ledger witness396 :=
  PaidTree.certify check396_1

theorem check396_2 :
    Thirteen.Loss.Test (select ledger ![429,430,432,455,490,491,492,500,507,509,515,516,517,522,526,527,536,543,545,547]) witness396 := by
  decide +kernel

def rows396_2 : PaidTree.Certified ledger witness396 :=
  PaidTree.certify check396_2

theorem check396_3 :
    Thirteen.Loss.Test (select ledger ![550,552,554]) witness396 := by
  decide +kernel

def rows396_3 : PaidTree.Certified ledger witness396 :=
  PaidTree.certify check396_3

def face396 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows396_0 rows396_1) (PaidTree.union rows396_2 rows396_3)) 78000593423464954969068025499281033226417579381986623959886704138165211478664623616428455275015031068983282106846678130351064274650590780806353348714449330957570807152 (by decide +kernel)

def witness264 : List (Row 7) := [(1,![7297,373,6949,5460,-1341,2322,5674]), (1,![-6130,-3709,2505,7498,8797,5761,-6763]), (1,![-3021,7810,-5655,3365,3570,-7834,4684]), (1,![12,5007,-3662,-1612,2833,-109,-291])]

theorem check264_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,10,12,17,20,29,42,178,179,180,182,324,330,481,532]) witness264 := by
  decide +kernel

def rows264_0 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_0

def face264 : Ticket ledger :=
  PaidTree.finishCover rows264_0 14059105607947494939780033468503156072162263081026100975636148715780811515658804536313054199940098356018421035481935840698095769840586403568080800151695803946328 (by decide +kernel)

def witness314 : List (Row 7) := [(1,![4108,-3431,1125,-8548,-6174,4624,-3255]), (1,![-1492,-4120,149,-1732,-7091,-3912,2077]), (1,![4253,8316,-5424,-459,-3398,-7454,8820]), (1,![7922,-1434,8322,4866,-115,2777,2694])]

theorem check314_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,40,119,126,216,223,224,231,242]) witness314 := by
  decide +kernel

def rows314_0 : PaidTree.Certified ledger witness314 :=
  PaidTree.certify check314_0

def face314 : Ticket ledger :=
  PaidTree.finishCover rows314_0 7070879677519224994743786079343470874887809644727364039467395464602595696 (by decide +kernel)

def witness380 : List (Row 7) := [(1,![-5577,819,-7966,-5719,-4719,-7127,931]), (1,![-3364,-7451,4166,2354,-2784,-544,-1334]), (1,![-7584,80,-4082,-472,7422,3028,-7080]), (1,![-169,-6615,1574,-7842,-3853,6301,-6869])]

theorem check380_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,42,123,142,167,239,244,255,261,282,305,312]) witness380 := by
  decide +kernel

def rows380_0 : PaidTree.Certified ledger witness380 :=
  PaidTree.certify check380_0

def face380 : Ticket ledger :=
  PaidTree.finishCover rows380_0 8408884518079437896291113274776955283609674533814090739172707964252637938156182962373971154288 (by decide +kernel)

def witness320 : List (Row 7) := [(1,![3649,515,4391,6815,-2228,-4632,7169]), (1,![177,5,4634,6445,8360,6170,-3335]), (1,![-9218,-2846,-3967,-476,1519,-2236,-3794]), (1,![1282,-9570,6592,-3429,-4775,5953,-4800])]

theorem check320_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,42,103,124,140,142,256,263]) witness320 := by
  decide +kernel

def rows320_0 : PaidTree.Certified ledger witness320 :=
  PaidTree.certify check320_0

def face320 : Ticket ledger :=
  PaidTree.finishCover rows320_0 14937179511613789209640657066120740120040832164066526256275732593352742851843440 (by decide +kernel)

def witness321 : List (Row 7) := [(1,![609,5561,-2315,4754,-2877,-8865,9129]), (1,![-2265,-8300,7358,7276,2149,2402,-1948]), (1,![7113,245,4668,-2893,-7042,2027,3274]), (1,![6623,-306,4319,-4006,-6122,3390,1453])]

theorem check321_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,9,10,11,20,25,34,38]) witness321 := by
  decide +kernel

def rows321_0 : PaidTree.Certified ledger witness321 :=
  PaidTree.certify check321_0

def face321 : Ticket ledger :=
  PaidTree.finishCover rows321_0 292092383096 (by decide +kernel)

def witness373 : List (Row 7) := [(1,![-8313,-4540,-527,4768,4204,-910,-4745]), (1,![636,-6606,5280,-4455,-398,9047,-7880]), (1,![-4796,4142,-8458,-6712,4501,-472,-3849]), (1,![-2730,-4307,-513,-3512,-7865,-4130,722])]

theorem check373_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,16,18,23,24,39,40,41,46,49,50,111,246,265,268,275]) witness373 := by
  decide +kernel

def rows373_0 : PaidTree.Certified ledger witness373 :=
  PaidTree.certify check373_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check373_1 :
    Thirteen.Loss.Test (select ledger ![304,305,306,307]) witness373 := by
  decide +kernel

def rows373_1 : PaidTree.Certified ledger witness373 :=
  PaidTree.certify check373_1

def face373 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows373_0 rows373_1) 488888634381518633646764763858812355432838454239334566975353905151733351028248857295871869298 (by decide +kernel)

def witness371 : List (Row 7) := [(1,![5347,892,283,-9368,-6508,-472,2746]), (1,![5738,-1389,6092,3424,-7288,-2609,7521]), (1,![4442,-4566,7375,669,-479,9473,-2952]), (1,![-4325,-8740,2895,-178,-2064,1787,-5209])]

theorem check371_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,10,13,16,18,23,24,39,40,41,46,48,265,304]) witness371 := by
  decide +kernel

def rows371_0 : PaidTree.Certified ledger witness371 :=
  PaidTree.certify check371_0

def face371 : Ticket ledger :=
  PaidTree.finishCover rows371_0 32592575621411062929984636906606918921147942507475854242327055158458303079225794513347093850 (by decide +kernel)

def witness325 : List (Row 7) := [(1,![-79,9250,-8023,281,2385,-7025,6394]), (1,![-2024,-1332,2714,9584,2996,-2907,2324]), (1,![-9521,-3070,-5051,-2813,-660,-3474,-3967]), (1,![-2282,1786,-1645,-343,9212,5486,-6160])]

theorem check325_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,18,23,40,41,46,50,60,265,268,306]) witness325 := by
  decide +kernel

def rows325_0 : PaidTree.Certified ledger witness325 :=
  PaidTree.certify check325_0

def face325 : Ticket ledger :=
  PaidTree.finishCover rows325_0 130370302485940679468386077086712017406214011074007788130052260477774223733116133968919658864 (by decide +kernel)

def witness327 : List (Row 7) := [(1,![1154,-4011,6974,8021,-716,630,2577]), (1,![4056,3034,3184,4007,6216,8137,-1451]), (1,![-6555,-6888,-541,-3173,1900,4967,-9402]), (1,![-6261,5218,-6395,3083,7563,-2947,-1680])]

theorem check327_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,10,12,13,18,23,24,26,34,39]) witness327 := by
  decide +kernel

def rows327_0 : PaidTree.Certified ledger witness327 :=
  PaidTree.certify check327_0

def face327 : Ticket ledger :=
  PaidTree.finishCover rows327_0 567028233554 (by decide +kernel)

def witness357 : List (Row 7) := [(1,![-9968,-2259,-4645,2111,5712,-1176,-5892]), (1,![-754,6905,-7023,1091,-1397,-9552,7448]), (1,![-166,-1767,3694,8975,-636,-2624,3120]), (1,![-6,6637,-3926,3711,8061,673,180])]

theorem check357_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,11,16,21,23,102,109,154,265,269,270,271,295]) witness357 := by
  decide +kernel

def rows357_0 : PaidTree.Certified ledger witness357 :=
  PaidTree.certify check357_0

def face357 : Ticket ledger :=
  PaidTree.finishCover rows357_0 63657380959719805110054730188915976195506006896811823943692066751475673542520781504842098 (by decide +kernel)

def witness385 : List (Row 7) := [(1,![-624,664,635,5960,-1279,-4817,4343]), (1,![3407,2900,1184,2616,-4734,-5006,6996]), (1,![-5165,-8082,3956,5912,3771,3623,-5651]), (1,![-7828,5078,-9083,4759,7854,-6210,-476])]

theorem check385_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,11,13,14,16,20,21,22,23,24,26,34,38,39,48]) witness385 := by
  decide +kernel

def rows385_0 : PaidTree.Certified ledger witness385 :=
  PaidTree.certify check385_0

theorem check385_1 :
    Thirteen.Loss.Test (select ledger ![49,101,102,109,153,154,155,236,269,270,271,295,304]) witness385 := by
  decide +kernel

def rows385_1 : PaidTree.Certified ledger witness385 :=
  PaidTree.certify check385_1

def face385 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows385_0 rows385_1) 32656233002252211635826107794230747229293508247617257717450746808820739606065910661193492858 (by decide +kernel)

def witness383 : List (Row 7) := [(1,![-6981,-4929,-889,-1662,5842,6136,-9796]), (1,![6356,-5031,6932,-6604,-5559,6802,-1949]), (1,![2536,6443,-2296,1485,5815,2271,444]), (1,![-2098,2972,-6771,-7168,-1054,-3299,-73])]

theorem check383_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,11,13,14,16,22,23,24,26,45,102,109,111,141,154,155]) witness383 := by
  decide +kernel

def rows383_0 : PaidTree.Certified ledger witness383 :=
  PaidTree.certify check383_0

theorem check383_1 :
    Thirteen.Loss.Test (select ledger ![156,165,166,243,265,269,270,271,272,296,304]) witness383 := by
  decide +kernel

def rows383_1 : PaidTree.Certified ledger witness383 :=
  PaidTree.certify check383_1

def face383 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows383_0 rows383_1) 32719890384160500249992605374007982330747749869044852043226318437020097984808758367009991026 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
