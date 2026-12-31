import QubitMeasurements.Seven.TenJoint1529AltRightCut00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check118_2 :
    Thirteen.Loss.Test (select ledger ![101,102,103,104,105,106,107,116,119,120,122,123,128,129,131,133,134,136,139,141]) witness118 := by
  decide +kernel

def rows118_2 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_2

theorem check118_3 :
    Thirteen.Loss.Test (select ledger ![142,144,145,146,147,148,149,150,151,152,156,163,164,165,167,169,170,171,172,173]) witness118 := by
  decide +kernel

def rows118_3 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_3

theorem check118_4 :
    Thirteen.Loss.Test (select ledger ![174,178,181,183,185,186,188,189,192,193,194,196,200,202,203,205,210,211,212,213]) witness118 := by
  decide +kernel

def rows118_4 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_4

theorem check118_5 :
    Thirteen.Loss.Test (select ledger ![215,217,220,223,227,228,229,230,231,232,233,238,239,241,242,247,248,249,250,251]) witness118 := by
  decide +kernel

def rows118_5 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_5

theorem check118_6 :
    Thirteen.Loss.Test (select ledger ![253,254,255,262,264]) witness118 := by
  decide +kernel

def rows118_6 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_6

def face118 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows118_0 (PaidTree.union rows118_1 rows118_2)) (PaidTree.union (PaidTree.union rows118_3 rows118_4) (PaidTree.union rows118_5 rows118_6))) 37161809436801320909233129666933648915815908122369572396946449453898608075100160 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![8034,2058,4808,-4351,-2829,4973,616]), (1,![-1368,-8136,-3340,4512,-7369,4268,-3741]), (1,![-5715,-5128,6474,-4920,5088,-3436,-3912]), (1,![950,-1803,4878,6040,-3433,-6725,8385])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![12,14,42,43,45,46,47,48,51,52,58,61,62,66,70,73,74,83,86,88]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![90,93,97,100,102,104,284,285,287,288,289,290,291,294,296,298,301,302,303,304]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

theorem check91_2 :
    Thirteen.Loss.Test (select ledger ![309,311,317,318,326,330,333,335,338]) witness91 := by
  decide +kernel

def rows91_2 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_2

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 (PaidTree.union rows91_1 rows91_2)) 649750974702591333019512236186548189708085437663238031707831368779420717639148209562966117203564318720 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![-8898,-6119,-3486,8032,673,-6489,1038]), (1,![1659,3917,-7798,3361,-3263,3832,5]), (1,![-2156,5304,1176,-4396,9416,-3275,300]), (1,![3660,4367,5063,2202,455,-5697,9940])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![12,42,43,44,45,46,47,48,51,52,61,62,66,70,73,74,85,88,90,93]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

theorem check66_1 :
    Thirteen.Loss.Test (select ledger ![97,102,104]) witness66 := by
  decide +kernel

def rows66_1 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_1

def face66 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows66_0 rows66_1) 25522957990178236478006669348864 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![-6843,-5496,-2560,-2196,2363,2007,-9049]), (1,![-6463,602,-3094,5193,4167,-7297,3507]), (1,![440,4368,6683,-7799,8660,-3157,791]), (1,![-3345,-7095,6260,2714,-1425,-5722,2273])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![12,42,43,45,46,47,48,51,52,58,61,62,64,66,70,73,74,75,78,83]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

theorem check67_1 :
    Thirteen.Loss.Test (select ledger ![85,87,88,93,102,104,119,120,146,193,195]) witness67 := by
  decide +kernel

def rows67_1 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_1

def face67 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows67_0 rows67_1) 62771017353866896841340682221926336156757012484261362536448 (by decide +kernel)

def witness663 : List (Row 7) := [(1,![-7349,-5703,435,-3139,6026,-1594,-6682]), (1,![4891,3369,-1096,-7218,0,8450,-5478]), (1,![3525,3550,7725,-5586,5467,-4778,4913]), (1,![-3104,6596,-6239,2612,5813,-1793,1092])]

theorem check663_0 :
    Thirteen.Loss.Test (select ledger ![12,14,44,45,46,47,48,51,52,58,61,62,63,64,65,66,69,70,73,74]) witness663 := by
  decide +kernel

def rows663_0 : PaidTree.Certified ledger witness663 :=
  PaidTree.certify check663_0

theorem check663_1 :
    Thirteen.Loss.Test (select ledger ![76,81,83,85,86,88,90,95,96,102,103,104,106,107,116,120,122,123,142,146]) witness663 := by
  decide +kernel

def rows663_1 : PaidTree.Certified ledger witness663 :=
  PaidTree.certify check663_1

theorem check663_2 :
    Thirteen.Loss.Test (select ledger ![150,151,152,171,172,212,215,229,233,242]) witness663 := by
  decide +kernel

def rows663_2 : PaidTree.Certified ledger witness663 :=
  PaidTree.certify check663_2

def face663 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows663_0 (PaidTree.union rows663_1 rows663_2)) 7082054529338631329953885852903176415389249827409001064573394138530074624 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![-6545,-1826,1886,1486,7609,-8784,1681]), (1,![5882,9330,2441,-3489,2521,83,5656]), (1,![-2381,2728,-5582,-5247,5624,4560,-8033]), (1,![-4108,-1465,-7701,7620,-2024,-1418,795])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![12,42,44,45,46,47,48,51,55,61,62,63,65,66,68,73,74,83,85,88]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

theorem check69_1 :
    Thirteen.Loss.Test (select ledger ![89,90,94,102]) witness69 := by
  decide +kernel

def rows69_1 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_1

def face69 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows69_0 rows69_1) 5092624222399224689289884340224 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![1645,5020,4734,-5493,6113,-5875,4659]), (1,![-2581,-6186,5844,-4143,2639,-4716,-2587]), (1,![-9518,-2882,-5422,4179,4908,-4521,-5094]), (1,![-113,5310,-3744,-5931,5618,4773,-6755])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,42,44,45,46,48,49,51,58,61,62,69,83]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 9672004061710563988756480 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![783,-4680,7747,603,-2422,-3790,3340]), (1,![3230,5847,4998,203,2119,-5319,8528]), (1,![-7531,-1684,-1564,-833,8954,-5513,-3296]), (1,![5676,6407,3542,-9944,3075,5190,-2290])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![12,42,44,45,46,47,48,51,61,62,63,65,83,86,95]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 39701123969181612864893358080 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-3879,-8370,-250,281,-1866,1822,-6522]), (1,![271,833,-7933,3603,-4033,7086,-3423]), (1,![8260,-194,6038,-415,-8108,3511,5250]), (1,![-4078,-5403,-731,9314,-3809,-5841,4262])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![12,14,42,44,45,46,48,51,58,61,62,63,83,86,95]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 39701123932576214356137627648 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![-7802,-8551,-1253,2088,2856,-3714,-5001]), (1,![-3090,2919,-8036,-3707,5814,5244,-8066]), (1,![2792,-3944,-609,487,-7509,7042,-2733]), (1,![-4665,-1666,-5784,9035,-1278,-3016,1559])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,44,45,46,47,48,51,58,61,62,63,65,83]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

def face76 : Ticket ledger :=
  PaidTree.finishCover rows76_0 9671459882333779045406720 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-3838,4707,-3416,-4289,8972,-1127,-3465]), (1,![-6720,-3518,-7073,8923,-1174,-3818,607]), (1,![-649,2113,6050,1295,3904,-8991,7685]), (1,![-6299,-7809,1296,-540,1695,-1816,-5344])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![12,42,44,45,46,47,48,58,62,65,66,74,83,88,89]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 938145441067814310803148800 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-6005,-5726,4957,2443,2255,-8198,2783]), (1,![3701,2240,8091,-8886,5234,-677,117]), (1,![-105,7712,-1088,2089,5094,-5668,6540]), (1,![7086,1644,2960,3268,-6446,-436,7032])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![12,14,43,45,46,47,48,51,58,62,73,74,83,85,100]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 1267698985600115588637629894656 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![-4864,-3533,4783,-2949,6946,-7027,-162]), (1,![5354,5547,2490,-8028,3467,3205,-782]), (1,![-4201,6366,-6480,4578,5725,-3338,1731]), (1,![-5478,-4025,-5376,-2425,2635,5402,-9816])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![12,14,44,45,46,47,48,51,55,58,62,63,65,69,73]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 10086084378631449104384 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![5917,5642,3524,-3251,6047,-3360,6521]), (1,![-4863,6562,-6819,6531,3352,-2160,2814]), (1,![4496,4163,-5473,5735,-6944,3107,1834]), (1,![4594,2784,-3334,-3724,-1989,8623,-6795])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,49,50,51,52,58,64,69,70,74,82,83,103,104,116,120]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

theorem check119_1 :
    Thirteen.Loss.Test (select ledger ![129]) witness119 := by
  decide +kernel

def rows119_1 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_1

def face119 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows119_0 rows119_1) 681977069011027333308147575268801773568 (by decide +kernel)

def witness342 : List (Row 7) := [(1,![518,-7315,5160,-3201,-4506,1488,-3435]), (1,![-5900,-6575,455,-2321,-1258,2993,-7941]), (1,![-1124,538,-8552,7386,-8201,4686,-2652]), (1,![-7977,-1718,-53,5458,3293,-8176,4252])]

theorem check342_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,47,48,49,50,52,58,64,70,74,81,83,86,96,102,103,104,109]) witness342 := by
  decide +kernel

def rows342_0 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_0

theorem check342_1 :
    Thirteen.Loss.Test (select ledger ![110,116,123,129,147,153,213,229,233,234,235]) witness342 := by
  decide +kernel

def rows342_1 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_1

def face342 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows342_0 rows342_1) 97487180312453172067164275390804639494217230441578353472580708349247488 (by decide +kernel)

def witness340 : List (Row 7) := [(1,![9661,5096,-353,-4125,-1376,5822,-31]), (1,![2470,-3879,5181,-1435,-2633,-2234,2067]), (1,![-351,1436,-7915,6819,-8346,5056,-2458]), (1,![647,7543,-3218,5866,4636,-5961,9469])]

theorem check340_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,47,49,50,51,52,58,64,70,74,81,83,86,103,104,109,116,120]) witness340 := by
  decide +kernel

def rows340_0 : PaidTree.Certified ledger witness340 :=
  PaidTree.certify check340_0

def face340 : Ticket ledger :=
  PaidTree.finishCover rows340_0 1412984206332676045372152998688456704 (by decide +kernel)

def witness1252 : List (Row 7) := [(1,![-780,9008,-7789,7829,-571,-104,3155]), (1,![-6502,-913,1385,-3187,9693,-4130,-1754]), (1,![2596,4086,4132,2286,2348,-9059,9186]), (1,![7096,1142,4507,-4827,-439,920,1602])]

theorem check1252_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,12,14,15,17,20,43,44,45,46,47,48,49,51]) witness1252 := by
  decide +kernel

def rows1252_0 : PaidTree.Certified ledger witness1252 :=
  PaidTree.certify check1252_0

theorem check1252_1 :
    Thirteen.Loss.Test (select ledger ![52,58,64,69,70,74,76,81,83,103,120,123,129,134,411,426,427,429,432,433]) witness1252 := by
  decide +kernel

def rows1252_1 : PaidTree.Certified ledger witness1252 :=
  PaidTree.certify check1252_1

theorem check1252_2 :
    Thirteen.Loss.Test (select ledger ![435,438]) witness1252 := by
  decide +kernel

def rows1252_2 : PaidTree.Certified ledger witness1252 :=
  PaidTree.certify check1252_2

def face1252 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1252_0 (PaidTree.union rows1252_1 rows1252_2)) 833707123939400268411473206609845945339211991729303310160823333173249306686050384418323070859422752185766818345446582352238269879276 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![-8119,-2507,-3254,-117,3440,1156,-5344]), (1,![1627,-1524,9016,-8104,7421,-4327,1749]), (1,![-3509,6694,-1372,5780,5731,-8875,7953]), (1,![4372,6823,-2495,939,473,1074,2258])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,48,49,56,58,64,70,74,76,83,88,103]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 10141524053888942901333776662528 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![2262,5411,-4949,2811,-726,1779,520]), (1,![8829,5256,3471,-2867,2364,-1343,4877]), (1,![-1490,-2263,7945,-7645,7617,-3103,189]), (1,![3832,-6160,557,-5042,-5987,9241,-8711])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![43,45,46,47,48,49,50,52,56,64,70,74,76,83,88,96,103,116,123]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

def face216 : Ticket ledger :=
  PaidTree.finishCover rows216_0 10716910936768100628211564882027347968 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![-5494,-2218,-6172,2520,-3101,4977,-6533]), (1,![-2988,-190,-5127,7463,-4600,-586,761]), (1,![5751,8152,-5963,5267,-1750,835,3676]), (1,![5272,-5345,177,-3194,-8133,8612,-6574])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![43,45,46,47,48,50,56,58,64,70,74,76,83,88,103]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

def face126 : Ticket ledger :=
  PaidTree.finishCover rows126_0 10141524053888943446691544039424 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![3446,5763,-3724,-4289,1985,6497,-3762]), (1,![1343,-2949,-6062,7323,-9045,6611,-2403]), (1,![5508,7389,-66,1184,689,-2032,8868]), (1,![-7481,1863,-7026,5154,3709,-3152,-1186])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![12,42,43,44,45,46,48,50,51,52,57,58,59,64,69,70,74,75,83,87]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

theorem check127_1 :
    Thirteen.Loss.Test (select ledger ![97,164,169,182,188,192,196,203]) witness127 := by
  decide +kernel

def rows127_1 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_1

def face127 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows127_0 rows127_1) 12962613533185793772934795069962594442110701044708102102847488 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![1355,-513,7555,201,731,-7432,7783]), (1,![8538,8211,-1297,-1211,-124,2608,5193]), (1,![2654,-4637,-2606,7450,-9753,4050,368]), (1,![4266,-3285,5868,-6556,-2076,4642,-3507])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![42,43,45,46,48,50,51,52,58,64,70,74,83,86,97]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 158543387776341736655100575744 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![-5687,-7667,4049,2503,-1091,-4135,-479]), (1,![1056,-6008,-3583,-676,-6996,8873,-8587]), (1,![-5525,-145,580,-5202,6740,-545,-5098]), (1,![-5999,-2254,-8391,8136,-2102,-1964,-144])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![42,43,45,46,47,48,52,57,70,73,74,75,79,83,86,87,104,105,145,149]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

theorem check131_1 :
    Thirteen.Loss.Test (select ledger ![205]) witness131 := by
  decide +kernel

def rows131_1 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_1

def face131 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows131_0 rows131_1) 51422017416287689575568123705019237564192792786639293083811840 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![-5867,-6310,1871,-3104,2962,-646,-7083]), (1,![6136,6475,4102,-9428,4522,3169,-502]), (1,![-506,760,-8510,1077,-2666,7679,-6866]), (1,![5258,-4203,2688,-545,-7978,5528,-1555])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,48,51,52,64,70,74,79,83,86,102,104]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 25353099671775021560032791625728 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![3878,-57,8588,-7997,2110,1432,-1451]), (1,![-5191,-8984,964,5347,-3799,-3182,-592]), (1,![427,-4180,-4877,-1433,-5109,8898,-8783]), (1,![-7603,-1339,-1231,-2321,7416,-2937,-4514])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,47,48,52,70,74,83,86,102,104,106]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 106482737481900344593371174535168 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![-7064,-1723,-1796,-2211,5226,-807,-5126]), (1,![-2394,-7005,4885,-2743,-316,392,-3776]), (1,![1500,-5119,-6588,1558,-7802,8967,-7318]), (1,![6488,4662,5430,-9227,3422,4333,-2427])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,47,48,52,70,74,79,86,102,104,106]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

def face136 : Ticket ledger :=
  PaidTree.finishCover rows136_0 106482728414956697483652364238848 (by decide +kernel)

def witness919 : List (Row 7) := [(1,![631,3868,-6524,-1864,482,7056,-7936]), (1,![-2886,-207,6526,-7496,7596,-3197,-3597]), (1,![1626,-6970,3387,4328,-6339,-1647,4849]), (1,![9413,6033,1831,-4645,-1364,6104,735])]

theorem check919_0 :
    Thirteen.Loss.Test (select ledger ![12,14,43,45,46,47,50,51,52,57,58,64,70,73,74,79,83,86,109,285]) witness919 := by
  decide +kernel

def rows919_0 : PaidTree.Certified ledger witness919 :=
  PaidTree.certify check919_0

theorem check919_1 :
    Thirteen.Loss.Test (select ledger ![287,288,289,291,292,294,298,299,313,317,322,340]) witness919 := by
  decide +kernel

def rows919_1 : PaidTree.Certified ledger witness919 :=
  PaidTree.certify check919_1

def face919 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows919_0 rows919_1) 2239753569813299446667429090009878128138537614804696142594081156894274935833715013407190281831250415616 (by decide +kernel)

def witness921 : List (Row 7) := [(1,![33,-312,-4253,-1938,-1754,7548,-9610]), (1,![-8600,-6382,2133,1137,4359,-6547,-786]), (1,![3463,-7617,5619,-301,-6276,-342,1509]), (1,![-3745,-1066,-6765,9739,-6206,-188,2176])]

theorem check921_0 :
    Thirteen.Loss.Test (select ledger ![12,43,44,45,46,47,50,51,52,58,64,70,73,74,79,83,86,109,285,286]) witness921 := by
  decide +kernel

def rows921_0 : PaidTree.Certified ledger witness921 :=
  PaidTree.certify check921_0

theorem check921_1 :
    Thirteen.Loss.Test (select ledger ![288,289,291,292,294,298,313,317,322,340,368,369]) witness921 := by
  decide +kernel

def rows921_1 : PaidTree.Certified ledger witness921 :=
  PaidTree.certify check921_1

def face921 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows921_0 rows921_1) 1803680705810057488831401902682663581544607564010360549722159849419947020720046790073164430226792626677451067392 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![5291,4879,-2547,3864,-3033,-78,5215]), (1,![3980,-4074,-956,-2776,-8129,8594,-8293]), (1,![4970,7657,-4291,-1709,1776,4912,-1173]), (1,![5607,-978,8612,-8627,4642,-1412,1622])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,50,51,52,64,70,74,83,86,103,109]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

def face140 : Ticket ledger :=
  PaidTree.finishCover rows140_0 659178399181426813481834178936832 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![-6096,-8542,-3802,6267,-7883,1043,-2938]), (1,![-1032,3610,-9209,4277,-2075,3636,-674]), (1,![-5588,-1523,-327,-4534,5716,2517,-8382]), (1,![5525,3415,-782,-4675,926,8907,-4543])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![12,42,43,44,46,47,48,50,51,52,56,57,58,59,64,69,70,73,74,75]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

theorem check142_1 :
    Thirteen.Loss.Test (select ledger ![78,79,81,83,85,86,87,93,98,102,103,104,105,107,117,119,120,145,146,164]) witness142 := by
  decide +kernel

def rows142_1 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_1

theorem check142_2 :
    Thirteen.Loss.Test (select ledger ![169,188,192,203,205,206,211,213,241,250,262,267]) witness142 := by
  decide +kernel

def rows142_2 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_2

def face142 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows142_0 (PaidTree.union rows142_1 rows142_2)) 244554705254300283979077872037945555173186095407788607275873645350110916440494080 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![2464,-1171,-1266,5391,-5065,-1089,3744]), (1,![256,-1773,-9455,6439,-7455,4919,-3493]), (1,![-5439,1970,-566,5370,3737,-8580,7158]), (1,![-8016,-9570,2943,780,-2187,-993,-4746])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![43,45,46,47,48,50,52,57,64,70,74,78,81,83,86]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 89782830760963735208067072 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![-4344,-9537,-1184,-904,-6110,6303,-8881]), (1,![-1643,615,-3975,7805,-3478,-2773,3506]), (1,![-3686,-2201,7943,-4304,6082,-6175,2858]), (1,![-8051,1948,-4437,4440,3683,-3798,810])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,48,50,58,64,70,74,78,83,86,108,110,112,113,115,131]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

theorem check144_1 :
    Thirteen.Loss.Test (select ledger ![147,152,215]) witness144 := by
  decide +kernel

def rows144_1 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_1

def face144 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows144_0 rows144_1) 52656145834278593354846413296564973894620225248059697416097497088 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![5879,5417,5619,-9721,4141,3453,-2128]), (1,![-7536,-3921,-3558,-2080,6463,-156,-7754]), (1,![2895,3008,-7361,384,-4648,8640,-4351]), (1,![499,-6798,1252,-1003,-4410,3658,-4049])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![12,14,43,44,45,46,47,48,51,52,55,61,64,65,68,70,74,76,83,86]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

theorem check174_1 :
    Thirteen.Loss.Test (select ledger ![90,103,108,110,113]) witness174 := by
  decide +kernel

def rows174_1 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_1

def face174 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows174_0 rows174_1) 12017329015242293782419192196124672 (by decide +kernel)

def witness321 : List (Row 7) := [(1,![7305,-2493,-557,-2863,-6529,8110,-5265]), (1,![-5698,-9412,1488,-2964,-2680,4052,-7978]), (1,![-3720,-1210,-7190,8455,-6055,436,-343]), (1,![-551,-1929,6765,-3393,3676,-4195,2914])]

theorem check321_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,48,50,64,70,74,76,86,96,102,107,108,110,113,122,147]) witness321 := by
  decide +kernel

def rows321_0 : PaidTree.Certified ledger witness321 :=
  PaidTree.certify check321_0

theorem check321_1 :
    Thirteen.Loss.Test (select ledger ![150,151,152]) witness321 := by
  decide +kernel

def rows321_1 : PaidTree.Certified ledger witness321 :=
  PaidTree.certify check321_1

def face321 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows321_0 rows321_1) 10169139815859050731350172352204231523950395392 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![-5260,789,-8166,9363,-4371,-390,22]), (1,![-5714,-127,5063,-272,7462,-8867,5654]), (1,![6187,8145,-926,2750,2189,-3595,7586]), (1,![1176,-5744,2607,-2162,-4517,2878,-3235])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,48,50,64,70,74,76,83,86,93,96,102,103,110,116,131]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

theorem check150_1 :
    Thirteen.Loss.Test (select ledger ![147]) witness150 := by
  decide +kernel

def rows150_1 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_1

def face150 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows150_0 rows150_1) 178408683931570477617208274823820203089985536 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![5287,-696,7089,-569,-2685,-1306,4539]), (1,![5826,9840,567,-2174,4161,-1695,6021]), (1,![-5537,797,-420,6214,2987,-9150,6518]), (1,![2725,-1428,-7017,7504,-8157,3417,798])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![42,43,45,46,47,48,57,58,70,73,74,79,83,102,104]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 25353022309949278158741280129024 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![574,4449,-6436,-1612,1576,4500,-3541]), (1,![-3163,2555,-4064,7932,591,-6622,6675]), (1,![8934,7414,4619,-2905,87,163,6318]), (1,![-3134,4323,4550,-5101,9856,-5988,1722])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,47,48,58,70,73,74,79,83,102,104]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

def face152 : Ticket ledger :=
  PaidTree.finishCover rows152_0 25353022309949134061145390317568 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![8476,5654,-4852,3873,-6487,5215,3808]), (1,![-1926,5404,-7979,-736,3034,5284,-6153]), (1,![1587,6224,2080,-4227,6910,-2739,3419]), (1,![4680,258,2906,-8159,972,6112,-5994])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![12,14,43,45,46,47,50,51,58,64,70,73,74,81,83,109,116,287,288,289]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

theorem check157_1 :
    Thirteen.Loss.Test (select ledger ![291,292,294,298,313,325,330,340,343,352,381]) witness157 := by
  decide +kernel

def rows157_1 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_1

def face157 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows157_0 rows157_1) 4925250783743464323793764182819501621647063316952916053771729386060243109176044969009838558925504796332490930278400 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![2955,5871,-4858,-2484,1587,6022,-4214]), (1,![7103,-3142,1730,-4615,-6865,7090,-5402]), (1,![6027,5069,4767,-4388,5957,-3402,6741]), (1,![-2115,-5472,7118,-7297,3853,-1371,-2756])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,50,51,58,64,70,74,83,103,109,116]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

def face158 : Ticket ledger :=
  PaidTree.finishCover rows158_0 83735928058367416698360284789604352 (by decide +kernel)

def witness315 : List (Row 7) := [(1,![7543,-1594,-352,-2231,-6148,8500,-3659]), (1,![-312,5512,-4325,-4489,5320,2662,-3173]), (1,![3258,3738,-7618,8232,-3839,-72,4188]), (1,![-5689,-7286,-4808,2663,-4376,4542,-7680])]

theorem check315_0 :
    Thirteen.Loss.Test (select ledger ![43,45,46,47,48,50,52,57,58,59,64,70,73,74,78,83,98,103,104,119]) witness315 := by
  decide +kernel

def rows315_0 : PaidTree.Certified ledger witness315 :=
  PaidTree.certify check315_0

def face315 : Ticket ledger :=
  PaidTree.finishCover rows315_0 664644738429516643278944902615924736 (by decide +kernel)

def witness273 : List (Row 7) := [(1,![759,-753,8985,-8148,6830,-4306,2312]), (1,![-3349,7750,-2921,5248,7079,-7819,7104]), (1,![-8784,-4913,-1570,-983,1463,1440,-6264]), (1,![3322,3901,-2873,-2256,1036,4269,-2222])]

theorem check273_0 :
    Thirteen.Loss.Test (select ledger ![43,45,46,47,48,50,56,58,64,70,73,74,83,103,116,117,123,135,142,242]) witness273 := by
  decide +kernel

def rows273_0 : PaidTree.Certified ledger witness273 :=
  PaidTree.certify check273_0

theorem check273_1 :
    Thirteen.Loss.Test (select ledger ![254,255]) witness273 := by
  decide +kernel

def rows273_1 : PaidTree.Certified ledger witness273 :=
  PaidTree.certify check273_1

def face273 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows273_0 rows273_1) 86851134316246260104996571946518908182769124097710537714142583605850556858368 (by decide +kernel)

def witness345 : List (Row 7) := [(1,![-4878,-1974,-1123,5121,-1334,-3659,1861]), (1,![5276,-4832,274,-2476,-8331,7661,-5560]), (1,![3097,-735,9386,-6759,5326,-4660,4315]), (1,![6227,8497,-3246,4684,648,-2486,6854])]

theorem check345_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,48,50,58,64,70,74,83,96,102,103,116,117,131,133,147]) witness345 := by
  decide +kernel

def rows345_0 : PaidTree.Certified ledger witness345 :=
  PaidTree.certify check345_0

theorem check345_1 :
    Thirteen.Loss.Test (select ledger ![153,234,235,236]) witness345 := by
  decide +kernel

def rows345_1 : PaidTree.Certified ledger witness345 :=
  PaidTree.certify check345_1

def face345 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows345_0 rows345_1) 193248897710135786048173175740157827448477462612611334843739042907947008 (by decide +kernel)

def witness327 : List (Row 7) := [(1,![-4627,5811,-6286,8282,2020,-5610,5264]), (1,![-4494,-2066,-1530,-2597,1831,2832,-5506]), (1,![-2124,2702,7624,-4764,9377,-7777,5326]), (1,![-7339,-7392,36,1395,-2151,-22,-3687])]

theorem check327_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,47,48,50,58,64,70,73,74,78,83,96,102,105,106,107,117]) witness327 := by
  decide +kernel

def rows327_0 : PaidTree.Certified ledger witness327 :=
  PaidTree.certify check327_0

theorem check327_1 :
    Thirteen.Loss.Test (select ledger ![122,131,147,150,152]) witness327 := by
  decide +kernel

def rows327_1 : PaidTree.Certified ledger witness327 :=
  PaidTree.certify check327_1

def face327 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows327_0 rows327_1) 7314647152860334344119218998260598123240882176 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![-6842,425,-2513,6769,3189,-8815,5711]), (1,![6027,9353,-4445,896,2048,312,6102]), (1,![4104,-642,4961,773,-2493,-2223,5094]), (1,![54,-3451,-7021,7263,-8911,4152,-2044])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![43,45,47,48,50,57,58,64,70,73,74,79,83,109,117]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 166802536590736740704466208617922560 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![-5394,1702,1257,4063,6146,-9625,6829]), (1,![922,8572,-7004,4149,3223,-100,3036]), (1,![-2385,-1215,-6796,8133,-7137,2324,-1387]), (1,![8021,4705,1776,339,-940,-1386,6496])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,47,48,50,58,64,70,73,74,83,103,109,117]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

def face168 : Ticket ledger :=
  PaidTree.finishCover rows168_0 166812677794934103485773271766401024 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-3091,2089,5040,-525,7551,-9309,6685]), (1,![-2558,-7144,952,4693,-6379,-977,-638]), (1,![1655,6005,-6900,7350,-1137,-2385,6911]), (1,![9008,2919,5105,-4864,-989,2584,2669])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,47,48,50,58,64,70,73,74,79,83,109,117]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 166802536590736740560368612728111104 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
