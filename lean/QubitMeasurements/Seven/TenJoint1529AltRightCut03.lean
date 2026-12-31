import QubitMeasurements.Seven.TenJoint1529AltRightBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness274 : List (Row 7) := [(1,![534,3441,4234,-753,7440,-7857,8746]), (1,![-3407,-9207,7127,-1730,-1180,-4863,751]), (1,![7489,-205,1673,747,-6450,1260,3127]), (1,![-5658,1823,-5334,9791,-1280,-3607,3625])]

theorem check274_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,50,51,58,64,69,70,72,73,74,82,103,104,116,120,128,130]) witness274 := by
  decide +kernel

def rows274_0 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_0

theorem check274_1 :
    Thirteen.Loss.Test (select ledger ![134,174,229]) witness274 := by
  decide +kernel

def rows274_1 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_1

def face274 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows274_0 rows274_1) 862718293348820497374587308837622489058274815472994097167541448212480 (by decide +kernel)

def witness272 : List (Row 7) := [(1,![1966,8780,-6271,6304,581,-485,4163]), (1,![2439,4537,5298,96,5234,-9370,8789]), (1,![-3187,670,1401,-5441,7182,-1119,-2219]), (1,![-8945,1366,-5534,5534,4546,-3270,-697])]

theorem check272_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,56,58,64,70,73,74,83,103,123,135]) witness272 := by
  decide +kernel

def rows272_0 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_0

def face272 : Ticket ledger :=
  PaidTree.finishCover rows272_0 43566776799987617153061170432092546269184 (by decide +kernel)

def witness801 : List (Row 7) := [(1,![-7448,-3318,-2641,7481,-1184,-3730,-466]), (1,![916,-9163,7298,-5975,-6415,2151,-5078]), (1,![3190,525,5567,530,1200,-7325,8563]), (1,![5787,2177,-2960,2835,-7483,5271,801])]

theorem check801_0 :
    Thirteen.Loss.Test (select ledger ![3,5,7,17,44,45,47,51,56,58,64,69,70,73,74,81,103,116,118,120]) witness801 := by
  decide +kernel

def rows801_0 : PaidTree.Certified ledger witness801 :=
  PaidTree.certify check801_0

theorem check801_1 :
    Thirteen.Loss.Test (select ledger ![128,134,169,192,426,427,429,430,432,433,434,435,439,440,444]) witness801 := by
  decide +kernel

def rows801_1 : PaidTree.Certified ledger witness801 :=
  PaidTree.certify check801_1

def face801 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows801_0 rows801_1) 49857279980401080050295425604828386441536687602821878712035823043743178287808347797981295297662108531744374296598376757497433522569384 (by decide +kernel)

def witness802 : List (Row 7) := [(1,![-648,2616,-4606,8911,-2888,-2361,4646]), (1,![7673,5001,3001,-2154,2656,-2734,7550]), (1,![4358,-6418,4955,-3876,-8637,4205,-3522]), (1,![4658,5190,-6724,954,-3160,8322,-2998])]

theorem check802_0 :
    Thirteen.Loss.Test (select ledger ![5,7,17,45,47,50,51,56,58,64,69,70,73,74,81,103,116,118,120,128]) witness802 := by
  decide +kernel

def rows802_0 : PaidTree.Certified ledger witness802 :=
  PaidTree.certify check802_0

theorem check802_1 :
    Thirteen.Loss.Test (select ledger ![134,169,192,426,427,428,429,430,432,433,434,435,439,440,444]) witness802 := by
  decide +kernel

def rows802_1 : PaidTree.Certified ledger witness802 :=
  PaidTree.certify check802_1

def face802 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows802_0 rows802_1) 49857973147824610254010320208374422212462546712090722666179615663638331943135299204387055291263634566638898644401117109498698486907040 (by decide +kernel)

def witness569 : List (Row 7) := [(1,![4837,1215,3567,3966,-2611,-4455,8192]), (1,![-2388,-8587,889,3102,-8216,2989,-4916]), (1,![-6015,1242,-4344,7615,2439,-5413,2891]), (1,![-5891,-4820,8222,-4080,4441,-6473,589])]

theorem check569_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,51,58,64,69,70,73,74,76,81,83,93,96,102,103,104]) witness569 := by
  decide +kernel

def rows569_0 : PaidTree.Certified ledger witness569 :=
  PaidTree.certify check569_0

theorem check569_1 :
    Thirteen.Loss.Test (select ledger ![116,123,131,133,134,135,136,141,142,164,172,174,188,189,192,196,210,211,212,213]) witness569 := by
  decide +kernel

def rows569_1 : PaidTree.Certified ledger witness569 :=
  PaidTree.certify check569_1

theorem check569_2 :
    Thirteen.Loss.Test (select ledger ![214,215,220,223,228,229,232,233,234,239,241,242,246,250,251,252,253,258,259,260]) witness569 := by
  decide +kernel

def rows569_2 : PaidTree.Certified ledger witness569 :=
  PaidTree.certify check569_2

theorem check569_3 :
    Thirteen.Loss.Test (select ledger ![267]) witness569 := by
  decide +kernel

def rows569_3 : PaidTree.Certified ledger witness569 :=
  PaidTree.certify check569_3

def face569 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows569_0 rows569_1) (PaidTree.union rows569_2 rows569_3)) 240411640639923055063183448359205670169599496054625437850513208506085454108426240 (by decide +kernel)

def witness809 : List (Row 7) := [(1,![-5475,-4078,-5365,5761,-6206,3379,-5155]), (1,![526,8414,-8408,5429,2426,1059,2269]), (1,![-7175,850,367,3510,7076,-8802,4436]), (1,![-4271,-3439,607,-5000,2347,3156,-6970])]

theorem check809_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,50,58,64,69,70,73,74,83,103,123,134,136,142,200,212,239]) witness809 := by
  decide +kernel

def rows809_0 : PaidTree.Certified ledger witness809 :=
  PaidTree.certify check809_0

theorem check809_1 :
    Thirteen.Loss.Test (select ledger ![241]) witness809 := by
  decide +kernel

def rows809_1 : PaidTree.Certified ledger witness809 :=
  PaidTree.certify check809_1

def face809 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows809_0 rows809_1) 4417117668529585991287326910758399069181334388310035609720147127711039488 (by decide +kernel)

def witness1033 : List (Row 7) := [(1,![-5320,-8056,6005,3736,-1223,-8786,2909]), (1,![-7193,-1301,-1620,-240,4744,-4122,-4095]), (1,![-4312,5626,-6569,-4774,7761,2079,-7690]), (1,![-1157,-1320,4260,-7948,3969,-1212,-3953])]

theorem check1033_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,45,47,50,51,58,64,69,70,73,74,81,103,104,116,118]) witness1033 := by
  decide +kernel

def rows1033_0 : PaidTree.Certified ledger witness1033 :=
  PaidTree.certify check1033_0

theorem check1033_1 :
    Thirteen.Loss.Test (select ledger ![120,128,134,229,283,284,287,288,289,291,292,294,296,298,299,300,307,312,313,325]) witness1033 := by
  decide +kernel

def rows1033_1 : PaidTree.Certified ledger witness1033 :=
  PaidTree.certify check1033_1

theorem check1033_2 :
    Thirteen.Loss.Test (select ledger ![328,330,333,340,343,344,347,348,356,358,361,364,366,369,381,391]) witness1033 := by
  decide +kernel

def rows1033_2 : PaidTree.Certified ledger witness1033 :=
  PaidTree.certify check1033_2

def face1033 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1033_0 (PaidTree.union rows1033_1 rows1033_2)) 5048383439682172449747009069788646691384154501022902614764993228016993361656932648003057043115403109253108967101463552 (by decide +kernel)

def witness785 : List (Row 7) := [(1,![-3611,-2412,-6887,1752,-2976,6694,-8214]), (1,![-9141,-3108,1958,1921,4107,-6648,401]), (1,![1783,2833,-4663,9655,-2615,-2194,4745]), (1,![445,-8745,5193,-90,-8211,2483,-3136])]

theorem check785_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,64,69,70,73,74,81,83,102,103,116,118,128,134,141]) witness785 := by
  decide +kernel

def rows785_0 : PaidTree.Certified ledger witness785 :=
  PaidTree.certify check785_0

theorem check785_1 :
    Thirteen.Loss.Test (select ledger ![192,213,216,239,241,250,253,261,265]) witness785 := by
  decide +kernel

def rows785_1 : PaidTree.Certified ledger witness785 :=
  PaidTree.certify check785_1

def face785 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows785_0 rows785_1) 63007184224766788322699283701307242307871719156136530549154212888190461656694784 (by decide +kernel)

def witness284 : List (Row 7) := [(1,![1638,-9082,7542,-8032,-4771,2540,-4625]), (1,![5326,1493,-4060,-207,-6396,9022,-4188]), (1,![2821,-1580,1870,4389,-5824,-2402,4569]), (1,![7809,3574,4808,-4021,1545,-2522,6339])]

theorem check284_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,56,58,69,70,73,74,103,118,125,128,134]) witness284 := by
  decide +kernel

def rows284_0 : PaidTree.Certified ledger witness284 :=
  PaidTree.certify check284_0

def face284 : Ticket ledger :=
  PaidTree.finishCover rows284_0 22161221462866268493951779352879569043456 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![6920,-611,7497,-1023,-4481,-4488,7305]), (1,![6375,3169,800,-3062,-1351,2641,1789]), (1,![87,-9463,5456,-8668,-5706,5189,-6295]), (1,![3383,80,-3657,3797,-6747,6777,-1945])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,69,70,99,103,116,118,125,128,134]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

def face287 : Ticket ledger :=
  PaidTree.finishCover rows287_0 22161304540249830322973679868232255668224 (by decide +kernel)

def witness952 : List (Row 7) := [(1,![-1651,1912,2413,-5889,7453,-2841,-2219]), (1,![7773,-4468,7559,-2582,-6321,-56,6296]), (1,![5692,6079,174,-7652,1600,5902,-4824]), (1,![2106,6278,-6082,-265,-1387,7555,-5670])]

theorem check952_0 :
    Thirteen.Loss.Test (select ledger ![10,40,41,42,44,45,46,47,50,51,58,59,64,70,119,282,283,284,286,287]) witness952 := by
  decide +kernel

def rows952_0 : PaidTree.Certified ledger witness952 :=
  PaidTree.certify check952_0

theorem check952_1 :
    Thirteen.Loss.Test (select ledger ![288,289,292,294,298,300,306,312,347]) witness952 := by
  decide +kernel

def rows952_1 : PaidTree.Certified ledger witness952 :=
  PaidTree.certify check952_1

def face952 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows952_0 rows952_1) 286687327007235596613090270441197131719472364206014451119531002917656905803843224926326057401516220744704 (by decide +kernel)

def witness555 : List (Row 7) := [(1,![-4564,-2880,-6020,9298,-3215,-2873,1418]), (1,![536,-6238,-2281,-38,-6989,7806,-7593]), (1,![3774,-3035,6031,3595,-5582,-2428,5655]), (1,![-8039,-6600,4708,-768,3105,-4989,-2888])]

theorem check555_0 :
    Thirteen.Loss.Test (select ledger ![42,45,46,47,48,51,52,57,58,59,64,69,70,73,75,78,83,87,102,104]) witness555 := by
  decide +kernel

def rows555_0 : PaidTree.Certified ledger witness555 :=
  PaidTree.certify check555_0

theorem check555_1 :
    Thirteen.Loss.Test (select ledger ![105,119,120,145,146,149,192,203,205]) witness555 := by
  decide +kernel

def rows555_1 : PaidTree.Certified ledger witness555 :=
  PaidTree.certify check555_1

def face555 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows555_0 rows555_1) 64283798872094998549870639021141302819012350689573284593270784 (by decide +kernel)

def witness311 : List (Row 7) := [(1,![9554,4928,6206,-5212,-3570,4286,3607]), (1,![-894,-4120,1617,8124,-5202,-5439,6966]), (1,![282,5529,3723,-1762,7328,-5987,6038]), (1,![-2796,-5305,6707,-1927,2545,-4022,-1414])]

theorem check311_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,48,51,52,70,73,78,83,85,102,120]) witness311 := by
  decide +kernel

def rows311_0 : PaidTree.Certified ledger witness311 :=
  PaidTree.certify check311_0

def face311 : Ticket ledger :=
  PaidTree.finishCover rows311_0 1329233066435986675392793483331764224 (by decide +kernel)

def witness662 : List (Row 7) := [(1,![-5138,-7179,6594,-4594,3464,-3436,-4370]), (1,![7739,2830,6009,-8414,1828,3363,167]), (1,![1959,1024,3898,2811,-253,-7053,8525]), (1,![-3139,6275,-2281,-414,9197,-5207,2860])]

theorem check662_0 :
    Thirteen.Loss.Test (select ledger ![12,44,45,47,48,50,52,58,64,69,70,73,78,83,102,104,107,116,120,123]) witness662 := by
  decide +kernel

def rows662_0 : PaidTree.Certified ledger witness662 :=
  PaidTree.certify check662_0

theorem check662_1 :
    Thirteen.Loss.Test (select ledger ![128,136,145,146,148,153,169,171,172,174,181,200,212,213,229,231,233,234,235,238]) witness662 := by
  decide +kernel

def rows662_1 : PaidTree.Certified ledger witness662 :=
  PaidTree.certify check662_1

theorem check662_2 :
    Thirteen.Loss.Test (select ledger ![239,241,248]) witness662 := by
  decide +kernel

def rows662_2 : PaidTree.Certified ledger witness662 :=
  PaidTree.certify check662_2

def face662 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows662_0 (PaidTree.union rows662_1 rows662_2)) 457272616071476418904066857209215706740966177723390953829325753033420705792 (by decide +kernel)

def witness632 : List (Row 7) := [(1,![9215,7033,1982,-1818,-1210,1206,5756]), (1,![-239,-1613,7959,-286,2120,-7529,5993]), (1,![3013,-2769,5712,-9437,465,4546,-5076]), (1,![-2433,6344,-277,-2746,9685,-4602,2273])]

theorem check632_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,64,70,73,78,83,96,102,103,104,106,107,116,122,133]) witness632 := by
  decide +kernel

def rows632_0 : PaidTree.Certified ledger witness632 :=
  PaidTree.certify check632_0

theorem check632_1 :
    Thirteen.Loss.Test (select ledger ![145,147,150,151,152,153,188,200,212,213,214,215,222,224,225,233]) witness632 := by
  decide +kernel

def rows632_1 : PaidTree.Certified ledger witness632 :=
  PaidTree.certify check632_1

def face632 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows632_0 rows632_1) 13891211252130136789682182396561256985515563276434470309336990978408448 (by decide +kernel)

def witness328 : List (Row 7) := [(1,![-4667,-8935,2747,397,-2553,-698,-3274]), (1,![4956,428,-1493,4527,-7309,1730,3111]), (1,![-7316,803,-7514,8907,484,-3782,1640]), (1,![-356,-4396,-5810,-11,-6310,9066,-8769])]

theorem check328_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,56,58,70,73,102,104,106,107,150,152]) witness328 := by
  decide +kernel

def rows328_0 : PaidTree.Certified ledger witness328 :=
  PaidTree.certify check328_0

def face328 : Ticket ledger :=
  PaidTree.finishCover rows328_0 7136238463530068147218688857566012767652020224 (by decide +kernel)

def witness329 : List (Row 7) := [(1,![558,-1994,8923,-4817,3472,-4347,3229]), (1,![-6903,-9290,123,-296,-4006,3050,-7372]), (1,![-1769,1593,4079,-6121,7155,-1857,-240]), (1,![-6992,2677,-1925,6263,4549,-8266,5929])]

theorem check329_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,56,58,70,73,102,104,106,107,150,152]) witness329 := by
  decide +kernel

def rows329_0 : PaidTree.Certified ledger witness329 :=
  PaidTree.certify check329_0

def face329 : Ticket ledger :=
  PaidTree.finishCover rows329_0 7136238463530068147218688857567121075372818432 (by decide +kernel)

def witness334 : List (Row 7) := [(1,![-1530,5739,-1882,-4264,7877,-98,-2062]), (1,![8133,3111,-402,-4385,-4597,8687,-2637]), (1,![-4817,-7557,-1634,-2609,-203,4264,-9350]), (1,![-2878,511,-9675,7467,-4094,2515,-1164])]

theorem check334_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,52,58,64,70,73,76,83,85,93,96,102,103,104,106,116]) witness334 := by
  decide +kernel

def rows334_0 : PaidTree.Certified ledger witness334 :=
  PaidTree.certify check334_0

theorem check334_1 :
    Thirteen.Loss.Test (select ledger ![122,123,131,133,147,152,215,233]) witness334 := by
  decide +kernel

def rows334_1 : PaidTree.Certified ledger witness334 :=
  PaidTree.certify check334_1

def face334 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows334_0 rows334_1) 13803545349726961853462866570978252480809136486751409615756483243278336 (by decide +kernel)

def witness332 : List (Row 7) := [(1,![986,8866,-1753,2253,5952,-5090,6416]), (1,![7658,131,-1299,-3089,-4573,7693,-4329]), (1,![5767,4587,239,2684,-965,-2545,6048]), (1,![-2665,558,-9755,8841,-6535,2899,-1867])]

theorem check332_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,64,70,76,83,85,96,102,106,122,131,147,152]) witness332 := by
  decide +kernel

def rows332_0 : PaidTree.Certified ledger witness332 :=
  PaidTree.certify check332_0

def face332 : Ticket ledger :=
  PaidTree.finishCover rows332_0 5887399459988018139530212646143241632314556416 (by decide +kernel)

def witness339 : List (Row 7) := [(1,![9333,5583,-3417,59,-3500,5593,1161]), (1,![3213,-5270,7329,-2047,-3979,-350,1183]), (1,![1569,6406,3639,-20,6176,-8049,8823]), (1,![-301,-30,4620,-9787,5810,1948,-4404])]

theorem check339_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,51,52,58,64,69,70,73,104,116,120]) witness339 := by
  decide +kernel

def rows339_0 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_0

def face339 : Ticket ledger :=
  PaidTree.finishCover rows339_0 1412325027931088000994499278997028864 (by decide +kernel)

def witness495 : List (Row 7) := [(1,![6816,498,270,-2890,-5864,8655,-1335]), (1,![-4802,-5422,4373,-5345,2634,-1692,-5321]), (1,![4959,6656,2106,-4891,3011,-699,4760]), (1,![-2424,5101,-8738,-6255,7042,4660,-6872])]

theorem check495_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,14,41,42,45,46,47,48,51,58,59,64,65,69,70,83,87,102]) witness495 := by
  decide +kernel

def rows495_0 : PaidTree.Certified ledger witness495 :=
  PaidTree.certify check495_0

theorem check495_1 :
    Thirteen.Loss.Test (select ledger ![104,119,120,144,146,156,159,160,162,164,168,169,171,172,177,188,192,196,198,283]) witness495 := by
  decide +kernel

def rows495_1 : PaidTree.Certified ledger witness495 :=
  PaidTree.certify check495_1

theorem check495_2 :
    Thirteen.Loss.Test (select ledger ![284,288,289,290,294,307,312,326,338,347,348,391]) witness495 := by
  decide +kernel

def rows495_2 : PaidTree.Certified ledger witness495 :=
  PaidTree.certify check495_2

def face495 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows495_0 (PaidTree.union rows495_1 rows495_2)) 5043456793139353961225610728860548120227533107533618799032316222522570272701215007058420427614408099821234165488053248 (by decide +kernel)

def witness350 : List (Row 7) := [(1,![-1642,-6568,5392,7249,-4755,-6655,4916]), (1,![1590,4548,3599,-5053,4374,-5821,4287]), (1,![4608,6007,178,998,-1548,973,5918]), (1,![-8574,289,-7611,4572,7472,-4567,-4734])]

theorem check350_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,41,42,44,45,46,48,51,60,65,67,69,70,83,87,92,104]) witness350 := by
  decide +kernel

def rows350_0 : PaidTree.Certified ledger witness350 :=
  PaidTree.certify check350_0

theorem check350_1 :
    Thirteen.Loss.Test (select ledger ![120,144,146,148,152,154,156,159,164,168,169,182]) witness350 := by
  decide +kernel

def rows350_1 : PaidTree.Certified ledger witness350 :=
  PaidTree.certify check350_1

def face350 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows350_0 rows350_1) 6131128831855163364571740277531469725680881625460653056 (by decide +kernel)

def witness352 : List (Row 7) := [(1,![-9518,-4624,-6788,7138,4865,-4756,-4142]), (1,![-892,-7034,1057,-323,-4597,3376,-4827]), (1,![854,5396,-7251,-3995,2504,8112,-5737]), (1,![2802,77,459,5741,-6993,382,5157])]

theorem check352_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,44,45,46,47,48,51,65,70,83,120,144,156]) witness352 := by
  decide +kernel

def rows352_0 : PaidTree.Certified ledger witness352 :=
  PaidTree.certify check352_0

def face352 : Ticket ledger :=
  PaidTree.finishCover rows352_0 91366153079709191006666426259988967206091238400 (by decide +kernel)

def witness379 : List (Row 7) := [(1,![5337,-429,8369,2651,-6562,-3701,9280]), (1,![-108,-5307,-1914,4136,-7116,3996,-2051]), (1,![8427,7280,1426,-7247,-2427,8291,394]), (1,![-680,4316,-4924,4828,626,-1256,3083])]

theorem check379_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,44,45,46,47,48,51,65,67,70,83,102,120,155,156,158,165,166]) witness379 := by
  decide +kernel

def rows379_0 : PaidTree.Certified ledger witness379 :=
  PaidTree.certify check379_0

def face379 : Ticket ledger :=
  PaidTree.finishCover rows379_0 140806548371600507258752657591566832363668829648896 (by decide +kernel)

def witness368 : List (Row 7) := [(1,![-192,-3017,-4773,4608,-6360,4168,-2022]), (1,![4291,-4067,8350,1433,-7463,-873,4770]), (1,![8781,8601,2650,-4981,-1954,4834,4737]), (1,![-2104,-600,678,7203,-85,-7647,7120])]

theorem check368_0 :
    Thirteen.Loss.Test (select ledger ![11,13,42,44,45,46,47,48,51,65,67,70,83,87,102,104,155,156,159,165]) witness368 := by
  decide +kernel

def rows368_0 : PaidTree.Certified ledger witness368 :=
  PaidTree.certify check368_0

theorem check368_1 :
    Thirteen.Loss.Test (select ledger ![167,170,173,174,175,284,286,288,289,290,294,307,312,333,338,353,355,369]) witness368 := by
  decide +kernel

def rows368_1 : PaidTree.Certified ledger witness368 :=
  PaidTree.certify check368_1

def face368 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows368_0 rows368_1) 1202545542902276415487069075826458930760866661631647557245538262454234696663328143697134243162083360771456116736 (by decide +kernel)

def witness416 : List (Row 7) := [(1,![196,2278,-3674,-7006,2909,5966,-6614]), (1,![6179,9600,-304,-6068,3333,2457,4632]), (1,![14,-1137,-4753,-14,-3150,6041,-5292]), (1,![7859,-1155,7987,-3752,-8395,4674,2602])]

theorem check416_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,42,44,45,46,47,48,51,67,70,83,87,104,154,156,160,171,172]) witness416 := by
  decide +kernel

def rows416_0 : PaidTree.Certified ledger witness416 :=
  PaidTree.certify check416_0

theorem check416_1 :
    Thirteen.Loss.Test (select ledger ![174,177]) witness416 := by
  decide +kernel

def rows416_1 : PaidTree.Certified ledger witness416 :=
  PaidTree.certify check416_1

def face416 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows416_0 rows416_1) 224488227175479435615814961226950235368172381903267840 (by decide +kernel)

def witness358 : List (Row 7) := [(1,![7368,8093,2242,-8528,354,4423,2789]), (1,![65,5599,-3904,3145,2255,-858,2727]), (1,![-4899,1720,-8899,-3037,7632,4016,-9081]), (1,![-4656,406,-718,2853,6043,-7972,1519])]

theorem check358_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,41,44,45,46,47,48,51,65,70,83,144,156,159,160]) witness358 := by
  decide +kernel

def rows358_0 : PaidTree.Certified ledger witness358 :=
  PaidTree.certify check358_0

def face358 : Ticket ledger :=
  PaidTree.finishCover rows358_0 2283618609074734340316408759461509691828732963840 (by decide +kernel)

def witness361 : List (Row 7) := [(1,![8024,1635,6677,-8119,-4749,2924,3316]), (1,![1082,8075,-2754,2534,3910,-2376,4553]), (1,![5355,1496,3431,3961,-7830,-43,7039]), (1,![2399,5465,-6003,-3457,911,9262,-4326])]

theorem check361_0 :
    Thirteen.Loss.Test (select ledger ![13,14,41,44,45,46,47,48,51,55,64,69,70,120,121,154]) witness361 := by
  decide +kernel

def rows361_0 : PaidTree.Certified ledger witness361 :=
  PaidTree.certify check361_0

def face361 : Ticket ledger :=
  PaidTree.finishCover rows361_0 22835963087283042084287324919276346666414792704 (by decide +kernel)

def witness467 : List (Row 7) := [(1,![-8233,206,-6715,4511,6066,-5159,-3549]), (1,![-3123,352,-6168,-5199,4546,5512,-8910]), (1,![2950,1954,-3933,3821,-3703,6525,114]), (1,![-3705,-9798,1173,6164,-5367,633,-2825])]

theorem check467_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,41,42,45,46,48,51,58,59,64,65,69,70,75,83,87,119,120]) witness467 := by
  decide +kernel

def rows467_0 : PaidTree.Certified ledger witness467 :=
  PaidTree.certify check467_0

theorem check467_1 :
    Thirteen.Loss.Test (select ledger ![162,164,169,182,188,192,196,197,198]) witness467 := by
  decide +kernel

def rows467_1 : PaidTree.Certified ledger witness467 :=
  PaidTree.certify check467_1

def face467 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows467_0 rows467_1) 709710945716838928476659721375879558239696454016125768841216 (by decide +kernel)

def witness364 : List (Row 7) := [(1,![8190,3922,1902,1181,-4724,2866,7135]), (1,![-5190,3152,-5147,5991,4449,-5172,1242]), (1,![-125,6080,-7515,-2125,4221,5546,-4457]), (1,![-2438,-6140,-3660,7627,-6329,5853,-5260])]

theorem check364_0 :
    Thirteen.Loss.Test (select ledger ![11,12,41,42,44,45,46,48,51,57,60,64,65,69,87,92,120,146,159,179]) witness364 := by
  decide +kernel

def rows364_0 : PaidTree.Certified ledger witness364 :=
  PaidTree.certify check364_0

def face364 : Ticket ledger :=
  PaidTree.finishCover rows364_0 766248501272966076753983108875133004933215819000715264 (by decide +kernel)

def witness366 : List (Row 7) := [(1,![2137,-5856,6099,4960,-8479,-2527,5135]), (1,![5034,5015,-3029,522,-4306,6406,1283]), (1,![6272,243,5045,-8518,-3086,6285,-1761]), (1,![5545,6362,5306,-1596,140,-3613,8299])]

theorem check366_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,44,45,46,47,48,51,65,69,102,120,144,156]) witness366 := by
  decide +kernel

def rows366_0 : PaidTree.Certified ledger witness366 :=
  PaidTree.certify check366_0

def face366 : Ticket ledger :=
  PaidTree.finishCover rows366_0 91366153079709196077259155176053845800800761856 (by decide +kernel)

def witness675 : List (Row 7) := [(1,![173,1738,3818,3651,597,-8610,7763]), (1,![-7445,-4135,-5984,8786,499,-1038,-4195]), (1,![-6561,975,-3370,-3054,8870,-4525,-4663]), (1,![1215,8883,-6184,-362,4548,2072,606])]

theorem check675_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,41,44,45,46,48,51,55,58,59,60,64,65,69,70,73,75,83]) witness675 := by
  decide +kernel

def rows675_0 : PaidTree.Certified ledger witness675 :=
  PaidTree.certify check675_0

theorem check675_1 :
    Thirteen.Loss.Test (select ledger ![87,102,104,120,128,134,144,146,148,152,154,156,159,160,164,165,166,169,170,171]) witness675 := by
  decide +kernel

def rows675_1 : PaidTree.Certified ledger witness675 :=
  PaidTree.certify check675_1

theorem check675_2 :
    Thirteen.Loss.Test (select ledger ![172,173,175,180,182,186,187,188,190,192,196,198,199,203,238,239,240]) witness675 := by
  decide +kernel

def rows675_2 : PaidTree.Certified ledger witness675 :=
  PaidTree.certify check675_2

def face675 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows675_0 (PaidTree.union rows675_1 rows675_2)) 3091982363376342258954705664134684706280355276961753739768353868281296896 (by decide +kernel)

def witness370 : List (Row 7) := [(1,![-1007,-2410,-4408,2781,-3567,5378,-4307]), (1,![-8803,-412,-8031,2384,8693,-2399,-6394]), (1,![4604,7950,-3421,-7761,2944,7070,-2005]), (1,![521,5550,-2086,5131,1738,-3914,6043])]

theorem check370_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,44,45,46,47,48,51,69,70,83,102,144,154,156,159,160,165,170]) witness370 := by
  decide +kernel

def rows370_0 : PaidTree.Certified ledger witness370 :=
  PaidTree.certify check370_0

theorem check370_1 :
    Thirteen.Loss.Test (select ledger ![171,177]) witness370 := by
  decide +kernel

def rows370_1 : PaidTree.Certified ledger witness370 :=
  PaidTree.certify check370_1

def face370 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows370_0 rows370_1) 196100750145083387982601100058276429466896613842626560 (by decide +kernel)

def witness372 : List (Row 7) := [(1,![5148,-4003,8270,1420,-9622,1269,4705]), (1,![-6125,-6705,-5297,3084,321,1666,-8294]), (1,![5866,6074,-1224,-9395,-262,9598,-2981]), (1,![1252,-1449,1424,-429,-2687,1864,-415])]

theorem check372_0 :
    Thirteen.Loss.Test (select ledger ![11,13,41,42,44,45,46,47,48,51,65,70,83,156,160]) witness372 := by
  decide +kernel

def rows372_0 : PaidTree.Certified ledger witness372 :=
  PaidTree.certify check372_0

def face372 : Ticket ledger :=
  PaidTree.finishCover rows372_0 1552845489664084350591424807385095538037307222016 (by decide +kernel)

def witness375 : List (Row 7) := [(1,![1913,-1811,4916,-3424,-1121,1286,-333]), (1,![-4067,3226,-8382,-7556,7591,4103,-9068]), (1,![7541,9277,-605,-3572,705,3796,4053]), (1,![-4787,474,2276,-4289,6372,-8190,-1103])]

theorem check375_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,41,42,45,46,48,51,57,59,64,69,70,119,120,283,284,287]) witness375 := by
  decide +kernel

def rows375_0 : PaidTree.Certified ledger witness375 :=
  PaidTree.certify check375_0

theorem check375_1 :
    Thirteen.Loss.Test (select ledger ![288,290,294,295,299,312,313,338,368]) witness375 := by
  decide +kernel

def rows375_1 : PaidTree.Certified ledger witness375 :=
  PaidTree.certify check375_1

def face375 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows375_0 rows375_1) 601226901750037516916372948567007466539404034130679554171071827508647015040036484885673390407259202601030285312 (by decide +kernel)

def witness376 : List (Row 7) := [(1,![1271,5629,-2043,-4566,4655,146,378]), (1,![-8065,-7209,6606,-4842,4367,-9098,-3330]), (1,![5182,-2681,7216,6016,-7532,-3491,9417]), (1,![2545,3023,-326,-4415,1584,2236,-257])]

theorem check376_0 :
    Thirteen.Loss.Test (select ledger ![11,12,41,42,45,46,48,51,57,64,69,70,87,102,120,146,159]) witness376 := by
  decide +kernel

def rows376_0 : PaidTree.Certified ledger witness376 :=
  PaidTree.certify check376_0

def face376 : Ticket ledger :=
  PaidTree.finishCover rows376_0 730840021647574814660950620311445124618324547584 (by decide +kernel)

def witness381 : List (Row 7) := [(1,![-324,-8131,2838,-157,-5621,3978,-5003]), (1,![-7268,-2109,-503,-3191,7918,-3777,-5756]), (1,![6085,3437,9198,-6721,1601,329,2785]), (1,![3166,4195,-2659,-6678,1767,8354,-5837])]

theorem check381_0 :
    Thirteen.Loss.Test (select ledger ![12,42,44,45,47,48,83,102,120,146,148,156,165,166,167]) witness381 := by
  decide +kernel

def rows381_0 : PaidTree.Certified ledger witness381 :=
  PaidTree.certify check381_0

def face381 : Ticket ledger :=
  PaidTree.finishCover rows381_0 327468156629360734955542360533049995868355065548800 (by decide +kernel)

def witness382 : List (Row 7) := [(1,![6384,2818,9076,-5674,-419,-1199,5150]), (1,![3209,9276,-3950,-5113,4577,4307,-726]), (1,![-3179,1418,54,5587,3499,-8553,6273]), (1,![6230,1996,1414,3228,-8161,2612,5794])]

theorem check382_0 :
    Thirteen.Loss.Test (select ledger ![12,44,45,46,47,48,51,83,102,120,148,156,158,165,166,167]) witness382 := by
  decide +kernel

def rows382_0 : PaidTree.Certified ledger witness382 :=
  PaidTree.certify check382_0

def face382 : Ticket ledger :=
  PaidTree.finishCover rows382_0 327833442835712666562600715598355978347593536114688 (by decide +kernel)

def witness383 : List (Row 7) := [(1,![1072,-6171,5474,5162,-7058,-3152,4790]), (1,![-7809,-6260,-888,348,5308,-4220,-5493]), (1,![4408,474,1256,-6310,-2730,8091,-5294]), (1,![4291,4741,8225,-5778,3813,-2601,4341])]

theorem check383_0 :
    Thirteen.Loss.Test (select ledger ![12,42,44,45,46,47,48,83,102,120,148,158,165,166,167]) witness383 := by
  decide +kernel

def rows383_0 : PaidTree.Certified ledger witness383 :=
  PaidTree.certify check383_0

def face383 : Ticket ledger :=
  PaidTree.finishCover rows383_0 327742098983379485130212985296311208411463273156608 (by decide +kernel)

def witness388 : List (Row 7) := [(1,![1289,48,6158,-2597,3111,-5930,3781]), (1,![-5660,-9134,3066,-2728,3180,-2600,-6623]), (1,![6515,2331,3790,-9101,-386,7555,-3368]), (1,![4883,-3333,6188,1722,-8946,-987,5520])]

theorem check388_0 :
    Thirteen.Loss.Test (select ledger ![12,13,44,45,47,48,51,55,69,70,102,120,144,146,148,156,165,169,170]) witness388 := by
  decide +kernel

def rows388_0 : PaidTree.Certified ledger witness388 :=
  PaidTree.certify check388_0

def face388 : Ticket ledger :=
  PaidTree.finishCover rows388_0 2291726379502839455551917907569817015724531414740992 (by decide +kernel)

def witness389 : List (Row 7) := [(1,![-2265,-7814,209,-582,-3886,3534,-6597]), (1,![9462,4769,3246,-5911,-5323,7303,1662]), (1,![-1969,3792,-5486,-5804,6882,4642,-7224]), (1,![-1204,1338,-7701,5570,-3030,3551,-1229])]

theorem check389_0 :
    Thirteen.Loss.Test (select ledger ![12,13,44,45,46,47,48,51,55,69,70,102,120,144,148,152,156,165,170,172]) witness389 := by
  decide +kernel

def rows389_0 : PaidTree.Certified ledger witness389 :=
  PaidTree.certify check389_0

def face389 : Ticket ledger :=
  PaidTree.finishCover rows389_0 7529753867484585544110956015025980065628861900009472 (by decide +kernel)

def witness1011 : List (Row 7) := [(1,![-5882,-3646,-3001,5316,733,-3584,-1966]), (1,![1331,-7090,7642,-7097,-2206,1054,-4277]), (1,![-4875,1325,-5506,-3701,9201,3524,-8748]), (1,![6312,5886,-1500,-2767,-3150,8579,1138])]

theorem check1011_0 :
    Thirteen.Loss.Test (select ledger ![13,14,41,44,45,47,48,51,58,64,69,70,73,102,120,128,144,156,165,169]) witness1011 := by
  decide +kernel

def rows1011_0 : PaidTree.Certified ledger witness1011 :=
  PaidTree.certify check1011_0

theorem check1011_1 :
    Thirteen.Loss.Test (select ledger ![170,171,238,283,286,287,288,289,290,291,294,295,296,312,313,317,325,336,352,369]) witness1011 := by
  decide +kernel

def rows1011_1 : PaidTree.Certified ledger witness1011 :=
  PaidTree.certify check1011_1

theorem check1011_2 :
    Thirteen.Loss.Test (select ledger ![378,390]) witness1011 := by
  decide +kernel

def rows1011_2 : PaidTree.Certified ledger witness1011 :=
  PaidTree.certify check1011_2

def face1011 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1011_0 (PaidTree.union rows1011_1 rows1011_2)) 2522345255379041848042813392841713653850861084421461968560561692122969016795039026992159485512324774386084037106098176 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
