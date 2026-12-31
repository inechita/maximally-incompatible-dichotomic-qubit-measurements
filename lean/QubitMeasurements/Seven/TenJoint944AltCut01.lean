import QubitMeasurements.Seven.TenJoint944AltCut00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check100_2 :
    Thirteen.Loss.Test (select ledger ![186,187,190,191,192,212,216,217,220]) witness100 := by
  decide +kernel

def rows100_2 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_2

def face100 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows100_0 (PaidTree.union rows100_1 rows100_2)) 2007515571259360396171493902710871181433280696837469872717027082240 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![2309,8282,-2848,-1442,6388,5402,1787]), (1,![3013,-2583,9046,-5906,-4209,868,7661]), (1,![1992,-4925,2909,2887,-3651,1957,-4364]), (1,![9034,686,1254,7395,-5304,8137,-4364])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![27,29,30,35,72,73,77,80,82,83,88,93,95]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 49842967899718446717647978496 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![3021,5987,667,-2065,-769,1415,5719]), (1,![-7348,-5129,2020,-5832,-3053,-8404,7834]), (1,![-6026,4860,-5587,-2775,5935,-3082,2118]), (1,![-741,-3770,8015,-7349,7406,4225,-1188])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![27,28,29,30,35,72,73,77,80,82,83,88,95]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 39939447585435404518723420160 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-3167,4569,3251,-9571,6441,1749,4050]), (1,![8253,-2364,5411,1502,-320,8638,-2968]), (1,![-3910,4637,-7327,2466,7436,3732,-6623]), (1,![-2560,-7212,2540,185,1755,2896,-5559])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![9,11,24,25,27,28,29,35,71,72,73,74,78,89,142,143,144,145,146,147]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

theorem check103_1 :
    Thirteen.Loss.Test (select ledger ![148,150,153,154,156,158,165,166,169,175,178,183]) witness103 := by
  decide +kernel

def rows103_1 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_1

def face103 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows103_0 rows103_1) 12691867783899641940863835409438515610997257044863486464 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![4297,-9555,4089,3959,-8376,-1754,904]), (1,![-8627,-316,-5611,-2766,2918,-6747,712]), (1,![-2651,-2866,3825,-5762,-4420,-7123,8854]), (1,![-243,-593,6094,-6592,1330,804,4501])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![24,25,27,28,29,35,71,73,74,78,80,82,83]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

def face104 : Ticket ledger :=
  PaidTree.finishCover rows104_0 16048962492032524608339968 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![-4542,6251,-9586,2571,5059,-1493,-4478]), (1,![4679,3,-1924,6786,-7984,-1464,332]), (1,![3155,7387,2007,-2317,2664,4415,1794]), (1,![-6893,-2518,597,-6477,-1881,-8724,8752])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![24,27,28,29,30,35,71,73,74,79,80,82,83]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 16351193946936182942203904 (by decide +kernel)

def witness220 : List (Row 7) := [(1,![7363,5351,4529,771,2344,8651,-2929]), (1,![1499,-7210,8648,-3864,-5421,-2171,6772]), (1,![130,746,1208,-1235,5195,4040,-3334]), (1,![6596,-4336,-1796,9107,-6174,2024,-5868])]

theorem check220_0 :
    Thirteen.Loss.Test (select ledger ![24,25,27,28,29,30,35,71,74,79,80,82,83,142,144,145,146,147,148,149]) witness220 := by
  decide +kernel

def rows220_0 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_0

theorem check220_1 :
    Thirteen.Loss.Test (select ledger ![158,165,166,169,175,183]) witness220 := by
  decide +kernel

def rows220_1 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_1

def face220 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows220_0 rows220_1) 12308743772360598549197533866818896240043683604944912384 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![1895,8861,-5997,-2669,7142,5002,2620]), (1,![-4453,689,-4160,-717,1605,-3814,1044]), (1,![-3175,-3974,-6817,6305,-4192,-5128,-5841]), (1,![8153,-2279,492,7252,-5369,5841,-7610])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![24,25,27,29,30,35,72,73,74,75,78,79,80,81,83,87,88,89,96,142]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

theorem check117_1 :
    Thirteen.Loss.Test (select ledger ![143,144,145,146,148,149,150,153,154,155,156,158,160,161,162,163,164,165,166,167]) witness117 := by
  decide +kernel

def rows117_1 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_1

theorem check117_2 :
    Thirteen.Loss.Test (select ledger ![168,174,175,177,179,181,182,183,184,185,186,187,191,192,193,194,195,197,198]) witness117 := by
  decide +kernel

def rows117_2 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_2

def face117 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows117_0 (PaidTree.union rows117_1 rows117_2)) 700287127755803012529576606506522240122593835252181700182016 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![3452,9408,-6707,4043,3144,3972,-2439]), (1,![-2831,-1889,1909,-3509,8567,2517,-3934]), (1,![-7360,2627,-1154,-7802,2684,-5932,8859]), (1,![5087,999,7072,-3235,3080,6533,-272])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![27,28,29,30,35,72,73,79,80,82,83,87,88,89,96,97,99,146,147,148]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

theorem check124_1 :
    Thirteen.Loss.Test (select ledger ![149,150,161,166,190,212,215,216,217,220,221,222]) witness124 := by
  decide +kernel

def rows124_1 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_1

def face124 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows124_0 rows124_1) 12170151707516915418086695621397322090239589774448979891969297743872 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![-1947,9429,-4238,-4931,9660,5267,-2825]), (1,![1786,2082,8720,-6815,2195,2223,5422]), (1,![1900,2320,-194,141,-1313,-412,3218]), (1,![9455,1163,2438,5404,-341,8193,-7228])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![24,25,27,28,29,30,35,75,78,79,88,89,96]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 80157562017024946765184368640 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![-1429,-8880,656,3448,-4109,-3097,-2566]), (1,![-2425,-2771,7167,-8610,3012,1118,3474]), (1,![3930,-2269,1390,3555,-8554,-6181,8385]), (1,![-8753,-2881,-6801,1145,922,-7136,-3319])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,25,26,27,28,29,30,35,71,73,74,78,86]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 77704179292378613642435584 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-132,4007,-7751,5760,947,436,-4306]), (1,![-7272,-4451,-1656,-221,5388,2018,-7425]), (1,![-5182,612,-6093,2758,-4432,-9773,3102]), (1,![-4497,7983,-162,-7690,7100,457,4085])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![11,25,26,27,28,29,35,71,72,73,74,78,79,82,83,86,88]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 402305484225389415622510592 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![2109,-5890,5366,-957,2871,5701,-6128]), (1,![-588,5714,-557,-3083,8903,5231,-3460]), (1,![-7634,-5537,4379,-8775,3379,-4463,5020]), (1,![6076,1404,7190,-3544,-1027,4495,5026])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![11,26,27,28,29,30,35,71,73,80,82,86,88]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 392912697290961692332656640 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![1950,2557,5801,-6391,4775,3551,4978]), (1,![1412,-2231,7059,-5477,8130,7413,-4275]), (1,![-7472,-9362,3978,-3966,3249,-1516,-3972]), (1,![6193,-901,817,3662,-729,5488,-6415])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![11,26,27,28,29,30,35,72,73,80,82,86,88]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 392915058474203127155263488 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![-1320,-933,-1625,1333,7046,5811,-7942]), (1,![-9305,-7854,962,-5593,6180,-3113,-3660]), (1,![3381,-231,9503,-8144,3477,7390,3103]), (1,![479,6112,-2472,-781,235,-1381,3726])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![9,11,26,27,28,29,30,71,72,73,74,82,86]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 82242373482416308299500032 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![-6119,-5424,5749,-7815,7907,796,-751]), (1,![4163,6148,-1011,996,5812,7108,-5102]), (1,![6572,-1649,7953,-2376,1137,6782,-565]), (1,![-1422,5481,1632,-5680,1545,-1682,8548])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![11,26,27,28,29,30,35,71,72,73,79,82,88,144,146,147,148,149,150,212]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

theorem check134_1 :
    Thirteen.Loss.Test (select ledger ![213,214,215,216,217,219,220,221]) witness134 := by
  decide +kernel

def rows134_1 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_1

def face134 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows134_0 rows134_1) 6312155481884146377709249377439812865006781687058785701973721090048 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![-230,3024,-912,-342,7423,5348,-6602]), (1,![-4800,-591,7869,-9633,5758,-20,6163]), (1,![3495,-7948,2812,2639,-2105,1880,-3552]), (1,![-8042,-5226,-5415,327,-2700,-8236,2408])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![25,26,27,28,29,30,35,71,79,80,82,83,88]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 325807869569384033879588864 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![-3229,7596,-1642,-4511,1488,-2645,7942]), (1,![6052,2420,2052,1073,4159,7392,-5970]), (1,![-7092,-5628,4914,-5773,4623,-1941,1007]), (1,![1620,2181,8302,-6719,7687,5880,501])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![26,27,28,29,30,35,72,79,80,81,82,83,88]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

def face136 : Ticket ledger :=
  PaidTree.finishCover rows136_0 328228082391854727018053632 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-928,6671,1311,-5635,3694,818,5677]), (1,![-5822,-5052,-4605,2750,-6003,-8025,2288]), (1,![6633,-2226,1412,4579,24,5643,-7639]), (1,![-4608,-5000,8664,-6300,7092,1749,-2038])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![25,26,27,28,29,30,35,72,79,81,82,83,88]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 327019156572240097876901888 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![3915,3244,2137,-2892,983,2916,2531]), (1,![5049,8057,104,-6710,3504,4026,5452]), (1,![7047,-1818,3390,6810,-9297,-4617,5606]), (1,![3083,-4607,9160,465,547,7345,-5694])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,10,15,17,100,102,105]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

def face139 : Ticket ledger :=
  PaidTree.finishCover rows139_0 46903072208444487855378018764661 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![6486,9322,286,-5298,-2254,1997,9027]), (1,![7312,3322,-1688,6804,-6242,1405,1880]), (1,![-1985,1267,-6510,1363,125,-3312,671]), (1,![714,-658,7394,-4874,7477,9113,-3808])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,13,16,17,100,104,107]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

def face141 : Ticket ledger :=
  PaidTree.finishCover rows141_0 183809337033093263217021964985329 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![-5148,-8210,1739,3469,3797,2803,-9725]), (1,![8311,639,5960,3513,-1160,7964,-1881]), (1,![1695,-5349,6820,2820,-7379,-3594,1113]), (1,![-1235,1888,3862,-8225,5456,3972,795])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,16,17,100,101,104,106]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 105214999818943040324226366243701 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![9048,4073,412,2066,-7711,-2785,6125]), (1,![-2971,4414,-4443,-3495,2827,-1890,2860]), (1,![-2169,-7945,-1209,7963,-2634,-1311,-7011]), (1,![2142,-887,8866,-4481,5059,9324,-2265])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,13,16,17,100,101,106]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 84932590215291369900279114965877 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![-3641,-7128,-8220,7703,-5143,-8509,-2991]), (1,![5807,6151,4152,-2628,-2635,447,7362]), (1,![1821,2804,-3305,1251,-3829,-4436,4788]), (1,![-7048,-1862,2059,-5672,7206,2775,-3729])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,16,17,19,21,22,100,101,103]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 13944156602510523416463742271990 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![7836,4051,-2307,6119,-9097,-3737,4414]), (1,![2282,-68,5315,-3040,3344,6975,-1028]), (1,![5142,9136,3757,-5824,-1040,879,8880]), (1,![-2632,300,-7232,4402,-2226,-6049,-768])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,13,16,17,19,21,100,101]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

def face156 : Ticket ledger :=
  PaidTree.finishCover rows156_0 3802951800684688204490112443250 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![5293,6537,-2195,-2116,-772,-145,7980]), (1,![-588,-3265,98,5726,-7748,-8001,5492]), (1,![-3514,6058,-8554,-7907,6272,-616,2103]), (1,![7698,3146,4689,437,-146,5963,1311])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![9,10,23,24,25,27,28,29,30,31,33,108,109]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

def face157 : Ticket ledger :=
  PaidTree.finishCover rows157_0 973555660975280180349480871134720 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![1453,-1113,-89,6327,3986,8200,-7813]), (1,![9385,2637,8166,4643,-5800,3959,4859]), (1,![139,7633,-5688,-5730,7070,3959,130]), (1,![-3125,-5791,964,2357,-681,-1179,-3914])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![9,10,12,24,25,27,28,29,30,31,33,101,108,109]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

def face158 : Ticket ledger :=
  PaidTree.finishCover rows158_0 976090962175736639152474269160960 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![2641,9469,-3936,-7698,4772,1936,5018]), (1,![1602,-234,2519,-1927,4310,7119,-3521]), (1,![-7050,-515,-8145,5662,7525,1615,-7841]), (1,![6382,3161,3435,-2226,1414,6553,961])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![9,10,12,101,111,112,113,114,115,116,117,118,119,120,121,142,143,144,145,147]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

theorem check161_1 :
    Thirteen.Loss.Test (select ledger ![148,149,150,153,154,155,156,160,161,162,163,166,179,181,182,183,184,192]) witness161 := by
  decide +kernel

def rows161_1 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_1

def face161 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows161_0 rows161_1) 6323842965015749163505397214337623588793524957597963130368 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![-2404,3318,-2770,-8130,-2184,-6565,7423]), (1,![6858,3673,2532,-2403,3885,7220,83]), (1,![5374,-2065,7963,-1509,-8071,-1234,4067]), (1,![4277,8439,-4742,-5082,3870,1796,5323])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![9,101,110,111,112,114,115,116,117,118,119,120,121]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 5305231850509160585909837617787044352 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![-764,-3211,-1301,5606,-2880,-1899,-4538]), (1,![1474,9407,-4466,-6307,6564,1971,8192]), (1,![-4060,1041,-1170,-5347,4452,-2797,1973]), (1,![-8985,-305,-8774,426,5364,-9201,-2895])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![9,10,52,53,55,57,58,59,60,61,62,101,122]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 5316914518440863957202827679207785984 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-436,7155,-7098,-1465,5991,4203,-892]), (1,![-2779,1839,-4021,-1626,7053,6907,-5233]), (1,![-9595,-4844,-4213,-2764,3560,-5543,-4110]), (1,![44,-4684,-3961,9357,-1289,1971,-7410])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![9,10,12,101,124,125,126,127,128,129,130,131,135,136,137]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 310316250986498621225087639867801529751040 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![480,-7512,-188,8729,-6332,-3174,-5826]), (1,![-4279,-3190,1135,-338,1940,412,-3736]), (1,![206,-2914,8502,-2105,-6913,-9039,6827]), (1,![-9022,-4989,5136,-4386,2887,-2834,-2341])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![124,125,126,127,128,129,130,131,132,135,136,137,139]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 1012659056308780308613036370803977711779840 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![5712,4818,-2782,117,-3944,-3169,8117]), (1,![-3269,-4814,6182,-1123,-1101,-718,-2828]), (1,![-3500,5826,-5215,-8979,7885,377,3723]), (1,![-6665,-4432,5179,-4253,-4588,-9449,3499])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![9,123,124,125,127,128,129,130,131,132,133,134,135,136,137,138,140]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 2090599157946549405576124513952443706376704 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-4713,2583,-4715,-5057,2247,-5164,3482]), (1,![5064,3759,-5537,5935,142,4610,-1857]), (1,![-3780,-8888,1003,6157,-4240,-5409,-4842]), (1,![-6151,-419,-6789,-1129,8771,4774,-7808])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![9,10,12,101,124,125,127,128,129,130,131,133,134,135,136,137,138]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 691347431346219465688201356539523984528896 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![-2752,4168,-1169,-8409,3865,-837,3943]), (1,![-908,3353,-3965,-1805,-3606,-7809,8654]), (1,![3743,-6763,8698,4948,-8466,-2702,1269]), (1,![-8807,-5061,-2691,1233,-603,-5567,-2815])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![9,10,141,142,143,145,146,147,148,151,152,154,157]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

def face176 : Ticket ledger :=
  PaidTree.finishCover rows176_0 214775689413898615148237810719092288618909140480 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![1075,-7463,5640,5726,-9106,-3997,-191]), (1,![9225,2892,5504,2554,-668,7847,-1263]), (1,![3683,4004,-6030,5691,-2801,-143,1436]), (1,![-396,4460,-1234,-5318,-2963,-4734,9813])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![9,141,142,143,145,146,147,148,149,151,152,154,157,159,160,165]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 49175794163845499354912208849699298194660840702464 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![6297,-5500,6721,7544,-5896,3195,-3475]), (1,![-7270,-7986,921,-1771,-848,-6269,-1199]), (1,![2313,2401,6830,-6312,616,2424,4335]), (1,![-1457,438,-2703,287,8007,6678,-8226])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![9,10,12,101,142,143,145,146,147,148,149,151,153,154,157,160]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

def face201 : Ticket ledger :=
  PaidTree.finishCover rows201_0 1682697153768828539024093438789572758336782210560 (by decide +kernel)

def witness181 : List (Row 7) := [(1,![-4802,-3835,5132,-5416,-2688,-5366,5263]), (1,![1640,8643,-2202,-5617,6208,3871,3666]), (1,![-882,-2677,4960,-2064,6670,4310,-5645]), (1,![-8571,1847,-6638,-5902,3117,-6133,5194])]

theorem check181_0 :
    Thirteen.Loss.Test (select ledger ![141,142,143,145,146,147,148,149,154,155,161,162,163,165]) witness181 := by
  decide +kernel

def rows181_0 : PaidTree.Certified ledger witness181 :=
  PaidTree.certify check181_0

def face181 : Ticket ledger :=
  PaidTree.finishCover rows181_0 67298985365825777924590324089768987436448957333504 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![-2168,-2777,-2393,3410,-8712,-5865,1997]), (1,![-6824,-7540,5923,-5769,1454,-4537,100]), (1,![6083,-3246,4667,6452,1152,6498,-8939]), (1,![-3422,4987,-6115,-3667,4544,-1666,4010])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![141,146,147,148,149,150,158,161,162,163,164,165,167,172,174,175,198]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 401734589164840208063611159396949105652492416052207353331712 (by decide +kernel)

def witness186 : List (Row 7) := [(1,![5146,-6789,7503,6235,-5753,3146,-7129]), (1,![3131,5677,-5433,3925,-3427,855,2099]), (1,![5289,1978,2350,1743,7425,7965,-5769]), (1,![5977,4214,-2940,6532,-42,5090,-3387])]

theorem check186_0 :
    Thirteen.Loss.Test (select ledger ![141,142,146,147,148,149,150,158,161,165,167,172,174,175]) witness186 := by
  decide +kernel

def rows186_0 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_0

def face186 : Ticket ledger :=
  PaidTree.finishCover rows186_0 78059170598908041654234611065089815311218233409798144 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![-1805,-1115,2878,-3644,-7636,-6626,7690]), (1,![3150,-8092,6138,7362,-5201,1082,-6144]), (1,![-180,-2799,7063,-3460,2879,2462,-1498]), (1,![-9315,-5041,-2031,-4531,2514,-6989,918])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![141,142,143,146,147,148,149,153,154,160,161,162,163,165]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

def face187 : Ticket ledger :=
  PaidTree.finishCover rows187_0 68726188457041340744402326987781937276108691996672 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![1285,-3293,6242,-1406,7532,6041,-6718]), (1,![8791,5165,802,3925,-678,7215,-1535]), (1,![-4542,4251,-1310,-8975,4254,-2621,7241]), (1,![646,6663,-7659,1430,4969,2137,-229])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![141,146,147,148,149,150,153,158,160,161,162,163,165,172,173,177,199]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 803469231719440003954647978028608937222065755883591583137792 (by decide +kernel)

def witness200 : List (Row 7) := [(1,![-9181,-1961,-4326,-5944,-107,-9345,4825]), (1,![-2866,-2957,5571,-5853,3088,111,-139]), (1,![-1659,6569,-7027,-3409,8961,3003,-556]), (1,![2173,6649,-923,-4332,-3183,-1904,8738])]

theorem check200_0 :
    Thirteen.Loss.Test (select ledger ![9,141,142,143,146,147,148,149,151,153,154,157,160,165]) witness200 := by
  decide +kernel

def rows200_0 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_0

def face200 : Ticket ledger :=
  PaidTree.finishCover rows200_0 48450707734460474674088316505782409368655393456640 (by decide +kernel)

def witness202 : List (Row 7) := [(1,![-4699,3914,-7191,-1725,-582,-6959,4472]), (1,![-3545,1015,-6922,1866,8241,4372,-7285]), (1,![-3055,-9106,595,4556,-3785,-4000,-3788]), (1,![7484,-839,29,8531,-4172,4054,-3543])]

theorem check202_0 :
    Thirteen.Loss.Test (select ledger ![9,101,142,143,145,146,147,148,153,154,156,157,160]) witness202 := by
  decide +kernel

def rows202_0 : PaidTree.Certified ledger witness202 :=
  PaidTree.certify check202_0

def face202 : Ticket ledger :=
  PaidTree.finishCover rows202_0 1770472886870245071709178025910716709224321122816 (by decide +kernel)

def witness207 : List (Row 7) := [(1,![-5904,2321,-6908,-2515,2150,-5181,2004]), (1,![286,1639,-6747,4980,6449,6305,-9298]), (1,![-4174,5699,-764,-8295,7317,1318,2195]), (1,![-6900,-7709,-2480,-206,473,-5625,-2165])]

theorem check207_0 :
    Thirteen.Loss.Test (select ledger ![10,12,101,142,143,144,145,146,147,148,149,153,154,158,160,161,163,165,167,175]) witness207 := by
  decide +kernel

def rows207_0 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_0

theorem check207_1 :
    Thirteen.Loss.Test (select ledger ![183,184,185,190,191,192,193,194,195]) witness207 := by
  decide +kernel

def rows207_1 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_1

def face207 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows207_0 rows207_1) 98950220223432194875557048656672762383483330862139440108544 (by decide +kernel)

def witness205 : List (Row 7) := [(1,![-4977,-2009,-3155,-1201,6518,3376,-6357]), (1,![6026,6271,2214,536,2489,8854,-703]), (1,![6235,-7143,7186,4898,-7082,1989,243]), (1,![156,2365,5786,-8617,-1070,-2496,7682])]

theorem check205_0 :
    Thirteen.Loss.Test (select ledger ![9,10,12,101,142,143,144,145,146,147,148,153,154,156,160,161,178]) witness205 := by
  decide +kernel

def rows205_0 : PaidTree.Certified ledger witness205 :=
  PaidTree.certify check205_0

def face205 : Ticket ledger :=
  PaidTree.finishCover rows205_0 383128396027229825476160721016200267924704221246526976 (by decide +kernel)

def witness209 : List (Row 7) := [(1,![-789,8314,-22,-6325,3456,694,4805]), (1,![-2401,4788,-6914,1116,68,-4248,1390]), (1,![270,1730,-5943,5226,7345,7047,-8658]), (1,![9671,2221,4105,5605,-5838,5639,16])]

theorem check209_0 :
    Thirteen.Loss.Test (select ledger ![9,142,143,144,146,147,148,153,154,156,161,170,178]) witness209 := by
  decide +kernel

def rows209_0 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_0

def face209 : Ticket ledger :=
  PaidTree.finishCover rows209_0 384623512157617848764419309015797132449712523819614720 (by decide +kernel)

def witness211 : List (Row 7) := [(1,![-2167,-215,-4879,2840,-2456,-5015,-54]), (1,![-506,9966,-4676,-1808,1044,-1683,4066]), (1,![7656,-742,6739,1678,-9499,1059,3731]), (1,![-6034,-263,2984,-9264,-1618,-8419,8338])]

theorem check211_0 :
    Thirteen.Loss.Test (select ledger ![9,142,143,144,146,147,148,150,153,154,156,170,178]) witness211 := by
  decide +kernel

def rows211_0 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_0

def face211 : Ticket ledger :=
  PaidTree.finishCover rows211_0 384620590581590879664542782704417669333168348337275392 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![-7391,-3571,-3832,-2122,5257,-2458,-3003]), (1,![-1489,2673,-9056,4362,3263,763,-4896]), (1,![2826,6449,67,-1305,7207,8537,-3596]), (1,![5929,-6204,1809,8646,-3124,4526,-7353])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![142,143,144,145,146,147,148,153,154,156,160,161,164,179]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

def face212 : Ticket ledger :=
  PaidTree.finishCover rows212_0 766275665269899334512436201459900567898900503306698752 (by decide +kernel)

def witness213 : List (Row 7) := [(1,![-5251,-8298,-4035,2086,-2997,-7583,-165]), (1,![-331,910,-8266,4562,6742,4856,-8865]), (1,![-8426,4163,-3740,-8311,5732,-4037,4622]), (1,![1139,-3600,1181,2397,-3562,-1610,-90])]

theorem check213_0 :
    Thirteen.Loss.Test (select ledger ![142,143,144,145,146,147,148,149,154,160,161,164,179]) witness213 := by
  decide +kernel

def rows213_0 : PaidTree.Certified ledger witness213 :=
  PaidTree.certify check213_0

def face213 : Ticket ledger :=
  PaidTree.finishCover rows213_0 766275563221689306036304705792453752259998251940315136 (by decide +kernel)

def witness214 : List (Row 7) := [(1,![508,9873,-3309,-1913,6534,4757,-932]), (1,![-6516,352,-7639,801,-405,-7347,972]), (1,![699,1379,5519,-5401,-4605,-4154,9548]), (1,![7535,-696,-468,8156,-5994,2473,-2646])]

theorem check214_0 :
    Thirteen.Loss.Test (select ledger ![142,144,145,146,147,148,153,154,156,160,161,164,166,179,182]) witness214 := by
  decide +kernel

def rows214_0 : PaidTree.Certified ledger witness214 :=
  PaidTree.certify check214_0

def face214 : Ticket ledger :=
  PaidTree.finishCover rows214_0 6896351364827093573133324034319663285350790790970867712 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![-6903,-2852,3695,-9716,1211,-6194,8095]), (1,![-2501,8831,-5075,-1890,8122,2590,-1925]), (1,![-839,-3136,964,-355,5597,3780,-5355]), (1,![6736,2007,7723,-1370,-1103,6373,1438])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![142,144,146,147,148,149,153,154,160,161,165,166,169,175,182,183]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

def face216 : Ticket ledger :=
  PaidTree.finishCover rows216_0 18438729989162999777159922934652873025325560253982441472 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![1670,-6707,-4755,8249,-2283,355,-7620]), (1,![-4085,-4987,4542,-5262,1857,-1912,2406]), (1,![-8941,-977,-7205,-1704,2062,-7033,954]), (1,![742,-5402,2197,1160,-9331,-6836,5935])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![144,145,146,147,148,149,154,160,161,164,165,166,167,179,182,183]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

def face223 : Ticket ledger :=
  PaidTree.finishCover rows223_0 19156549429962392169691248689642540614376784375903682560 (by decide +kernel)

def witness224 : List (Row 7) := [(1,![6342,-2515,635,6474,-9365,-1931,1300]), (1,![4527,8340,-3689,1553,2860,5134,-1046]), (1,![-4516,4259,-2207,-4707,-1873,-7304,8736]), (1,![-4345,-2440,-9005,5788,-775,-4069,-4569])]

theorem check224_0 :
    Thirteen.Loss.Test (select ledger ![145,146,147,148,153,154,155,156,160,161,166,179,181]) witness224 := by
  decide +kernel

def rows224_0 : PaidTree.Certified ledger witness224 :=
  PaidTree.certify check224_0

def face224 : Ticket ledger :=
  PaidTree.finishCover rows224_0 3831336944713168797062491635999952832128031964048392192 (by decide +kernel)

def witness225 : List (Row 7) := [(1,![-50,7110,938,-4122,-2185,-2270,7138]), (1,![5975,6502,-1686,4370,3928,8902,-6222]), (1,![-1059,-993,-8365,6360,-2671,-3561,-3143]), (1,![-7947,2483,-5128,-4842,8523,-1703,-663])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,153,154,160,161,165,166,167,179,182]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

def face225 : Ticket ledger :=
  PaidTree.finishCover rows225_0 6896561730360163314429868392524424285676572910058209280 (by decide +kernel)

def witness227 : List (Row 7) := [(1,![-3937,-2065,-7724,3909,-3176,-6779,-353]), (1,![1340,-168,-4274,5237,6356,6068,-9148]), (1,![3744,9691,-3968,1192,-1335,1842,2833]), (1,![-8286,1329,-2510,-7473,6907,-3715,2853])]

theorem check227_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,153,154,156,161,166,167,179,184,185]) witness227 := by
  decide +kernel

def rows227_0 : PaidTree.Certified ledger witness227 :=
  PaidTree.certify check227_0

def face227 : Ticket ledger :=
  PaidTree.finishCover rows227_0 74326317390249093495582269253268850772329134368858570752 (by decide +kernel)

def witness228 : List (Row 7) := [(1,![-4882,-6040,5023,-5325,-3167,-6356,4963]), (1,![-4785,-6072,-4481,3280,2562,-3015,-5422]), (1,![6712,-1600,414,7801,-7659,1854,-3021]), (1,![-2863,4906,-7382,116,-4972,-6860,6068])]

theorem check228_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,154,156,161,166,167,179,185]) witness228 := by
  decide +kernel

def rows228_0 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_0

def face228 : Ticket ledger :=
  PaidTree.finishCover rows228_0 49806388737822119454554676699922189803878803550303682560 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![-4119,-1125,4408,-9167,-1916,-5953,8634]), (1,![-6945,-1453,-2283,-3954,9036,-243,-3500]), (1,![-2194,-8583,3011,560,-3819,-3417,-1400]), (1,![5474,-4790,8141,12,-269,7267,-3351])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![142,146,147,148,150,153,154,156,158,160,161,163,166,175,180,181,182,183,184,186]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

theorem check229_1 :
    Thirteen.Loss.Test (select ledger ![191]) witness229 := by
  decide +kernel

def rows229_1 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_1

def face229 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows229_0 rows229_1) 3284185944666905132341894891872930524879450636896559955968 (by decide +kernel)

def witness270 : List (Row 7) := [(1,![-8334,923,-1083,-9404,4677,-5861,7045]), (1,![-4940,-1227,-6334,1666,-1733,-6088,769]), (1,![1309,3786,-4024,2509,8348,5345,-5782]), (1,![2099,9126,-6520,1571,-2324,-1,4040])]

theorem check270_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,154,158,160,161,164,167,184,186,187,189,196,198]) witness270 := by
  decide +kernel

def rows270_0 : PaidTree.Certified ledger witness270 :=
  PaidTree.certify check270_0

def face270 : Ticket ledger :=
  PaidTree.finishCover rows270_0 503271535835601036418886179256069076810199198649530949042176 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![-6504,-5297,-1387,-2049,-4391,-8922,4109]), (1,![2817,-8217,7332,1602,-40,3664,-5509]), (1,![4044,958,4735,-912,-7565,-197,5098]), (1,![-5778,-1867,4676,-9612,4845,-2629,5173])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,154,158,160,161,166,175,184,186,189,190,191]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

def face259 : Ticket ledger :=
  PaidTree.finishCover rows259_0 5615111650541273183584589289436085588443677581239677616128 (by decide +kernel)

def witness237 : List (Row 7) := [(1,![5562,-981,668,7092,-7601,2136,-3177]), (1,![6973,6748,-3219,6877,3669,8368,-6326]), (1,![-3098,-1371,-3583,1544,5162,-808,-4124]), (1,![3290,-7183,8737,-98,1449,4974,-5732])]

theorem check237_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,158,160,161,186,187,189,190]) witness237 := by
  decide +kernel

def rows237_0 : PaidTree.Certified ledger witness237 :=
  PaidTree.certify check237_0

def face237 : Ticket ledger :=
  PaidTree.finishCover rows237_0 2648152299380319542514923623395726692442505374932848869376 (by decide +kernel)

def witness247 : List (Row 7) := [(1,![-177,-4679,3634,-637,-8806,-5940,6830]), (1,![-8903,1241,-7347,-3789,3272,-7281,3083]), (1,![-949,-8271,2008,2675,-2992,-1702,-3554]), (1,![4448,2852,-5363,8835,-1667,2965,-5586])]

theorem check247_0 :
    Thirteen.Loss.Test (select ledger ![142,146,147,148,149,153,154,161,163,171,193,195,197]) witness247 := by
  decide +kernel

def rows247_0 : PaidTree.Certified ledger witness247 :=
  PaidTree.certify check247_0

def face247 : Ticket ledger :=
  PaidTree.finishCover rows247_0 263638275894046559272624515945095051596702098066452544225280 (by decide +kernel)

def witness249 : List (Row 7) := [(1,![3733,-2176,-282,7013,-666,3608,-7869]), (1,![532,-3725,1098,3037,-9958,-4053,2266]), (1,![-8339,-6620,2461,-6416,605,-6819,3065]), (1,![-4028,6128,-9625,638,92,-4904,4851])]

theorem check249_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,154,161,171,175,193,195,197]) witness249 := by
  decide +kernel

def rows249_0 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_0

def face249 : Ticket ledger :=
  PaidTree.finishCover rows249_0 263638323772841619905510522625035444284173703327848658370560 (by decide +kernel)

def witness250 : List (Row 7) := [(1,![363,-7912,4531,3538,-2819,101,-4890]), (1,![-730,-6016,-848,5106,-8994,-7369,3497]), (1,![2961,562,-6212,7138,812,3774,-7964]), (1,![9516,933,6336,3231,-3238,5606,-646])]

theorem check250_0 :
    Thirteen.Loss.Test (select ledger ![142,145,146,147,148,149,154,155,161,163,165,191,192]) witness250 := by
  decide +kernel

def rows250_0 : PaidTree.Certified ledger witness250 :=
  PaidTree.certify check250_0

def face250 : Ticket ledger :=
  PaidTree.finishCover rows250_0 9415652664532986024290101304947620923233468119295337693184 (by decide +kernel)

def witness257 : List (Row 7) := [(1,![-2382,-3707,4938,-4013,7199,2446,-3687]), (1,![-3758,7179,-2506,-7143,5912,-946,6641]), (1,![-6685,-5891,4089,-5630,-3039,-7055,6020]), (1,![5958,-5,7252,-1074,1991,6583,-2459])]

theorem check257_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,154,161,165,167,175,191,192,194]) witness257 := by
  decide +kernel

def rows257_0 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_0

def face257 : Ticket ledger :=
  PaidTree.finishCover rows257_0 34524107671912680744759499109398655928095388494510757511168 (by decide +kernel)

def witness261 : List (Row 7) := [(1,![-7688,-5212,488,-4773,2353,-5705,2076]), (1,![-1674,-3425,7733,-7505,2967,369,3095]), (1,![2838,3867,-356,402,8833,6814,-5466]), (1,![5479,-6792,6310,4550,-2761,4569,-7498])]

theorem check261_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,158,161,175,185,190,191,194]) witness261 := by
  decide +kernel

def rows261_0 : PaidTree.Certified ledger witness261 :=
  PaidTree.certify check261_0

def face261 : Ticket ledger :=
  PaidTree.finishCover rows261_0 29865320994182656088655087605726131407957017250855259209728 (by decide +kernel)

def witness265 : List (Row 7) := [(1,![4688,8367,-1122,-1559,-2576,2008,5526]), (1,![27,246,5537,-4579,2997,2439,676]), (1,![-7476,4350,-7723,-7330,6686,-3639,3914]), (1,![-4703,-3316,2901,-4780,-6298,-8761,7326])]

theorem check265_0 :
    Thirteen.Loss.Test (select ledger ![142,143,146,147,148,149,153,154,160,161,162,163,167,183]) witness265 := by
  decide +kernel

def rows265_0 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_0

def face265 : Ticket ledger :=
  PaidTree.finishCover rows265_0 12260173357269964081737851845380710049272995010496692224 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
