import QubitMeasurements.Seven.TenJoint630Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint630
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness85 : List (Row 7) := [(1,![5745,6477,3972,602,5790,9694,-4379]), (1,![5853,-6625,3978,-4995,-1729,312,8464]), (1,![-5490,-3161,2764,5769,176,1533,-2244]), (1,![-1584,2022,-7791,-6432,7964,-1859,-1999])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,13,16,18,21,22,33,37,41]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 2345058771059 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-4954,-8113,754,420,-2664,-5122,5069]), (1,![4468,-4139,763,-6082,4182,1274,6089]), (1,![-1734,3825,3382,7730,-7742,1458,-4515]), (1,![-7242,1549,-9347,-1746,3929,-8365,-4100])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,11,13,16,18,21,33,37,39,41]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 2894810392675 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-1031,4452,205,1415,5360,6743,-6316]), (1,![-5854,-3662,-7187,-3136,7850,189,-2724]), (1,![1699,8127,6880,6813,-2024,6511,-6004]), (1,![7857,822,960,-6458,2348,3472,4075])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,11,13,16,18,21,33,37,39,41]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 2894810392659 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![-9599,-1052,-4395,2043,4122,-1475,-4847]), (1,![-876,-1077,6081,8188,-8018,-1046,985]), (1,![-2427,9614,-4064,3164,-224,-617,-7010]), (1,![-1074,-2294,-5211,-4327,-4317,-9814,5134])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,10,11,13,16,21,22,33,37,38,39,41]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 3169692232819 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![-4362,6175,-5285,4718,-5949,-6166,-4217]), (1,![4318,-1128,-4673,-8278,-3811,-6893,6724]), (1,![5631,-747,7061,3025,-6915,880,3777]), (1,![5530,7746,-581,144,1496,3695,-4764])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,10,11,13,16,18,21,33,37,38,39,40,41,42]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 8667246439546 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![879,-874,855,-916,354,729,952]), (1,![-554,-5251,-5327,-8273,-400,-8696,5835]), (1,![-2216,-8463,5399,4265,-7817,-3961,5350]), (1,![9694,78,6458,-3533,-6210,2851,6032])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,11,12,15,16,18,19,21,22,33,34,37,38,39,41]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

def face91 : Ticket ledger :=
  PaidTree.finishCover rows91_0 3186872916083 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![1696,8183,-2966,-73,-2097,-1286,-2297]), (1,![-9269,1882,-4676,5400,4578,-581,-7739]), (1,![-1492,3812,-4710,-3959,8453,4594,-4955]), (1,![-2990,-3862,-6864,-7424,1774,-8767,3200])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,10,11,12,16,21,22,33,34,38]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 300654074995 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![3751,1098,5875,4925,-8186,1188,1434]), (1,![-8981,-4196,-3730,2171,-2982,-7900,1078]), (1,![-1310,-7998,6517,2334,-4787,-658,6727]), (1,![-1875,4145,3011,8096,1063,5976,-7176])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,12,13,15,18,19,33,38]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 283468673267 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-2253,-3998,-5099,-7600,7202,-1511,2227]), (1,![-8906,-2411,-127,6245,1907,-27,-4162]), (1,![-2829,5564,-8598,-1571,454,-5357,-4307]), (1,![-2750,-6871,131,-859,-6652,-8305,7690])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,10,12,13,15,18,19,33,38]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 283468674163 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-6100,-6346,-2448,-3455,6769,-1658,2064]), (1,![6757,3508,4860,821,1133,8674,-2314]), (1,![-3658,-1272,4658,9263,-841,3378,-2806]), (1,![-1926,6765,-6975,1241,7222,3249,-9082])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,11,12,15,18,19,22,33,34,38]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 300652730611 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![-711,-488,6923,6952,4328,8174,-4194]), (1,![1326,-8018,5527,-5294,1986,1721,8078]), (1,![5230,4116,-1115,-3732,5833,5387,-4134]), (1,![-8387,-4301,-4499,-3109,6578,-1076,-163])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,10,12,13,14,18,33,36,40,42]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 5574867842298 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![7794,-465,1904,-3731,-4800,-2178,4890]), (1,![2305,-397,-1142,-5195,8727,5667,-1216]), (1,![5822,7269,4803,7651,-854,7102,-6993]), (1,![35,6837,-8483,-713,-184,-3558,-5066])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,11,12,13,14,18,33,36,40]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 1176821332210 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![-1898,-9181,511,-6033,3280,-1213,6938]), (1,![-3064,-3423,6596,7131,-5607,24,1490]), (1,![6970,-1822,2490,-3347,-6822,-3538,6952]), (1,![6196,793,7071,1227,3349,9272,-1126])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,10,11,12,13,14,18,33,40,42]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 5506148367474 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-1228,-2607,2926,8144,-6389,-5083,6499]), (1,![-2131,-7642,7219,3462,3507,4587,3943]), (1,![6688,2836,5432,2016,-6701,291,5378]), (1,![7013,5169,3125,-4193,1394,7280,-3641])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,7,8,9,10,12,13,17,43,44,45,46,47,49,50,53]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

theorem check102_1 :
    Thirteen.Loss.Test (select ledger ![54,55]) witness102 := by
  decide +kernel

def rows102_1 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_1

def face102 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows102_0 rows102_1) 65011923527284663 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![8,-5826,7927,-1330,4460,6001,4561]), (1,![-9626,-7752,-2087,7148,128,-5666,2978]), (1,![-1513,-1836,-1185,-6523,8311,5640,-4692]), (1,![-2238,1598,-5601,-2131,3313,170,-6948])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,12,13,43,45]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 43980465125310 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![5608,4379,1356,-1027,-9676,-5358,5932]), (1,![-3098,-639,-2886,2542,-671,-3436,-256]), (1,![7670,3041,3854,-9556,2188,7245,-64]), (1,![311,8434,-8656,1056,-1020,-2628,-8045])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,8,9,10,12,16,17,18,20,21,22,25,29,43,44,51]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

theorem check104_1 :
    Thirteen.Loss.Test (select ledger ![59,60]) witness104 := by
  decide +kernel

def rows104_1 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_1

def face104 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows104_0 rows104_1) 1731660445581252414 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![515,1805,-2156,-4426,8441,6639,-8104]), (1,![-6300,-1927,-6894,4451,865,-5306,-2825]), (1,![2155,-2578,5979,-4434,3486,5261,3757]), (1,![7440,9292,-3468,-6396,-3979,235,-3492])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,10,12,17,18,43,44,45,51]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 2313372465239486 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![6322,5907,-792,-390,-8859,-9456,4267]), (1,![6886,5191,-6811,-9939,4035,2725,353]), (1,![-487,6163,-6221,852,1308,-271,-8582]), (1,![3512,363,3774,-550,-1869,1746,2824])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,8,9,10,12,13,15,16,17,18,43,44,46,48]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 378232000460597 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-2624,-6063,3272,-2972,8604,8474,-38]), (1,![7179,-528,5377,-4697,-1843,2523,7464]), (1,![-6059,-7932,7768,8213,-1887,-339,3874]), (1,![2195,29,98,-1268,-4357,-4655,5408])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,8,9,10,12,13,16,17,18,21,43,44,59]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 576487140585060156 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![8667,9635,-7577,-6808,-752,175,-3910]), (1,![-3935,-818,-5829,91,819,-4385,-1141]), (1,![1010,-2538,-1426,-7257,5176,3479,3683]), (1,![-2888,145,-2556,-967,8482,8282,-8355])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,12,13,15,17,18,43,44,47,48]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 448600744571317 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-8732,-9157,6393,6430,4693,3187,1087]), (1,![324,-3131,5994,3510,-6816,-4642,9410]), (1,![-4318,383,-4531,6672,-5451,-8129,-2012]), (1,![2223,2477,1623,1333,-1332,1474,-2485])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,10,12,13,17,18,43,44]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 26388279473596 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![707,-5880,9199,2535,-827,6007,6197]), (1,![-5091,-28,-1433,5485,559,-905,-7798]), (1,![2785,-393,-1881,-7941,8199,7639,855]), (1,![-8111,-8076,-3122,616,5634,-2170,-137])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,8,9,10,13,16,18,21,23,43,51,52]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 6764195544901415 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![3603,1508,593,-4488,1646,5860,1529]), (1,![6863,9709,317,-1848,-4848,2748,-2404]), (1,![2745,-1842,9676,3687,-8361,-1231,7190]), (1,![5687,-170,2425,-7925,1958,7520,6336])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,8,9,12,16,18,21,23,43,44,51,52]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 6781787730940711 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![-6793,-1836,-2938,8524,-5002,-9934,-4323]), (1,![-6506,-6023,-5635,-3125,8597,124,-717]), (1,![1407,2231,-1462,-1292,243,437,-2096]), (1,![3082,7439,-7579,-3984,988,-1034,-8739])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,7,8,9,12,13,18,43,51,53,55,56]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 119354186218615719 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![2972,-3013,8134,880,-3574,2156,9230]), (1,![583,-3984,3431,-3668,6395,8465,2853]), (1,![8762,6995,-1029,-7888,1145,4856,874]), (1,![-3743,-5108,-4580,-4849,6706,-274,2421])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,8,9,12,13,18,43,50,51,53,54,56]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 102465687615976231 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-354,4685,-7483,-1377,5496,3275,-9494]), (1,![-8381,-5644,-6032,4270,3467,-7681,-1235]), (1,![-1630,663,2717,8675,-6935,-5162,-986]), (1,![-5190,-6761,448,2139,3104,-1897,2708])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,7,8,9,12,18,43,44,51,54]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 20292586602501031 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![2917,-3083,6134,-5175,6276,9430,3273]), (1,![-8870,-9127,1410,5290,1630,-2981,3689]), (1,![2692,-1964,4621,-833,-4114,-1457,8696]), (1,![-2350,-1813,-6244,-6672,6402,-180,-139])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,7,8,9,10,12,13,17,18,25,43,45,49,51,60]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 1155780234873026470 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![-5801,-1913,-3024,9284,-5623,-9386,1176]), (1,![4564,5005,174,630,-6931,-2613,519]), (1,![3147,8332,-7329,-2745,-592,-698,-8420]), (1,![-5965,-1354,-6089,2414,4467,-2132,-5235])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,7,8,9,10,12,18,43,44,45,49,51]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 2876322418530214 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![2705,-4472,9301,1399,-1265,5437,7925]), (1,![3592,7403,-3162,-259,-6127,-4935,-1797]), (1,![-156,-2121,-893,-4992,7779,5302,-694]), (1,![-8928,-4546,-1627,8545,-556,-4234,-5784])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,8,9,10,13,16,18,29,43,44]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 26388816275246 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![-5584,-1358,-3045,6645,-5483,-8658,-1962]), (1,![6055,-149,7191,-1456,-4173,2312,9355]), (1,![5398,9829,-3916,-1636,-6155,-4419,-2156]), (1,![-1722,-1222,4863,7142,-3822,342,-1985])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,8,9,10,13,16,18,21,29,43,44]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

def face119 : Ticket ledger :=
  PaidTree.finishCover rows119_0 26388818372390 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![-7561,-1452,-8374,3258,976,-6186,-5361]), (1,![-5314,-5616,3908,8785,-4429,-4501,4764]), (1,![-2284,-6345,2992,-2698,3964,1989,6949]), (1,![-3054,-5104,2371,-2213,7980,6121,-493])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,8,9,10,12,13,18,43,45]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

def face120 : Ticket ledger :=
  PaidTree.finishCover rows120_0 43980465387438 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![-1514,-212,-168,-1073,8241,7665,-7620]), (1,![-6343,-1975,-2790,6786,-1987,-4698,-6084]), (1,![6295,7677,7576,2434,-4867,4366,-2207]), (1,![-4219,-6090,5895,6843,-2101,-265,-109])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,13,16,18,20,21,22,43,44,51,59]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 578738940403851543 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![-4640,2418,-2800,7102,136,-673,-8396]), (1,![-3464,-4884,-1392,3027,-5286,-9808,4733]), (1,![3703,3115,9285,5233,-7802,-209,2050]), (1,![-7261,-7782,-1993,3602,3336,-1807,-1689])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,9,12,16,17,18,20,21,22,43,44,51,57]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 146393376176411415 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![1847,4134,2913,5369,-9742,-6251,3130]), (1,![7252,3920,-1088,-8305,-737,-253,7060]), (1,![1470,-5511,7009,1448,-2084,1735,5883]), (1,![-6465,-6093,-6416,-260,412,-7604,2390])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,9,10,12,13,16,17,20,21,22,29,43,44,51,57,58]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

theorem check124_1 :
    Thirteen.Loss.Test (select ledger ![59]) witness124 := by
  decide +kernel

def rows124_1 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_1

def face124 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows124_0 rows124_1) 1011084505168164631 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![-2323,166,1468,9156,-6890,-4856,297]), (1,![6844,6670,-1077,-3539,-7233,-4791,7112]), (1,![5010,6012,1411,-1885,383,4086,-2945]), (1,![4756,-4393,9729,204,157,6060,6373])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,8,9,10,13,16,29,43,44,59]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 576487141119436574 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![5082,6681,-3206,-7173,8243,6568,-5866]), (1,![-5478,-1872,-18,5970,-26,-855,-3341]), (1,![2414,-7168,8825,-1482,4347,7480,4772]), (1,![6188,669,3435,-3267,-3622,374,5622])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,9,10,12,13,16,18,43,44,59]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 576487140582831678 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![314,-2748,724,-4813,6578,5143,2413]), (1,![-5474,-6011,5773,8683,-1826,-104,-574]), (1,![7578,5191,7976,144,-6238,3263,3170]), (1,![3530,5416,1576,-1176,3801,7928,-9152])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,12,13,15,17,18,43,44,52]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 4529987906875799 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![-3,3248,-8662,-4350,363,-4640,-1252]), (1,![-4138,-5865,25,3056,-5507,-8483,7537]), (1,![-4112,-6751,-3777,-5657,8102,1365,2129]), (1,![8119,3073,3266,-6300,-1965,2144,6087])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,10,12,13,15,17,18,43,52]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

def face131 : Ticket ledger :=
  PaidTree.finishCover rows131_0 4512395720832279 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![-714,2619,-6813,-2510,-2388,-6895,783]), (1,![5608,9581,-2382,-3648,3959,5726,-6568]), (1,![-6828,-843,-6875,413,6392,-765,-6634]), (1,![-4624,770,773,8955,-6143,-4366,-3495])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,9,10,12,13,17,18,43,44,57]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 144141576355329559 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-1505,-805,-8336,-6474,5611,-1026,-34]), (1,![-7570,-3229,-1048,4139,5737,4066,-7908]), (1,![3391,-1677,2769,-5732,5960,8869,1977]), (1,![5376,9277,-4659,-2839,205,1928,-5790])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,8,9,10,12,13,17,18,43,44,57]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 144141576355329813 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![-1299,4060,-7023,3883,-7098,-8349,-1661]), (1,![-4123,-1132,-6592,-3136,7017,1077,-5415]), (1,![8818,8084,-1209,-7938,-23,3381,-1718]), (1,![-1874,-4105,-2391,-3469,-585,-4203,8058])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,8,10,12,13,17,18,43,45]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 43980465517982 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![-2904,917,-6503,-2876,7257,2099,-7291]), (1,![-498,-5667,2958,-5352,6513,4702,4492]), (1,![-5030,-3749,-6648,-927,-1936,-8457,5152]), (1,![-8123,-7277,2173,7886,1061,-1386,-294])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,8,10,12,13,17,18,43,45,51]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 2295780279203222 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![165,3989,-3570,4923,-9344,-8991,3042]), (1,![-2527,-5067,5604,7513,-1251,697,2867]), (1,![5281,-1607,7355,-1054,-2877,2383,8837]), (1,![-8103,-7469,-1312,4262,1676,-3600,2096])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,8,9,10,12,13,17,25,43,44,60]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 1152947892919613214 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![5920,9583,-2896,-1496,-5216,-1875,-4128]), (1,![-563,60,-1836,1749,-7576,-7916,5500]), (1,![-3286,-2846,4731,9177,-3711,-222,-1043]), (1,![7334,114,8113,-3233,-1258,5808,7182])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,8,10,12,13,17,18,25,43,44,60]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

def face139 : Ticket ledger :=
  PaidTree.finishCover rows139_0 1152947892919874830 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![8968,2459,5991,-7959,4049,7591,2705]), (1,![-3275,-5079,2248,1496,2894,1192,1286]), (1,![-2889,-8059,7166,5862,-5972,-3244,9000]), (1,![677,1782,-2769,143,-6287,-5513,3160])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,10,12,13,17,18,25,43,44]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 26388313028286 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![3045,1889,-2345,-5693,5396,3330,-344]), (1,![7330,-1282,3760,-5462,-1201,1983,7077]), (1,![4719,-3252,6953,-1822,2589,7423,2899]), (1,![3833,9175,-5655,-5864,7918,5463,-6431])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,9,10,12,13,16,18,43,44]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

def face141 : Ticket ledger :=
  PaidTree.finishCover rows141_0 26388279408183 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![6736,-778,5502,-5251,3735,7316,2827]), (1,![-3127,2111,-2182,5344,-4467,-4401,-2536]), (1,![-4766,-9694,7001,6616,-7424,-5063,8826]), (1,![-4700,-956,-3989,247,3308,-1194,-2763])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,7,9,10,12,13,18,43,44]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 26388279342775 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![-6877,-1376,-8504,-5076,1408,-8220,73]), (1,![-679,-5016,4177,5637,-6963,-4577,8983]), (1,![-7223,-8358,2820,6285,5969,2183,28]), (1,![171,-1747,1497,1711,-3723,-2584,4390])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,10,12,13,15,22,33,34,43,44,45,61,62]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 6917590626066281907 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![6878,8454,-4826,-7954,-6689,-4454,-32]), (1,![2965,2307,645,-2243,4805,4362,-4070]), (1,![-6467,473,-8628,-5627,2859,-6794,-2279]), (1,![1429,4790,-1348,51,4894,3866,-8843])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,10,12,13,33,34,43,45]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 44006234928570 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![3452,-391,5858,2484,2991,7758,-1601]), (1,![-1781,-5242,6223,7347,4122,5939,-231]), (1,![6920,8361,-817,-2925,-3539,1785,-3582]), (1,![-6081,1555,-5124,5591,7842,1145,-9193])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,8,10,12,16,18,21,29,33,34,35,43,44,45,51,61]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 2308156442347377978 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![-2515,-7079,4351,2393,-1979,-226,7008]), (1,![3734,4229,2040,2397,3222,5801,-5964]), (1,![7393,806,7032,600,-4732,5152,3042]), (1,![5004,5596,-5237,-9388,-7954,-6302,2455])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,10,12,18,33,34,43,45]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

def face148 : Ticket ledger :=
  PaidTree.finishCover rows148_0 44006235182522 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![3398,4326,1701,2181,2946,6271,-5772]), (1,![-1988,118,-5605,-5101,-3494,-7705,2949]), (1,![-7213,-8883,3852,8295,3528,512,2566]), (1,![5695,-1526,7129,-608,-8163,1004,7167])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,10,12,18,33,34,43,44,45,51]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 2313398234912178 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![5354,5102,-7835,-9294,2605,-3127,958]), (1,![-8222,-6972,2013,3349,6979,6439,-3096]), (1,![-1258,4977,-4487,-395,6558,6362,-9403]), (1,![1454,-746,3793,1489,-1208,2871,1018])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,8,10,12,13,16,18,33,34,43,44]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 26414049211697 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-3229,-1733,-1210,-279,4100,1900,-1903]), (1,![-4902,-8471,8388,6653,-3631,-1394,6620]), (1,![-4053,-1147,67,2821,4124,3488,-4385]), (1,![7006,4888,-5304,-6904,-7277,-9069,5769])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,8,10,12,13,16,18,33,34,43,44]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 26414049211704 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![-7293,-8184,5566,6798,-1472,-1091,3837]), (1,![-3470,-1910,5412,6540,5141,9403,-6009]), (1,![5728,4332,3063,2122,-5173,855,-428]), (1,![-1382,3251,-5505,-2545,6678,3101,-6996])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,8,10,12,13,18,33,34,43,44]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

def face152 : Ticket ledger :=
  PaidTree.finishCover rows152_0 26414049146289 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![7848,7536,-5268,-6736,-4785,-4460,-108]), (1,![-3864,-6273,6430,5898,-1378,1623,4527]), (1,![3890,1842,5445,4185,-565,6301,-2889]), (1,![2884,-658,1095,-1515,-8651,-6142,8433])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,8,10,12,13,18,33,34,43,44]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

def face153 : Ticket ledger :=
  PaidTree.finishCover rows153_0 26414049146296 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![-8830,-2435,-5555,2937,482,-7566,-3281]), (1,![2276,9264,-7055,-3796,1813,-2544,-6210]), (1,![4063,943,-2251,-5672,-4010,-5922,6946]), (1,![-542,-2704,-3776,-6690,8965,1086,1546])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,10,13,16,18,21,33,43,51,64,65]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

def face154 : Ticket ledger :=
  PaidTree.finishCover rows154_0 55342492825627730979 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![224,6515,-635,5092,-6460,-1330,-7404]), (1,![989,-875,1942,1654,-6813,-2546,4144]), (1,![-1293,-6406,9196,7115,540,8974,1167]), (1,![-9862,-3964,-3351,4547,3394,-3343,-5158])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![1,5,8,10,13,16,18,21,29,33,34,43,51,64,65]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

def face168 : Ticket ledger :=
  PaidTree.finishCover rows168_0 55342492843344471330 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![-6043,-6472,613,641,8567,6991,-1915]), (1,![6619,705,6030,-503,-3015,6243,3812]), (1,![-272,7039,-4771,1033,631,-1178,-8525]), (1,![-4423,-2833,6361,9911,-4133,3274,-3015])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![0,5,8,10,13,16,18,21,33,43,51,64,65]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

def face156 : Ticket ledger :=
  PaidTree.finishCover rows156_0 55342492825627731233 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![4029,-4748,4829,-3291,822,4632,9262]), (1,![-1103,3157,-8747,-7683,4879,-5994,-1842]), (1,![2897,4315,164,1614,-8440,-6135,2501]), (1,![8609,6987,333,-5244,-2060,2222,2127])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,8,10,13,16,21,22,23,33,34,43,51,64,65,66]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

def face157 : Ticket ledger :=
  PaidTree.finishCover rows157_0 129129469137658127651 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![-94,440,1674,2788,-4572,-2284,525]), (1,![-8737,-4327,-5245,-283,7735,-2476,-3534]), (1,![-4489,-2117,5743,9195,-2483,5250,-4547]), (1,![-1861,8750,-6055,2748,-3615,-7814,-8156])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,8,10,13,16,18,21,33,34,65,66]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

def face158 : Ticket ledger :=
  PaidTree.finishCover rows158_0 110680464468029547811 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint630
