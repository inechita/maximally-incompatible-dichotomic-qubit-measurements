import QubitMeasurements.Seven.TenJoint903Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness167 : List (Row 7) := [(1,![-1405,-1357,3132,4119,5036,-6172,-5255]), (1,![-3174,-8321,7161,-4989,-8152,3740,-5339]), (1,![-8510,-4930,-6032,-7546,604,-4949,-5261]), (1,![-3940,-2145,-1585,-1085,2793,-4837,-4023])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,10,11,12,13,14,15,25,51]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 2251799847305175 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![3835,-1767,7302,-2420,-6441,7859,-4840]), (1,![-7870,-5011,-5746,-7029,1274,-4746,-4605]), (1,![2953,7180,-3676,6506,7111,-3254,7331]), (1,![3823,4495,356,1548,2511,2259,1266])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,51,58]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

def face170 : Ticket ledger :=
  PaidTree.finishCover rows170_0 290482175965462515 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![-29,-5210,6785,-4470,-9775,7558,-5633]), (1,![-5134,-3729,-1821,-150,1756,-5638,-611]), (1,![299,-2279,6308,3339,681,-2515,-1183]), (1,![-8575,-7331,-3292,-8296,-933,-2178,-8153])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,51,57,58]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 434597364041285619 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-7844,-8064,-429,-4499,-6193,-844,-2929]), (1,![4933,4592,830,7914,-1958,-454,8918]), (1,![-2590,1223,-5038,3204,7487,-9929,1783]), (1,![2723,-3517,8586,2615,-1318,694,-2948])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,9,10,11,12,13,14,32,33,42,51,55,57,58,59,62]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

theorem check173_1 :
    Thirteen.Loss.Test (select ledger ![64,65,68,75]) witness173 := by
  decide +kernel

def rows173_1 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_1

def face173 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows173_0 rows173_1) 38135078777700365663923 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![1017,-4857,8387,-4013,-7445,8841,-3842]), (1,![-8800,-7866,-2131,-7501,-4552,325,-5044]), (1,![-2186,-3655,1875,-1498,4602,-4575,-6865]), (1,![-4091,-1076,-4645,-5037,1628,-882,-3558])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,9,10,11,12,13,14,16,17,22,29,32,51,57,58,59,66]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 74798034416019144339 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![-874,2776,-6404,8301,3866,-5517,7228]), (1,![4304,5220,-1531,-2473,4184,915,-2775]), (1,![-6421,-1115,-6144,-1731,6863,-8289,-4270]), (1,![6282,7986,-4345,4687,4520,-50,4668])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,12,13,14,15,17,51,59]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 578712552117304307 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![-2159,855,-6266,2853,9163,-9830,-2248]), (1,![4953,4895,465,4564,840,1490,4011]), (1,![6637,8474,-3260,8143,1505,803,8419]), (1,![-5171,-1864,-7062,-2166,-3612,-691,2821])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,9,11,12,13,14,15,17,20,23,24,54,57,72]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

def face183 : Ticket ledger :=
  PaidTree.finishCover rows183_0 4722528612456256961431 (by decide +kernel)

def witness184 : List (Row 7) := [(1,![-636,-187,649,1242,8082,-7857,-5722]), (1,![-7288,-7035,229,-8436,-5299,2131,-4368]), (1,![-998,-5789,9483,2158,-879,-2137,-4440]), (1,![6743,4116,3095,4756,-2409,5397,5333])]

theorem check184_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,10,11,12,13,14,15,23,24,57,72]) witness184 := by
  decide +kernel

def rows184_0 : PaidTree.Certified ledger witness184 :=
  PaidTree.certify check184_0

def face184 : Ticket ledger :=
  PaidTree.finishCover rows184_0 4722510598057746300311 (by decide +kernel)

def witness196 : List (Row 7) := [(1,![-9202,-7368,-795,-8780,1756,-7621,-9701]), (1,![-2806,-1735,-1124,-2757,-4566,2835,851]), (1,![-2719,-1552,-1259,2225,-1653,-4170,1994]), (1,![190,6346,-9823,-3215,8562,-4059,1083])]

theorem check196_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,10,11,12,13,14,15,23,51,55,57,72]) witness196 := by
  decide +kernel

def rows196_0 : PaidTree.Certified ledger witness196 :=
  PaidTree.certify check196_0

def face196 : Ticket ledger :=
  PaidTree.finishCover rows196_0 4722548878654562172815 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![-4875,-7534,4547,330,-8435,2971,1441]), (1,![-7580,-1390,-6893,3585,2798,-9165,-661]), (1,![-3530,-2899,-229,1830,-3068,-727,1282]), (1,![2508,5734,-5633,9147,-3404,2576,9789])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,11,12,13,14,15,16,17,20,24,51,55,72]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 4722404763466495949711 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![-784,-2549,1569,4584,-8305,6499,6634]), (1,![305,-6126,5734,-5050,463,3397,-7203]), (1,![-7445,-7100,-341,-6173,-5380,3801,-1847]), (1,![-6621,2356,-8032,-3919,1361,-5635,829])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,10,11,12,13,14,15,17,20,24,51,55,72,96,97]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 237684492265197776247127735951 (by decide +kernel)

def witness192 : List (Row 7) := [(1,![-6186,-9197,2277,-7584,-4273,4603,-5050]), (1,![-1093,1433,-2428,-4817,8598,-7868,-6235]), (1,![-815,3631,-4611,3120,-1954,-1185,5523]), (1,![-7737,-404,-8224,-3086,-1994,-3934,2258])]

theorem check192_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,10,11,12,13,14,15,16,17,23,24,55,71,72,96]) witness192 := by
  decide +kernel

def rows192_0 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_0

theorem check192_1 :
    Thirteen.Loss.Test (select ledger ![97]) witness192 := by
  decide +kernel

def rows192_1 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_1

def face192 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows192_0 rows192_1) 237684494626378765882144063119 (by decide +kernel)

def witness194 : List (Row 7) := [(1,![-1321,2168,-5008,1636,9384,-8227,-1624]), (1,![2985,1868,1526,1585,-2251,3196,2221]), (1,![9418,8160,1567,9406,-2614,4412,8942]), (1,![-786,5021,-8374,-2513,-102,1620,3530])]

theorem check194_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,10,11,12,13,14,15,17,23,24,57,72]) witness194 := by
  decide +kernel

def rows194_0 : PaidTree.Certified ledger witness194 :=
  PaidTree.certify check194_0

def face194 : Ticket ledger :=
  PaidTree.finishCover rows194_0 4722510598057746431885 (by decide +kernel)

def witness199 : List (Row 7) := [(1,![5757,3075,3397,4845,-5626,8474,5736]), (1,![-7870,-8020,364,-4788,-7507,3629,-1581]), (1,![1039,-3714,6163,-4793,3255,2449,-8035]), (1,![-1955,3524,-7094,-5533,1174,3001,156])]

theorem check199_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,10,11,12,13,14,15,17,24,57,71,72]) witness199 := by
  decide +kernel

def rows199_0 : PaidTree.Certified ledger witness199 :=
  PaidTree.certify check199_0

def face199 : Ticket ledger :=
  PaidTree.finishCover rows199_0 7083693839492560649359 (by decide +kernel)

def witness200 : List (Row 7) := [(1,![-6741,-8463,3155,-8374,-3046,2355,-7232]), (1,![-1228,3441,-7107,-4555,1866,1437,-730]), (1,![-4558,-3828,-789,-2099,2352,-3750,-3873]), (1,![-5680,-1366,-6237,-2170,9038,-8849,-5670])]

theorem check200_0 :
    Thirteen.Loss.Test (select ledger ![2,3,7,8,9,10,11,12,13,14,15,17,24,25,51,55,61,74]) witness200 := by
  decide +kernel

def rows200_0 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_0

def face200 : Ticket ledger :=
  PaidTree.finishCover rows200_0 18891810055084677726092 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![141,2153,-2853,-4252,-295,4080,-1093]), (1,![-7561,-2550,-7244,-3640,1901,-4300,-2248]), (1,![-5720,-9401,5134,-7438,-4430,4634,-6381]), (1,![3174,676,3606,3651,-8755,6585,7281])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![2,3,7,9,10,11,12,13,14,15,17,20,24,25,51,55,74]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

def face201 : Ticket ledger :=
  PaidTree.finishCover rows201_0 18889504212075465080460 (by decide +kernel)

def witness202 : List (Row 7) := [(1,![7998,6776,4897,4768,-4378,7032,5490]), (1,![-5152,-5214,-2169,-6847,-7319,6264,-545]), (1,![-962,-4602,3863,1908,-254,-2339,-1050]), (1,![-2923,2385,-7508,5169,-5214,-2415,8273])]

theorem check202_0 :
    Thirteen.Loss.Test (select ledger ![2,3,7,8,9,10,11,12,13,14,15,17,20,24,55,63]) witness202 := by
  decide +kernel

def rows202_0 : PaidTree.Certified ledger witness202 :=
  PaidTree.certify check202_0

def face202 : Ticket ledger :=
  PaidTree.finishCover rows202_0 9259400833891762060 (by decide +kernel)

def witness206 : List (Row 7) := [(1,![5417,8244,-3356,8611,5029,-7770,4547]), (1,![1391,4681,-4414,880,1253,-730,1294]), (1,![-7980,-3177,-7543,-4969,8548,-6095,-8760]), (1,![2241,-102,3512,-597,-205,1388,-948])]

theorem check206_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,9,10,11,12,13,14,15,16,17,20,24,31,51,74,96]) witness206 := by
  decide +kernel

def rows206_0 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_0

theorem check206_1 :
    Thirteen.Loss.Test (select ledger ![97]) witness206 := by
  decide +kernel

def rows206_1 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_1

def face206 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows206_0 rows206_1) 237684506432261196061191962332 (by decide +kernel)

def witness341 : List (Row 7) := [(1,![-5983,-6530,1251,3886,2351,-6728,-257]), (1,![-1019,-6133,8356,-4598,-7954,7206,-647]), (1,![7476,3922,5282,4374,-2488,1660,4755]), (1,![2694,2085,828,6679,-4999,-169,8768])]

theorem check341_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,11,12,13,14,15,16,17,20,24,51,61,74,84]) witness341 := by
  decide +kernel

def rows341_0 : PaidTree.Certified ledger witness341 :=
  PaidTree.certify check341_0

def face341 : Ticket ledger :=
  PaidTree.finishCover rows341_0 19361704887860354421619644 (by decide +kernel)

def witness217 : List (Row 7) := [(1,![1497,4960,-4303,-1702,7420,130,-394]), (1,![9547,5265,6880,6351,148,4058,2901]), (1,![-1876,-3101,1996,3672,5281,-7474,-534]), (1,![1755,6168,-5490,6576,4125,-5255,9546])]

theorem check217_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,9,10,11,12,13,14,32,55,62,66,75]) witness217 := by
  decide +kernel

def rows217_0 : PaidTree.Certified ledger witness217 :=
  PaidTree.certify check217_0

def face217 : Ticket ledger :=
  PaidTree.finishCover rows217_0 37857366554071741267859 (by decide +kernel)

def witness233 : List (Row 7) := [(1,![-4304,-4411,572,-2315,4385,-4582,-7100]), (1,![-7747,-7296,-768,-1242,-2777,-4494,-1395]), (1,![-213,5094,-7918,2501,8471,-6296,3024]), (1,![-4626,-1163,-6030,-9318,-1130,4376,-6203])]

theorem check233_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,10,11,12,13,14,15,16,17,22,29,32,33,36,42,51]) witness233 := by
  decide +kernel

def rows233_0 : PaidTree.Certified ledger witness233 :=
  PaidTree.certify check233_0

theorem check233_1 :
    Thirteen.Loss.Test (select ledger ![54,55,61,62,64,65,66,68,69,72,75,76,85]) witness233 := by
  decide +kernel

def rows233_1 : PaidTree.Certified ledger witness233 :=
  PaidTree.certify check233_1

def face233 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows233_0 rows233_1) 38804706934492431921708466 (by decide +kernel)

def witness239 : List (Row 7) := [(1,![-8192,-4429,-5065,-4744,-1549,-2784,-2028]), (1,![5270,8140,-3832,4983,844,877,9181]), (1,![-2166,2354,-6066,1755,9838,-7525,1201]), (1,![636,-2927,4780,7040,-291,-5903,3183])]

theorem check239_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,8,10,11,12,13,14,32,33,42,51,55,62,64,65,68,75]) witness239 := by
  decide +kernel

def rows239_0 : PaidTree.Certified ledger witness239 :=
  PaidTree.certify check239_0

def face239 : Ticket ledger :=
  PaidTree.finishCover rows239_0 38134069971383834672561 (by decide +kernel)

def witness232 : List (Row 7) := [(1,![-3296,1974,-7240,1500,4918,-7055,2990]), (1,![-4289,-1428,-5221,-1871,-8661,2577,4674]), (1,![521,-2278,4455,7134,587,-6013,2568]), (1,![8393,9426,-674,6583,657,2723,7912])]

theorem check232_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,10,11,12,13,14,17,32,54,55,75,76]) witness232 := by
  decide +kernel

def rows232_0 : PaidTree.Certified ledger witness232 :=
  PaidTree.certify check232_0

def face232 : Ticket ledger :=
  PaidTree.finishCover rows232_0 113336849632071308705171 (by decide +kernel)

def witness236 : List (Row 7) := [(1,![-3459,-4730,2491,-6903,-4904,5502,-7656]), (1,![-1231,-5942,7079,4658,1665,-7022,-1612]), (1,![-7104,-6463,362,-3542,-2670,-1757,-4341]), (1,![6003,725,6598,4252,-8126,4160,4463])]

theorem check236_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,8,10,11,12,13,14,16,17,22,24,29,32,33,34,36,51]) witness236 := by
  decide +kernel

def rows236_0 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_0

theorem check236_1 :
    Thirteen.Loss.Test (select ledger ![55,61,62,66,72,77,78,85]) witness236 := by
  decide +kernel

def rows236_1 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_1

def face236 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows236_0 rows236_1) 39143776519292507830582705 (by decide +kernel)

def witness240 : List (Row 7) := [(1,![3189,-2645,8671,4577,-5977,1304,1994]), (1,![-6154,-5030,-1162,605,6159,-9176,-3576]), (1,![-567,2425,-4539,-1535,-421,1382,1906]), (1,![-7184,-7861,1684,-8735,-5113,3489,-8921])]

theorem check240_0 :
    Thirteen.Loss.Test (select ledger ![0,4,7,8,10,11,12,13,14,15,51,61,62,64,68,75]) witness240 := by
  decide +kernel

def rows240_0 : PaidTree.Certified ledger witness240 :=
  PaidTree.certify check240_0

def face240 : Ticket ledger :=
  PaidTree.finishCover rows240_0 38099446293037678919057 (by decide +kernel)

def witness241 : List (Row 7) := [(1,![7197,3971,5181,5994,4096,-1298,1373]), (1,![4981,8972,-5965,6238,3616,-2569,8705]), (1,![-4275,-1431,-3429,846,6268,-9439,-1743]), (1,![-2260,1288,-5079,-4942,5553,-1613,-4390])]

theorem check241_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,10,11,12,13,14,15,51,61,62,64,68,75]) witness241 := by
  decide +kernel

def rows241_0 : PaidTree.Certified ledger witness241 :=
  PaidTree.certify check241_0

def face241 : Ticket ledger :=
  PaidTree.finishCover rows241_0 38099446293037678918803 (by decide +kernel)

def witness242 : List (Row 7) := [(1,![-4856,-839,-7522,-6956,-6253,4971,1698]), (1,![-7625,-6781,-1587,-3976,1911,-7174,-6087]), (1,![-864,2965,-5462,-1241,7130,-4686,-1103]), (1,![-4185,-6671,3324,-5852,-2527,1355,-7670])]

theorem check242_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,10,11,12,13,14,15,54,61,62,68,69,75]) witness242 := by
  decide +kernel

def rows242_0 : PaidTree.Certified ledger witness242 :=
  PaidTree.certify check242_0

def face242 : Ticket ledger :=
  PaidTree.finishCover rows242_0 38671311121921370815891 (by decide +kernel)

def witness244 : List (Row 7) := [(1,![-3157,60,-4874,-3281,-4187,1847,1836]), (1,![-9446,-7552,-3218,-5647,1382,-5721,-6365]), (1,![752,6553,-8083,2113,8864,-4535,4742]), (1,![-464,-57,-726,-7271,-1401,6578,-5798])]

theorem check244_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,10,11,12,13,14,33,51,62,65,68,75,79]) witness244 := by
  decide +kernel

def rows244_0 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_0

def face244 : Ticket ledger :=
  PaidTree.finishCover rows244_0 642578497001425352031635 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![6740,575,7146,3055,-2574,7294,-1631]), (1,![-1453,4165,-6526,-4576,7306,-1512,-278]), (1,![-5274,-7439,2502,-7857,-207,3212,-9494]), (1,![-4962,-5193,253,2825,-6319,-5845,2666])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,11,12,13,14,15,40,42,51,54,55,75,77]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 188894715615278708883371 (by decide +kernel)

def witness276 : List (Row 7) := [(1,![4727,8419,-4049,-539,2168,5875,3470]), (1,![1078,5005,-4089,4911,3419,-7326,5633]), (1,![7694,1569,7261,8185,-2885,2949,3151]), (1,![-4155,-1257,-3760,2928,-8676,-1759,6803])]

theorem check276_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,9,10,11,12,13,14,15,22,34,40,42,54,55,62,66]) witness276 := by
  decide +kernel

def rows276_0 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_0

theorem check276_1 :
    Thirteen.Loss.Test (select ledger ![75,77,83]) witness276 := by
  decide +kernel

def rows276_1 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_1

def face276 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows276_0 rows276_1) 9860379668942842742505355 (by decide +kernel)

def witness312 : List (Row 7) := [(1,![-5534,-443,-6567,1136,-1186,-6817,3659]), (1,![-147,3345,-4786,323,-5951,6290,6181]), (1,![5924,9117,-3604,3546,6998,-3595,3005]), (1,![5851,2340,4578,9274,-3767,1012,6273])]

theorem check312_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,10,11,12,13,14,15,17,22,42,54,55,61,62,75,77,80]) witness312 := by
  decide +kernel

def rows312_0 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_0

def face312 : Ticket ledger :=
  PaidTree.finishCover rows312_0 1397827450506036203682955 (by decide +kernel)

def witness286 : List (Row 7) := [(1,![8526,7793,-248,7318,3890,-3145,6232]), (1,![3077,-2663,6402,5264,-8380,3634,3840]), (1,![1394,-4693,7674,1006,3035,-3347,-5820]), (1,![3984,3184,191,-4207,2327,8104,-3540])]

theorem check286_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,10,11,12,13,14,17,18,20,22,24,25,27,32,33,34]) witness286 := by
  decide +kernel

def rows286_0 : PaidTree.Certified ledger witness286 :=
  PaidTree.certify check286_0

theorem check286_1 :
    Thirteen.Loss.Test (select ledger ![40,41,50,51,54,55,61,66,70,76,77,81,82,86,87,88,89,90,91,93]) witness286 := by
  decide +kernel

def rows286_1 : PaidTree.Certified ledger witness286 :=
  PaidTree.certify check286_1

theorem check286_2 :
    Thirteen.Loss.Test (select ledger ![94,95]) witness286 := by
  decide +kernel

def rows286_2 : PaidTree.Certified ledger witness286 :=
  PaidTree.certify check286_2

def face286 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows286_0 (PaidTree.union rows286_1 rows286_2)) 74206512589918209990286802091 (by decide +kernel)

def witness311 : List (Row 7) := [(1,![-621,-1114,736,-3307,-7770,8193,659]), (1,![-2844,-1115,-1869,3891,-3097,-4603,4939]), (1,![-8109,-9541,3086,-5420,-219,-3162,-8336]), (1,![5075,-2542,9296,6673,-5475,1295,2379])]

theorem check311_0 :
    Thirteen.Loss.Test (select ledger ![0,3,7,8,10,11,12,13,14,15,17,22,51,54,55,61,62,75,77,83]) witness311 := by
  decide +kernel

def rows311_0 : PaidTree.Certified ledger witness311 :=
  PaidTree.certify check311_0

def face311 : Ticket ledger :=
  PaidTree.finishCover rows311_0 9860308190055842193800585 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![-1085,-1501,89,5734,-8229,555,6470]), (1,![4221,8882,-6319,6521,2217,-1893,7571]), (1,![-7615,-3989,-5626,0,2262,-9475,-155]), (1,![4795,1708,5328,4956,4715,-2513,-875])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,9,11,12,13,14,15,17,22,32,54,55,75,77]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

def face275 : Ticket ledger :=
  PaidTree.finishCover rows275_0 188894713357985636350859 (by decide +kernel)

def witness277 : List (Row 7) := [(1,![-2378,-4928,1855,-3823,-7332,8408,-1124]), (1,![-6985,-847,-8487,723,-5899,-4365,5871]), (1,![-192,4234,-4905,-3191,1602,2028,691]), (1,![6745,7553,668,8640,-2976,2473,7986])]

theorem check277_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,9,10,11,12,13,14,17,22,32,34,55,75]) witness277 := by
  decide +kernel

def rows277_0 : PaidTree.Certified ledger witness277 :=
  PaidTree.certify check277_0

def face277 : Ticket ledger :=
  PaidTree.finishCover rows277_0 37778967891775659867787 (by decide +kernel)

def witness279 : List (Row 7) := [(1,![4486,1885,3329,139,7419,546,-3927]), (1,![4386,4571,-564,-4120,1791,9406,-2268]), (1,![-5459,2138,-8764,-6398,6207,-3102,-1060]), (1,![5552,8424,-3432,6485,1791,-1262,8848])]

theorem check279_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,10,11,12,13,14,15,22,41,42,50,51,77]) witness279 := by
  decide +kernel

def rows279_0 : PaidTree.Certified ledger witness279 :=
  PaidTree.certify check279_0

def face279 : Ticket ledger :=
  PaidTree.finishCover rows279_0 151115730836125441392043 (by decide +kernel)

def witness280 : List (Row 7) := [(1,![2228,-5503,9176,1517,-467,559,-5676]), (1,![-6877,-4128,-2597,-736,1882,-9177,-807]), (1,![-3495,-5704,2557,2823,-9807,-1018,2732]), (1,![5959,4486,1583,9443,-208,-3798,7724])]

theorem check280_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,10,11,12,13,14,22,34,40,41,42,51,54,67,77]) witness280 := by
  decide +kernel

def rows280_0 : PaidTree.Certified ledger witness280 :=
  PaidTree.certify check280_0

def face280 : Ticket ledger :=
  PaidTree.finishCover rows280_0 151263321678330411908523 (by decide +kernel)

def witness281 : List (Row 7) := [(1,![-4923,-8505,5501,2555,-4396,-5218,-1514]), (1,![8528,3113,6544,5808,1568,2098,1200]), (1,![1066,-2081,3960,-1801,-8358,7633,-30]), (1,![-1372,-3691,3350,-7515,2887,3177,-9811])]

theorem check281_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,11,12,13,14,22,32,40,42,51,67,77]) witness281 := by
  decide +kernel

def rows281_0 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_0

def face281 : Ticket ledger :=
  PaidTree.finishCover rows281_0 151263303661719994268067 (by decide +kernel)

def witness283 : List (Row 7) := [(1,![-1744,1012,-3665,3486,-5425,-1758,7436]), (1,![2478,6206,-5257,-3753,1474,6668,921]), (1,![-5354,934,-7673,-3626,6704,-6446,-1094]), (1,![-7882,-7718,160,-7783,-4841,3297,-6530])]

theorem check283_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,10,11,12,13,14,22,32,40,42,51,67,77]) witness283 := by
  decide +kernel

def rows283_0 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_0

def face283 : Ticket ledger :=
  PaidTree.finishCover rows283_0 151263303661719994268835 (by decide +kernel)

def witness284 : List (Row 7) := [(1,![2418,4259,-2514,-4357,-1671,8082,-641]), (1,![-7923,-8591,317,-7351,-4390,600,-7078]), (1,![85,-1710,1922,5027,-8325,-1116,5373]), (1,![-5599,2261,-9480,-1296,2934,-5749,4538])]

theorem check284_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,10,11,12,13,14,22,32,42,51,67,77]) witness284 := by
  decide +kernel

def rows284_0 : PaidTree.Certified ledger witness284 :=
  PaidTree.certify check284_0

def face284 : Ticket ledger :=
  PaidTree.finishCover rows284_0 151263303660620482641315 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![4762,2086,2562,1752,-6549,6697,2570]), (1,![-341,-4754,5394,7583,-5067,-6569,3753]), (1,![-217,6066,-7444,2995,926,-3409,8576]), (1,![-8783,-6019,-2985,-5518,-5528,-596,-2395])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,10,11,12,14,18,22,32,34,40,41,43,51,54,70,77]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

theorem check287_1 :
    Thirteen.Loss.Test (select ledger ![90]) witness287 := by
  decide +kernel

def rows287_1 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_1

def face287 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows287_0 rows287_1) 1238092335624731135387655587 (by decide +kernel)

def witness290 : List (Row 7) := [(1,![-2204,-2047,-240,-671,-8866,7036,3547]), (1,![1908,-5319,9373,-128,-2741,4135,-4470]), (1,![-1306,1362,-3450,-8035,3636,4753,-5476]), (1,![9475,8102,409,5911,803,3282,6118])]

theorem check290_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,11,12,13,14,15,17,22,32,51,54,61,77]) witness290 := by
  decide +kernel

def rows290_0 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_0

def face290 : Ticket ledger :=
  PaidTree.finishCover rows290_0 151118053561040483055755 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-77,1982,-2129,-7016,8969,884,-6644]), (1,![309,-7067,9050,-73,-891,724,-6677]), (1,![-191,-176,-664,-4598,-3529,8930,-1739]), (1,![9992,6788,3620,5441,2509,4350,2869])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,10,11,12,13,14,22,27,40,54,66,77]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 151189532443621644598667 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![-1779,2376,-5129,-8865,3607,5811,-4619]), (1,![-891,-4467,4767,-1909,6599,-3991,-7604]), (1,![3051,7211,-4633,3187,6076,-4054,4525]), (1,![9312,4731,5430,2756,2549,5817,-583])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,10,11,12,14,22,27,32,40,43,54,66,77,81,82]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

def face292 : Ticket ledger :=
  PaidTree.finishCover rows292_0 7404744450140197080817027 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![-1061,-7081,8682,-1560,128,-357,-6711]), (1,![-3750,-2820,-2439,-5960,-8518,7478,419]), (1,![5501,3417,3047,7755,-4359,2080,7138]), (1,![-7385,-5497,-3061,1375,-2901,-6294,1953])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,11,12,13,14,17,27,32,33,54,61,66,77,81,82]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

def face296 : Ticket ledger :=
  PaidTree.finishCover rows296_0 7404746755973319275739523 (by decide +kernel)

def witness297 : List (Row 7) := [(1,![450,-5966,8951,3403,-1806,-2074,-2681]), (1,![3553,827,3476,-4769,-129,8007,-5160]), (1,![7664,6816,1093,6969,-2933,3518,8064]), (1,![-5331,-4152,-2564,-4133,-9386,4380,1070])]

theorem check297_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,10,11,12,13,14,17,32,54,61,66,77,81,82]) witness297 := by
  decide +kernel

def rows297_0 : PaidTree.Certified ledger witness297 :=
  PaidTree.certify check297_0

def face297 : Ticket ledger :=
  PaidTree.finishCover rows297_0 7404746755973310551588227 (by decide +kernel)

def witness298 : List (Row 7) := [(1,![1664,1997,-408,7990,-5421,-959,8242]), (1,![-1016,2116,-4823,-3802,-6645,8067,3452]), (1,![5130,-1242,8744,1156,-1270,5586,-2716]), (1,![-8358,-9485,324,-4512,-4982,-1665,-3572])]

theorem check298_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,10,11,12,13,14,17,27,33,54,61,66,77,81,82]) witness298 := by
  decide +kernel

def rows298_0 : PaidTree.Certified ledger witness298 :=
  PaidTree.certify check298_0

def face298 : Ticket ledger :=
  PaidTree.finishCover rows298_0 7404746755973314980773251 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
