import QubitMeasurements.Seven.TenJoint3602Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness166 : List (Row 7) := [(1,![-3301,876,-388,5264,-2157,-7390,3714]), (1,![5909,6569,-4146,4764,749,-2954,8914]), (1,![3505,4188,7335,-4881,-8831,-5813,2477]), (1,![-6471,6206,-5370,-5074,-4097,-1689,771])]

theorem check166_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,7,11,12,13,14,15,20,32,37,51,52,54,57,59,62]) witness166 := by
  decide +kernel

def rows166_0 : PaidTree.Certified ledger witness166 :=
  PaidTree.certify check166_0

theorem check166_1 :
    Thirteen.Loss.Test (select ledger ![64,66,69]) witness166 := by
  decide +kernel

def rows166_1 : PaidTree.Certified ledger witness166 :=
  PaidTree.certify check166_1

def face166 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows166_0 rows166_1) 687886562625745647799 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![-2630,-6999,-4718,6164,9629,6133,-5525]), (1,![-8045,929,-6952,4736,478,-4369,875]), (1,![4776,-885,2108,-6095,2327,6576,-2867]), (1,![-2350,-7025,4995,-1550,-1271,-172,-7777])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,9,10,11,12,13,14,15,16,18,51,61]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 2308094809027772039 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![-1157,-1704,6227,-81,-6394,-6247,-1030]), (1,![-1333,8973,-2587,-475,-6234,-7246,8758]), (1,![2203,2710,-445,2618,-355,-1420,4577]), (1,![-9592,-3034,-7370,9638,4484,-2538,-1125])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,7,10,11,12,13,14,15,16,18,51,61]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

def face168 : Ticket ledger :=
  PaidTree.finishCover rows168_0 2308094809027771559 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![-6334,-2288,-411,1023,-4024,-7107,-3239]), (1,![-4127,-7118,-5818,8653,7919,3398,-5549]), (1,![3820,-6639,8007,-4831,-3346,1356,-7621]), (1,![5313,26,1357,-851,3142,6006,784])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,9,10,11,12,13,14,15,16,20,51,61,68,69]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 887751810347087036079 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![4565,-2511,9300,-5561,-1372,3937,-3361]), (1,![4915,7922,1003,2517,-4274,-7075,9173]), (1,![-3142,5550,-2069,-7111,-5538,-934,-463]), (1,![6717,-329,-2865,3487,7011,5792,2079])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,11,12,13,14,15,20,31,37,50,51,52,55,57,58]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

theorem check175_1 :
    Thirteen.Loss.Test (select ledger ![60,64,65,66,67,69,73,77,80]) witness175 := by
  decide +kernel

def rows175_1 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_1

def face175 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows175_0 rows175_1) 1370354906180966249724063 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![-5551,-2797,-3975,5067,1387,-2708,-1649]), (1,![6421,4692,5898,-2809,-4320,326,4622]), (1,![-562,-6901,6827,-3969,-6840,-3520,-6419]), (1,![-5255,4746,-1668,7117,-5711,-8953,5891])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,9,10,11,12,13,14,15,16,20,50,51,55,56,65]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

theorem check176_1 :
    Thirteen.Loss.Test (select ledger ![68,69]) witness176 := by
  decide +kernel

def rows176_1 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_1

def face176 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows176_0 rows176_1) 922448667776256179899 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![4986,-1138,9368,-3588,-5112,-2087,49]), (1,![2174,9852,-2646,2269,-3155,-4920,8351]), (1,![2458,354,1279,8170,98,-4599,5198]), (1,![8022,-1224,-1891,3899,7993,7090,1793])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,11,12,13,14,15,16,20,51,52]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

def face178 : Ticket ledger :=
  PaidTree.finishCover rows178_0 6755399442233531 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![-996,-6025,-4890,5341,8713,5528,-3424]), (1,![8327,2244,3433,-5645,1768,7778,-861]), (1,![-4839,-6382,48,3195,-206,-2957,-5108]), (1,![-2499,4232,-8017,5420,4571,-426,7837])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,9,11,12,13,14,16,18,20,51]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

def face187 : Ticket ledger :=
  PaidTree.finishCover rows187_0 2251799815092911 (by decide +kernel)

def witness191 : List (Row 7) := [(1,![4729,8160,-310,691,-5955,-6892,9829]), (1,![4588,-5241,5944,3599,2506,3310,-1229]), (1,![-6486,2433,-5972,4091,-700,-5825,-527]), (1,![3808,88,5375,-8355,-7600,-2758,1261])]

theorem check191_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,9,10,11,12,13,14,15,16,30,50,68]) witness191 := by
  decide +kernel

def rows191_0 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_0

def face191 : Ticket ledger :=
  PaidTree.finishCover rows191_0 295149031080333540999 (by decide +kernel)

def witness193 : List (Row 7) := [(1,![6241,-1406,5616,-5207,-2287,2251,737]), (1,![-7027,-4686,-3033,-5586,4165,6488,-8521]), (1,![-2981,8719,-6056,-427,-2867,-4878,5175]), (1,![-1662,114,-4750,6440,8318,5388,-214])]

theorem check193_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,10,11,12,13,14,15,16,30,32,51,54,59]) witness193 := by
  decide +kernel

def rows193_0 : PaidTree.Certified ledger witness193 :=
  PaidTree.certify check193_0

def face193 : Ticket ledger :=
  PaidTree.finishCover rows193_0 596726955995430067 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![805,6929,-1815,-8641,-5946,-535,2321]), (1,![-6058,4173,-3497,1349,-6310,-8445,3650]), (1,![3687,5763,-3790,4141,50,-2630,7867]), (1,![7003,1159,8372,2519,-4981,-4632,4402])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,11,12,13,14,15,37,51,54,58,64,69]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

def face203 : Ticket ledger :=
  PaidTree.finishCover rows203_0 609051051144329099413 (by decide +kernel)

def witness218 : List (Row 7) := [(1,![-879,-8861,2830,-1477,5308,8092,-8293]), (1,![-9642,-412,-5941,-1913,-2741,-3471,-4624]), (1,![-2460,3110,-6661,5487,1571,-3034,3108]), (1,![-442,3409,3507,-8002,-7863,-3639,412])]

theorem check218_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,11,12,13,14,15,16,31,32,37,50,51,55,60,65]) witness218 := by
  decide +kernel

def rows218_0 : PaidTree.Certified ledger witness218 :=
  PaidTree.certify check218_0

theorem check218_1 :
    Thirteen.Loss.Test (select ledger ![73,77,80]) witness218 := by
  decide +kernel

def rows218_1 : PaidTree.Certified ledger witness218 :=
  PaidTree.certify check218_1

def face218 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows218_0 rows218_1) 1369524365848489758947983 (by decide +kernel)

def witness219 : List (Row 7) := [(1,![4844,-4455,5396,467,4151,6474,-551]), (1,![6905,540,3092,4046,5278,5010,4775]), (1,![-266,8267,-6593,7333,1880,-4432,6806]), (1,![-5364,-3390,-4223,5442,7166,3649,-5527])]

theorem check219_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,9,11,12,13,14,15,16,30,32,50,51]) witness219 := by
  decide +kernel

def rows219_0 : PaidTree.Certified ledger witness219 :=
  PaidTree.certify check219_0

def face219 : Ticket ledger :=
  PaidTree.finishCover rows219_0 3377705089366667 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![7437,-3946,6364,3914,-2176,2077,2897]), (1,![-3728,4939,-7683,5090,6121,814,5128]), (1,![5478,-6227,-579,4804,7523,9337,-68]), (1,![-872,-4609,330,-5973,1085,2798,-8080])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,9,10,11,12,13,14,15,16,18,21,30]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

def face226 : Ticket ledger :=
  PaidTree.finishCover rows226_0 1076231787 (by decide +kernel)

def witness228 : List (Row 7) := [(1,![7387,338,6139,-1080,-5402,-7312,4698]), (1,![-6707,1733,-3565,-6118,-2192,5313,-4586]), (1,![-228,-7041,6934,-4963,-3315,2155,-6490]), (1,![-605,-6877,1229,6063,7417,3695,-3843])]

theorem check228_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,10,11,12,13,14,15,26,30]) witness228 := by
  decide +kernel

def rows228_0 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_0

def face228 : Ticket ledger :=
  PaidTree.finishCover rows228_0 1140915703 (by decide +kernel)

def witness231 : List (Row 7) := [(1,![4149,1578,-2007,8294,4767,944,5016]), (1,![4398,-7800,2523,4468,7841,9012,-3061]), (1,![247,5394,-6195,3326,2615,1060,3776]), (1,![7960,2750,7155,402,-2988,-4092,7155])]

theorem check231_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,11,12,13,14,15,16,31,53,63]) witness231 := by
  decide +kernel

def rows231_0 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_0

def face231 : Ticket ledger :=
  PaidTree.finishCover rows231_0 9232379238257129966 (by decide +kernel)

def witness264 : List (Row 7) := [(1,![-4843,-1411,-182,-5560,-3382,-2590,-5227]), (1,![-1610,6972,-2489,-7289,-7726,-8926,2663]), (1,![-4705,5855,-9421,3630,4986,2378,1606]), (1,![-7197,-3887,-2235,-1662,1997,2819,-7937])]

theorem check264_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,8,11,12,13,14,15,16,20,30,31,63,75]) witness264 := by
  decide +kernel

def rows264_0 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_0

def face264 : Ticket ledger :=
  PaidTree.finishCover rows264_0 37788155234997238888935 (by decide +kernel)

def witness236 : List (Row 7) := [(1,![5539,4650,-2720,8121,1770,-6064,9097]), (1,![-5654,1898,3589,-4210,-7701,-6510,-922]), (1,![6066,-1433,8710,-838,-391,491,1202]), (1,![732,-8526,1958,3950,6114,4536,-3864])]

theorem check236_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,11,12,13,14,15,31,51,66,73,80]) witness236 := by
  decide +kernel

def rows236_0 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_0

def face236 : Ticket ledger :=
  PaidTree.finishCover rows236_0 1218444341808465264572639 (by decide +kernel)

def witness246 : List (Row 7) := [(1,![-9367,-3395,-2507,-677,-755,-1464,-4576]), (1,![-3162,2055,6653,-8716,-8039,-1320,-4067]), (1,![610,-7127,1361,-2395,5885,9040,-7816]), (1,![-1363,-5783,6898,4221,-380,-3791,-1185])]

theorem check246_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,11,12,13,14,17,51,66,71,74,78]) witness246 := by
  decide +kernel

def rows246_0 : PaidTree.Certified ledger witness246 :=
  PaidTree.certify check246_0

def face246 : Ticket ledger :=
  PaidTree.finishCover rows246_0 323555893304665349191935 (by decide +kernel)

def witness239 : List (Row 7) := [(1,![-376,6073,-6360,6069,813,-4332,7635]), (1,![-9700,2440,-4877,-6534,-2048,1077,-3545]), (1,![-1765,4246,-3210,608,-1368,-2754,3328]), (1,![-1625,-6254,-5044,4482,9657,8513,-4248])]

theorem check239_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,11,12,13,14,15,17,22,51,53,71,76,78]) witness239 := by
  decide +kernel

def rows239_0 : PaidTree.Certified ledger witness239 :=
  PaidTree.certify check239_0

def face239 : Ticket ledger :=
  PaidTree.finishCover rows239_0 380150513130005512517751 (by decide +kernel)

def witness241 : List (Row 7) := [(1,![5476,-3627,5860,-1920,1839,4696,-2119]), (1,![1561,-3781,-5651,8068,8980,4560,328]), (1,![-1364,-8493,3266,-3584,3459,7557,-8813]), (1,![-8106,627,-4801,-4285,-1999,168,-4210])]

theorem check241_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,11,12,13,14,15,17,51,53,71,76,78]) witness241 := by
  decide +kernel

def rows241_0 : PaidTree.Certified ledger witness241 :=
  PaidTree.certify check241_0

def face241 : Ticket ledger :=
  PaidTree.finishCover rows241_0 380150513130005508323423 (by decide +kernel)

def witness243 : List (Row 7) := [(1,![-4351,2093,-1149,5016,-3293,-8658,5154]), (1,![-8783,-3030,-1432,-4827,-678,1939,-7114]), (1,![-1276,7176,3397,-7158,-9059,-4217,1124]), (1,![1510,5909,-9223,529,2571,1862,4641])]

theorem check243_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,11,12,13,14,22,24,29,40,76,78]) witness243 := by
  decide +kernel

def rows243_0 : PaidTree.Certified ledger witness243 :=
  PaidTree.certify check243_0

def face243 : Ticket ledger :=
  PaidTree.finishCover rows243_0 377789318630671686596863 (by decide +kernel)

def witness244 : List (Row 7) := [(1,![7646,-175,-4426,3473,7779,6509,2402]), (1,![-3640,-9446,-1082,4088,6243,3292,-5551]), (1,![4067,803,3119,7346,-345,-5736,6719]), (1,![3424,-3173,8336,-4152,-610,3725,-4271])]

theorem check244_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,11,12,13,14,17,22,29,76]) witness244 := by
  decide +kernel

def rows244_0 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_0

def face244 : Ticket ledger :=
  PaidTree.finishCover rows244_0 75557863725914864646398 (by decide +kernel)

def witness245 : List (Row 7) := [(1,![4267,-843,3476,-5881,93,5952,-3895]), (1,![4207,-2838,-5508,6855,9149,5531,1782]), (1,![-5852,-8129,277,-2226,3998,5781,-9022]), (1,![5461,-5014,7582,3666,528,-742,-493])]

theorem check245_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,11,12,13,14,17,22,71,74,76,78]) witness245 := by
  decide +kernel

def rows245_0 : PaidTree.Certified ledger witness245 :=
  PaidTree.certify check245_0

def face245 : Ticket ledger :=
  PaidTree.finishCover rows245_0 399039967802485024913527 (by decide +kernel)

def witness248 : List (Row 7) := [(1,![-4201,-4506,-5115,-4880,5877,8401,-8926]), (1,![-5551,1781,1756,-2730,-6387,-4862,-559]), (1,![1990,-8723,8387,7476,2999,-1212,-2297]), (1,![-6896,-648,629,-3580,-3955,-2071,-3837])]

theorem check248_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,11,12,13,14,15,17,22,29,71,76]) witness248 := by
  decide +kernel

def rows248_0 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_0

def face248 : Ticket ledger :=
  PaidTree.finishCover rows248_0 77919046967349687285884 (by decide +kernel)

def witness250 : List (Row 7) := [(1,![1900,8877,-5640,2258,-2249,-4760,8376]), (1,![41,-1004,-1247,-5828,1980,6968,-4846]), (1,![-4189,-3300,-8090,5064,6344,2185,-1063]), (1,![-8878,3046,-1076,-5939,-7125,-4898,-2282])]

theorem check250_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,11,12,13,14,17,71,74,76,78]) witness250 := by
  decide +kernel

def rows250_0 : PaidTree.Certified ledger witness250 :=
  PaidTree.certify check250_0

def face250 : Ticket ledger :=
  PaidTree.finishCover rows250_0 399039967802485020719199 (by decide +kernel)

def witness253 : List (Row 7) := [(1,![6552,3499,9670,-4644,-3695,422,2835]), (1,![-4706,5207,582,-3739,-7822,-6643,999]), (1,![-1485,-7709,1801,-5782,2699,7325,-8769]), (1,![-5719,1090,-1698,-5568,-4226,-1420,-3748])]

theorem check253_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,11,12,13,14,16,22,24,31,40,70,78,79]) witness253 := by
  decide +kernel

def rows253_0 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_0

def face253 : Ticket ledger :=
  PaidTree.finishCover rows253_0 907874956332790972512478 (by decide +kernel)

def witness265 : List (Row 7) := [(1,![-8912,1440,-1568,-9233,-6549,-846,-5539]), (1,![-4357,-1652,-5618,2084,4634,5582,-3596]), (1,![419,9337,-4114,233,-4161,-7374,7401]), (1,![1180,-2828,7003,-3214,-4278,-3706,-1260])]

theorem check265_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,11,12,13,14,15,20,31,73,75]) witness265 := by
  decide +kernel

def rows265_0 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_0

def face265 : Ticket ledger :=
  PaidTree.finishCover rows265_0 47223664828698600732903 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![3284,-9299,7509,-873,2236,4184,-4435]), (1,![7624,3233,5241,3653,-2890,-8037,7926]), (1,![-4085,1125,2436,-6842,-7328,-3726,-2173]), (1,![3793,1335,-3194,6250,5739,2000,3572])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,11,12,13,14,15,20,31,73,75]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

def face267 : Ticket ledger :=
  PaidTree.finishCover rows267_0 47223664828698600732915 (by decide +kernel)

def witness268 : List (Row 7) := [(1,![-784,1871,4655,-8525,-9083,-4639,-908]), (1,![97,9821,-4588,4734,-4058,-8823,8902]), (1,![-681,44,-547,629,30,-617,50]), (1,![-9944,-138,-7547,-2121,1002,-492,-4462])]

theorem check268_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,11,12,13,14,15,16,31,51,55,73,77,80]) witness268 := by
  decide +kernel

def rows268_0 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_0

def face268 : Ticket ledger :=
  PaidTree.finishCover rows268_0 1369486318312796092233939 (by decide +kernel)

def witness270 : List (Row 7) := [(1,![-1437,3015,-7604,7204,4814,-829,4142]), (1,![5349,-6206,5480,2042,4551,7355,-2522]), (1,![-4433,-7173,-2718,1861,7119,6694,-6857]), (1,![7046,961,2177,6360,2327,624,5426])]

theorem check270_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,11,12,13,14,15,16,31,51,73,80]) witness270 := by
  decide +kernel

def rows270_0 : PaidTree.Certified ledger witness270 :=
  PaidTree.certify check270_0

def face270 : Ticket ledger :=
  PaidTree.finishCover rows270_0 1218370554832170426431687 (by decide +kernel)

def witness271 : List (Row 7) := [(1,![-3449,5965,667,-3972,-7248,-6428,1969]), (1,![-4413,1623,-8873,4336,4975,804,1239]), (1,![-2068,7764,-4101,2919,-3128,-7597,7382]), (1,![8021,-1220,1995,7542,3593,-550,6331])]

theorem check271_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,11,12,13,14,15,16,31,51,73,80]) witness271 := by
  decide +kernel

def rows271_0 : PaidTree.Certified ledger witness271 :=
  PaidTree.certify check271_0

def face271 : Ticket ledger :=
  PaidTree.finishCover rows271_0 1218370554832170426431575 (by decide +kernel)

def witness274 : List (Row 7) := [(1,![5171,-3834,7871,-2921,-720,5576,-4223]), (1,![4880,-1275,1175,7310,2503,665,3324]), (1,![1676,-1825,-6037,6160,8508,7434,1657]), (1,![-6828,-8962,-443,-267,4561,3631,-8267])]

theorem check274_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,11,12,13,14,15,16,20,51,72]) witness274 := by
  decide +kernel

def rows274_0 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_0

def face274 : Ticket ledger :=
  PaidTree.finishCover rows274_0 4722368734669460076775 (by decide +kernel)

def witness276 : List (Row 7) := [(1,![-8348,901,-3302,-1363,-3034,-4631,-1405]), (1,![-355,-9256,70,3856,7162,5867,-5297]), (1,![5256,2352,7709,1522,-5450,-5870,4515]), (1,![-1592,-2821,5445,-8997,-3126,3106,-7040])]

theorem check276_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,11,12,13,14,15,16,20,51,72]) witness276 := by
  decide +kernel

def rows276_0 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_0

def face276 : Ticket ledger :=
  PaidTree.finishCover rows276_0 4722368734669460076790 (by decide +kernel)

def witness277 : List (Row 7) := [(1,![4452,-4049,9220,-5050,-2959,2386,-5718]), (1,![1565,5780,-1058,-1500,-3100,-2562,3940]), (1,![-1863,7067,2530,-3342,-9020,-8975,3912]), (1,![8616,477,2730,7814,506,-2679,6038])]

theorem check277_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,11,12,13,14,15,16,20,51,72]) witness277 := by
  decide +kernel

def rows277_0 : PaidTree.Certified ledger witness277 :=
  PaidTree.certify check277_0

def face277 : Ticket ledger :=
  PaidTree.finishCover rows277_0 4722368734669460076663 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
