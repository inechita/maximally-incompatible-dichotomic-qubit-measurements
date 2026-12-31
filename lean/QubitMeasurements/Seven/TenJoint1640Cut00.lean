import QubitMeasurements.Seven.TenJoint1640Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-2684,770,-5193,-7176,6776,6308,1613]), (1,![-115,127,-2928,-6516,2881,6729,4044]), (1,![1840,8161,7614,-1150,-4890,3532,-3516]), (1,![9453,-5720,2535,2157,-4665,1544,8282])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,8,9,10,11,12,13,14,15,16,17,20,65]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 36893488147420413755 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![51,-7270,172,8342,-3524,-7386,7589]), (1,![2268,-3308,-70,2623,896,-511,4200]), (1,![4854,-5147,-4375,-1483,9009,4433,4518]), (1,![8441,3111,8988,4615,-2361,5049,2077])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,23]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![25,26,29,30,31,32,33,34,35,36,41,45,47,67,68,76,77,78,85,87]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

theorem check42_2 :
    Thirteen.Loss.Test (select ledger ![89,110,116,151]) witness42 := by
  decide +kernel

def rows42_2 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_2

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 (PaidTree.union rows42_1 rows42_2)) 2854495385496294586880690386411759070710005739 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![-2318,-2645,-7075,-7750,7742,4011,2947]), (1,![-3603,9481,1355,-4716,147,3802,-5338]), (1,![4238,1423,1912,-4127,-921,6591,4971]), (1,![-7972,-1007,-6665,-745,6257,-5097,-6164])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

theorem check55_1 :
    Thirteen.Loss.Test (select ledger ![23,26,27,31,34,35,36,37,38,41,45,46,48,51,56,59,65,67,68,69]) witness55 := by
  decide +kernel

def rows55_1 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_1

theorem check55_2 :
    Thirteen.Loss.Test (select ledger ![73,74,75,76,77,78,79,81,84,86,96,98,99,101,102,106,110,112,117,130]) witness55 := by
  decide +kernel

def rows55_2 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_2

def face55 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows55_0 (PaidTree.union rows55_1 rows55_2)) 1361302201319908598002498926880892125113 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![2196,-834,105,-2821,1174,3502,2239]), (1,![-3798,-231,1985,6150,-8459,-7578,-183]), (1,![-8599,5405,-4381,-1715,2605,-5469,-8197]), (1,![-2605,-8367,-8765,-7157,4498,597,5266])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,9,10,11,12,13,14,15,16,21,25]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 35782619 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-2655,6132,3477,797,-6218,-1158,-6819]), (1,![3827,-7355,399,5582,1087,-3009,4157]), (1,![-5682,-1686,-8917,-6688,5512,166,2871]), (1,![6781,2326,2863,-4842,5453,9463,5286])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,16,17,20,21,23,24]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

theorem check8_1 :
    Thirteen.Loss.Test (select ledger ![25,38,65,67,68,76,77,80,110]) witness8 := by
  decide +kernel

def rows8_1 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_1

def face8 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows8_0 rows8_1) 1298074216069785933271187615612923 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![8792,5943,5505,-2767,1793,8108,-300]), (1,![-2143,-1821,1490,1110,-7777,-2668,4589]), (1,![980,-7804,-5133,-996,3446,-264,7423]), (1,![-4137,-656,-6410,-9491,4939,5198,4871])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,23]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![28,38,41,65,66,67,68,71,76,77,82,83,84]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 34079511125953480152842227 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![1022,-7259,-7023,-2832,5610,433,6612]), (1,![-3457,-6258,-2641,8404,-3034,-9250,1757]), (1,![-9140,2030,-6277,-3615,7276,-2881,-6604]), (1,![1826,-1995,-2070,-2867,2526,2422,3081])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,10,11,12,13,14,15,17,20,21,24,38]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 274898025899 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-2786,1331,3931,6537,-6169,-4858,-2744]), (1,![4078,-8649,-1817,2239,-2253,-717,9134]), (1,![3979,-372,-2975,-6690,6713,5765,2136]), (1,![-7731,-4819,-8505,2728,3431,-6523,-2105])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,16,21,38,41,43,44]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

theorem check9_1 :
    Thirteen.Loss.Test (select ledger ![65]) witness9 := by
  decide +kernel

def rows9_1 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_1

def face9 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows9_0 rows9_1) 36893517009601560059 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![-3947,-3143,-4651,-1832,-862,-1758,1756]), (1,![4677,-2005,-3118,-8752,5811,9158,5633]), (1,![5440,6273,6737,1479,2373,3527,-3480]), (1,![5734,-6836,4820,4218,-7729,-731,7279])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,15,17,19,20,21,24,38]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

theorem check32_1 :
    Thirteen.Loss.Test (select ledger ![40,41,46,48,50,51,57,58,65,77,148,155,156,157,159,161,162,163,165]) witness32 := by
  decide +kernel

def rows32_1 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_1

def face32 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows32_0 rows32_1) 68279886430976297199798665501109266716991862538206 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-1938,-3849,3746,7790,-7639,-9877,3457]), (1,![-8244,3552,-3469,-5274,-998,-1035,-6282]), (1,![-3597,7363,4739,-1125,-5417,-912,-6628]), (1,![3904,4280,7167,3187,-3356,612,-2126])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,8,9,10,11,12,13,14,15,16,17,18,41,65,72,105]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 40564819212062600821110590668651 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![668,1597,736,-891,1395,1236,-869]), (1,![4711,7984,7291,-2333,3269,5915,-4300]), (1,![7264,-5622,5347,3739,-6599,918,5852]), (1,![-4955,1433,4204,8930,-6617,-7912,-6817])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,12,13,14,17,20,48,50,57,58,65]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 37327241086531436030 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![7338,475,3759,-4024,5449,8442,4593]), (1,![4256,-7683,-994,1517,-3409,-209,7075]), (1,![3975,-3560,5507,8725,-7379,-4952,-1456]), (1,![3493,5295,7384,2312,2050,2033,-5166])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,20,38,39,65,77]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 151152620940800700874750 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![3459,213,7007,7564,-8150,-4394,-1558]), (1,![260,-55,-2537,-4017,3529,3342,1850]), (1,![-5380,-1463,-1404,5151,-395,-7080,-4802]), (1,![7680,9888,6516,247,4574,4399,-8429])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,13,14,15,17,20,22,24,38,40]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

theorem check33_1 :
    Thirteen.Loss.Test (select ledger ![46,48,50,51,53,57,58,61,65,96,110,111,134,148,168,169,170]) witness33 := by
  decide +kernel

def rows33_1 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_1

def face33 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows33_0 rows33_1) 2619011290930679281288215418524402138623152137371638 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![5141,-5535,6804,8583,-7201,-6368,2903]), (1,![3730,412,5133,-1140,-5401,2325,6169]), (1,![1237,8298,5161,2591,-380,-1172,-6400]), (1,![-7621,-546,828,4274,-4336,-7255,-3537])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,8,9,10,11,12,13,14,15,17,20,37,38,39,41,43,48]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

theorem check81_1 :
    Thirteen.Loss.Test (select ledger ![51,54,55,65,66,73,86,150,152,154,155,167]) witness81 := by
  decide +kernel

def rows81_1 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_1

def face81 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows81_0 rows81_1) 187147853706068989403767825124872975113063889043260 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-2160,-4944,-7192,-4981,1196,3305,6255]), (1,![3377,-8625,1336,3886,-6270,-3476,7350]), (1,![-4897,792,-5994,-5952,3001,3968,1233]), (1,![7740,699,-3244,-4960,7085,7823,2297])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,13,14,15,17,19,22,23,38,39]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

theorem check35_1 :
    Thirteen.Loss.Test (select ledger ![40,42,48,49,50,51,56,57,58,60,62,63,64,65,77,96,112,164,166,169]) witness35 := by
  decide +kernel

def rows35_1 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_1

theorem check35_2 :
    Thirteen.Loss.Test (select ledger ![171,172,173,174]) witness35 := by
  decide +kernel

def rows35_2 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_2

def face35 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows35_0 (PaidTree.union rows35_1 rows35_2)) 45762539268105232179986155568860782368629864444657534 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-2349,-1953,650,4046,-5037,-5075,1248]), (1,![-1314,-9190,-7057,512,340,-4395,8246]), (1,![-4664,3088,-6726,-9104,7723,2829,-4100]), (1,![8421,-1434,2113,-687,3849,6847,3671])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,22,39]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

theorem check22_1 :
    Thirteen.Loss.Test (select ledger ![41,50,51,57,58,65,77,96]) witness22 := by
  decide +kernel

def rows22_1 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_1

def face22 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows22_0 rows22_1) 79228313667321003582343086062 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-3933,2211,-8283,-1878,8166,-1157,-6760]), (1,![947,-3732,770,1391,-2749,-680,3622]), (1,![6868,-5536,-3700,-6347,3801,5867,6346]), (1,![6036,7106,4132,-7363,3357,7984,-936])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,11,12,13,14,15,16,17,19,37,39,41,46,48]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

theorem check107_1 :
    Thirteen.Loss.Test (select ledger ![50,51,58,65,70,73,74,77,86,96,98,99,110,111,112,114,116,117,124,130]) witness107 := by
  decide +kernel

def rows107_1 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_1

theorem check107_2 :
    Thirteen.Loss.Test (select ledger ![131,132,133,134,150,151,152,155,156,158,159,161,162,163,165]) witness107 := by
  decide +kernel

def rows107_2 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_2

def face107 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows107_0 (PaidTree.union rows107_1 rows107_2)) 68472208099784985526886387419355070062344121612796 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![588,7324,7281,360,-1529,2198,-5443]), (1,![-3280,1042,-6664,-4501,7895,297,-2819]), (1,![8189,2509,1593,-8876,4340,9720,2299]), (1,![4666,-6243,-19,889,-4056,761,7558])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,8,10,11,12,13,14,15,17,22,39,48,50,51,57,65]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 37041263059952401838 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-5604,34,-3910,5516,4083,-8774,-7056]), (1,![-5933,8554,-3972,-7846,8090,3988,-6818]), (1,![-1162,1771,-569,-931,1543,278,-1731]), (1,![-5660,-4865,-8282,-2662,3937,-2641,848])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,7,9,10,11,12,13,14,15,17,22,37,48,52,60,73,111,134]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

theorem check27_1 :
    Thirteen.Loss.Test (select ledger ![145,152]) witness27 := by
  decide +kernel

def rows27_1 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_1

def face27 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows27_0 rows27_1) 5753614039294979859007153830023090605817790124 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![5991,5520,158,-240,5526,3680,-6149]), (1,![-7357,5632,-960,-1428,944,-1586,-6426]), (1,![-2895,4672,2269,685,-1667,-1740,-3386]), (1,![-1251,-3994,-9688,-9869,8109,8993,3064])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,8,9,10,11,12,13,14,15,16,17,18,41,65,66,67]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

theorem check139_1 :
    Thirteen.Loss.Test (select ledger ![68,71,74,75,76,82,83,86,98,99,101,175]) witness139 := by
  decide +kernel

def rows139_1 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_1

def face139 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows139_0 rows139_1) 47890485652059026823701830729611292756737725978640219 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-4732,-6971,-3699,1120,-2978,-3374,6250]), (1,![4911,-2100,-7780,-8633,8564,9102,5907]), (1,![-3478,-1522,-5038,-984,4213,-351,-2319]), (1,![6431,-6679,-574,4817,48,-2361,4541])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,10,11,12,13,14,15,65,66]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 110680464442257374587 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![1736,-3832,-7468,-4492,8506,2258,-931]), (1,![5330,1720,6458,-1685,-3487,4570,5546]), (1,![7068,2517,1553,-8176,3882,8597,3247]), (1,![-4304,8716,155,-3173,605,243,-7603])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,11,12,13,14,15,16,18,41,65,67,68,73,75]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

theorem check39_1 :
    Thirteen.Loss.Test (select ledger ![76,79,86,101,102,107]) witness39 := by
  decide +kernel

def rows39_1 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_1

def face39 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows39_0 rows39_1) 169865258529559248846866245614073 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![-4924,1111,-2467,-4445,-1852,-990,1099]), (1,![7831,-3130,7067,-298,-2021,6811,9891]), (1,![3743,-4848,-61,-209,3634,3163,606]), (1,![-633,8088,6629,8949,-8902,-6526,-745])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,11,12,13,14,17,18,41,65,68,73,74,76,79]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 708687013825972577663961 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-1376,6119,4542,-852,-5339,259,-1949]), (1,![6951,-6082,2120,6284,2237,1272,7593]), (1,![-1441,-2147,4512,7700,-8031,-7203,5406]), (1,![-6905,-4575,-7381,-671,1399,-6811,-3047])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,9,11,12,13,14,18,73,76,77]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 236118324143482260978409 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-9497,4738,-6709,-2417,-144,-5255,-8913]), (1,![1615,-1090,5853,5690,-6367,-2958,1954]), (1,![1624,-5761,-4548,-1862,6963,2536,-15]), (1,![2125,6568,-55,-7633,3305,7560,4087])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,11,12,13,14,16,41,65,68,73,76,79]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 689797547894493996481528 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-3992,8051,-54,-6950,-2513,3948,2928]), (1,![-5316,5725,1439,-1458,-4798,-2625,-1518]), (1,![7432,-1183,4261,-145,495,5931,9193]), (1,![730,984,8930,7037,-8389,-6504,2140])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,11,12,13,14,41,67,68,73,75,76,79,80]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 1936612979836522590141305 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![7165,-2076,5092,3850,739,3536,7359]), (1,![-6904,2295,-1590,-266,-4739,-5810,-5592]), (1,![-649,2363,-5780,-8699,6708,5937,-3369]), (1,![-737,-9209,-6172,3065,5653,-4295,-1783])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,9,11,12,13,14,65,73,76,79]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 689502399987115620334569 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![1698,-7182,1117,6383,-255,-3707,-1836]), (1,![-2198,4232,6241,5814,-9770,-5368,-380]), (1,![-6970,822,-6370,-4532,1885,-2278,-6413]), (1,![6601,5455,4382,-2217,938,7224,7433])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,11,12,13,14,65,70,73,76,79]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 690682991607833031638001 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![1006,-179,-6957,-9449,9752,7315,-134]), (1,![-5644,-6554,-4004,-1968,-539,-2742,4757]), (1,![3472,-592,1469,2208,638,581,375]), (1,![7419,7525,5778,-1392,-2044,6212,8785])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,11,12,13,14,18,41,68,73,76]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 85297744599031990221809 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![4191,-275,-5117,-6474,8312,9267,5786]), (1,![2537,-9113,-3170,4201,3315,-3014,4731]), (1,![-6087,3556,-1163,-2446,-1632,-1192,-6638]), (1,![6237,2049,7897,5866,-4147,-1886,-179])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,11,12,13,14,18,41,68,71,76,101,107]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 164794578107884017069298939100025 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![6545,-7228,5088,9624,-2918,-5692,9801]), (1,![7007,-85,125,-269,4519,6504,1195]), (1,![2167,276,-1263,-1366,2849,3504,-840]), (1,![-1824,6902,8513,2324,-7931,-3604,-1326])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,11,12,13,14,15,16,17,18,41,65,67,68,73,74]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

theorem check135_1 :
    Thirteen.Loss.Test (select ledger ![75,76,85,86,87,88,89,90,91,92,93,94,95,99,100,101,103,105,108]) witness135 := by
  decide +kernel

def rows135_1 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_1

def face135 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows135_0 rows135_1) 379740544387393352251927391894377 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![2995,7031,7374,2220,-4041,561,-1278]), (1,![7046,-142,86,-2958,4337,8426,8240]), (1,![6121,-6980,-263,6793,4640,-1945,-2549]), (1,![1969,-1335,6747,6336,-6579,-4986,4892])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,11,12,13,14,18,41,67,68,75,76,101,102]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 7605903715148893857819757149041 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![-2166,5368,-4731,-9541,6541,5274,-8596]), (1,![299,-7775,-5602,1268,4464,-2080,3276]), (1,![-6362,2437,784,1144,-6008,-6037,-2264]), (1,![7394,2176,6752,2459,-1048,5596,3165])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,9,11,12,13,14,15,16,18,41,73,77]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 160560460419766960913128 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![2915,5080,774,4295,4719,612,-5770]), (1,![7382,-1550,2563,751,3382,6526,2022]), (1,![-3767,8369,2959,7262,-3705,-7434,-6272]), (1,![4774,1307,9167,5312,-7247,1315,4821])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,7,8,9,11,12,13,14,15,17,18,41,74,163]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 11692013098647223345629478680619730090925064911832 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![1260,8144,7538,1294,-6292,1697,-1713]), (1,![6254,689,4321,1373,-78,4455,4622]), (1,![6306,884,-514,-4402,6449,8271,1568]), (1,![-4417,5681,-4921,-8772,4335,2959,-8553])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,8,9,11,12,13,14,18,41,68,73]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 9739880873117666802664 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![6102,4427,-1949,-3620,8422,6941,-4535]), (1,![2052,2486,3597,7616,-1090,-4271,-7795]), (1,![-3092,-5905,-2111,3841,-282,-5351,-2452]), (1,![6997,6270,8875,3755,-5269,2216,3552])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,9,11,12,13,14,15,17,18,41,65,66,70,73,74,75]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

theorem check125_1 :
    Thirteen.Loss.Test (select ledger ![77,96,103,104,105]) witness125 := by
  decide +kernel

def rows125_1 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_1

def face125 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows125_0 rows125_1) 71067661993815241120771295607537 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![6080,-4882,1473,-3366,-570,5898,8873]), (1,![1622,1202,-8459,-6951,9851,7665,-2299]), (1,![6324,5809,4708,3973,1353,498,-3633]), (1,![4513,-6398,2016,4952,-867,-2485,1657])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,9,11,12,13,14,15,16,17,41,46,65,66,73,74,86]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

theorem check83_1 :
    Thirteen.Loss.Test (select ledger ![161,162,163,165,167]) witness83 := by
  decide +kernel

def rows83_1 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_1

def face83 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows83_0 rows83_1) 254301284895577107767441238292330580190627339959132 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![-6395,-5831,-2901,5146,-3282,-9379,-4268]), (1,![7305,-4222,7729,7662,-2376,-424,2801]), (1,![2045,-4376,-5329,-1879,7312,3112,-1751]), (1,![-1231,-5385,1840,-3352,-5483,1458,8416])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,9,11,12,13,14,16,41,73,74,77]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 179449926351245541473008 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
