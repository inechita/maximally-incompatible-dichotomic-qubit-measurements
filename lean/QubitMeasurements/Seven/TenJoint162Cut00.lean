import QubitMeasurements.Seven.TenJoint162Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness105 : List (Row 7) := [(1,![5446,5127,7860,2296,5242,3926,-3175]), (1,![-1274,-913,1995,-614,-3628,-2063,-318]), (1,![8031,-3736,-3478,5960,4707,5718,8794]), (1,![2044,-7673,4701,7668,-6096,-6899,3528])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,22,26]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

theorem check105_1 :
    Thirteen.Loss.Test (select ledger ![28,29,33,35,58,60,65,67,70,85,87]) witness105 := by
  decide +kernel

def rows105_1 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_1

def face105 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows105_0 rows105_1) 193429497638554047045697277 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![3007,-6581,7781,3685,-8956,-4227,5272]), (1,![4641,3426,2681,-447,1673,4977,-532]), (1,![5498,-5941,-977,9274,4068,5922,8479]), (1,![-6257,-3102,-5592,414,635,-4717,-27])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,10,11,12,13,14,15,16,17,18,19,20,26,29]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![31,33]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 11343494619 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![4092,-4468,6489,5015,-7161,-2917,3698]), (1,![-5939,6800,-1669,-7925,2126,-640,-8010]), (1,![-71,3793,6822,-3440,-5191,-1676,-4533]), (1,![6924,4403,2919,-402,4147,9393,1263])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,10,11,12,13,14,15,16,17,18,19,26,28,29,33]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 9463397499 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-7366,8550,1319,-9174,1266,-1046,-9636]), (1,![5365,338,8032,2622,-7001,918,717]), (1,![1425,2849,-3473,-2935,6696,8720,1782]), (1,![-3858,-4314,-4653,-551,-2126,-4689,1851])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,10,11,12,13,14,15,16,18,19,21,24,26,28]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

theorem check8_1 :
    Thirteen.Loss.Test (select ledger ![29,52,54,58,61,65,66,67]) witness8 := by
  decide +kernel

def rows8_1 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_1

def face8 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows8_0 rows8_1) 260871008416328187007 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![1067,-2402,6781,-1223,-5804,566,4276]), (1,![4944,-9270,5932,8213,-3128,-5000,7156]), (1,![6900,-1089,618,5249,4163,4297,4772]), (1,![5173,2660,-4290,1859,6257,7495,2773])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,22,24]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

theorem check28_1 :
    Thirteen.Loss.Test (select ledger ![25,26,28,33,39,41,54,55,56,58,59,60,64,65,66,70,74,76,77,78]) witness28 := by
  decide +kernel

def rows28_1 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_1

theorem check28_2 :
    Thirteen.Loss.Test (select ledger ![79,81,82,83,85,87]) witness28 := by
  decide +kernel

def rows28_2 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_2

def face28 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows28_0 (PaidTree.union rows28_1 rows28_2)) 211506661897311083598708473 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![4837,1019,-398,550,2641,8962,3546]), (1,![4916,-1524,9890,1344,-9388,-898,2019]), (1,![394,3555,1392,-3035,364,4281,-1292]), (1,![-7228,9163,-208,-9415,2171,711,-9035])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21,22,24]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

theorem check63_1 :
    Thirteen.Loss.Test (select ledger ![26,28,33,34,39,52,53,54,58,61,62,65,66,67,69,70,73,82]) witness63 := by
  decide +kernel

def rows63_1 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_1

def face63 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows63_0 rows63_1) 4847184390557541110643835 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![-9003,4792,-5507,-9078,1341,347,-4518]), (1,![-2871,-3554,1067,-2638,-6096,-5165,1118]), (1,![3012,-6462,-8027,2740,3071,7295,8441]), (1,![1260,4755,-2016,1750,7181,4466,-2656])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,9,10,11,12,13,14,15,16,17,18,19,20,24,26]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

theorem check98_1 :
    Thirteen.Loss.Test (select ledger ![28,29,45,56,57,58,59,60,65,66,67,70,73,74,75,79,80,81,85,87]) witness98 := by
  decide +kernel

def rows98_1 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_1

def face98 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows98_0 rows98_1) 197726925717610394881621725 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![-2101,2975,-126,-5381,-921,3375,-1327]), (1,![-4850,3636,5171,-5638,-5953,-7465,-6631]), (1,![7690,1135,8535,3595,-4310,3874,1192]), (1,![-3590,8752,-591,-5128,6716,4224,-7266])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,10,11,12,13,14,15,16,17,18,19,20,21,24,26]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

theorem check62_1 :
    Thirteen.Loss.Test (select ledger ![28,29,34,45,52,58,59,65,66,70,73,82]) witness62 := by
  decide +kernel

def rows62_1 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_1

def face62 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows62_0 rows62_1) 4846440152739346185714783 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![1097,6820,3423,-2947,1778,5332,-6414]), (1,![47,4142,7038,-3332,-4339,-468,-5458]), (1,![-5322,5875,-6100,-5872,5369,5727,-5316]), (1,![-8392,-1330,-1197,-6761,-7006,-6203,-875])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,9,10,11,12,13,14,15,16,17,18,19,20,22,24]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

theorem check20_1 :
    Thirteen.Loss.Test (select ledger ![26,33,35,39,41,50,51,54,56,57,58,59,64,65,66,74,76,77,78,79]) witness20 := by
  decide +kernel

def rows20_1 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_1

theorem check20_2 :
    Thirteen.Loss.Test (select ledger ![81]) witness20 := by
  decide +kernel

def rows20_2 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_2

def face20 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows20_0 (PaidTree.union rows20_1 rows20_2)) 3570239290516768366263997 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![-526,-2250,6134,-2128,-9580,-7366,707]), (1,![6372,-5150,2909,9569,-293,3528,6797]), (1,![-7272,-8240,-6471,1289,-381,-5750,7251]), (1,![2491,-707,3464,1486,-2817,-422,829])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,10,11,12,13,14,15,16,17,18,19,20,26,33,50]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 1125908565982367 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![4332,5426,2000,-498,3887,7223,-3637]), (1,![2578,6119,1406,-1912,3797,6292,-5088]), (1,![8282,-5153,3999,9349,-1417,712,6811]), (1,![2440,2553,8831,-2941,-8272,-2773,-3802])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,10,11,12,13,14,15,16,17,18,19,20,26,33,39]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

theorem check11_1 :
    Thirteen.Loss.Test (select ledger ![41,50,51,66,71]) witness11 := by
  decide +kernel

def rows11_1 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_1

def face11 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows11_0 rows11_1) 2434973598186819550271 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![-5211,7528,4756,-9228,-3286,-941,-8904]), (1,![-5388,-5008,-3231,70,-3030,-9217,1506]), (1,![-1556,3666,-3374,-368,6677,3413,-3479]), (1,![-6430,2135,-7442,-3829,5937,1559,-2470])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,11,12,13,14,15,16,17,18,19,20,21,24,26]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 88078399 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![-7462,-137,-7756,-4033,4299,-3286,-2215]), (1,![-1397,-3918,-4617,1985,2131,-2727,2437]), (1,![-2775,8123,-1303,-6731,6088,6813,-5125]), (1,![5884,-4313,-4098,5869,6314,5942,7928])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,10,11,12,13,14,15,16,17,18,19,20,21,22,24]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

theorem check61_1 :
    Thirteen.Loss.Test (select ledger ![26,34,39,45,52,54,58,59,61,62,65,66,67,70,74,82]) witness61 := by
  decide +kernel

def rows61_1 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_1

def face61 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows61_0 rows61_1) 4856039395201650257820791 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![7672,-8133,-622,9873,-324,942,9694]), (1,![4552,341,7382,1210,-7317,2838,1489]), (1,![4395,4938,6672,-977,-477,8236,-1358]), (1,![-1027,-3050,753,236,-6789,-4815,1384])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,18,19,20,29,31]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

theorem check12_1 :
    Thirteen.Loss.Test (select ledger ![38,39,40,41,45,52,65,72]) witness12 := by
  decide +kernel

def rows12_1 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_1

def face12 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows12_0 rows12_1) 4759264513926918831486 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![-3930,-4467,463,-5293,-8856,-7004,2098]), (1,![-6429,-5027,-9421,-1382,1913,-5063,2315]), (1,![-6556,7395,-400,-8102,1037,-4935,-9496]), (1,![453,181,3289,-2097,-4099,-956,-120])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,25,26]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![27,29,30,31,38,41,42,43]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 15672035770332 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![7966,1786,5908,5352,6807,6179,2690]), (1,![1550,-2982,-5458,3748,4515,513,4179]), (1,![-5718,2615,-4122,-4187,1800,-3056,-6617]), (1,![-1190,-9003,-4275,6304,-5477,-7224,5610])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,25,26]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

theorem check33_1 :
    Thirteen.Loss.Test (select ledger ![27,29,30,31,38,42,43,48]) witness33 := by
  decide +kernel

def rows33_1 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_1

def face33 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows33_0 rows33_1) 294947988176892 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-4604,-2748,-7944,2242,2719,-5927,-1072]), (1,![-6390,4125,673,-7392,-4897,-2967,-5993]), (1,![-6141,3074,-3518,-4904,-921,-2986,-5304]), (1,![-478,8120,-4902,-4035,8228,6864,-5897])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,31,38]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 277027487224 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![4359,4784,2825,-2573,2071,5301,-1633]), (1,![410,7906,-2222,-6551,6260,5440,-5482]), (1,![-8603,1806,-8147,-5029,3491,-3822,-5032]), (1,![2605,-3363,-4548,5013,6655,5260,6475])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,29,31]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 2685402618 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![8314,1542,7372,5446,1677,4874,903]), (1,![-2319,9826,2609,-6315,4212,7476,-9250]), (1,![-2749,483,-4667,196,4445,-1874,-2273]), (1,![-4232,891,4127,-5512,-7723,-4100,-2900])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

theorem check107_1 :
    Thirteen.Loss.Test (select ledger ![24,25,26,27,30,34,35,39,41,42,43,50,51,54,64,65,74,77,79]) witness107 := by
  decide +kernel

def rows107_1 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_1

def face107 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows107_0 rows107_1) 774523464830936965709756 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-2029,-5884,-9264,1230,2054,-849,5118]), (1,![-6303,1718,-2102,-7891,-3288,-1018,-2112]), (1,![3872,-7894,2603,4055,-7689,-3400,6954]), (1,![6415,-296,-1716,4446,5079,9308,4579])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,31]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

theorem check6_1 :
    Thirteen.Loss.Test (select ledger ![41,45,62,65]) witness6 := by
  decide +kernel

def rows6_1 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_1

def face6 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows6_0 rows6_1) 41505211551393513181 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-5438,813,3279,-4135,-5508,-5463,-3782]), (1,![7646,-6337,-2418,7538,2214,1937,8316]), (1,![2863,5904,7497,-4832,-3215,6474,-2056]), (1,![-1932,4928,-5211,-1639,7374,4945,-3504])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,9,11,12,13,14,15,16,17,18,19,20,21,23,25,39]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

theorem check22_1 :
    Thirteen.Loss.Test (select ledger ![45,47,50,52,56,58,61,65,66,67]) witness22 := by
  decide +kernel

def rows22_1 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_1

def face22 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows22_0 rows22_1) 260926353982533663349 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![6873,4249,8092,1934,530,5258,-790]), (1,![3738,-7315,3644,7582,-3705,-5462,4256]), (1,![2920,1425,-1881,650,5766,5384,2391]), (1,![5497,-5134,-4204,6189,7260,3672,8689])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,22,23]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![24,25,28,39,50,54,56,57,58,59,60,64,65,66,67,70,74,76,77,78]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

theorem check26_2 :
    Thirteen.Loss.Test (select ledger ![79,80,81,87]) witness26 := by
  decide +kernel

def rows26_2 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_2

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 (PaidTree.union rows26_1 rows26_2)) 159522999337044702054579957 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![2894,764,8333,96,-7538,1040,273]), (1,![-3607,843,1373,-1752,-2849,-5021,-4579]), (1,![-2111,9912,3464,-6976,2733,6527,-7487]), (1,![-8609,638,-4079,-6943,-5250,-5573,-4780])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

theorem check108_1 :
    Thirteen.Loss.Test (select ledger ![23,25,27,30,32,34,39,40,42,43,45,46,49,50,65]) witness108 := by
  decide +kernel

def rows108_1 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_1

def face108 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows108_0 rows108_1) 36895297416535736308 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-6755,6769,1769,-7809,-1874,-1186,-8818]), (1,![-4729,-3551,-1044,-3928,-8163,-4679,1342]), (1,![258,-6442,439,4711,-2831,-7654,2288]), (1,![-5648,-191,-9775,-1167,4670,-4251,-3896])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

theorem check29_1 :
    Thirteen.Loss.Test (select ledger ![25,34,39,41,42,45,52,54,56,57,58,59,64,65,70,74,77,79,80,87]) witness29 := by
  decide +kernel

def rows29_1 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_1

def face29 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows29_0 rows29_1) 156727135868754981034131320 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-4370,3479,-3622,-2141,5989,-1811,-6144]), (1,![7229,2850,8080,4458,3569,4508,-160]), (1,![-2999,-4702,1263,2379,-6644,-8663,-710]), (1,![-4429,7591,4468,-8357,-2684,1146,-7854])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,19,21,22,36]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 68726815996 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![9220,1816,3322,5134,7344,8433,4006]), (1,![1418,-2608,3287,4476,-1159,-3838,232]), (1,![898,-7309,-8254,6057,1390,-3425,6060]), (1,![3484,-6037,3160,4109,-6538,-1541,6865])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,22,36,37]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 206163671804 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![-665,-8245,-832,6289,-5301,-7903,3466]), (1,![-4730,989,4879,-3820,-7219,-4744,-4753]), (1,![6003,-4835,1106,5124,-1584,2285,8003]), (1,![-6412,-2760,-8616,-4424,-4152,-3127,1138])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,22,37]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 137444196092 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-7060,-4841,-5545,207,-3600,-9780,-2985]), (1,![6839,-6838,1951,9884,2981,-1378,6499]), (1,![1206,1750,-1770,1486,3950,1135,-1796]), (1,![1376,-5168,7891,-154,-7906,-1061,6752])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,25,26,27]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

theorem check34_1 :
    Thirteen.Loss.Test (select ledger ![30,43]) witness34 := by
  decide +kernel

def rows34_1 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_1

def face34 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows34_0 rows34_1) 8797403738104 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-9131,1257,-4746,-3256,-191,-6946,-6676]), (1,![-3406,-8397,-3715,2037,-5310,-6777,5787]), (1,![-1609,3101,7906,-8802,-8375,2235,-618]), (1,![1546,-4273,-1059,2782,-1262,-888,4639])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

theorem check35_1 :
    Thirteen.Loss.Test (select ledger ![25,27,31,33,39,40,41,42,44,45,47,50,51,65,88]) witness35 := by
  decide +kernel

def rows35_1 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_1

def face35 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows35_0 rows35_1) 309485046718412687161687036 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-1661,1317,-2517,3691,9299,-3682,-5988]), (1,![5389,8784,9037,-2377,2095,8889,-3562]), (1,![-7126,2824,-3396,-7203,-2656,-2649,-5338]), (1,![4168,-3618,641,5367,1431,613,4788])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,9,10,11,13,14,15,16,17,18,20,25,26,27,30]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

theorem check36_1 :
    Thirteen.Loss.Test (select ledger ![41,42,43,48]) witness36 := by
  decide +kernel

def rows36_1 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_1

def face36 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows36_0 rows36_1) 296869449691004 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![9512,-1649,4013,3957,-468,7149,6148]), (1,![1482,587,6029,-6882,-8546,2665,2307]), (1,![-2357,-9760,-5527,4572,-2456,-6137,7524]), (1,![-1317,-1279,-4118,4005,4547,-2020,-480])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,11,13,14,15,16,17,18,19,20,30,31,41,44]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

theorem check37_1 :
    Thirteen.Loss.Test (select ledger ![47,88]) witness37 := by
  decide +kernel

def rows37_1 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_1

def face37 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows37_0 rows37_1) 309485009821505600645753214 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![-9261,1810,-6267,-1668,4586,-7029,-5525]), (1,![1770,-8134,-1675,5086,-3339,-4294,7302]), (1,![-2053,3716,7263,-8320,-8043,-681,-3374]), (1,![2619,4089,2268,-1440,1760,5626,-2180])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,11,12,13,14,15,16,17,18,19,20,40,41,47]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 144036025334134 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![7188,-4545,4665,5821,-561,2361,7707]), (1,![-1532,4726,5494,-7882,-9272,2669,-2230]), (1,![6564,5177,6646,1134,-139,8973,-145]), (1,![-1692,5493,-1961,-1632,3693,2600,-5964])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,39,40,41]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![45,47,50]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 rows42_1) 1305670060081010 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
