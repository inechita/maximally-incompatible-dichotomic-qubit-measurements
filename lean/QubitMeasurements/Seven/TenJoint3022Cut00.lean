import QubitMeasurements.Seven.TenJoint3022Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![2850,-1227,-3965,-604,-3765,4202,-4338]), (1,![7930,9662,852,3637,-9048,5019,8228]), (1,![-3549,2201,-7428,8017,-1803,6561,-1821]), (1,![4043,510,5324,-4700,-818,-3751,3182])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,28,38]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

theorem check0_1 :
    Thirteen.Loss.Test (select ledger ![41,49,53,64]) witness0 := by
  decide +kernel

def rows0_1 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_1

def face0 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows0_0 rows0_1) 18456316697088360413 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-6672,-5825,-6841,2519,3926,2261,-9704]), (1,![-365,-5871,3687,-7938,1231,-7559,-1033]), (1,![-7030,-1587,5979,-1904,8815,-2577,179]), (1,![-2427,-5390,1954,-5194,2307,-5574,-2166])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,27,28]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![38,40,41,44,49,52,66]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 73792064010421534686 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![7511,7585,5998,-1278,-4260,-2819,8872]), (1,![3571,2725,1142,-23,-4631,-2629,4059]), (1,![-3938,4578,-2479,5349,3070,8809,-261]), (1,![3908,-3745,7519,-8349,7138,-2740,-2168])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,20,28,49]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

theorem check118_1 :
    Thirteen.Loss.Test (select ledger ![53,64]) witness118 := by
  decide +kernel

def rows118_1 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_1

def face118 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows118_0 rows118_1) 18456314223187718141 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![-6282,-755,-7593,8826,2385,6790,-9117]), (1,![3950,7822,5948,-1306,6345,6639,613]), (1,![3630,4549,-2509,4220,-4516,3051,1353]), (1,![5632,4184,-796,1598,-5799,686,3825])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

theorem check117_1 :
    Thirteen.Loss.Test (select ledger ![23,26,28,41,49,52,53,64,65,66,67]) witness117 := by
  decide +kernel

def rows117_1 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_1

def face117 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows117_0 rows117_1) 276715237053850189309 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![6614,-2323,-3702,-1960,-7479,-5691,1565]), (1,![4850,5165,91,2437,-5150,-1559,5981]), (1,![-1839,717,-9227,8630,-1491,7783,-4492]), (1,![5414,8208,1056,3962,-3909,2136,6446])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,20,21,22]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

theorem check120_1 :
    Thirteen.Loss.Test (select ledger ![24,25,27,28,39,40,44,49,52,54,66]) witness120 := by
  decide +kernel

def rows120_1 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_1

def face120 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows120_0 rows120_1) 73810076484842811390 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![4780,823,-5346,2793,-6393,-462,1183]), (1,![5321,5933,7429,-6926,-3420,-4254,9276]), (1,![-2473,-6199,119,-4822,-2252,-8805,1299]), (1,![6535,5051,-4014,4558,-6501,1986,3255])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,27]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

theorem check10_1 :
    Thirteen.Loss.Test (select ledger ![39,40,44,49,52,65]) witness10 := by
  decide +kernel

def rows10_1 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_1

def face10 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows10_0 rows10_1) 36898573938589695486 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![494,-208,-3184,2340,1505,3939,-3673]), (1,![2484,3990,7428,-3095,-2929,-4728,8251]), (1,![949,-3991,-4521,-1155,-6423,-6103,1267]), (1,![9625,8250,-3769,9141,-6918,4983,4096])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,27,28]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

theorem check11_1 :
    Thirteen.Loss.Test (select ledger ![44,49,50,52,53]) witness11 := by
  decide +kernel

def rows11_1 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_1

def face11 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows11_0 rows11_1) 15217241331859454 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![9203,5643,1669,-1800,-5179,3546,2684]), (1,![3195,752,6061,-2806,-5687,-7557,8363]), (1,![-1080,-8136,7299,-8766,5526,-5176,-3763]), (1,![1870,-1062,2618,-3434,3165,1774,-2915])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,20,23,26]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

theorem check62_1 :
    Thirteen.Loss.Test (select ledger ![28,38,41,60,64]) witness62 := by
  decide +kernel

def rows62_1 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_1

def face62 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows62_0 rows62_1) 19599668052563066749 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![4178,9420,1535,6316,-1204,7157,6155]), (1,![-8283,-2468,-3140,4830,4426,1714,-4550]), (1,![-2986,-780,2474,-1210,7509,6393,-6373]), (1,![-2232,-2129,-9034,5939,-4747,-2220,-870])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,23,26]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

theorem check94_1 :
    Thirteen.Loss.Test (select ledger ![27,28,38,39,40,41,44,49,50,51,52,53,57,58,64,65,66]) witness94 := by
  decide +kernel

def rows94_1 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_1

def face94 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows94_0 rows94_1) 129577027244584861685 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![7371,6326,-951,2187,-6974,531,7153]), (1,![-1545,-1780,5458,-3439,3307,-1171,-870]), (1,![6029,2008,3095,-2844,-6206,-4311,6919]), (1,![2625,7262,-7725,8676,-1370,8928,-393])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,27,28]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

theorem check17_1 :
    Thirteen.Loss.Test (select ledger ![29,32,33,38,39,41,44,49,52,54,55,66]) witness17 := by
  decide +kernel

def rows17_1 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_1

def face17 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows17_0 rows17_1) 73846106669615939454 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![6355,8742,5931,-662,-6540,-2644,8825]), (1,![2468,1607,-1381,-578,1349,6547,-2732]), (1,![-7183,-2750,2072,2988,3894,-7073,2127]), (1,![1373,-3660,7654,-9501,6341,267,-3177])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,20,28,29]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

theorem check95_1 :
    Thirteen.Loss.Test (select ledger ![38,41,49,51,52,53,54,56,58,66,67]) witness95 := by
  decide +kernel

def rows95_1 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_1

def face95 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows95_0 rows95_1) 221755559276570998781 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![-4721,-9013,806,-5579,8521,2008,-8389]), (1,![2993,-1592,-8784,2245,-4582,3269,-3316]), (1,![-7500,-3738,-4006,7920,2130,-3570,-707]), (1,![-3531,-1489,2472,1036,-1349,-8514,4253])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,22,24,41,55]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![58]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 324261372215425020 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![1158,-549,-6429,3894,287,6628,-5429]), (1,![-1088,5458,7175,323,6329,5991,1036]), (1,![9744,7586,-66,-718,-6606,2652,5590]), (1,![-1580,3511,-2674,9175,-4024,-3621,6178])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,12,13,14,15,16,17,18,20,22,24,27]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

theorem check93_1 :
    Thirteen.Loss.Test (select ledger ![28,38,39,40,41,44,49,50,52,57,58]) witness93 := by
  decide +kernel

def rows93_1 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_1

def face93 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows93_0 rows93_1) 438559729495046134 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-2841,-6498,-7386,3553,-377,-727,-5297]), (1,![680,4299,1612,5097,-5432,-6135,8091]), (1,![-6984,-6123,5539,-7496,3728,-7587,-105]), (1,![-6531,-1329,3482,2273,7510,2055,-2536])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,20,24,55,58]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 324259173188761598 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-1480,-7777,-6150,-8192,-673,-2419,-5995]), (1,![3726,3791,3677,-761,-7100,-5200,7908]), (1,![2941,-2377,-4170,-5653,-6243,-4048,711]), (1,![8675,4415,-5588,-527,-3179,7121,-997])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,27,28,29,30]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

theorem check28_1 :
    Thirteen.Loss.Test (select ledger ![31,32,50,51,52,54,63,66]) witness28 := by
  decide +kernel

def rows28_1 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_1

def face28 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows28_0 rows28_1) 83036244038006341626 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![-7375,-6908,1757,-2708,7459,709,-7322]), (1,![5641,-6830,-988,-8360,-5566,-7461,-1113]), (1,![2138,-2147,-6984,891,-3177,1856,-3500]), (1,![-3028,-988,-6865,4685,1800,6352,-5732])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,24,27,29,31]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

theorem check24_1 :
    Thirteen.Loss.Test (select ledger ![32,38,39,43,48,49,50,51,56,59,61,63,64,66,67]) witness24 := by
  decide +kernel

def rows24_1 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_1

def face24 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows24_0 rows24_1) 251989638103142232058 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![7900,3442,-6882,2536,-7885,2256,1466]), (1,![4116,329,2994,-7447,-5849,-6551,6902]), (1,![-1484,-1083,-5136,5810,1851,4401,-5569]), (1,![-4294,-9316,-4146,-2066,-392,-5700,-4375])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,27,29,31,32]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

theorem check25_1 :
    Thirteen.Loss.Test (select ledger ![41,49,50,52,54,55,56,64,65,66,67,68,70]) witness25 := by
  decide +kernel

def rows25_1 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_1

def face25 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows25_0 rows25_1) 1752572982447598730746 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![-2216,-574,9089,-4100,4546,-7599,5390]), (1,![2180,-4784,-3622,-4221,-3336,-266,-5744]), (1,![9421,6501,342,-2027,-8190,3287,5476]), (1,![-1244,5873,-2026,7824,1041,5599,2817])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,24,27,29,31]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![32,38,41,43,46,49,51,52,54,55,56,59,63,66,67,72]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 rows26_1) 4953660745328148086746 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-2484,4987,-3549,9599,-1380,-211,5083]), (1,![-8304,-7694,-2103,1785,8210,-1248,-6768]), (1,![4755,-1341,-9103,-600,-4838,6062,-5137]), (1,![1493,3755,-287,2070,2691,7850,-1386])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,9,10,12,13,14,15,16,17,18,30,31,32]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 7516714970 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-3436,88,-6265,6326,2296,5665,-3348]), (1,![8268,42,-6411,-2723,-8982,-1603,998]), (1,![4063,9035,4181,2330,15,5343,5205]), (1,![-1814,4280,-1454,6862,-3743,-6063,7788])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,10,13,14,15,16,17,18,29,30,31,32,38,39]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

theorem check29_1 :
    Thirteen.Loss.Test (select ledger ![46,48]) witness29 := by
  decide +kernel

def rows29_1 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_1

def face29 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows29_0 rows29_1) 352676408190962 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![1932,-2541,-7861,-1688,1374,7288,-7407]), (1,![7943,2513,780,-7791,-7013,1197,1064]), (1,![4286,4367,922,-2310,586,6739,-1583]), (1,![3842,8253,-6059,5574,-6968,20,6439])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,10,12,13,14,15,16,17,18,31,33,34]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 27917809530 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-3469,3661,-2456,9720,-1643,-4126,5923]), (1,![-6965,-8668,-1128,891,4478,-4304,-3882]), (1,![6277,3086,-6801,-567,-8057,1088,1704]), (1,![-144,-1380,-6812,2091,3506,7952,-6848])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,10,12,13,14,15,16,17,18,30,33,34]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 26844067706 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![4067,-4978,-5519,-6640,-4699,-955,-4158]), (1,![-2987,-4401,4536,-3998,8236,4875,-8384]), (1,![7622,5630,5116,-5805,-3153,3080,2937]), (1,![4050,4911,-4771,2488,-321,8112,-1938])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,12,13,14,15,16,17,18,24,29,30,31,32,33]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

theorem check75_1 :
    Thirteen.Loss.Test (select ledger ![38,51,59,60,63,66,67,69]) witness75 := by
  decide +kernel

def rows75_1 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_1

def face75 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows75_0 rows75_1) 822611745628337207154 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-647,5946,72,8123,-838,545,5204]), (1,![6147,3082,-1623,-2519,-9152,-4695,7029]), (1,![5980,7371,5725,-5155,1451,7450,586]), (1,![5097,-740,-8032,-1010,-3651,4689,-4783])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,10,12,13,14,15,16,17,18,29,30,31,36]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 72478094834 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![-9366,-4514,-993,5879,4919,-3118,-2436]), (1,![1435,8714,3197,8076,1763,5647,5068]), (1,![305,-1598,-4811,-131,2895,5488,-7282]), (1,![-3175,1049,8100,391,8017,5314,-3914])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,27,30,31,32,36]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![37,43,46]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 rows42_1) 79378646302706 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![5659,9226,1460,4835,-4347,1594,9059]), (1,![-6010,-722,5174,2935,4156,-3406,1591]), (1,![1216,-2991,-6793,426,-7730,-9258,3170]), (1,![5506,2313,4991,-8233,-2007,326,2304])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,10,12,13,14,15,16,17,18,24,27,30,32,35]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

theorem check44_1 :
    Thirteen.Loss.Test (select ledger ![36,37,43,46,48,49,52,54,66]) witness44 := by
  decide +kernel

def rows44_1 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_1

def face44 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows44_0 rows44_1) 73810418128780785650 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![6137,-1919,-1747,-8859,-2720,3702,-4605]), (1,![2442,2702,7779,-4288,-477,-1613,3916]), (1,![-2801,-6548,-5343,-466,-4067,-9028,-140]), (1,![6962,6788,-2783,1698,-8705,-1463,7962])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,9,10,12,13,14,15,16,17,18,24,27,29,30,31,32]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

theorem check82_1 :
    Thirteen.Loss.Test (select ledger ![36,38,41,49,51,55,56,66]) witness82 := by
  decide +kernel

def rows82_1 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_1

def face82 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows82_0 rows82_1) 73897879986487425008 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![52,-1363,7174,-9545,6655,2988,-2951]), (1,![551,-1945,-3032,-1100,3035,6888,-5840]), (1,![9982,7746,-1665,-2006,-6793,5210,2696]), (1,![-153,5858,6044,1900,-565,-4055,7062])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,28,38,41]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

theorem check98_1 :
    Thirteen.Loss.Test (select ledger ![50,52]) witness98 := by
  decide +kernel

def rows98_1 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_1

def face98 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows98_0 rows98_1) 5631973704333310 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![1803,-5486,-2286,-8955,-3793,-6657,-1111]), (1,![-3559,893,8714,-3219,7361,4353,-3111]), (1,![-4713,-5315,-3401,1188,-597,-6052,-1487]), (1,![-7863,-6389,-2688,2828,5571,276,-9319])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,10,11,12,13,14,15,16,17,18,27,31,39,42,43]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

theorem check41_1 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48]) witness41 := by
  decide +kernel

def rows41_1 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_1

def face41 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows41_0 rows41_1) 541511758904818 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-2486,5076,8582,3313,7701,7732,-996]), (1,![-7617,-2633,-3118,6832,1896,-4027,501]), (1,![-4874,-7920,3002,-5963,4323,-3121,-7375]), (1,![-3464,-2132,-2751,2598,4287,3772,-6658])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,11,12,13,14,15,16,17,18,27,31,39,43,46]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 79716875239282 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![-9200,-2914,-2490,5227,7944,2349,-6764]), (1,![1595,-5176,3199,-8165,2184,-705,-6834]), (1,![-2136,-5649,-3458,-2303,-1599,-5299,-2736]), (1,![2865,5725,8460,-825,5434,8116,-112])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,31,38,39,40]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

theorem check45_1 :
    Thirteen.Loss.Test (select ledger ![42,45]) witness45 := by
  decide +kernel

def rows45_1 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_1

def face45 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows45_0 rows45_1) 41508711956465 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![773,-2682,5239,-6383,1228,-3423,-754]), (1,![-5643,-8261,-6525,2124,-845,-8311,-4559]), (1,![1115,4913,-3663,5611,-4181,-391,8155]), (1,![8141,-629,-4064,-4819,-8959,-4361,3480])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,9,10,11,12,13,14,15,16,17,18,31,38,39,42,45]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 40409200328530 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![751,-5023,7965,-6946,3482,-7787,183]), (1,![-1856,3024,-3851,4655,-339,4848,-150]), (1,![-7189,-5511,-2023,5446,3965,-3727,-4130]), (1,![6654,5933,-4195,-625,-8487,-1381,9103])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,10,11,12,13,14,15,16,17,18,31,38,39,45]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 36011153816915 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![3055,-6875,-7319,-2094,-7468,-9650,-1111]), (1,![-4709,-4702,3377,-2751,6238,864,-7696]), (1,![-7862,-994,-3258,9148,2225,-1677,77]), (1,![-2521,-5417,-4925,2028,-322,-1811,-6258])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,7,8,10,13,14,15,16,17,18,31,38,39,42,46,48]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 357068549121490 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-4022,-2895,-8010,7282,-2136,-2084,-2432]), (1,![5846,4122,-4201,939,-6996,-424,6518]), (1,![-6104,7239,3087,6430,6648,9769,2025]), (1,![3513,4711,2936,-2170,-1505,114,6889])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,7,8,10,11,13,14,15,16,17,18,31,38,39,40,45,47,48]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 459323130506706 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![728,8549,1018,1324,-31,6138,7237]), (1,![-2420,-3037,8677,-5175,7699,608,-4182]), (1,![548,3204,-4171,3417,-2647,6268,914]), (1,![-9658,-2717,-2495,7730,5803,4757,-5410])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,10,11,13,14,15,16,17,18,31,38,39,40,41,45]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 39309688696151 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-3371,-5648,6451,-7277,5942,-2878,-5848]), (1,![7368,4988,5816,-5836,-831,4207,3663]), (1,![5655,1517,-1820,-1624,-6782,-4846,6494]), (1,![1521,-6395,-4604,-3209,-4239,-7106,-3189])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,9,10,11,12,13,14,15,16,17,18,27,38,39,40,41]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 4123303346006 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![3942,-5657,-406,-7924,-5117,604,-7219]), (1,![-8652,-7592,-2962,1035,6730,-5057,-4810]), (1,![-1531,1697,-9541,5998,-4540,8236,-4832]), (1,![2688,2728,-30,348,-2807,2489,1167])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,31,38,66,67]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 221360929161540534233 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
