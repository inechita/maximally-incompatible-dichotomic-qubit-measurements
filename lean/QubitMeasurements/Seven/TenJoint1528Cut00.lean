import QubitMeasurements.Seven.TenJoint1528Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![9218,337,5913,-5795,0,6973,6362]), (1,![-2908,-7025,-407,-6014,7742,1891,-2308]), (1,![-2378,-7004,7950,5092,2105,1647,-729]), (1,![-936,-1200,-1272,-2070,5966,6712,-7323])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,8,9,12,15,17,18,24,25]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 50762685 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-599,-9274,5110,-7114,8870,-1190,6966]), (1,![5573,481,4093,-2350,-686,4701,4667]), (1,![-189,996,-5020,-6549,-10,-3947,3780]), (1,![-8277,-3569,-5648,-969,4562,-7802,-3921])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,9,10,12,14,15,17,18,33,36]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 77309859805 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![8585,7413,1686,-138,-2116,7728,-909]), (1,![4364,-5330,8921,-9116,2572,687,6735]), (1,![-1326,2780,-4119,3562,-2738,-1662,-1210]), (1,![-2335,-2978,-761,-2036,9021,6083,-7232])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,13,15,17,18,23,24,33]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

def face25 : Ticket ledger :=
  PaidTree.finishCover rows25_0 8615535613 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![9537,4171,4913,-1383,-4258,5039,6169]), (1,![-2985,-2679,3176,7630,-5411,-7928,7790]), (1,![272,8649,-7515,4525,-7196,-3384,-1048]), (1,![-206,766,-3041,-4399,880,-526,-315])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,8,9,12,15,17,18]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 431085 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![697,-2868,4220,-1319,6389,7607,-5086]), (1,![-4338,-7072,-3558,-7689,5635,-5237,2054]), (1,![-5871,-5951,6751,6095,4495,2001,-6748]), (1,![-6796,-2510,-4891,1398,2679,-3266,-4933])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,12,15,18,19,26]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 67932925 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![3092,4478,-8194,-6804,-1269,-2799,5059]), (1,![-9179,-5504,-4289,1871,4041,-4284,-6218]), (1,![-1737,-7038,-2692,-7060,8041,641,-1133]), (1,![1766,275,2681,568,4166,8565,-5866])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,12,15,17,18,19,20,25]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 35557628 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-5882,-5118,3155,6171,3604,3953,-8327]), (1,![-2185,-4914,-5645,-7349,7513,1090,-2096]), (1,![-4515,-518,-7502,-2788,389,-9102,1022]), (1,![6341,7025,1363,-296,-5511,553,5017])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,10,12,15,17,18,19,20,21,25,27,29,30]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 1782486718 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![-2077,2137,-8169,-2726,5593,6469,-8564]), (1,![-4656,1002,-2677,5092,-4258,-6701,-350]), (1,![-2182,5190,-3314,7673,-4963,-446,-4028]), (1,![-8319,-8213,3883,2779,5091,-3605,-3204])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,12,15,16,17,18,33,34,40,43]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

def face120 : Ticket ledger :=
  PaidTree.finishCover rows120_0 9921374950269 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![9423,6249,4167,-3695,-2842,7452,1222]), (1,![-856,-2608,-702,-5143,7164,4629,-3457]), (1,![-1998,7237,-7869,7570,-2860,-700,-5520]), (1,![-2539,1318,-4493,1598,5690,4745,-7487])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,13,14,15,17,18,20,21,22,23,24]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![27,28,29,30,31,32,33,37,38,40,41,44,47,48,49,50,52]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 rows26_1) 6635982069100540 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-2496,-253,-7671,-7370,7256,-1321,-2680]), (1,![5655,-2707,4747,-4372,569,4219,7412]), (1,![7370,1589,3628,-3352,-1009,8371,4422]), (1,![2726,9489,-2327,3910,-6780,3216,-4275])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,15,17,18,21,23,33,38]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

theorem check59_1 :
    Thirteen.Loss.Test (select ledger ![44,53,54,56,60,61,63,64,67]) witness59 := by
  decide +kernel

def rows59_1 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_1

def face59 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows59_0 rows59_1) 178801930281528262622 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![7411,6533,13,-3850,92,8745,-3709]), (1,![5314,3612,5067,7692,-9772,-3006,7402]), (1,![2109,538,-255,-4633,965,1749,593]), (1,![-3516,6629,-8615,2125,-1877,-3374,-5574])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,20,21,23,33]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

theorem check8_1 :
    Thirteen.Loss.Test (select ledger ![38,44,53,54,58,60,61,63,67,69]) witness8 := by
  decide +kernel

def rows8_1 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_1

def face8 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows8_0 rows8_1) 750867169348639195118 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-6045,-5518,-2316,45,6086,1742,-6575]), (1,![2579,1076,9442,8795,-3147,7805,-1860]), (1,![3585,-2405,2291,-4422,2968,5233,2043]), (1,![6627,7910,-437,-1747,-6649,-2937,7007])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,12,13,15,17,18,21,32]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 4297504702 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![2933,1379,-6614,-7698,5465,6274,-1876]), (1,![-1652,-9358,5640,-3931,4815,-2310,4093]), (1,![-8987,-3212,-4726,2874,5397,-442,-8677]), (1,![-2804,-410,1439,4122,-4217,-7421,2097])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,9,12,13,14,15,16,17,18,21,23,24,27,29,31]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

theorem check122_1 :
    Thirteen.Loss.Test (select ledger ![33,37,38,40,43,44,45,46,47,49,53,55]) witness122 := by
  decide +kernel

def rows122_1 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_1

def face122 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows122_0 rows122_1) 45873148375593852 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-8340,-6102,-6192,-2162,4529,-7050,-2203]), (1,![-4580,-7086,2174,442,8815,5304,-7705]), (1,![-708,-2910,-1420,-3616,1046,-3754,3228]), (1,![2987,2012,-7408,-9056,807,-2834,5032])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,9,12,14,15,16,17,18,20,21,22,24,28,29]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 829936376 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-5797,-3629,-9256,-4771,4219,-5528,-1150]), (1,![-4417,917,-442,6829,-4576,-5397,-717]), (1,![-4873,-8777,2725,-1549,5268,-2353,-459]), (1,![-4807,-2985,2581,5307,5785,5893,-9895])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,14,15,16,17,18,22,24,28]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 289915644 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![1419,-21,-3979,-5641,-350,-3216,4592]), (1,![2903,-1581,3291,-3624,3416,5063,-47]), (1,![-4789,-5202,6901,5454,6023,5561,-8677]), (1,![8160,8391,5066,5025,-7203,5749,1893])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,12,18,19,25,26]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 101454588 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![-3586,4552,-6714,3759,-505,349,-5971]), (1,![1873,3590,2109,3635,722,9161,-5279]), (1,![6421,4393,-5272,-7603,807,3636,2325]), (1,![-6509,-6859,-4759,-3849,9926,1642,-5571])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,15,16,21,27,31]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 2283898750 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![617,7302,-5715,444,539,7076,-6235]), (1,![3242,-1422,5479,261,-2426,-650,4600]), (1,![-2726,2648,5607,9768,-7993,-6803,-292]), (1,![9035,6133,2416,-2067,-5467,1786,6312])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,10,11,12,15,21,31]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 2149621118 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![-7079,-8451,-7781,-6575,7724,-5571,-1067]), (1,![491,-364,-2575,-3121,350,-1864,2004]), (1,![-5382,-2789,513,4320,714,-2468,-3168]), (1,![4543,4541,-5704,-5322,-6298,-7704,9207])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,15,16,20,21,28,29]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 808550654 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![91,-1374,4487,3052,-5508,-5814,4822]), (1,![983,-4173,-4015,-9456,1555,-5779,6194]), (1,![4991,8115,-140,133,-7170,-2184,4276]), (1,![8609,3845,7980,-1106,-3971,5290,4480])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,15,20,27,28,29]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 940609022 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-5152,-2603,-7883,-4001,2346,-8454,447]), (1,![6958,8487,96,-2522,-7239,-3412,6018]), (1,![1420,4560,4832,8073,-5028,1918,-1366]), (1,![4794,-601,3799,-3521,-4092,-3628,7852])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,11,15,20,29,30,32]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 5906665406 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![3969,9434,-7082,-1076,-2069,5635,-3673]), (1,![-2365,1796,69,4917,-2509,-1680,-2517]), (1,![-7305,-2686,-6828,-703,7866,2699,-8839]), (1,![-5026,722,1783,8610,-5245,-7622,-1416])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,12,15,16,27,31]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 2281804666 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![4927,5571,-7056,-7361,-4358,-5811,8964]), (1,![-1574,1237,280,3302,-5012,-5633,2639]), (1,![7324,7951,6977,5485,-7410,5465,2123]), (1,![4424,2044,1190,-2188,-972,2145,2852])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,12,15,16,20,28,29]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 806457594 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![6235,1100,-336,-7888,1652,2691,7060]), (1,![433,-8182,4029,-4541,8679,2150,912]), (1,![6426,5313,685,-2072,1918,9116,-3120]), (1,![-4428,1892,-9118,-3582,4269,-2235,-6289])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,12,14,17,24,33,35,36,40]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 1211197707220 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-6992,-4576,919,5110,1035,-3341,-4569]), (1,![3286,-7419,6498,-8408,8462,4437,1150]), (1,![-1323,-3819,5354,1623,-5077,-6872,8474]), (1,![6207,3064,5313,-725,-1229,4678,2442])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,16,17,18,33,35,39,40]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 1692217574389 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-1470,8727,-6291,5889,-6057,-2059,-2404]), (1,![4570,320,6789,-22,-6858,-1858,9380]), (1,![7966,4852,3780,-4602,3163,9265,-1512]), (1,![-3669,-379,63,6641,-2497,-2535,-1978])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,14,17,18,24,33,35,40,41]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 3341501744116 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-5703,-4489,2418,6434,-5095,-8926,5449]), (1,![-4405,-6286,-1478,-5344,7116,-1239,-3044]), (1,![3759,2999,-1713,-4455,-2803,-931,5933]), (1,![-5823,5595,-9434,3187,-3938,-4228,-5081])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,9,12,17,18,33,35]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 42950071269 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
