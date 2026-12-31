import QubitMeasurements.Seven.TenJoint720Cut01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check101_1 :
    Thirteen.Loss.Test (select ledger ![30,31,37,39,43,45,48,50,51,52,53,55,56,58,59,60,61,65,66,69]) witness101 := by
  decide +kernel

def rows101_1 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_1

theorem check101_2 :
    Thirteen.Loss.Test (select ledger ![73,75,76,79,80,81,83,85,86,90,91,94,97,98,99,103,104,107,110,113]) witness101 := by
  decide +kernel

def rows101_2 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_2

theorem check101_3 :
    Thirteen.Loss.Test (select ledger ![114,115,117,121,122,123,126,141,148,149,151,154,155,161,162,166,167,168,169,175]) witness101 := by
  decide +kernel

def rows101_3 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_3

theorem check101_4 :
    Thirteen.Loss.Test (select ledger ![177,178,183,188]) witness101 := by
  decide +kernel

def rows101_4 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_4

def face101 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows101_0 rows101_1) (PaidTree.union rows101_2 (PaidTree.union rows101_3 rows101_4))) 405202810985088695709428079915277673938805811787273862859 (by decide +kernel)

def witness505 : List (Row 7) := [(1,![-4510,-4801,2867,-423,137,-3453,-4384]), (1,![-647,-509,6526,-192,-7277,-7164,-5585]), (1,![-6482,3531,4662,-9973,4087,6026,-109]), (1,![6099,8013,5239,-543,-5506,-656,7040])]

theorem check505_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,8,9,10,11,12,14,17,22,25,28,31,46,50,51]) witness505 := by
  decide +kernel

def rows505_0 : PaidTree.Certified ledger witness505 :=
  PaidTree.certify check505_0

theorem check505_1 :
    Thirteen.Loss.Test (select ledger ![52,55,56,58,59,60,61,65,66,73,75,76,79,80,82,83,86,91,96,97]) witness505 := by
  decide +kernel

def rows505_1 : PaidTree.Certified ledger witness505 :=
  PaidTree.certify check505_1

theorem check505_2 :
    Thirteen.Loss.Test (select ledger ![98,100,103,104,106,113,121,123,124,141,146,150,154,161,162,163,164,166,167,168]) witness505 := by
  decide +kernel

def rows505_2 : PaidTree.Certified ledger witness505 :=
  PaidTree.certify check505_2

theorem check505_3 :
    Thirteen.Loss.Test (select ledger ![169,172,173,174,175,176,178,179,180,181,182,183,184]) witness505 := by
  decide +kernel

def rows505_3 : PaidTree.Certified ledger witness505 :=
  PaidTree.certify check505_3

def face505 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows505_0 rows505_1) (PaidTree.union rows505_2 rows505_3)) 48843755965369858960224053505970519760566897991932338095 (by decide +kernel)

def witness627 : List (Row 7) := [(1,![7677,3777,4175,4564,-7299,-5883,5835]), (1,![1787,9065,1202,-5821,610,6759,4516]), (1,![-211,1713,3467,-1743,-6778,-4419,-6748]), (1,![-6149,776,8312,-6499,628,-401,59])]

theorem check627_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,10,12,14,16,17,22,23,25,28,31,46,50,51]) witness627 := by
  decide +kernel

def rows627_0 : PaidTree.Certified ledger witness627 :=
  PaidTree.certify check627_0

theorem check627_1 :
    Thirteen.Loss.Test (select ledger ![52,53,55,56,58,59,60,61,64,65,66,73,75,76,79,80,83,90,91,93]) witness627 := by
  decide +kernel

def rows627_1 : PaidTree.Certified ledger witness627 :=
  PaidTree.certify check627_1

theorem check627_2 :
    Thirteen.Loss.Test (select ledger ![95,96,97,98,99,100,102,103,104,105,107,113,114,121,124,136,141,145,146,150]) witness627 := by
  decide +kernel

def rows627_2 : PaidTree.Certified ledger witness627 :=
  PaidTree.certify check627_2

theorem check627_3 :
    Thirteen.Loss.Test (select ledger ![151,154,162,163,166,167,168,169,172,173,174,175,176,178,179,180,181,182,183,185]) witness627 := by
  decide +kernel

def rows627_3 : PaidTree.Certified ledger witness627 :=
  PaidTree.certify check627_3

theorem check627_4 :
    Thirteen.Loss.Test (select ledger ![187,188,189,190]) witness627 := by
  decide +kernel

def rows627_4 : PaidTree.Certified ledger witness627 :=
  PaidTree.certify check627_4

def face627 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows627_0 rows627_1) (PaidTree.union rows627_2 (PaidTree.union rows627_3 rows627_4))) 3015755096777600400763213355842001870290456337942743046031 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-3839,-5223,3499,492,-4428,-7257,-9201]), (1,![6938,6129,1255,2020,-5804,-1258,3560]), (1,![1542,-5897,-9244,6818,2728,-696,-1197]), (1,![-5894,590,-843,-7012,6265,6726,-1099])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,8,9,10,12,14,17,20,25,50,51,52,55,56,79]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

theorem check109_1 :
    Thirteen.Loss.Test (select ledger ![83,91,100,154,161,162,163,164,165]) witness109 := by
  decide +kernel

def rows109_1 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_1

def face109 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows109_0 rows109_1) 90635937477599276287995528960097121994934867613615 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![-4516,-6913,2471,1248,2693,-3220,-651]), (1,![-1846,5533,2942,-6370,5195,7328,6770]), (1,![-6400,623,6439,-7171,-1576,-931,-6012]), (1,![5934,4603,6615,2536,-7953,-5920,4193])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,10,12,14,16,17,20,22,25,50,51,52,55,56,61]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

theorem check167_1 :
    Thirteen.Loss.Test (select ledger ![67,79,83,89,91,96,98,102,143,145,154,160,162,166]) witness167 := by
  decide +kernel

def rows167_1 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_1

def face167 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows167_0 rows167_1) 100866504690778593046178888211832317131624333662093 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![8314,2985,3029,6443,-9763,-8305,-80]), (1,![2815,-3593,-7127,5654,-1021,-690,-5303]), (1,![-1805,-8323,-3520,4697,-1859,-4512,-8455]), (1,![4436,2983,-5255,2105,416,3188,608])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,8,9,10,14,19,25,26,31,62,79,88]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 310089477342838403988211471 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![-5589,-4212,1595,-1952,7211,2576,3333]), (1,![-3726,6221,8198,-8534,-880,1725,1351]), (1,![7405,5103,3011,3242,-3514,-2225,9014]), (1,![165,-4183,4600,3581,-5904,-9242,-2405])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,8,9,10,12,14,16,25,26,31,79,87,89]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 774316987463169988647540495 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![4034,-5354,-3372,8487,-7177,-8194,-7169]), (1,![-2037,955,8810,-2668,-2497,-4221,2374]), (1,![5155,1582,-336,4315,-4987,-3750,-341]), (1,![7279,8240,3300,1489,-4166,-976,6545])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,8,9,10,12,17,25,26,31,62,79,87,89]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 774316992074856007074977543 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![3614,1811,-4901,2333,-5697,-1606,-5539]), (1,![-2041,1116,8584,-2871,-3050,-3794,1078]), (1,![-7560,-8886,-1502,-2035,2707,-1283,-8187]), (1,![5060,-4061,130,9064,-7134,-9020,-1051])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![0,2,8,9,10,12,14,16,17,19,20,22,25,26,31,49,50,52,56,59]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

theorem check187_1 :
    Thirteen.Loss.Test (select ledger ![62,79,81,87,89,97,101]) witness187 := by
  decide +kernel

def rows187_1 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_1

def face187 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows187_0 rows187_1) 2694534260329356274241753536261 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![-7449,-6681,601,-3114,3091,-220,-4424]), (1,![-2784,5553,3818,-5653,8039,7664,5982]), (1,![3597,-4893,-6855,6169,3690,1504,2113]), (1,![-4879,-761,-6169,-4503,3490,6240,-6337])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,10,11,12,14,16,17,18,19,20,22,26,27,28,48]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

theorem check172_1 :
    Thirteen.Loss.Test (select ledger ![49,50,52,53,55,56,59,61,65,73,75,76,79,81,83,85,94,97,98,121]) witness172 := by
  decide +kernel

def rows172_1 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_1

theorem check172_2 :
    Thirteen.Loss.Test (select ledger ![154,155,156,162,166,178,183]) witness172 := by
  decide +kernel

def rows172_2 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_2

def face172 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows172_0 (PaidTree.union rows172_1 rows172_2)) 12643187754106663168580763989884053679164649491394420167 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![-568,8853,6797,-7160,1573,5566,4208]), (1,![-3462,-930,-7304,-3029,3750,5818,-3812]), (1,![-7970,-2984,642,-5888,1147,403,-6996]), (1,![-4915,-3441,118,-2209,9062,5915,4337])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,9,10,11,14,18,19,48,49,51,56,75,79]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 642241916824090531614595 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![-7462,-347,-48,-8255,9269,9333,1737]), (1,![5861,3275,-3042,4078,-3315,-815,484]), (1,![-417,3575,7925,-2754,1127,-249,5936]), (1,![3124,8738,5283,-2760,1348,3486,7841])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,8,9,10,14,15,17,18,19,21,25,26,31,43,48,49]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

theorem check296_1 :
    Thirteen.Loss.Test (select ledger ![51,52,56,75,79,92,94,142]) witness296 := by
  decide +kernel

def rows296_1 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_1

def face296 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows296_0 rows296_1) 5575186299632680544826957197104076861392743 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![-2413,-6785,-9877,2591,3141,1507,-4616]), (1,![-5480,1680,11,-7100,-834,2057,-7063]), (1,![-8007,-4250,1548,-4717,7744,4303,272]), (1,![92,-5750,-156,4539,-5427,-8658,-5358])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,8,9,10,11,14,17,19,20,26,49,51,56,79]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 604462984679658461220803 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![2100,1748,5483,881,-7072,-6290,-2165]), (1,![1041,1086,-2665,209,3155,3789,3300]), (1,![2788,-7013,-7834,8877,-4047,-6669,-6257]), (1,![9312,6824,1199,4512,-4862,-1259,6727])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,8,9,10,11,12,14,17,19,20,21,25,26,50,51,52]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

theorem check128_1 :
    Thirteen.Loss.Test (select ledger ![56,79]) witness128 := by
  decide +kernel

def rows128_1 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_1

def face128 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows128_0 rows128_1) 604462989746208077668199 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![-5094,5389,6974,-9424,2007,4746,903]), (1,![4037,4807,2758,-47,-8811,-4589,-3826]), (1,![7185,6910,-1115,1538,-225,3805,8558]), (1,![-2470,286,-6518,-2965,4274,6474,-3361])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,10,16,17,20,23,25,28,49,50,51,52,53,55]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

theorem check176_1 :
    Thirteen.Loss.Test (select ledger ![56,79,83,91,95,96,102,145,154,162,163,185,186]) witness176 := by
  decide +kernel

def rows176_1 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_1

def face176 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows176_0 rows176_1) 147119589484025542946928757585794121803009545620788807567 (by decide +kernel)

def witness257 : List (Row 7) := [(1,![-508,3673,-1011,-3184,7490,8265,5674]), (1,![-5321,4150,2893,-8781,807,3712,-3274]), (1,![-1539,-3331,7886,1257,2570,-2795,5077]), (1,![8309,7627,5329,3339,-6052,-3176,5594])]

theorem check257_0 :
    Thirteen.Loss.Test (select ledger ![0,3,7,8,9,10,11,12,13,14,15,16,17,18,19,30,43,45,47,48]) witness257 := by
  decide +kernel

def rows257_0 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_0

theorem check257_1 :
    Thirteen.Loss.Test (select ledger ![49,51,53,55,56,61,66,72,73,75,78,79,93,94,95,96,98,110,114,126]) witness257 := by
  decide +kernel

def rows257_1 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_1

theorem check257_2 :
    Thirteen.Loss.Test (select ledger ![161]) witness257 := by
  decide +kernel

def rows257_2 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_2

def face257 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows257_0 (PaidTree.union rows257_1 rows257_2)) 2923003274746898495864719467803743145517391019913 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![7887,142,-7197,7580,-1971,-764,1373]), (1,![4487,1640,6609,3249,-9351,-8716,1091]), (1,![-3600,-3524,-451,-822,-1625,-2419,-9633]), (1,![-2163,-9211,-2075,5593,2453,-4193,-2028])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,10,11,12,14,16,17,29,31,46,55,56,61,66,73]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

theorem check136_1 :
    Thirteen.Loss.Test (select ledger ![75,76,79,81,82,84,98,106,110,121,122,167,168,170,178]) witness136 := by
  decide +kernel

def rows136_1 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_1

def face136 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows136_0 rows136_1) 385181679521834133875165040534559119136241316255719309 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-5892,-3393,-4189,-4107,3865,4063,-8583]), (1,![-6902,1840,6007,-8776,6740,4534,4657]), (1,![-4040,-8934,367,2395,2664,-2969,-2057]), (1,![-1145,-2295,6798,604,-5702,-7356,-624])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![0,2,8,9,10,12,14,15,16,18,27,31,56,61,73,79,93,94,95,96]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 148553418624266306647306393349 (by decide +kernel)

def witness404 : List (Row 7) := [(1,![1492,-1046,4812,2303,-5979,-7566,-208]), (1,![4098,899,-644,3713,-5186,-4005,-505]), (1,![-2210,-9862,-8202,2751,-4783,-4058,-9495]), (1,![8722,908,-3023,8563,-3802,-3198,3086])]

theorem check404_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,10,12,13,14,15,17,18,19,27,31,32,36]) witness404 := by
  decide +kernel

def rows404_0 : PaidTree.Certified ledger witness404 :=
  PaidTree.certify check404_0

theorem check404_1 :
    Thirteen.Loss.Test (select ledger ![43,48,49,52,53,56,61,68,73,75,79,93,94,139,145,155,156,161]) witness404 := by
  decide +kernel

def rows404_1 : PaidTree.Certified ledger witness404 :=
  PaidTree.certify check404_1

def face404 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows404_0 rows404_1) 3060064351550262500346932575854422821875343095287 (by decide +kernel)

def witness679 : List (Row 7) := [(1,![-9043,-8331,-197,-4757,5220,1179,-5589]), (1,![3507,-4874,873,7767,-7942,-9712,-3258]), (1,![-2306,2107,9809,-3661,2154,-610,7124]), (1,![768,-1543,-1723,1903,-2243,-1973,-2716])]

theorem check679_0 :
    Thirteen.Loss.Test (select ledger ![0,2,8,9,10,12,14,15,18,43,48,49,53,56,75,79,93,94,95,96]) witness679 := by
  decide +kernel

def rows679_0 : PaidTree.Certified ledger witness679 :=
  PaidTree.certify check679_0

theorem check679_1 :
    Thirteen.Loss.Test (select ledger ![161]) witness679 := by
  decide +kernel

def rows679_1 : PaidTree.Certified ledger witness679 :=
  PaidTree.certify check679_1

def face679 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows679_0 rows679_1) 2923003274661805836555923112388735260585825195781 (by decide +kernel)

def witness663 : List (Row 7) := [(1,![-590,2581,-7354,-2955,6906,9311,300]), (1,![5162,9434,3694,-2253,-4177,1366,6748]), (1,![-360,-2008,429,1507,4654,1208,7083]), (1,![8535,-532,-5663,9160,-3630,-3157,2046])]

theorem check663_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,10,12,14,16,17,22,28,29,31,45,46,50,51,52]) witness663 := by
  decide +kernel

def rows663_0 : PaidTree.Certified ledger witness663 :=
  PaidTree.certify check663_0

theorem check663_1 :
    Thirteen.Loss.Test (select ledger ![55,56,60,61,66,73,75,76,79,80,81,83,90,91,93,95,98,100,110,114]) witness663 := by
  decide +kernel

def rows663_1 : PaidTree.Certified ledger witness663 :=
  PaidTree.certify check663_1

theorem check663_2 :
    Thirteen.Loss.Test (select ledger ![115,117,121,122,126,141,147,151,154,162,166,167,168,169,170,172,176,177,178,180]) witness663 := by
  decide +kernel

def rows663_2 : PaidTree.Certified ledger witness663 :=
  PaidTree.certify check663_2

theorem check663_3 :
    Thirteen.Loss.Test (select ledger ![181,185,188,189,190]) witness663 := by
  decide +kernel

def rows663_3 : PaidTree.Certified ledger witness663 :=
  PaidTree.certify check663_3

def face663 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows663_0 rows663_1) (PaidTree.union rows663_2 rows663_3)) 2800548711762940943926307206297332484472420350956268640141 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![-4111,-6424,-6045,271,2521,333,-8451]), (1,![-3301,823,5883,-4407,-4610,-3209,-5202]), (1,![-4066,4536,-1363,-8425,6892,9421,1207]), (1,![7460,6121,-5193,3082,-4987,903,226])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,9,10,12,16,17,20,45,49,50,51,52,55,56,66,75,79]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

theorem check154_1 :
    Thirteen.Loss.Test (select ledger ![91,95,96,98,100,102,154,166,185,186,188,190]) witness154 := by
  decide +kernel

def rows154_1 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_1

def face154 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows154_0 rows154_1) 2108713957790403821362167639268071723376607049475568113541 (by decide +kernel)

def witness228 : List (Row 7) := [(1,![-8171,-7754,2427,-3428,5821,338,-1871]), (1,![3554,2626,3360,2466,962,-325,8313]), (1,![3969,-5465,-6815,8120,-4191,-4597,-5200]), (1,![-2199,1759,-6029,-4027,6900,8867,-573])]

theorem check228_0 :
    Thirteen.Loss.Test (select ledger ![0,2,8,9,10,12,15,16,18,45,49,53,55,56,66,75,79,93,94,95]) witness228 := by
  decide +kernel

def rows228_0 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_0

theorem check228_1 :
    Thirteen.Loss.Test (select ledger ![96,161]) witness228 := by
  decide +kernel

def rows228_1 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_1

def face228 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows228_0 rows228_1) 2923003274661805836555923112462558010590984771333 (by decide +kernel)

def witness535 : List (Row 7) := [(1,![-247,1517,8771,-584,588,-3182,6935]), (1,![-5676,-3456,-2784,-3772,8640,6212,-1312]), (1,![1332,9240,1090,-3801,4766,6889,5637]), (1,![-8120,600,3758,-8424,1505,1949,-4288])]

theorem check535_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,7,8,10,11,12,13,14,15,16,17,18,19,48,56,61,79]) witness535 := by
  decide +kernel

def rows535_0 : PaidTree.Certified ledger witness535 :=
  PaidTree.certify check535_0

def face535 : Ticket ledger :=
  PaidTree.finishCover rows535_0 604465287989392816733637 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![3588,4198,-6442,598,-2573,2635,-3813]), (1,![-7605,-3025,3719,-6510,2984,928,-3349]), (1,![-1580,-8550,-5659,4045,-1469,-3422,-8614]), (1,![-5174,332,-3553,-6394,9072,8970,-187])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,8,9,10,12,14,15,16,17,18,19,27,31,38,40,48,53,56]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

theorem check171_1 :
    Thirteen.Loss.Test (select ledger ![67,79,92]) witness171 := by
  decide +kernel

def rows171_1 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_1

def face171 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows171_0 rows171_1) 4952364767706628648801916741 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![1817,2645,9044,683,-3550,-4712,6262]), (1,![-4182,-4570,2420,-1197,5281,678,2282]), (1,![-6986,2490,3174,-9895,7612,7375,1763]), (1,![5513,8118,-1502,422,1244,4788,7242])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,8,9,10,12,14,16,17,18,19,22,25,26,31,32,33,48,49]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

theorem check174_1 :
    Thirteen.Loss.Test (select ledger ![52,53,55,56,67,79,92,95,96,101,142]) witness174 := by
  decide +kernel

def rows174_1 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_1

def face174 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows174_0 rows174_1) 5575186299635314881192925171194107966478149 (by decide +kernel)

def witness477 : List (Row 7) := [(1,![1600,-222,-9112,1501,-619,1881,-3689]), (1,![-5810,-9625,-4063,1079,4604,-738,-3808]), (1,![-3013,2696,-661,-5242,8748,9310,4914]), (1,![-7389,177,-53,-8311,1365,3037,-6909])]

theorem check477_0 :
    Thirteen.Loss.Test (select ledger ![0,6,7,8,9,10,11,12,13,14,16,17,18,19,20,26,49,56,58,61]) witness477 := by
  decide +kernel

def rows477_0 : PaidTree.Certified ledger witness477 :=
  PaidTree.certify check477_0

theorem check477_1 :
    Thirteen.Loss.Test (select ledger ![79,155,156]) witness477 := by
  decide +kernel

def rows477_1 : PaidTree.Certified ledger witness477 :=
  PaidTree.certify check477_1

def face477 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows477_0 rows477_1) 137015778499772148581596057532728034336756957121 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
