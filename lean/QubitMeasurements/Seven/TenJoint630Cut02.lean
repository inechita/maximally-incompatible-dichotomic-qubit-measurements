import QubitMeasurements.Seven.TenJoint630Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint630
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness161 : List (Row 7) := [(1,![-2906,3391,-1370,6230,-4038,-3775,-5602]), (1,![-1012,2370,511,3597,3072,7015,-6688]), (1,![7629,9092,-3208,-6174,-2227,-477,-839]), (1,![-5683,439,-9357,-3178,8323,-6023,-4813])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,8,12,15,16,18,21,22,23,28,33,34,43,44,51,61,62,65]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

theorem check161_1 :
    Thirteen.Loss.Test (select ledger ![66]) witness161 := by
  decide +kernel

def rows161_1 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_1

def face161 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows161_0 rows161_1) 117600271684044427555 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![-2601,7310,-8531,-3038,4578,-3945,-7884]), (1,![7388,6356,2075,-1996,-8506,-3269,4805]), (1,![-6103,-2438,-2292,4121,-117,-7033,-1714]), (1,![-1166,-428,4199,8353,-2576,4925,-3432])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,8,10,12,16,22,33,34,43,44,51]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 2278213866820899 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![-2065,-3617,8251,7679,-72,6552,-2789]), (1,![6969,4537,1686,-5564,468,3981,2341]), (1,![-2436,-228,-4598,-3162,9890,2783,-6267]), (1,![-6420,-8139,-2806,167,1392,-5783,6889])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,12,13,18,33,43,44,52,61,62]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

def face163 : Ticket ledger :=
  PaidTree.finishCover rows163_0 6922059024137728387 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![2351,2482,-6651,-7327,-3264,-6893,4713]), (1,![-6005,-9077,-34,1614,-3035,-6795,7642]), (1,![-7585,-3096,-7160,-790,7119,-1733,-4181]), (1,![-913,1353,2114,6561,-5424,-1808,-1367])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,10,12,13,18,33,43,52,61,62]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

def face164 : Ticket ledger :=
  PaidTree.finishCover rows164_0 6922041431951684995 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![3376,1589,-4824,-9019,4035,227,1377]), (1,![5915,3862,-1361,-2810,-8596,-7426,5331]), (1,![-7296,-7502,-1229,596,92,-6340,5531]), (1,![592,-5122,8563,3221,-3128,2135,6250])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![0,5,7,8,10,12,13,18,33,43,44,61,62]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 6917555424510358945 (by decide +kernel)

def witness166 : List (Row 7) := [(1,![-1989,-5654,8158,8019,-2222,4162,2511]), (1,![-8636,-2801,-4663,4016,7590,-2238,-4656]), (1,![2016,739,3363,3277,-5808,238,1091]), (1,![4168,7721,602,2965,1924,8807,-8415])]

theorem check166_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,12,15,18,33,43,44,61,62]) witness166 := by
  decide +kernel

def rows166_0 : PaidTree.Certified ledger witness166 :=
  PaidTree.certify check166_0

def face166 : Ticket ledger :=
  PaidTree.finishCover rows166_0 6917555424510382499 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![3740,-2120,7217,3428,-5585,3946,5104]), (1,![-2184,5763,-2332,5595,-5958,-3371,-8067]), (1,![-3459,-48,-5588,-1961,-2147,-7576,966]), (1,![-8321,-7890,3347,7284,5354,3954,-2812])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,8,10,13,16,18,29,33,34,35,43,51,63]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 9225632693428233514 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-3611,-9051,5910,3080,1815,2221,7949]), (1,![7930,4071,90,-7739,-3003,-62,4375]), (1,![3492,672,5326,781,6520,9383,-4068]), (1,![-3440,-1011,-6054,-5475,6718,-2643,-1041])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,10,12,13,18,33,35,43,45,51,63]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 9225667860083520938 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![-3945,-5861,3346,4775,848,1580,-1394]), (1,![-4530,-6553,-7708,-4362,-495,-9657,6320]), (1,![2424,2156,-4366,-7245,5429,770,971]), (1,![-7616,-4244,-3206,2375,8338,1901,-7559])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,8,10,12,13,15,16,18,29,33,34,43,44]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

def face170 : Ticket ledger :=
  PaidTree.finishCover rows170_0 26414586115347 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![695,3138,-712,-819,7370,5871,-8176]), (1,![2781,1626,9769,7556,-3828,7686,-4012]), (1,![5252,3687,1640,-2041,-5566,-866,3875]), (1,![8010,8595,-1153,-6167,32,2380,-1413])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,12,13,15,18,33,34,43,44]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 26414049178003 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![-4218,-2057,-6144,-1641,2217,-4091,-325]), (1,![2824,3085,-3774,-7283,4900,836,366]), (1,![5534,6016,6017,1520,553,7066,-5729]), (1,![6601,7073,-3428,-6475,-8410,-5709,8179])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,8,10,13,16,18,29,33,34,43,44]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 26414586078490 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-2173,-210,-8638,-8034,2914,-5247,2448]), (1,![-5826,-4617,1205,4487,8781,4539,-6716]), (1,![-7525,-8827,-392,3325,713,-3347,5358]), (1,![-2163,-831,-4873,-2055,-3721,-6373,4490])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,8,10,12,13,18,33,34,43,45]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 44006235190682 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![5328,3625,-1729,-6111,-5162,-3343,5632]), (1,![-4123,-5113,3277,4846,3608,2907,-1723]), (1,![6065,3720,9190,4858,-3724,6623,-1958]), (1,![4217,6844,-1333,-3941,6814,6039,-7839])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![1,4,7,8,10,12,13,18,33,34,43,44,45]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 61598421235090 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![9244,2013,2133,-7148,-4,3036,6045]), (1,![-3376,-6730,-2494,-2070,-2520,-7137,5937]), (1,![76,7050,-9444,-6674,5432,-3812,-3807]), (1,![1761,955,15,197,-8006,-5027,3698])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,10,12,13,16,18,29,33,43,44,61]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

def face175 : Ticket ledger :=
  PaidTree.finishCover rows175_0 2305869406619907123 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![-486,-3779,2475,3612,-7988,-4419,5128]), (1,![9831,4021,3018,-5860,-1401,4020,5843]), (1,![-305,8037,-9139,-7231,1719,-7100,-1451]), (1,![-1723,2214,-1091,544,5588,3723,-6116])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,10,13,16,21,33,34,43,44,61]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

def face176 : Ticket ledger :=
  PaidTree.finishCover rows176_0 2305869423264736307 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![-6391,-297,-7426,-1881,2569,-9112,-1610]), (1,![-6007,1622,-4099,2762,8955,3821,-9806]), (1,![-1347,-2678,872,1464,1452,1519,-730]), (1,![4607,9490,-5219,-9308,3328,167,-818])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,10,12,16,21,33,34,43,44,61]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 2305869423264732211 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![-5899,1911,-4843,3099,798,-3639,-6207]), (1,![-1529,-6813,8615,7732,-1624,5512,1422]), (1,![-3143,-4911,-1504,640,-9293,-7505,6942]), (1,![-7277,-5077,116,5492,3214,146,-3351])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,10,13,16,18,29,33,43,44,61]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

def face178 : Ticket ledger :=
  PaidTree.finishCover rows178_0 2305869406619903034 (by decide +kernel)

def witness179 : List (Row 7) := [(1,![3858,2894,1153,-3540,5841,6209,-3467]), (1,![4555,-2323,4641,-2321,2690,5718,2847]), (1,![7545,6756,-2229,-7331,-6322,-4145,6033]), (1,![2722,-6368,8492,5319,-4317,3396,6590])]

theorem check179_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,10,13,16,21,33,34,43,44,61]) witness179 := by
  decide +kernel

def rows179_0 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_0

def face179 : Ticket ledger :=
  PaidTree.finishCover rows179_0 2305869423264736314 (by decide +kernel)

def witness180 : List (Row 7) := [(1,![-7666,-5949,-3074,1239,-325,-6261,2096]), (1,![2015,7857,-8074,-7113,8784,-505,-6246]), (1,![5840,1220,3351,-1906,-2483,2771,3008]), (1,![1737,-1160,-3753,-6648,-4066,-7268,6892])]

theorem check180_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,12,13,15,18,33,34,43,44]) witness180 := by
  decide +kernel

def rows180_0 : PaidTree.Certified ledger witness180 :=
  PaidTree.certify check180_0

def face180 : Ticket ledger :=
  PaidTree.finishCover rows180_0 26414049177779 (by decide +kernel)

def witness181 : List (Row 7) := [(1,![5819,6835,734,-2184,6499,7449,-5537]), (1,![-3607,-6636,7680,8647,-2788,4376,961]), (1,![-4754,-2240,-5489,-2850,3847,-4966,166]), (1,![5521,-2049,3211,-3506,-5929,-821,8267])]

theorem check181_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,12,13,15,18,22,33,34,43,44]) witness181 := by
  decide +kernel

def rows181_0 : PaidTree.Certified ledger witness181 :=
  PaidTree.certify check181_0

def face181 : Ticket ledger :=
  PaidTree.finishCover rows181_0 26414053371955 (by decide +kernel)

def witness182 : List (Row 7) := [(1,![-3244,-5720,5124,7202,-4149,356,3321]), (1,![7500,8027,-1270,-5423,-126,2021,-2926]), (1,![-2724,49,-6992,-3776,-6871,-9772,4424]), (1,![-5076,1679,-4817,2103,5960,-513,-7797])]

theorem check182_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,10,12,13,18,33,35,43,44]) witness182 := by
  decide +kernel

def rows182_0 : PaidTree.Certified ledger witness182 :=
  PaidTree.certify check182_0

def face182 : Ticket ledger :=
  PaidTree.finishCover rows182_0 26431229015226 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![-3508,3534,-4239,933,8621,1666,-9408]), (1,![7337,3819,5418,-1228,4976,8791,-2826]), (1,![5814,8516,-6347,-9065,-897,-3155,-1173]), (1,![-128,603,-3514,-3926,-278,-3155,1446])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,10,12,13,18,33,35,43,44,61]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

def face183 : Ticket ledger :=
  PaidTree.finishCover rows183_0 2305869440442709050 (by decide +kernel)

def witness184 : List (Row 7) := [(1,![52,954,-1310,-839,-1822,-1948,726]), (1,![4111,9334,-7463,-9959,-2218,-4165,-2785]), (1,![7516,614,5361,257,-7485,638,7121]), (1,![-5155,-3398,-3716,-131,-5975,-8855,6401])]

theorem check184_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,10,12,13,33,34,35,43,44,61]) witness184 := by
  decide +kernel

def rows184_0 : PaidTree.Certified ledger witness184 :=
  PaidTree.certify check184_0

def face184 : Ticket ledger :=
  PaidTree.finishCover rows184_0 2305869457622316090 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint630
