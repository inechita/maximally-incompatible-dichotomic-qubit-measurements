import QubitMeasurements.Seven.TenJoint176Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint176
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness32 : List (Row 7) := [(1,![6036,1457,-1212,4563,-4933,4043,-5723]), (1,![-2574,-2986,-861,-6807,-7770,-901,7620]), (1,![6989,6346,5743,-1693,-2706,7359,-977]), (1,![2842,6976,8049,-5474,2822,5354,2867])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19,20,23]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

theorem check32_1 :
    Thirteen.Loss.Test (select ledger ![25,30,35]) witness32 := by
  decide +kernel

def rows32_1 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_1

def face32 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows32_0 rows32_1) 35477517311 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![920,-4315,-5356,5814,-8662,110,-3973]), (1,![-8923,-2541,-7106,-2023,3259,-4849,-2961]), (1,![4371,8337,4302,-3413,186,8698,-3385]), (1,![643,-2322,1515,-7102,-3782,-894,7998])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,23]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![25,29,33,45,56]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 72092787580861435 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-3847,-2408,217,-6997,824,-3531,6305]), (1,![-4270,-454,-4660,1702,6572,-3180,-4940]), (1,![-1878,3843,3359,-6780,7286,285,5756]), (1,![7963,8900,8181,1464,1741,8793,1640])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,23,25]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 44039157 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![7638,6335,5860,5296,1248,5567,-7822]), (1,![-3326,-1528,-6823,-2540,-5507,1613,-4125]), (1,![-5279,-5037,-2819,3806,6769,-7722,-841]), (1,![1647,-5669,-3337,7141,-4720,-2599,-4590])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,24]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

theorem check105_1 :
    Thirteen.Loss.Test (select ledger ![27,43,45,52]) witness105 := by
  decide +kernel

def rows105_1 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_1

def face105 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows105_0 rows105_1) 4547580245571567 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-2368,-2418,-1632,6418,4534,-4646,-4889]), (1,![1802,-5877,2319,4473,123,-5937,6917]), (1,![-3513,3486,3907,-4896,8818,-2672,5259]), (1,![8876,6888,8756,3848,1283,6001,-751])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,12,14,15,16,17,18,19,20,21,22,24]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

theorem check83_1 :
    Thirteen.Loss.Test (select ledger ![27,29,33,38,40,45,48,56,57]) witness83 := by
  decide +kernel

def rows83_1 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_1

def face83 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows83_0 rows83_1) 216490825138296811 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![5517,8638,5112,-4826,-1523,9492,-1343]), (1,![5412,-3781,-156,3186,-8893,2058,2529]), (1,![-2071,-1950,67,-6400,-204,-2372,8304]), (1,![-5997,-2695,-8592,-5058,-4305,109,-4777])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

theorem check69_1 :
    Thirteen.Loss.Test (select ledger ![24,28,29,31,32,33,38,40,42,45,48,53,56,60]) witness69 := by
  decide +kernel

def rows69_1 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_1

def face69 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows69_0 rows69_1) 1234308745546170347 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-7715,1176,-4643,-6095,5700,-1976,-3693]), (1,![-1804,-4731,-7217,5092,-7325,-439,-7319]), (1,![2037,2160,2256,5617,3258,735,-3867]), (1,![5749,8458,4609,-2312,-1793,9764,-4222])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,8,9,11,12,13,14,15,16,17,18,19,20,22,24,28]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 291502955 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-1566,5839,5060,-5897,5064,2111,6331]), (1,![-7080,-4333,-6880,-6521,-3932,-2640,7012]), (1,![1414,2493,-460,-4722,-6695,5289,2843]), (1,![-6738,-6395,-5179,617,3748,-7783,1629])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,23,24]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

theorem check19_1 :
    Thirteen.Loss.Test (select ledger ![27,30,31,35,37]) witness19 := by
  decide +kernel

def rows19_1 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_1

def face19 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows19_0 rows19_1) 175181395949 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![-1330,-5393,-2770,-1325,-9682,-1805,1606]), (1,![4798,7890,5972,-1340,-56,9064,2340]), (1,![1051,2926,5519,-6418,-2197,3504,9348]), (1,![-8607,-287,-5116,-7432,1178,-1510,2128])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

theorem check111_1 :
    Thirteen.Loss.Test (select ledger ![27,30,32,36,59]) witness111 := by
  decide +kernel

def rows111_1 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_1

def face111 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows111_0 rows111_1) 576460826544701405 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![3526,234,3658,8757,4799,-2372,-4546]), (1,![-6968,-3667,-8183,709,1120,-4055,-7855]), (1,![5921,5481,2593,991,-3982,8595,-4087]), (1,![-1984,7512,3593,-4670,7736,2009,953])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![24,27,29,31,32,34,36,37,38,40,41,43,45,46,47,48,52,53,56,57]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

theorem check42_2 :
    Thirteen.Loss.Test (select ledger ![59,60]) witness42 := by
  decide +kernel

def rows42_2 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_2

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 (PaidTree.union rows42_1 rows42_2)) 1959606203470315497 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![3797,1728,151,3126,-3434,3529,-4535]), (1,![-1808,-45,-1161,-9029,-6911,2424,7090]), (1,![226,3379,5588,-2277,6292,-191,3601]), (1,![9069,9250,8209,1871,-918,9034,-4023])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,24,26]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![27,30,31,35,37]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 175240116199 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![2921,4075,6060,5544,7576,-710,-461]), (1,![-6740,-558,-1041,-7436,6001,-5187,3779]), (1,![420,7558,179,147,2106,6492,-6867]), (1,![6771,5093,7883,-3732,-1466,5515,6191])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

theorem check47_1 :
    Thirteen.Loss.Test (select ledger ![24,26,27,29,31,32,34,37,40,41,43,44,45,46,47,48,49,52,53,56]) witness47 := by
  decide +kernel

def rows47_1 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_1

theorem check47_2 :
    Thirteen.Loss.Test (select ledger ![57,58,59,60]) witness47 := by
  decide +kernel

def rows47_2 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_2

def face47 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows47_0 (PaidTree.union rows47_1 rows47_2)) 2248416778231218147 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![-4544,-5146,-7979,5003,1722,-3984,-7579]), (1,![127,2431,-2725,361,-9760,5607,-3483]), (1,![-4337,-601,-3981,-2918,-1284,178,-1270]), (1,![7778,8199,3611,8143,339,7255,-5366])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24,26]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

def face14 : Ticket ledger :=
  PaidTree.finishCover rows14_0 85983206 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-5818,-8788,-6713,4392,-40,-7546,699]), (1,![-3248,-160,883,-1051,5095,-2824,3504]), (1,![7361,4632,6577,6923,2568,3108,-9326]), (1,![1183,1125,-3297,-5626,-8211,5040,491])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,9,10,12,13,14,15,16,17,18,19,24,30]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

theorem check16_1 :
    Thirteen.Loss.Test (select ledger ![31,37]) witness16 := by
  decide +kernel

def rows16_1 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_1

def face16 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows16_0 rows16_1) 140678002671 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![3293,8514,3316,-3641,-900,8718,-2718]), (1,![-3311,-4265,-7707,3176,-2366,-2610,-5556]), (1,![-3568,-70,663,557,8586,-3685,42]), (1,![8090,3049,5399,8736,4456,1892,-7856])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,9,10,12,13,14,15,16,17,18,19,20,24,25]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

theorem check17_1 :
    Thirteen.Loss.Test (select ledger ![30,31]) witness17 := by
  decide +kernel

def rows17_1 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_1

def face17 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows17_0 rows17_1) 3273652175 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![4553,-887,-1501,7663,-1923,896,-8694]), (1,![4515,4748,6931,4719,7825,1290,-4254]), (1,![-2672,-7595,-1490,4351,4275,-8267,2001]), (1,![7192,4354,6890,-218,-4096,5401,1514])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,24,27]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

theorem check18_1 :
    Thirteen.Loss.Test (select ledger ![30,31,37]) witness18 := by
  decide +kernel

def rows18_1 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_1

def face18 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows18_0 rows18_1) 140813268974 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![-467,-4734,-5020,-1302,-8846,264,672]), (1,![-4795,1295,-3565,-9392,-3284,2727,2019]), (1,![-8724,-7222,-7600,2184,2266,-8653,-2235]), (1,![806,-4872,2078,-2304,-2408,-4195,9511])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

theorem check40_1 :
    Thirteen.Loss.Test (select ledger ![24,25,26,29,30,31,34,41,43,45,46,48,49,50,56,57]) witness40 := by
  decide +kernel

def rows40_1 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_1

def face40 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows40_0 rows40_1) 218259676247097291 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![3521,-3918,-793,7164,-3320,-1507,-2349]), (1,![5017,3903,6892,6027,5366,1316,-2903]), (1,![6825,-345,6616,-2197,-7320,2487,8328]), (1,![3978,8323,2842,-2741,-2567,9476,-4084])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24,27]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

theorem check21_1 :
    Thirteen.Loss.Test (select ledger ![29,30,31,37,40,41,43,45,46,47,51,52,53,60]) witness21 := by
  decide +kernel

def rows21_1 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_1

def face21 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows21_0 rows21_1) 1168942629885313002 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-6350,-8590,-9331,-4218,-4853,-5182,3280]), (1,![-7199,33,-2089,5228,8326,-5802,-7650]), (1,![2751,-3059,2109,3148,-1029,-2335,4691]), (1,![513,-4103,2027,6705,2459,-5833,2950])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,30,32]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

theorem check43_1 :
    Thirteen.Loss.Test (select ledger ![41,42,43,52,53]) witness43 := by
  decide +kernel

def rows43_1 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_1

def face43 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows43_0 rows43_1) 13526197414658027 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![8202,6425,8753,4379,2592,3910,549]), (1,![-1813,4478,-112,-7016,-431,3663,5160]), (1,![-5393,-3607,-2051,5423,7341,-8434,-8418]), (1,![584,5063,4376,1476,6260,-376,-1481])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,30,32]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

theorem check24_1 :
    Thirteen.Loss.Test (select ledger ![41]) witness24 := by
  decide +kernel

def rows24_1 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_1

def face24 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows24_0 rows24_1) 2204394061801 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![8755,2234,5121,-303,-6735,8393,3151]), (1,![656,7465,2541,8344,5893,4042,-7377]), (1,![4650,4011,8017,1322,3422,1172,3766]), (1,![1128,4813,1743,5340,2861,3439,-4631])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,30,32]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![41]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 rows26_1) 2204394061795 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![1680,6140,6311,-2113,8266,2879,485]), (1,![7463,7050,3887,2429,-306,8745,-4823]), (1,![-4957,2982,-2516,-2857,3224,1866,-3039]), (1,![4111,1917,6221,-9025,-4601,3425,8200])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,9,11,12,13,14,15,16,17,18,19,20,24,25]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![26,30,31,34]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 20520631259 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![5594,1935,7772,-741,1085,322,5959]), (1,![-4795,4581,-183,-8375,-5504,6672,4813]), (1,![5950,7519,6264,869,4762,6441,1442]), (1,![-3209,-4325,545,-5342,-6771,-3726,6263])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,25]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

theorem check31_1 :
    Thirteen.Loss.Test (select ledger ![30]) witness31 := by
  decide +kernel

def rows31_1 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_1

def face31 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows31_0 rows31_1) 1109393373 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-782,2889,-1463,5664,8380,-1405,-6101]), (1,![8395,6714,4256,6332,-2868,9173,-3766]), (1,![3559,5010,8494,-3431,4209,443,6496]), (1,![-4029,-4633,-2753,-4004,-1950,-3697,2526])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,7,8,9,10,12,13,14,15,16,17,18,19,20,30,35]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 35435575223 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-7038,-2183,-2498,-6912,1862,-4841,4650]), (1,![-6206,-7221,-6438,-4061,-4977,-3923,801]), (1,![481,5946,5641,-4622,3025,2301,6457]), (1,![-3422,-2778,-4525,3788,7911,-7474,-6002])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,10,12,13,14,15,16,17,18,19,20,23,30,35]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 35443963829 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-8082,-3126,-6088,4831,7347,-6751,-5617]), (1,![-5878,-7846,-5111,-2621,-4264,-6936,5163]), (1,![134,3992,3614,-3689,4182,1961,1905]), (1,![290,-3565,-4872,7494,-3214,-1567,-6176])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,24,27]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

theorem check35_1 :
    Thirteen.Loss.Test (select ledger ![30,31,34,35,36,37]) witness35 := by
  decide +kernel

def rows35_1 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_1

def face35 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows35_0 rows35_1) 261072354297 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![6848,-1589,1999,3927,-6569,1472,476]), (1,![-996,2173,-4530,8159,4283,1356,-9937]), (1,![-2485,-3411,-160,3145,5552,-5748,1004]), (1,![-6776,-9005,-8686,2847,-2767,-7933,-63])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,24,27]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

theorem check36_1 :
    Thirteen.Loss.Test (select ledger ![30,31,37]) witness36 := by
  decide +kernel

def rows36_1 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_1

def face36 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows36_0 rows36_1) 140813270010 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![4138,6270,309,7155,1228,7079,-8368]), (1,![4466,572,2920,-3174,-4515,2782,3285]), (1,![-1315,-6826,-6928,4252,-7844,-2793,-1511]), (1,![7822,3707,6585,-4543,-4070,5859,4108])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,24,25]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

theorem check37_1 :
    Thirteen.Loss.Test (select ledger ![27,30,31,35,36,37,58]) witness37 := by
  decide +kernel

def rows37_1 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_1

def face37 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows37_0 rows37_1) 288230620077751283 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![2019,6241,3727,286,4032,4939,-4909]), (1,![4025,4678,2305,1638,-719,5972,-4958]), (1,![-8569,-504,-5329,6081,7754,-4804,-6852]), (1,![-2504,-6237,-7237,7762,-4805,-4104,-2084])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,24,30]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![31,37]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 rows38_1) 140678003707 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![4925,6260,6953,-3723,2335,4474,2150]), (1,![-6696,-7485,-5781,-3449,-2405,-6196,4675]), (1,![-4741,-603,-557,8611,9414,-5887,-4371]), (1,![-2898,2099,-4233,274,-357,2629,-7376])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,11,12,13,14,15,16,17,18,19,31,37,41]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

theorem check102_1 :
    Thirteen.Loss.Test (select ledger ![43,45,46,47]) witness102 := by
  decide +kernel

def rows102_1 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_1

def face102 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows102_0 rows102_1) 257425308384235 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-9035,-6738,-8697,1056,362,-7319,-1634]), (1,![-567,-1608,4016,-8973,446,-2938,9510]), (1,![-3967,-768,47,2262,7294,-4896,-310]), (1,![-1512,7169,2865,-3637,6815,3716,-2601])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,9,11,12,13,14,15,16,17,18,19,20,27,31,39,41,49]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 565701016288131 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-2137,-4866,-4318,9288,1372,-5060,-5172]), (1,![5463,-312,-1118,2491,-8937,4919,-2604]), (1,![-4544,-8714,-4630,-1650,-3919,-7074,5564]), (1,![6703,523,7658,2186,1695,-355,5956])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,9,11,12,13,14,15,16,17,18,19,20,31,39,49,50]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 1689401765657483 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![-1506,-2918,236,-5409,-2086,-1989,6524]), (1,![8691,31,3303,5065,-9199,4780,-806]), (1,![-4377,-9188,-7260,6702,966,-7625,-2131]), (1,![1739,-2654,6025,375,3173,-3878,7227])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![1,3,8,9,11,12,13,14,15,16,17,18,19,20,27,31,39,41,46,51]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 2324919620729610 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![8166,7928,7491,-778,255,8652,-1503]), (1,![-5286,248,-822,696,7802,-3856,-1115]), (1,![807,4018,6351,-9356,3844,1645,6011]), (1,![2168,-4574,1685,-3369,-4927,-2747,7769])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,11,12,13,14,15,16,17,18,19,27,29,31]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

theorem check63_1 :
    Thirteen.Loss.Test (select ledger ![41,45]) witness63 := by
  decide +kernel

def rows63_1 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_1

def face63 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows63_0 rows63_1) 37386214964203 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![4284,5185,3293,-7617,-4808,8670,2478]), (1,![-1202,-507,-2942,1883,-2019,999,-3908]), (1,![6250,-4156,4841,1579,-3921,-2618,8704]), (1,![6412,7454,7553,5993,7577,4118,-1677])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,40,43,52,53]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

def face68 : Ticket ledger :=
  PaidTree.finishCover rows68_0 13520694487809931 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-2409,-6341,-133,6109,5067,-8672,2085]), (1,![1777,4027,6938,-4132,4188,740,8184]), (1,![-8035,-5999,-7181,-6169,-2365,-4683,5117]), (1,![5144,-2750,508,2745,-7154,1515,1570])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,12,13,14,15,16,17,18,19,20,27,48,52]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

theorem check75_1 :
    Thirteen.Loss.Test (select ledger ![53,55]) witness75 := by
  decide +kernel

def rows75_1 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_1

def face75 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows75_0 rows75_1) 49821071014098859 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint176
