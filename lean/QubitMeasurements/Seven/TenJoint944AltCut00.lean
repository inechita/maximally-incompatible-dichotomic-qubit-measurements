import QubitMeasurements.Seven.TenJoint944AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness146 : List (Row 7) := [(1,![-7745,-7542,-2646,3300,-67,-4976,-5908]), (1,![4801,-1789,3350,4892,-5169,255,30]), (1,![-3667,-4529,8014,-4328,7114,6689,-7829]), (1,![1870,4404,4187,-6814,4760,5515,1945])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,11,14,15,16,17,100,102,105]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 46903072208444487855378018847741 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![473,4384,5706,-9359,6081,7040,1336]), (1,![-8139,-2524,-7643,-879,5081,-2219,-5173]), (1,![1340,-85,-1654,3138,-5950,-6699,4757]), (1,![-5632,-8624,2504,1332,1335,-781,-6986])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,14,15,16,17,100,101,105]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 44367771007988029052384612442108 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![-9712,-5684,2175,-3710,3621,-3254,-2601]), (1,![1180,7716,3528,-8578,6021,3514,6160]), (1,![-354,2387,-7471,3367,-6112,-6699,5737]), (1,![-2032,1561,-5195,1139,-3641,-5671,4729])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,11,13,16,17,19,52,55,56,57,58,59,60]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

theorem check2_1 :
    Thirteen.Loss.Test (select ledger ![61,100,107,122,201]) witness2 := by
  decide +kernel

def rows2_1 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_1

def face2 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows2_0 rows2_1) 3213876088517980551083929501757835272137343775747722542000637 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![-4486,-7593,-3266,7624,-5205,-5536,-5180]), (1,![-3648,-5179,8566,-5263,7612,7505,-7232]), (1,![-5216,-3079,-1146,372,2150,-686,-3955]), (1,![6272,-2455,3823,3744,-3214,3541,-2283])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,11,13,16,17,19,100,107]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 163526927429441592793074714225533 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![3322,-2278,6152,-510,-2439,1235,1823]), (1,![22,-5343,-7277,9834,-8050,-8710,-797]), (1,![8265,6546,2017,1350,-2640,3292,4244]), (1,![-4542,-4837,-2258,1088,4718,3430,-8832])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,12,16,17,19,20,22,100,101]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 3802951800684688204490115587582 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![2025,-3405,6903,-3105,621,5794,-320]), (1,![7891,9037,6005,-4379,-1452,2607,8719]), (1,![-1029,-1627,-3977,4519,-2068,-3635,-1592]), (1,![-5706,2018,-665,-7124,9655,6811,-4617])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,16,17,19,100,101]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 3802951800684688204490110345086 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![-541,2266,-278,-2043,3021,2574,-886]), (1,![-811,3519,3064,-7631,7995,9017,-2060]), (1,![9785,6889,7257,-1401,-5049,2710,9744]), (1,![-1812,-5917,6153,-5968,1197,2169,72])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,11,12,16,17,20,26,27,28,29,30,71]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

theorem check126_1 :
    Thirteen.Loss.Test (select ledger ![73,74,78,86]) witness126 := by
  decide +kernel

def rows126_1 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_1

def face126 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows126_0 rows126_1) 77704179292378579250388986 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![7168,2552,-545,3586,-9422,-6709,6297]), (1,![-149,-9637,-1545,7783,-3171,154,-7404]), (1,![-6912,737,-8064,2411,-114,-7102,-719]), (1,![890,-242,5681,-4554,1065,2123,2234])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,11,13,16,17,18,20,21,26,27,28,29,71]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

theorem check155_1 :
    Thirteen.Loss.Test (select ledger ![72,73,74,78,82,86,100,101]) witness155 := by
  decide +kernel

def rows155_1 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_1

def face155 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows155_0 rows155_1) 3803034345289625524454632663934 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-3462,-2608,-9346,8518,-4321,-8010,-3566]), (1,![8877,8520,-1309,4048,-6150,1041,5515]), (1,![88,505,-3284,3250,-3649,-4137,1038]), (1,![-3030,-4509,-357,689,5493,4198,-7468])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,11,13,16,17,21]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 2305018 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-4482,-8379,3976,761,936,556,-7634]), (1,![-7295,-4502,-7152,3908,-1246,-7613,-5266]), (1,![-4843,2149,2878,-6642,5829,-441,3726]), (1,![1794,-2210,-4974,6325,-7973,-6443,-314])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,11,13,16,17,18,20,21,22,54,56,57,58,59]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

theorem check12_1 :
    Thirteen.Loss.Test (select ledger ![60,61,100,103,122,223,224]) witness12 := by
  decide +kernel

def rows12_1 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_1

def face12 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows12_0 rows12_1) 40439920000725959692000522630534762933847711699361096206189772351966 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![6006,5505,-1832,3006,-5106,-31,3269]), (1,![-4317,-7694,587,497,4807,1924,-7486]), (1,![-3406,-3209,-9649,7344,-7012,-8660,-1085]), (1,![-5803,434,1783,-6063,1280,-4613,5664])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,13,16,17,19,21,22,54,56,57,58,59,60]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![61,100,103,122,201,224]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 26959949881026728312647566170949132279354344532496797531223637043706 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![-3539,2430,-7665,-209,326,-5588,3870]), (1,![-7623,-3043,214,-4690,5369,1783,-9143]), (1,![-5378,-5705,-2416,5705,-4671,-7532,-871]), (1,![646,-7229,5945,6737,-7016,-2973,-809])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![9,10,23,24,25,27,28,29,30,31,33,34,35,36]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 133068490240 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![2480,1478,5266,-8040,5253,9411,-3424]), (1,![-6055,4500,-8221,-4281,8479,697,-5816]), (1,![-5197,-5547,2150,-3750,288,-2201,-3340]), (1,![-5491,-6839,231,1717,-645,-2466,-6579])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,24,25,27,28,29,30,31,33,34,35,36]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 133060107776 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![1163,8081,-7781,-797,3035,-964,4725]), (1,![-6147,-4879,-3120,2811,-1757,-5724,-3131]), (1,![-7798,-3170,-2312,-3814,5088,-1095,-6643]), (1,![-199,911,4934,-8769,7861,8067,-4871])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![9,11,23,25,26,27,28,29,30,31,32,34,35]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 60104378880 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-180,4359,-9115,5598,-1639,-5492,2660]), (1,![248,-2151,516,2300,-2763,-1978,655]), (1,![-3878,-8275,-1569,6895,-6753,-8115,-1656]), (1,![-9211,-2806,-3764,-3978,6638,230,-9473])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,25,26,27,28,29,30,31,32,34,35]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 60095991296 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![4274,7973,-4666,614,1113,-437,5242]), (1,![-2881,1389,-4375,2119,7191,5357,-7756]), (1,![-6953,1278,-7033,1957,3082,-3725,-2540]), (1,![-5006,-5732,-3099,9554,-6126,-7564,-2429])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,38,39,40,42,43,44,45,48,49]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 912319773154816 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![-8028,-6929,-5185,8354,-4475,-7434,-5272]), (1,![-2271,-6470,7169,-4204,1584,4085,-4279]), (1,![-2475,2932,-2560,-2840,7916,5144,-4186]), (1,![4924,1232,3893,-2111,-3844,-1252,6030])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,39,40,41,42,43,44,45,47,48,49,51]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 3306781220544000 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![7163,1501,8076,-6426,152,5457,3415]), (1,![3683,4602,1208,-5692,5181,5271,1757]), (1,![-4505,-4101,3989,-4258,7793,6268,-7982]), (1,![-3849,-7728,4170,2854,-3517,-1770,-4638])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![9,11,37,40,41,42,43,44,45,46,47,48,49]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 1124937834170880 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![-1777,-6293,5782,-1932,-540,2018,-3280]), (1,![-972,-3457,-2323,7180,-9694,-9422,2789]), (1,![9461,4259,7020,-6680,-1870,2661,8637]), (1,![2525,5504,-3446,264,1487,224,2614])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![9,11,39,40,41,42,43,44,45,46,47,48,49]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

def face25 : Ticket ledger :=
  PaidTree.finishCover rows25_0 1125350151031296 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![993,-151,3544,-5849,6815,8925,-4800]), (1,![9627,5299,4885,-7995,-793,3025,8765]), (1,![-1197,7264,-7695,709,6191,959,-126]), (1,![-2212,-4372,2085,1162,-3818,-3204,-296])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![9,11,38,39,40,42,43,44,45,46,47,48,49,50]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 2249325912525312 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![-8071,-5428,-3292,9608,-5070,-8322,-2886]), (1,![1599,-2395,2787,2065,1356,4366,-4560]), (1,![2409,-6007,8574,-1153,-7364,-1063,1447]), (1,![-5146,-5357,2805,-1436,4265,3245,-8292])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![9,37,38,40,42,43,44,45,46,47,48,49,50]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 2248913595662848 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-2767,-6436,4745,-1678,1028,3675,-6120]), (1,![5285,7197,430,-7180,6355,7203,2233]), (1,![-4033,2535,-4980,112,7569,4061,-6152]), (1,![6937,583,7244,-6753,-1118,4255,4438])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,38,39,40,42,43,44,45,47,48,49,51]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 3304857075191296 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-4102,-1740,-5184,3943,-153,-5900,-4864]), (1,![-3532,-8516,-1101,6536,-5054,-5408,-8535]), (1,![6857,577,782,6456,-6675,2312,1539]), (1,![-4864,4908,-8443,167,5465,-5530,-1049])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,53,54,55,57,58,59,60,61,62,63,64,101,122]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 5316914518440863984886454588654231040 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-5173,5492,-5316,-6493,9476,-1442,1065]), (1,![-5662,-3481,-1952,841,434,-4745,-5238]), (1,![-1654,-4991,7692,-5846,1744,4906,-3651]), (1,![6199,5726,2956,-4790,2637,7164,7621])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,52,53,55,57,58,59,60,61,62,63,64]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 36798912555244326400 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-5124,4089,-3291,-5234,8480,-412,-122]), (1,![-8460,-6509,-4265,2509,986,-6573,-9006]), (1,![-1444,-5897,1280,2584,-3288,-1531,-4272]), (1,![240,2474,-8326,7721,-4035,-7366,-778])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,54,55,56,57,58,59,60,61,63,64]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 32263787730482236928 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-48,-760,8332,-5994,5271,7012,-2331]), (1,![5459,-1674,3122,3765,-4709,2867,-182]), (1,![1136,-7711,3246,6648,-6998,-74,-6633]), (1,![-8300,-6095,-3206,2383,-1024,-6526,-7107])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,52,55,56,57,58,59,60,61,63,64]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 32250276931600125440 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![6158,2315,-5251,8258,-6517,-4592,2970]), (1,![-807,3377,-5557,1293,2644,1315,-2125]), (1,![-1549,-7543,1808,4026,-6838,-8514,353]), (1,![-7681,-5130,-6185,3729,1939,-2161,-9301])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,10,11,12,14,15,66,68,69]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 959230691832896740798 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![1216,-3216,-2817,7965,-5056,-5579,-2042]), (1,![-3552,368,1716,-5913,4411,3344,-823]), (1,![3838,9195,-6579,459,4711,7470,615]), (1,![8435,2224,6769,-1167,-5724,-1366,9734])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,10,11,12,14,15,20,65,66,68,69]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 996124179980316892598 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![3978,7285,-6373,4164,2370,4835,-1145]), (1,![3033,-5529,929,8582,-8677,-6702,732]), (1,![-2979,-3376,-2255,2747,2654,3774,-7837]), (1,![-8129,-2222,-7309,1201,3468,-4175,-6059])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,11,12,14,15,20,65,68]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 332041393326773034934 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-6678,162,1313,-8162,2988,-4054,3372]), (1,![1985,3359,-7413,4418,-4817,-6379,5991]), (1,![388,-4762,5559,2333,-7955,-5574,2131]), (1,![-7162,-8124,3520,2900,-2137,-3434,-6941])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,13,14,15,65,67,68,69,70]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 2250502776992565355445 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![9490,4638,-297,4991,-3595,3252,4502]), (1,![-299,-7021,2144,6697,-9023,-8595,1318]), (1,![-3074,-191,-7439,5441,2370,798,-7442]), (1,![621,5397,-6321,787,157,-3859,4753])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,11,14,15,65,67,68,70]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 1660206966633859697588 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-9487,-9052,4917,-370,970,-2208,-7028]), (1,![1990,-1519,-7936,8144,-9570,-9022,3182]), (1,![-2447,-1781,687,-162,-1596,-3646,1386]), (1,![157,-3545,-3515,5787,-2216,647,-6208])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,7,8,11,13,14,15,68,69]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 885443715538058537405 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![3093,2263,6089,-6118,-919,-2565,9703]), (1,![9239,4511,-3480,4895,-2552,3273,2034]), (1,![-347,-8626,5877,2614,-8025,-6744,250]), (1,![-2220,309,4032,-5635,5312,6100,-1276])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,11,13,14,15,19,65,67,68,69,70]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 2250502776992565881270 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![-2366,-2649,9781,-6449,-656,-2880,4817]), (1,![4934,8092,-690,-4229,2921,3573,6525]), (1,![4577,-2052,-1645,6328,-9441,-8648,3913]), (1,![-7006,-4824,1067,-679,1375,-2031,-4347])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,11,13,14,15,68,69]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 885443715538058537406 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![-4351,-2958,5989,-6090,4049,3497,-1554]), (1,![4518,5106,4696,-6192,-1845,-2613,9834]), (1,![-5270,5974,-6021,-4806,8336,1890,-112]), (1,![-5733,-5429,2411,-1206,-3269,-8795,917])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,8,9,11,13,14,15,19,65,68,124,125,126,127,128,129,131]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

theorem check168_1 :
    Thirteen.Loss.Test (select ledger ![132,135,136,137,139]) witness168 := by
  decide +kernel

def rows168_1 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_1

def face168 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows168_0 rows168_1) 1011297926841096554759514913767577411447606 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-4809,-4079,1596,-5048,-2206,-7242,4062]), (1,![5949,1288,2000,5290,-7821,-3559,7665]), (1,![5217,6263,4601,-6396,2219,5604,4972]), (1,![-3775,6516,-8501,-2367,5387,-1863,-72])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,24,25,27,28,29,30,32,33,34,36,73,74,76]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 103892062623233042554368 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![6362,3611,480,2828,4739,9455,-5880]), (1,![5476,1893,-2275,7420,-7080,-1488,3415]), (1,![-4570,-4959,-3170,4761,17,-2328,-6173]), (1,![2940,-7666,9194,3777,-5234,1715,-3955])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![9,23,24,25,27,28,29,30,32,33,34,36,73,74,77,78,79,82,83,88]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

theorem check54_1 :
    Thirteen.Loss.Test (select ledger ![89,90]) witness54 := by
  decide +kernel

def rows54_1 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_1

def face54 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows54_0 rows54_1) 2181988322875851150425326080 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![-8788,-4422,348,-4463,3574,-1837,-4310]), (1,![-781,-6374,213,7961,-3333,273,-6848]), (1,![-53,-1984,-462,3556,-8069,-8654,5816]), (1,![4704,-5988,9980,-2009,-3314,4651,-832])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![9,11,23,24,25,27,28,29,34,35,73,74,76,77,83,89]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 628896433989682184226605568 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![2031,9553,-5791,-1094,2200,-1829,6159]), (1,![8988,-2608,3602,5267,-4344,4980,-2082]), (1,![-3152,-105,-7257,8138,-1895,-3894,-3578]), (1,![2268,-1378,898,2194,-8525,-7528,6701])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![9,11,23,24,25,27,28,29,34,35,72,73,74,76,78,79,82,87,88,89]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

theorem check59_1 :
    Thirteen.Loss.Test (select ledger ![90,96]) witness59 := by
  decide +kernel

def rows59_1 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_1

def face59 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows59_0 rows59_1) 81555151099996701151937432064 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![7894,5034,430,2616,1933,7885,-1258]), (1,![-2644,3670,-6580,3361,6790,1475,-5768]), (1,![3963,-6930,5716,3541,-2447,5503,-7707]), (1,![3868,3626,-4882,8325,-6645,-2315,2393])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![9,23,24,27,28,29,34,72,73,74,77,78,79,82,83,88]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 325082986314263525010178560 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![-1480,-7293,6209,-2295,-7954,-4151,2558]), (1,![89,-3732,6719,-4940,4887,3260,-2500]), (1,![-5914,3696,-4014,-6631,684,-6381,9295]), (1,![7925,4383,410,5132,-3516,5604,-887])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![23,24,27,28,29,30,72,73,79,82,85,88,89,90,98]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 319123185085322148431100116992 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![-228,-6761,-347,8908,-7162,-3639,-3406]), (1,![4911,4182,-3169,3170,-4793,-1929,7241]), (1,![2194,6002,-6344,1113,5038,4497,-3096]), (1,![-8426,869,-7040,-3056,575,-7925,5134])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![23,24,25,27,28,29,30,34,35,74,75,76,77,78,79,83,87,88,89,90]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

theorem check65_1 :
    Thirteen.Loss.Test (select ledger ![91]) witness65 := by
  decide +kernel

def rows65_1 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_1

def face65 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows65_0 rows65_1) 4807879095141448802837200896 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![2709,36,-5135,6865,-6419,-3646,918]), (1,![38,5235,-6946,-304,4474,1525,948]), (1,![6238,7968,4,-4792,4243,6220,7905]), (1,![-7329,3014,-5037,-5458,4556,-6758,5979])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![23,24,27,29,30,34,35,72,74,75,77,78,79,87,88,89,90,91,141,142]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

theorem check81_1 :
    Thirteen.Loss.Test (select ledger ![146,148,149,150,153,154,155,158,160,161,162,163,165,167,174,175,177]) witness81 := by
  decide +kernel

def rows81_1 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_1

def face81 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows81_0 rows81_1) 263653881769386902279510703216763275772134920955101184 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![-5822,-4830,520,-1571,2668,-2234,-3008]), (1,![3878,5790,-2952,1340,7824,7537,-4959]), (1,![7090,-5645,4122,8261,-4592,4894,-8041]), (1,![884,-3356,8603,-5241,3251,3774,-1301])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![23,24,27,28,29,35,72,77,78,79,82,87,88,89,90,91,92,96,141,142]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

theorem check267_1 :
    Thirteen.Loss.Test (select ledger ![146,147,148,150,153,154,155,156,158,160,161,162,163,164,165,167,171,172,173,174]) witness267 := by
  decide +kernel

def rows267_1 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_1

theorem check267_2 :
    Thirteen.Loss.Test (select ledger ![175,184,185,187,191,192,193,194,195,196,197,198]) witness267 := by
  decide +kernel

def rows267_2 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_2

def face267 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows267_0 (PaidTree.union rows267_1 rows267_2)) 800600283544495662586496304009881982734601445799951717105664 (by decide +kernel)

def witness244 : List (Row 7) := [(1,![8514,2946,591,6778,3634,9529,-9082]), (1,![-1553,-7137,8514,-5146,3448,928,-2020]), (1,![-4771,5178,-5160,-4603,8143,-1440,3172]), (1,![1521,3681,711,-2522,2929,2500,1831])]

theorem check244_0 :
    Thirteen.Loss.Test (select ledger ![23,24,27,28,29,30,72,77,79,82,85,87,88,89,90,92,97,98,99,141]) witness244 := by
  decide +kernel

def rows244_0 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_0

theorem check244_1 :
    Thirteen.Loss.Test (select ledger ![142,146,147,148,149,150,153,158,160,161,164,165,167,175,177,185,186,187,190,194]) witness244 := by
  decide +kernel

def rows244_1 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_1

theorem check244_2 :
    Thirteen.Loss.Test (select ledger ![195,197]) witness244 := by
  decide +kernel

def rows244_2 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_2

def face244 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows244_0 (PaidTree.union rows244_1 rows244_2)) 278105270506431203327430133217172612917140266487359626805248 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-2108,-4974,2283,-629,-8425,-5576,3821]), (1,![-6009,-3788,-668,-2758,5019,-2900,-2899]), (1,![-7544,-699,-442,-8788,1947,-6990,7880]), (1,![-1586,7772,-9702,3840,99,-3409,3858])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![23,24,27,28,29,30,72,73,77,82,83,85,88,89,90,98,99,141,142,146]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

theorem check72_1 :
    Thirteen.Loss.Test (select ledger ![147,148,149,150,151,153,161,190,212,216,217,220]) witness72 := by
  decide +kernel

def rows72_1 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_1

def face72 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows72_0 rows72_1) 2007515561501146808215782000451847654304993093444589335766219358208 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![4583,3449,-3299,3709,-3203,-1507,5244]), (1,![-2832,2978,-6568,-2106,-782,-6407,6563]), (1,![5507,8684,-89,-7567,5969,7449,3055]), (1,![-6373,1950,-6778,-4952,7313,1078,-4480])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![9,10,23,24,25,27,28,29,30,34,36,74,76]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 94447329657480875607552 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-4041,8044,-9631,568,2837,-4384,3744]), (1,![3156,3243,1501,-2966,-3267,-2877,8635]), (1,![-8212,-878,1792,-8063,3590,-3757,2949]), (1,![2499,4898,1323,-5084,8269,7640,-1644])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![9,23,24,25,27,28,29,34,35,72,74,76,77,89]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 619220305066282281183740416 (by decide +kernel)

def witness179 : List (Row 7) := [(1,![-4701,-4291,6676,-7030,2641,-519,-134]), (1,![8040,1609,4209,718,3430,9047,-3894]), (1,![-3420,5018,-4756,-3982,8984,2331,-869]), (1,![-1243,7335,-3882,-5847,732,-3526,9167])]

theorem check179_0 :
    Thirteen.Loss.Test (select ledger ![9,23,24,25,27,28,29,72,74,77,88,89,90,91,141,142,143,145,146,147]) witness179 := by
  decide +kernel

def rows179_0 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_0

theorem check179_1 :
    Thirteen.Loss.Test (select ledger ![148,150,153,154,156,157,160,161,162,163,183]) witness179 := by
  decide +kernel

def rows179_1 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_1

def face179 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows179_0 rows179_1) 12259986559852955655608476456260384760283712781752992256 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![501,5266,-5605,1104,-2169,-3636,6108]), (1,![-6379,-2677,-6455,5460,-4986,-9119,-350]), (1,![6856,8062,-4327,2858,-4167,219,7882]), (1,![-3469,-303,2858,-7796,7283,1887,-649])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![9,11,23,26,27,28,29,30,34,35,72,76,78]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 382511685112494890682880 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-9108,-4716,-2261,-446,-1495,-7572,1208]), (1,![-2114,-8129,2513,2977,38,690,-8078]), (1,![-3543,2417,5560,-8577,7409,2357,2150]), (1,![-70,-2412,7592,-4167,6546,6051,-5352])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![11,23,25,26,27,28,29,30,34,35,72,76,78]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 382511685112494924236800 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![2688,-1873,1573,3037,2751,4087,-6729]), (1,![5025,2270,3351,-314,6442,7605,-4564]), (1,![1249,-9128,9088,-820,-4848,152,-2445]), (1,![-8120,-2828,1922,-9486,5235,-5041,5281])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![23,24,27,28,29,30,35,72,77,79,82,85,87,88,89,90,92,97,99]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 799598804503954853750038855680 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![1216,-3610,-1184,5450,-5993,-4195,1287]), (1,![7306,-3334,9814,-1223,-6362,1666,7639]), (1,![6656,3816,-1333,7633,210,7981,-6308]), (1,![911,7828,-690,-3242,4852,3989,419])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,24,25,27,28,29,30,35,71,73,74,77,78,79,82,83,88,89]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

theorem check95_1 :
    Thirteen.Loss.Test (select ledger ![96,97,99]) witness95 := by
  decide +kernel

def rows95_1 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_1

def face95 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows95_0 rows95_1) 872453838301681425774899371008 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-5154,-20,-762,-5452,6734,3552,-4724]), (1,![-2784,5787,-684,-7610,3264,-3132,5403]), (1,![6587,-4053,9912,-3332,-5217,2491,6536]), (1,![4720,7075,-827,1111,4093,8447,-2400])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,24,25,27,28,29,35,71,73,74,77]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 181811109590516690329088 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![5293,7966,-4880,5946,-1934,1516,603]), (1,![3725,749,4762,-3409,4721,8124,-1753]), (1,![-7587,5995,-5449,-4372,7253,-3719,1524]), (1,![727,-154,4878,-5821,-4620,-4224,9707])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![9,11,24,27,28,29,35,71,72,73,74,77,78,79,80,82,83,84,88,96]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

def face96 : Ticket ledger :=
  PaidTree.finishCover rows96_0 79573799600695291266518223360 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![3247,1924,-4029,8431,-2166,1918,-4424]), (1,![-2625,1357,-5082,2203,4955,1602,-7577]), (1,![8540,-3275,6913,4872,-4939,6388,-2173]), (1,![3100,9149,-3182,550,6807,7275,-4275])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![24,27,28,29,30,35,71,73,74,77,78,83,84]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 29498262235245275217133568 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![990,-9166,5976,-1010,-7704,-3133,3908]), (1,![8131,2125,3016,4821,-5613,5037,-960]), (1,![-4783,-2266,3591,-8353,-735,-5537,8967]), (1,![3163,-2513,6501,-2437,2929,5842,-1840])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![27,28,29,30,35,71,73,77,80,82,83,84,88]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 344706780233828353924136960 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![1347,-5119,6429,-4598,-6384,-2080,5470]), (1,![4334,7128,108,-2961,5995,5647,1773]), (1,![-5607,-1965,2636,-8313,-2002,-6586,8176]), (1,![-6924,4371,-7189,982,4391,-4515,-282])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![24,28,29,30,35,72,73,77,80,82,83,84,88,93,94,97,99,142,144,147]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

theorem check100_1 :
    Thirteen.Loss.Test (select ledger ![148,149,150,153,154,156,158,160,161,163,165,166,167,175,179,180,181,182,183,184]) witness100 := by
  decide +kernel

def rows100_1 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_1


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
