import QubitMeasurements.Seven.TenJoint864Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint864
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-6123,-1740,-8359,-7919,108,-1037,-454]), (1,![-7057,-8678,-3178,1732,-5653,-7823,-576]), (1,![1727,4548,-1592,-1037,5606,2620,-3055]), (1,![-3115,-975,-4181,5762,6049,-5553,-9493])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,21]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 2490363 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![6536,8299,3222,-5818,2730,9241,1716]), (1,![1665,-2795,2892,-3293,-9461,2615,9737]), (1,![6939,4468,8668,7435,-1409,1769,-88]), (1,![-2517,-1824,-2468,25,1013,-2149,-1490])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,21,23]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 11009787 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![-4451,-5150,-6352,-3058,244,-2449,601]), (1,![2886,5411,-2955,-3292,9285,4481,-5807]), (1,![-8472,-6374,-6907,2301,523,-7883,-4002]), (1,![-267,1882,1787,8631,3665,-3428,-7063])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,21]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 2619387 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![8956,8494,7076,5322,4214,3982,-4551]), (1,![4379,4677,3199,-7285,-1887,8543,7086]), (1,![-155,-2372,6220,4116,-8869,-3329,5351]), (1,![-751,-583,-994,-1284,-75,251,648])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,21,22,23]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 15204283 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-3268,891,-5296,-7540,4022,1268,-770]), (1,![5811,2057,1287,-5580,-3727,7620,8549]), (1,![-5069,-5492,-5873,-3287,-6392,-3005,4174]), (1,![-5462,-8050,-5982,1096,-5390,-5593,2981])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,19,26,27,28]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

theorem check4_1 :
    Thirteen.Loss.Test (select ledger ![41,43,44]) witness4 := by
  decide +kernel

def rows4_1 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_1

def face4 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows4_0 rows4_1) 28587772739582 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![5736,5546,6026,2699,2008,3136,-2698]), (1,![5462,3733,2705,-6887,-2586,8309,6872]), (1,![1219,4183,-2616,-4542,8960,4109,-4630]), (1,![5980,6147,7036,4964,2996,2054,-4902])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,19,21,22,23]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

theorem check5_1 :
    Thirteen.Loss.Test (select ledger ![28,37,41,43,44]) witness5 := by
  decide +kernel

def rows5_1 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_1

def face5 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows5_0 rows5_1) 28725025177534 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-166,-1634,4652,7054,-6850,-3679,1487]), (1,![-6506,-9168,-7933,-4798,-5371,-4072,5656]), (1,![6687,1919,3198,-5164,-3987,7791,8051]), (1,![-3594,-3095,-2274,-739,-2885,-3026,979])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,19,22,23,28]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

theorem check6_1 :
    Thirteen.Loss.Test (select ledger ![41,43,44]) witness6 := by
  decide +kernel

def rows6_1 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_1

def face6 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows6_0 rows6_1) 28587584126942 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![-8512,-6139,-7694,3054,2327,-7991,-4173]), (1,![4811,3710,3402,4768,6471,2488,-4257]), (1,![-2077,-2971,3304,7815,-5571,-5416,428]), (1,![246,-6301,-4277,-2615,-4653,774,8017])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,19,22,41]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 2199028234238 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-173,130,-1016,-6178,-6192,2948,5660]), (1,![-9609,-5641,-7194,-78,1872,-7977,-3884]), (1,![2703,8251,4665,-620,6666,3248,-6956]), (1,![562,-258,5042,7837,-3700,-4136,-2116])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,19,21,23,28]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

theorem check47_1 :
    Thirteen.Loss.Test (select ledger ![37,41,43,44]) witness47 := by
  decide +kernel

def rows47_1 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_1

def face47 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows47_0 rows47_1) 28725020983038 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-9114,-7948,-7197,649,-564,-7725,-2904]), (1,![-2880,-2828,1000,5670,-3184,-5729,-2006]), (1,![-2747,-4928,-3402,-6691,-3741,1623,7612]), (1,![1033,-2126,5967,4758,-8691,-2201,5440])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,22,23,25,29]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 583270393 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![9920,7279,7523,15,936,7265,1342]), (1,![-213,-2564,5831,9636,-8422,-6500,-375]), (1,![752,1324,1209,583,388,196,-1034]), (1,![-980,6218,2814,2604,5293,-2217,-9847])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,22,23,26,27,28]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

theorem check62_1 :
    Thirteen.Loss.Test (select ledger ![29,32,33,44]) witness62 := by
  decide +kernel

def rows62_1 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_1

def face62 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows62_0 rows62_1) 17606090423292 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![8745,2376,4381,-5908,-4164,8474,5356]), (1,![-3818,-3834,-6142,-2422,4121,-662,-117]), (1,![2002,7098,6301,4576,-366,-1661,-5755]), (1,![2217,5409,-1833,-6186,8095,4997,-6177])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,10,12,13,14,15,16,17,22,23]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 12842749 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![3878,6051,808,-7524,1771,7603,2428]), (1,![1979,-1010,3435,-2387,-8733,2474,8724]), (1,![-747,-1678,-1912,2934,3983,-1954,-3526]), (1,![-8970,-7716,-9158,-5391,2172,-5677,-2355])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,9,10,11,12,13,14,15,16,17,19,20,21,23,25]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

theorem check56_1 :
    Thirteen.Loss.Test (select ledger ![29]) witness56 := by
  decide +kernel

def rows56_1 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_1

def face56 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows56_0 rows56_1) 582745843 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![2013,5549,939,795,5637,1952,-7621]), (1,![721,-5051,-7557,2865,8201,-66,-4023]), (1,![9324,6569,5280,-5223,802,9769,5069]), (1,![2911,-723,3758,7991,-555,-858,130])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,12,13,14,15,16,17,19,20,21,22,25]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

theorem check39_1 :
    Thirteen.Loss.Test (select ledger ![29]) witness39 := by
  decide +kernel

def rows39_1 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_1

def face39 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows39_0 rows39_1) 578549747 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![-9429,-9452,-7384,-612,-512,-8567,-2250]), (1,![-1271,1151,4467,8226,-3652,-5125,-3426]), (1,![1246,-7,-3058,3470,9270,139,-9051]), (1,![2812,3052,4018,4461,-660,542,-1119])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

theorem check40_1 :
    Thirteen.Loss.Test (select ledger ![25,29]) witness40 := by
  decide +kernel

def rows40_1 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_1

def face40 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows40_0 rows40_1) 586940371 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-1051,628,696,-3173,-3788,880,5089]), (1,![-6508,-7978,-4577,5316,674,-8958,-5076]), (1,![7112,5991,7718,7463,244,1619,-4288]), (1,![2437,194,-4357,-2442,9226,4042,-5470])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

theorem check41_1 :
    Thirteen.Loss.Test (select ledger ![25,29,41,43,45,47]) witness41 := by
  decide +kernel

def rows41_1 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_1

def face41 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows41_0 rows41_1) 186917563662259 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-6934,-6351,-8394,-5502,2422,-3766,-1323]), (1,![1441,-1950,4393,4562,-7277,-1339,9633]), (1,![52,6785,3139,-6093,-3343,3068,1394]), (1,![-7059,-3132,-600,3431,-5476,-8637,-1871])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,8,9,10,11,12,13,14,15,16,17,20,22,23,25,29]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 584318945 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![-4648,-5597,-7519,-1787,3903,-3702,-5523]), (1,![-1237,220,-4025,-5186,2358,1395,-189]), (1,![-4620,2486,-554,-7901,-8748,-1358,4329]), (1,![7450,7901,5190,-2733,1634,9082,7120])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,10,11,12,13,14,15,16,19,20,21,25,29]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 574226419 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![2427,-3961,-5093,-2956,3859,4411,8466]), (1,![1293,4426,-207,-4374,4492,4738,-2733]), (1,![-3296,4079,13,-8250,-8054,2488,4408]), (1,![-9031,-6933,-8602,-2012,182,-7203,-1183])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,10,11,12,13,14,15,16,19,20,26,28,34,45]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

theorem check110_1 :
    Thirteen.Loss.Test (select ledger ![46,47,48]) witness110 := by
  decide +kernel

def rows110_1 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_1

def face110 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows110_0 rows110_1) 527783098449908 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-1753,7577,4307,-3875,-7057,1546,-1402]), (1,![3287,1898,7913,8996,-5878,-4348,-4987]), (1,![8804,5872,4278,-1568,3775,8758,1526]), (1,![-2931,2116,-715,-1249,1173,-1409,-8414])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,11,12,13,14,15,16,20,26,28,29,30,31,32]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

theorem check22_1 :
    Thirteen.Loss.Test (select ledger ![33]) witness22 := by
  decide +kernel

def rows22_1 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_1

def face22 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows22_0 rows22_1) 16979721204 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-8635,-7832,-5256,-1749,-5152,-7812,2190]), (1,![-2919,1557,-534,-6034,-3661,-173,1395]), (1,![2238,-3464,-4843,-7763,1515,5743,8363]), (1,![3448,4921,6973,499,-7599,2437,4827])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,8,9,10,11,12,13,14,15,16,17,19,20,22,23,25]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

theorem check72_1 :
    Thirteen.Loss.Test (select ledger ![26,28,29,30,31,32,33,35,38,39,40,41,43,45,47,48,49,50,51]) witness72 := by
  decide +kernel

def rows72_1 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_1

def face72 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows72_0 rows72_1) 4411017158983638 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![2070,-746,4165,8412,-829,-2935,-1874]), (1,![6117,9946,8978,-1681,-1136,6552,-2407]), (1,![218,-257,-1301,5119,8432,-1928,-8536]), (1,![7631,-658,-575,425,5186,6687,4221])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,12,13,14,15,16,17,19,20,22,25,26]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

theorem check71_1 :
    Thirteen.Loss.Test (select ledger ![28,29,30,33,38,41,45,47,48,51]) witness71 := by
  decide +kernel

def rows71_1 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_1

def face71 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows71_0 rows71_1) 2711681127675894 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![-9252,-4592,-5499,-3078,-3948,-6233,546]), (1,![-3446,19,-3512,-611,8243,-2020,-7331]), (1,![197,3175,6442,6968,-2816,-4676,-6753]), (1,![-1570,-8295,-3989,6448,2917,-5932,571])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,9,10,11,12,13,14,15,16,17,19,20,23,25,26,28]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![29,30,31,32,33,34,36,37,38,39,40,41,43,45,47,48,49,50,51]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 4411206133350132 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![5564,3352,-911,-5479,8303,8959,466]), (1,![7258,172,5352,4644,-4088,3398,7596]), (1,![3178,8380,8386,1635,-3758,1895,-6005]), (1,![2499,-4300,435,6762,449,-2140,2450])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,9,11,12,13,14,15,16,17,20,22,23,25,26,28,29]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

theorem check34_1 :
    Thirteen.Loss.Test (select ledger ![30,31,32,33]) witness34 := by
  decide +kernel

def rows34_1 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_1

def face34 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows34_0 rows34_1) 17025989604 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![-8421,-9930,-7293,953,-516,-7469,2611]), (1,![3132,1022,4710,3154,-6631,147,5626]), (1,![-304,-488,-4788,-9433,1974,5638,7696]), (1,![-4377,287,1295,-359,-7201,-3518,1511])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,10,11,12,13,14,15,16,17,19,20,22,23,25,26]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

theorem check112_1 :
    Thirteen.Loss.Test (select ledger ![28,29,30,31,32,33,34,36,37,38,45,46,47,48,49,51]) witness112 := by
  decide +kernel

def rows112_1 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_1

def face112 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows112_0 rows112_1) 3343030591160244 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![1151,4791,6273,6515,-2902,-2115,-2643]), (1,![7106,5825,3241,2641,4280,4942,-3769]), (1,![6389,6509,4893,-7061,-2269,8347,3572]), (1,![-2709,859,-5118,-838,8252,-1191,-8126])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,9,10,12,13,14,15,16,17,20,22,23,24,25,42]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 4398110734067 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![3331,3769,8455,7834,-7458,-1885,-8]), (1,![-52,-1713,622,-1938,-6016,452,6171]), (1,![-1287,-6813,-3755,-369,-2848,-1100,7213]), (1,![9339,6036,3741,-5893,219,9747,3140])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,9,10,12,13,14,15,16,17,19,20,22,23,24,25,28]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

theorem check121_1 :
    Thirteen.Loss.Test (select ledger ![34]) witness121 := by
  decide +kernel

def rows121_1 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_1

def face121 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows121_0 rows121_1) 17513051892 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-1563,2595,-371,900,3057,-1445,-4313]), (1,![-7499,-5900,-1753,5621,-3475,-7694,3609]), (1,![-6284,-1732,-7493,-1420,8747,-2868,-5714]), (1,![-1345,7445,6373,8097,-1430,-5520,-5975])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,9,10,12,13,14,15,16,17,20,22,23,24]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 30668501 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![5664,-3386,922,7010,8833,749,-1987]), (1,![-7599,-7922,-6020,3096,808,-9769,-3972]), (1,![-1258,-4935,-7778,-4628,1454,1987,8597]), (1,![-2928,1184,-1548,-4454,-4381,195,2518])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,20,34,41,46]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 72584948482038 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-7268,-8673,-9930,-2852,6038,-4830,3902]), (1,![-1271,4432,1072,-8649,-7513,6081,5490]), (1,![4622,-2242,100,3829,2478,1226,2849]), (1,![4917,286,468,-1540,-963,6178,6819])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,9,10,11,12,13,14,15,16,17,20,36]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 68720787190 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![154,323,3415,4958,-3187,-4261,-2241]), (1,![2303,6768,7825,439,-6347,1511,773]), (1,![-4872,-6937,-3553,4892,-1228,-8744,-872]), (1,![-8421,-2440,-3804,-7160,-6931,-1755,9675])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,9,10,11,12,13,14,15,16,17,20,22,23,34,37]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

theorem check50_1 :
    Thirteen.Loss.Test (select ledger ![38,40,41,45,46,47,50]) witness50 := by
  decide +kernel

def rows50_1 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_1

def face50 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows50_0 rows50_1) 1375918556970934 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-1704,-4589,-1027,7736,-928,-9225,-290]), (1,![4429,3966,8114,3095,-6005,-247,1367]), (1,![5567,3799,-775,5397,7926,-1499,-9168]), (1,![-6816,-6983,-5700,-1197,-475,-3546,3739])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,9,10,11,12,13,14,15,16,17,22]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 4456127 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![-9477,-6982,-6853,6198,3141,-9650,-1431]), (1,![1521,2625,6163,6229,-5430,-2446,485]), (1,![821,1552,-2347,90,6300,897,-5166]), (1,![-2679,-6475,-3087,-4770,-4577,252,8427])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,9,10,12,13,14,15,16,17,20,21,22,23,34]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

theorem check122_1 :
    Thirteen.Loss.Test (select ledger ![42]) witness122 := by
  decide +kernel

def rows122_1 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_1

def face122 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows122_0 rows122_1) 4415242368703 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-8610,-7979,-6992,2315,-23,-8055,-1215]), (1,![4692,5147,4320,3037,1976,2572,-2551]), (1,![1733,-1482,-1562,-8743,-2390,5160,6405]), (1,![-913,2762,-5476,-2992,9506,1360,-7139])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,10,12,13,14,15,16,17,22,23,42]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 4398059353339 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![-4565,-565,-2200,4306,4030,-4908,-4517]), (1,![-6505,-2204,-5341,4024,7336,-6104,-5880]), (1,![4544,6856,2296,-4765,5082,6167,-5523]), (1,![-4022,-6914,-7832,-6523,2026,-770,3809])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,10,12,13,14,15,16,17,20,21,23,34,42]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

def face123 : Ticket ledger :=
  PaidTree.finishCover rows123_0 4415238173951 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![864,-1721,-1474,-1320,-2621,1465,3995]), (1,![-8014,-9536,-8297,2259,6171,-8676,-696]), (1,![5320,-333,4878,9033,3604,-2196,-2999]), (1,![-2590,2444,2274,3397,6484,-4212,-8634])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,10,11,12,13,14,15,16,17,20,34,41]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 2216204434678 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![-8578,-7999,-6669,3596,787,-9037,-3671]), (1,![881,2140,-4085,-5247,7485,4222,-2782]), (1,![-4354,-5112,-4122,-6233,-6492,-398,8702]), (1,![-2582,-2297,-4672,-4546,1090,569,1742])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,10,11,12,13,14,15,16,17,19,23,38,39,40,41,45,47]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

theorem check82_1 :
    Thirteen.Loss.Test (select ledger ![50]) witness82 := by
  decide +kernel

def rows82_1 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_1

def face82 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows82_0 rows82_1) 1305944945065392 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![5287,5840,1310,-3983,5810,7232,-182]), (1,![3354,2620,3792,-4077,-7120,4476,9302]), (1,![-6767,-7639,-8196,-2522,-1182,-5256,845]), (1,![-3870,-806,-4087,-7819,-3759,-118,3564])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,11,12,13,14,15,16,19,41,43,45,47]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 186916977376752 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![-172,-4068,2082,4741,-6053,-3012,3302]), (1,![1973,5359,1261,1369,7929,1403,-7044]), (1,![2302,113,-3203,-8571,614,6378,6040]), (1,![-9527,-7395,-9154,-1473,294,-6947,-1725])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,11,12,13,14,15,16,17,23,38,40,41,47,50]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 1270210816638448 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-6040,-108,1303,-690,-8174,-5260,-515]), (1,![4134,-1288,885,-1766,-5307,3897,8577]), (1,![-6097,-6918,-9317,-5323,-1432,-2711,4930]), (1,![-3040,-7103,-3269,8249,1719,-7055,-1359])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,12,13,14,15,16,19,38,40,41,45,47,50]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 1305395180729844 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-1574,-2984,-1244,6207,4708,-5233,-4068]), (1,![6775,6401,8384,6472,7013,1666,-8649]), (1,![3613,2591,2306,1338,5202,2340,-2936]), (1,![6209,6587,4777,-4216,1253,8022,115])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,10,11,12,13,14,15,16,39,40,41,45,47]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 179770151271860 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint864
