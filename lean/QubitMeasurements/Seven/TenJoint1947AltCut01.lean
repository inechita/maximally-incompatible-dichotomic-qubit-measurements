import QubitMeasurements.Seven.TenJoint1947AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness314 : List (Row 7) := [(1,![1866,4693,5791,-5431,1700,8162,-5078]), (1,![8718,7515,3765,1536,5967,1841,1521]), (1,![-1256,3590,-5882,-7437,-2317,933,6177]), (1,![-4349,-2931,-4203,-3580,7491,-5394,-5806])]

theorem check314_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,13,14,16,21,22,23,24,28,35,36,38,39,40,48,50,53,60]) witness314 := by
  decide +kernel

def rows314_0 : PaidTree.Certified ledger witness314 :=
  PaidTree.certify check314_0

theorem check314_1 :
    Thirteen.Loss.Test (select ledger ![62,126,129,130,131,133,134,136,138,150,151,152,153,165,166,167,199,204,205,208]) witness314 := by
  decide +kernel

def rows314_1 : PaidTree.Certified ledger witness314 :=
  PaidTree.certify check314_1

theorem check314_2 :
    Thirteen.Loss.Test (select ledger ![215,216]) witness314 := by
  decide +kernel

def rows314_2 : PaidTree.Certified ledger witness314 :=
  PaidTree.certify check314_2

def face314 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows314_0 (PaidTree.union rows314_1 rows314_2)) 158457750137312969983555519573027220166786301863892363414899614081 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![6284,3099,4955,3196,8938,-903,-4476]), (1,![-6429,-6208,2089,-832,1276,-449,-8855]), (1,![-4191,-4846,-7500,930,2636,-9696,1064]), (1,![1263,-5324,3850,9392,-3392,-2224,640])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![14,16,21,22,23,24,28,29,35,36,39,40,49,50,52,60,62]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 5770801725705371648 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![6550,9336,-1282,-3075,280,4061,6543]), (1,![3609,-3397,5618,7875,-3061,297,1114]), (1,![6517,866,1470,5340,9457,-6471,-1911]), (1,![1255,731,8038,54,1051,6444,-7230])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,21,22,23,24,29,35,36,40,52,62]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 4616190821214044160 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![8550,8883,5887,2364,-842,6208,5511]), (1,![4147,1987,822,3545,8652,-4744,-2294]), (1,![-2987,3226,-1152,-8732,-1521,4782,-1537]), (1,![-875,-2592,-7958,2363,-4702,-4009,7873])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![9,12,14,16,20,21,22,23,24,28,30,32,35,38,39,40,47,59,60,61]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,77,83,95,100,102,104,109,115]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 42214072262246459615396377784308224 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![3825,-1578,2476,7046,8908,-6101,-3484]), (1,![7933,5016,2249,6326,-1403,938,7800]), (1,![-1698,-2927,-8715,1131,-358,-6674,5094]), (1,![-4420,-7985,-3584,3005,-4306,-4164,1023])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,23,24,28,36,38,39,40,47,59]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 576603482957627392 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-3127,1096,5926,-6011,839,6249,-8314]), (1,![8179,7895,6975,3052,-88,5798,3445]), (1,![-1124,-5988,1694,5070,-1189,-2611,-1369]), (1,![-4694,-771,-3653,-5369,-9892,4527,4137])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,23,24,28,35,36,38,40,60]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

def face80 : Ticket ledger :=
  PaidTree.finishCover rows80_0 1152922982376620032 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![6535,1814,2853,6392,-2596,733,6216]), (1,![-5372,-1682,1495,-4264,-8973,7078,-313]), (1,![4257,9680,124,-5665,977,5920,2849]), (1,![-3208,-390,-9465,-2974,-3432,-3780,7289])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![14,16,21,22,23,24,29,32,35,36,42,60,62]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

def face82 : Ticket ledger :=
  PaidTree.finishCover rows82_0 5764612029023338496 (by decide +kernel)

def witness342 : List (Row 7) := [(1,![4597,7307,4571,-2567,6688,2658,-8806]), (1,![2400,-5998,7738,6086,-5064,3388,2484]), (1,![-4605,-611,4125,-2521,-4819,7132,-2350]), (1,![-7203,3199,-1482,-7071,-2528,5529,-3276])]

theorem check342_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,20,22,23,24,26,29,31,32,35,41,42,53,60,62,64,67,68]) witness342 := by
  decide +kernel

def rows342_0 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_0

theorem check342_1 :
    Thirteen.Loss.Test (select ledger ![69,73,75,76,77,80,82,83,84,91,100,107,109,110,111,112,123,171,172,173]) witness342 := by
  decide +kernel

def rows342_1 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_1

theorem check342_2 :
    Thirteen.Loss.Test (select ledger ![174,175,176,178,179,180,181,185,187,188]) witness342 := by
  decide +kernel

def rows342_2 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_2

def face342 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows342_0 (PaidTree.union rows342_1 rows342_2)) 643453572065711830724678199930526388632754202612092485632 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![-8911,-6254,1681,-4159,-3849,2672,-6811]), (1,![3521,-6603,7183,9009,5248,-5813,-5240]), (1,![1548,943,-5015,762,6040,-7415,175]), (1,![2403,4047,4518,-966,4597,2015,-5110])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,21,22,23,24,29,32,35,41,42,64,67,68,69,74,75,76,91]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

theorem check201_1 :
    Thirteen.Loss.Test (select ledger ![95,104,109,114,115,118,119]) witness201 := by
  decide +kernel

def rows201_1 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_1

def face201 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows201_0 rows201_1) 1059897920748119954773080044826902528 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-7412,-7149,-2846,-1554,-3810,-2081,-1674]), (1,![-3169,1838,-3469,-4580,-8875,6520,5791]), (1,![-567,-6677,8704,5091,-799,1571,-5584]), (1,![5889,-954,-2020,7118,2463,-7119,5697])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,21,22,23,29,32,35,38,41,42,62]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 4611692929581432832 (by decide +kernel)

def witness436 : List (Row 7) := [(1,![-3571,-9755,4769,4313,-1532,-1655,-4820]), (1,![-6103,-426,-8322,-5748,-7056,846,5076]), (1,![-4322,1014,1769,-5251,-6910,9308,-846]), (1,![-5594,-1902,2204,-4557,310,3144,-7090])]

theorem check436_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,21,22,23,32,35,36,38,41,42,62,189,199,201]) witness436 := by
  decide +kernel

def rows436_0 : PaidTree.Certified ledger witness436 :=
  PaidTree.certify check436_0

def face436 : Ticket ledger :=
  PaidTree.finishCover rows436_0 4018129748364399023950384704530807464607524890580537856606208 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-3133,-8500,3521,3130,-5924,968,-325]), (1,![140,2758,103,-1729,-3565,4183,2266]), (1,![-3081,4201,-7785,-5686,-5447,3044,5281]), (1,![8980,1575,-5193,7407,4743,-8502,8176])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![14,15,20,21,22,23,24,29,32,35,36,42,60,67,68,70,73,74,75,76]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

theorem check87_1 :
    Thirteen.Loss.Test (select ledger ![95,98,104,107,109,114,119,199,201]) witness87 := by
  decide +kernel

def rows87_1 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_1

def face87 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows87_0 rows87_1) 4017345110647475688854905917068027153527082588274092189728768 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![656,-2526,3723,4081,-3461,476,1328]), (1,![-1327,4995,-7740,-8097,6953,-1487,-2456]), (1,![-9863,-8151,-4034,-46,-1341,-8095,-4380]), (1,![-719,1486,3154,-4214,6152,5659,-8544])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,14,15,16,18,20,21,22,24,43,48]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 290271094233600 (by decide +kernel)

def witness324 : List (Row 7) := [(1,![3009,5818,3247,-6142,-437,7744,749]), (1,![9290,7670,7749,2275,4258,5204,-69]), (1,![-1987,660,-3265,-7201,7557,-3295,-5569]), (1,![819,2622,-4328,-2284,-4955,1438,8271])]

theorem check324_0 :
    Thirteen.Loss.Test (select ledger ![0,4,7,8,9,12,13,14,16,21,22,23,24,28,29,45,48,60,126,127]) witness324 := by
  decide +kernel

def rows324_0 : PaidTree.Certified ledger witness324 :=
  PaidTree.certify check324_0

theorem check324_1 :
    Thirteen.Loss.Test (select ledger ![129,130,134,152,156,158,162,163,164,169,170]) witness324 := by
  decide +kernel

def rows324_1 : PaidTree.Certified ledger witness324 :=
  PaidTree.certify check324_1

def face324 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows324_0 rows324_1) 2286250989062043872531682359312403185880028900586385 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-8449,-6002,-8130,-2785,-6382,-3018,2916]), (1,![4458,1385,-1837,5392,-2997,-1398,8022]), (1,![2928,7571,-298,-6545,-3119,8058,4916]), (1,![393,-2171,5516,4506,-6367,4898,1720])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![9,14,16,21,22,23,24,26,28,29,31,35,45,53,60,62,63]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 14997021980927017472 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![906,-373,5667,1273,-7011,6269,8406]), (1,![4019,-1648,8234,5641,-3549,2928,3752]), (1,![1716,8476,-207,-7526,393,6814,1297]), (1,![-8947,-5027,126,-3147,-6170,2380,-3683])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![9,12,67,68,69,71,72,73,74,75,77,82,83,85,86,89,90,91,96,97]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

theorem check131_1 :
    Thirteen.Loss.Test (select ledger ![98,100,101,102,103,104]) witness131 := by
  decide +kernel

def rows131_1 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_1

def face131 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows131_0 rows131_1) 39856229324146404624901504766464 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![-94,-8190,-1012,7109,1968,-7605,-563]), (1,![8080,2306,3382,6792,-860,1056,7440]), (1,![3958,3352,8487,1370,4709,2002,-6594]), (1,![-4361,-4044,3936,-1201,-8555,6085,909])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![9,12,67,69,73,75,76,77,81,82,83,87,88,90,91,93,94,95,104,109]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

theorem check121_1 :
    Thirteen.Loss.Test (select ledger ![115,118,120]) witness121 := by
  decide +kernel

def rows121_1 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_1

def face121 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows121_0 rows121_1) 1703742762636233396451821073662480896 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![4664,-126,6875,3276,-607,3357,630]), (1,![-7512,-2095,-2691,-3449,-8140,6309,4541]), (1,![1119,8293,-5560,-5387,5705,-1659,-3452]), (1,![4533,-5177,-3815,6952,-893,-6794,8188])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,73,75,76,77,80,82,83,88,91,93,94]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 32511916997169896962530476032 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![5483,6984,-4982,-1513,8690,-5412,-3521]), (1,![-859,6585,4518,-5885,1575,6311,-6435]), (1,![-5529,23,-3918,-4094,2687,-3270,-6555]), (1,![6214,-2798,6277,6805,3842,-4491,-1792])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![9,67,68,69,73,75,77,81,82,83,88,91,92]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 7754249579418180179399279104 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![4482,8770,3680,-4593,3855,4482,-2064]), (1,![-2302,-1066,-8451,-1583,7874,-7853,-7274]), (1,![-2735,2831,-3662,-6595,-3134,3978,2830]), (1,![8192,3730,1268,5734,3647,-1547,5899])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![9,12,67,69,73,74,75,77,81,82,83,87,90]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 1409825472398632569769300480 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![6761,3842,-5594,3406,7088,-5584,3038]), (1,![-4733,699,3233,-6573,-4751,6449,-2240]), (1,![5369,5756,-1270,-140,-4582,5078,8897]), (1,![-1744,-7183,7524,6720,-2485,-1197,-2565])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![9,12,67,68,73,74,75,76,77,81,82,83,87]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 171960695829073029840769536 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![-351,-4784,4053,3416,7117,-5252,-8246]), (1,![-1636,6499,1026,-7083,308,5955,-3188]), (1,![-6497,-228,-8232,-5911,3006,-4309,-2564]), (1,![-7414,-5899,3839,-1789,-6339,4285,-3905])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![9,12,67,68,69,71,73,74,76,77,79,81,82,83,90,91,100]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 1271382208172460938967832859136 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![4624,3708,8805,2056,3866,2799,-3776]), (1,![-3788,1313,2965,-5863,-8893,8664,763]), (1,![-5238,-9190,1959,2233,1553,-4131,-7238]), (1,![6067,229,3133,7509,-1881,60,5722])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![9,12,67,69,73,74,76,77,81,82,83,87,90]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

def face139 : Ticket ledger :=
  PaidTree.finishCover rows139_0 1409863251330495526931010048 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![7477,7448,5423,2969,1304,3203,5188]), (1,![-687,-1493,-1690,609,6704,-4317,-7255]), (1,![5531,5646,7370,1985,4278,2420,-3524]), (1,![-3607,3225,3660,-9320,-5919,8076,-2832])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![9,67,69,73,74,75,77,82,83,84,89,97,98,99,100]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 2377497913337250002512721740288 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![8816,6961,5409,5633,5498,345,2228]), (1,![2752,-1657,-3421,6258,-1124,-3472,7688]), (1,![3681,3465,6330,1646,3279,1849,-3375]), (1,![-1067,-6064,-4353,5136,7598,-9186,-4951])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![9,67,69,73,74,75,76,77,83,84,89,97,98,99,100,101,103,104]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 35336408759125799708824629674496 (by decide +kernel)

def witness341 : List (Row 7) := [(1,![-3937,-9025,-4664,6110,-5612,-6301,8000]), (1,![-5595,-3944,-4778,-1057,-1056,-3657,1010]), (1,![-6991,-14,-2237,-6580,42,1479,-4672]), (1,![2074,-1726,7099,4271,-8208,6687,3623])]

theorem check341_0 :
    Thirteen.Loss.Test (select ledger ![0,3,8,9,11,12,13,67,69,73,75,76,77,82,83,97,98,99,100,104]) witness341 := by
  decide +kernel

def rows341_0 : PaidTree.Certified ledger witness341 :=
  PaidTree.certify check341_0

theorem check341_1 :
    Thirteen.Loss.Test (select ledger ![105,106,108,126,127,129,135,150,151,157,160,171,173,174,175,176,178,179,180,181]) witness341 := by
  decide +kernel

def rows341_1 : PaidTree.Certified ledger witness341 :=
  PaidTree.certify check341_1

theorem check341_2 :
    Thirteen.Loss.Test (select ledger ![185,187,188]) witness341 := by
  decide +kernel

def rows341_2 : PaidTree.Certified ledger witness341 :=
  PaidTree.certify check341_2

def face341 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows341_0 (PaidTree.union rows341_1 rows341_2)) 643447587403476452902985120992428793340753150634060954377 (by decide +kernel)

def witness236 : List (Row 7) := [(1,![4064,9143,3322,-3817,170,5982,1989]), (1,![-6129,-989,3245,-7480,-5067,6281,-6701]), (1,![4335,3204,5901,2809,-4306,4874,4143]), (1,![-5207,-2267,-6602,-4645,-7465,992,5828])]

theorem check236_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,77,80,82,83,84,97,98,100,101,102,103,104,107,109,111]) witness236 := by
  decide +kernel

def rows236_0 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_0

theorem check236_1 :
    Thirteen.Loss.Test (select ledger ![112,113,114,115,122,123,124]) witness236 := by
  decide +kernel

def rows236_1 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_1

def face236 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows236_0 rows236_1) 37299715552241939312560049428195442688 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![6016,5897,-5361,277,9807,-5617,6561]), (1,![6755,1300,8355,4881,-737,3565,-1837]), (1,![-2279,7714,-1011,-8554,-1572,7448,-1180]), (1,![3600,2000,-645,1705,-886,-498,7223])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,70,71,73,74,75,77,82,83,91,97,100,102,104,107,110,112]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

def face176 : Ticket ledger :=
  PaidTree.finishCover rows176_0 6679411959536561302039699820380160 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![9498,6594,4590,6789,3787,263,4748]), (1,![2338,-1929,-3474,5066,7325,-7473,1050]), (1,![1122,7001,1073,-5310,-2567,5795,1983]), (1,![1743,1938,8105,199,5038,3239,-8509])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![67,69,70,73,74,75,76,83,97,100,103,104,106]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 112979369560336958195182220607488 (by decide +kernel)

def witness303 : List (Row 7) := [(1,![-762,-1095,-6520,-55,7418,-8067,266]), (1,![7536,9767,2318,-3400,1936,5277,4760]), (1,![-6297,-1093,-7074,-7288,-4481,-160,4316]), (1,![1716,-1482,-1433,5942,-4596,-2653,7656])]

theorem check303_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,13,67,69,74,75,76,82,83,97,100,103,104,105,106,126,127,129]) witness303 := by
  decide +kernel

def rows303_0 : PaidTree.Certified ledger witness303 :=
  PaidTree.certify check303_0

theorem check303_1 :
    Thirteen.Loss.Test (select ledger ![130,134,135,139,140,150,151]) witness303 := by
  decide +kernel

def rows303_1 : PaidTree.Certified ledger witness303 :=
  PaidTree.certify check303_1

def face303 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows303_0 rows303_1) 4283901404100820969807582945892688393691734401 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![-3685,506,5421,-5777,-3087,5935,-7674]), (1,![9214,8604,8266,4733,4238,3116,1224]), (1,![1136,-4994,-1089,6489,6135,-6871,-2788]), (1,![-458,865,-1040,-1448,-5903,2799,5641])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,82,83,97,100,105,106,108]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 447639132855112207028111154348032 (by decide +kernel)

def witness246 : List (Row 7) := [(1,![7784,-884,7560,8027,-5320,397,5539]), (1,![1832,7396,2410,-5173,3868,8131,-3519]), (1,![5579,4265,-5082,1249,5344,-5796,7351]), (1,![2215,5130,-3346,-2689,5307,-335,1696])]

theorem check246_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,9,11,12,67,68,69,71,73,74,75,77,78]) witness246 := by
  decide +kernel

def rows246_0 : PaidTree.Certified ledger witness246 :=
  PaidTree.certify check246_0

theorem check246_1 :
    Thirteen.Loss.Test (select ledger ![83,91,100,126,127]) witness246 := by
  decide +kernel

def rows246_1 : PaidTree.Certified ledger witness246 :=
  PaidTree.certify check246_1

def face246 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows246_0 rows246_1) 255211776460840522165402059877256272863 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![8707,5462,2457,5889,5542,-3152,2515]), (1,![-999,-6924,9236,4438,-6464,8445,-1845]), (1,![1046,4665,-2664,-2594,4940,-3366,-2126]), (1,![-4698,672,1244,-6235,1756,2720,-9259])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![9,68,69,71,73,74,75,76,77,78,83,91,100]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 1270136749978160877628077113856 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![4562,4532,479,500,8912,-3145,-4786]), (1,![8087,7551,4358,1978,-776,4818,6758]), (1,![2644,-2925,-4876,6539,4301,-8120,3242]), (1,![2603,-3723,7549,7284,1204,-963,-4571])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![9,67,69,71,74,75,76,77,78,79,83,91,100,109]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

def face170 : Ticket ledger :=
  PaidTree.finishCover rows170_0 650307244661702217332925738779136 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-627,-6963,6568,8056,1397,-3501,-7438]), (1,![-247,-3721,-1467,4856,-1748,-3201,3636]), (1,![1366,850,-5288,-180,9270,-8485,-5179]), (1,![9882,6077,5170,3387,3005,2340,2147])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![9,67,68,69,71,74,75,76,77,79,83,91,109]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 649039593759537680932951094723072 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![2822,7576,5882,-3250,-4298,9095,1509]), (1,![6627,-1762,4643,8944,621,-1680,3435]), (1,![-6708,-6281,3338,-2194,-6529,3645,-4608]), (1,![1764,-177,5717,2145,6205,-1075,-8042])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![9,67,69,71,73,74,76,77,78,79,83,91,100]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 1270137316514564869395826344448 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![-5943,-7529,4569,2023,-7104,1818,-1738]), (1,![-890,6273,4135,-7271,577,7064,-4122]), (1,![1859,1641,-7575,-38,6915,-6467,449]), (1,![7772,1119,-2150,6559,-1169,-2228,8931])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![9,67,71,73,74,75,76,77,78,79,83,91,100]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 1270137353703200921994282402304 (by decide +kernel)

def witness181 : List (Row 7) := [(1,![-912,-4209,-3383,3092,6780,-8646,-4099]), (1,![-7058,-3352,2352,-3453,-4111,4233,-8189]), (1,![-3443,5228,-8690,-8763,3009,-665,3191]), (1,![-6122,-6610,-2736,1306,-5298,-2621,2437])]

theorem check181_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,74,75,77,82,83,84,91,100,107,110,112]) witness181 := by
  decide +kernel

def rows181_0 : PaidTree.Certified ledger witness181 :=
  PaidTree.certify check181_0

def face181 : Ticket ledger :=
  PaidTree.finishCover rows181_0 6653900510536794791340753939333120 (by decide +kernel)

def witness182 : List (Row 7) := [(1,![8634,2808,6742,7939,4554,-796,309]), (1,![-1302,-4696,1096,2971,-6358,583,3958]), (1,![4352,3090,-5059,2475,3859,-4029,8837]), (1,![-2190,-7778,-5267,4690,4891,-9098,-2474])]

theorem check182_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,77,82,83,84,91,100,107,110,112,122]) witness182 := by
  decide +kernel

def rows182_0 : PaidTree.Certified ledger witness182 :=
  PaidTree.certify check182_0

def face182 : Ticket ledger :=
  PaidTree.finishCover rows182_0 5323565883650209435991629554998312960 (by decide +kernel)

def witness184 : List (Row 7) := [(1,![1634,-2834,3750,5567,5609,-4304,-4957]), (1,![649,-4292,-5366,6483,-3652,-4627,7358]), (1,![-3650,-4841,-6339,66,4878,-7748,-3638]), (1,![9141,7078,4116,5191,5603,-127,2835])]

theorem check184_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,77,80,83,91,95,100,102,109,114,115,116,125]) witness184 := by
  decide +kernel

def rows184_0 : PaidTree.Certified ledger witness184 :=
  PaidTree.certify check184_0

def face184 : Ticket ledger :=
  PaidTree.finishCover rows184_0 42681335594617736293792415497274261504 (by decide +kernel)

def witness186 : List (Row 7) := [(1,![-5122,-1812,-8572,-4952,-5376,-1071,5001]), (1,![3284,5913,1133,-1858,5948,672,-1626]), (1,![-1095,5199,4871,-6881,-5958,9888,-1187]), (1,![-7859,-5890,-1220,-4966,454,-781,-8421])]

theorem check186_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,83,100,102,109,113,114,115]) witness186 := by
  decide +kernel

def rows186_0 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_0

def face186 : Ticket ledger :=
  PaidTree.finishCover rows186_0 73347531389619396821166815302385664 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![226,-4481,3810,4855,926,-1593,-3453]), (1,![3186,688,2751,3381,9457,-3630,-5357]), (1,![2870,7194,8615,-3492,-1215,9068,-3228]), (1,![9030,5260,1916,7266,2866,-1429,6996])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,83,95,100,102,104,107,114,115,116,117]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 311726731075418736445987656438906880 (by decide +kernel)

def witness191 : List (Row 7) := [(1,![-3850,-7594,2019,2183,111,-2054,-5743]), (1,![6831,3523,3588,5918,-830,1049,5144]), (1,![1192,-4497,-6595,6129,3602,-9666,4665]), (1,![6089,3110,6288,4757,9290,-1112,-4334])]

theorem check191_0 :
    Thirteen.Loss.Test (select ledger ![67,69,70,73,74,75,76,83,100,102,104,107,116,117]) witness191 := by
  decide +kernel

def rows191_0 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_0

def face191 : Ticket ledger :=
  PaidTree.finishCover rows191_0 249419129158920728363073621127593984 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![7055,6471,4218,3158,-3743,6147,7132]), (1,![7069,4433,5149,4770,8998,-2684,-2513]), (1,![-387,-1400,6250,888,1995,1303,-5308]), (1,![-297,6041,4075,-8153,1007,7301,-3823])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,77,91,95,104,109,115,120]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 1371435732260369859350671503162081280 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![3444,-6787,7012,8384,-1543,-1682,-1382]), (1,![3646,2561,5839,1318,3072,2684,-4772]), (1,![-2096,-5660,-1629,2313,3808,-6018,-3710]), (1,![-8392,-3914,3750,-4753,-8583,7330,-7844])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,70,73,74,75,91,95,98,104,107,109,114,115,118,119]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

def face203 : Ticket ledger :=
  PaidTree.finishCover rows203_0 1060060496937534274207931829388836864 (by decide +kernel)

def witness202 : List (Row 7) := [(1,![-1273,-7735,8956,4497,-1641,1236,-5055]), (1,![-5613,-5028,-2670,-1613,-6692,1271,1756]), (1,![-6515,-1871,3555,-4982,13,3336,-8443]), (1,![-4941,3371,25,-7234,-7246,9258,244])]

theorem check202_0 :
    Thirteen.Loss.Test (select ledger ![67,68,73,74,75,76,91,95,104,107,109,115,118,119]) witness202 := by
  decide +kernel

def rows202_0 : PaidTree.Certified ledger witness202 :=
  PaidTree.certify check202_0

def face202 : Ticket ledger :=
  PaidTree.finishCover rows202_0 1039290992590818693612754308102619136 (by decide +kernel)

def witness204 : List (Row 7) := [(1,![892,6804,1119,-4209,664,4966,-1178]), (1,![-4352,4599,-8557,-7734,-6336,3229,7152]), (1,![8909,5613,-3354,4734,6707,-6208,6854]), (1,![937,1009,3775,212,-3797,5134,674])]

theorem check204_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,74,75,76,95,104,107,109,114,115,119,121]) witness204 := by
  decide +kernel

def rows204_0 : PaidTree.Certified ledger witness204 :=
  PaidTree.certify check204_0

def face204 : Ticket ledger :=
  PaidTree.finishCover rows204_0 3386209170172671848700622718527078400 (by decide +kernel)

def witness208 : List (Row 7) := [(1,![-5389,-9001,-1363,3650,-46,-6139,-3223]), (1,![-7692,-1682,259,-5800,-9271,7181,-1379]), (1,![444,-2740,8129,2708,2301,3126,-9361]), (1,![3404,-2937,5655,6759,-2954,974,220])]

theorem check208_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,70,74,75,76,95,98,104,107,109,114,121]) witness208 := by
  decide +kernel

def rows208_0 : PaidTree.Certified ledger witness208 :=
  PaidTree.certify check208_0

def face208 : Ticket ledger :=
  PaidTree.finishCover rows208_0 2680057114324586528869446309340250112 (by decide +kernel)

def witness209 : List (Row 7) := [(1,![4693,-5512,5642,8946,7597,-7469,-5031]), (1,![-2224,-2042,8219,-747,-2461,6561,-6729]), (1,![8543,7070,449,3295,4498,-1066,4517]), (1,![191,3931,-628,-2921,3998,-94,-2999])]

theorem check209_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,74,75,76,95,98,104,109,114,119,121]) witness209 := by
  decide +kernel

def rows209_0 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_0

def face209 : Ticket ledger :=
  PaidTree.finishCover rows209_0 3344508852940214071366337544058830848 (by decide +kernel)

def witness304 : List (Row 7) := [(1,![1003,-734,-4071,1548,8866,-7868,-1841]), (1,![8297,8884,5298,-440,4157,4966,291]), (1,![-3569,4055,-6450,-9223,-1351,1998,3028]), (1,![-4172,-2018,3706,-3511,1506,3070,-9345])]

theorem check304_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,13,67,69,74,75,76,77,80,83,84,91,95,100,107,109,111,112]) witness304 := by
  decide +kernel

def rows304_0 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_0

theorem check304_1 :
    Thirteen.Loss.Test (select ledger ![123,124,126,127,129,130,131,133,134,135,136,138,139,140,151,165,166]) witness304 := by
  decide +kernel

def rows304_1 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_1

def face304 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows304_0 rows304_1) 140307014286682709263687352414723074529805161472385 (by decide +kernel)

def witness225 : List (Row 7) := [(1,![-929,-8511,6257,8490,-2731,-1972,-5062]), (1,![1329,1881,4383,-1208,2763,3034,-7530]), (1,![-8589,-3025,-494,-5044,-7526,4863,-1570]), (1,![-4855,-3854,-6433,-995,5314,-7952,-3897])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,74,75,77,80,83,84,91,107,109,111,112,123,124]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

def face225 : Ticket ledger :=
  PaidTree.finishCover rows225_0 31910071643016241299155163752563736576 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![4364,1214,8130,2809,-9300,7572,4178]), (1,![-7619,-6007,794,-1361,-1345,-324,-7260]), (1,![-4781,4545,602,-7740,-3208,6479,-3457]), (1,![198,-6463,5735,5508,-1179,-742,-4227])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,73,74,77,80,83,91,100,107,109,111,123,124]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

def face226 : Ticket ledger :=
  PaidTree.finishCover rows226_0 31904880613788935552443303468271140864 (by decide +kernel)

def witness235 : List (Row 7) := [(1,![-6811,-9540,-8515,711,789,-7847,-2536]), (1,![2558,1067,3526,2279,8625,-3044,-7806]), (1,![6011,-687,1045,9551,2687,-4244,4598]), (1,![-3304,-2712,3735,-1750,-4213,3336,-3386])]

theorem check235_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,77,80,83,91,100,109,111,114,123,124]) witness235 := by
  decide +kernel

def rows235_0 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_0

def face235 : Ticket ledger :=
  PaidTree.finishCover rows235_0 31925487541946283133377991653386616832 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![-5358,7164,-3904,-8959,2495,3339,-5593]), (1,![-6101,-5413,4900,-509,-9167,7161,-1022]), (1,![2156,4386,6900,-1639,1745,5928,-8170]), (1,![5422,-336,3622,4096,2583,-1553,-956])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![67,68,69,73,75,77,80,83,91,100,107,109,111,123,124]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

def face229 : Ticket ledger :=
  PaidTree.finishCover rows229_0 31904880613788954441909234946851995648 (by decide +kernel)

def witness241 : List (Row 7) := [(1,![-1304,-6457,-7125,5437,-1174,-7140,5327]), (1,![3291,-1657,4620,6395,6124,-3519,-4752]), (1,![-5739,-3919,808,-3835,-7444,3984,-1364]), (1,![-7383,-6339,-5217,-3849,2384,-4555,-6867])]

theorem check241_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,77,80,83,100,109,114,115,116,123,125]) witness241 := by
  decide +kernel

def rows241_0 : PaidTree.Certified ledger witness241 :=
  PaidTree.certify check241_0

def face241 : Ticket ledger :=
  PaidTree.finishCover rows241_0 53315154448204701028402336646133972992 (by decide +kernel)

def witness233 : List (Row 7) := [(1,![3778,-1676,-4855,7056,6492,-8462,3900]), (1,![-3586,-3839,425,-1397,5027,-2670,-8998]), (1,![6372,2012,7028,6854,4877,-413,-1947]), (1,![5678,8853,5180,-1122,2964,4590,110])]

theorem check233_0 :
    Thirteen.Loss.Test (select ledger ![67,69,73,74,75,76,80,83,100,107,114,115,116,123]) witness233 := by
  decide +kernel

def rows233_0 : PaidTree.Certified ledger witness233 :=
  PaidTree.certify check233_0

def face233 : Ticket ledger :=
  PaidTree.finishCover rows233_0 10779371805256754339662884154485243904 (by decide +kernel)

def witness301 : List (Row 7) := [(1,![3704,-3204,-732,7410,5281,-7922,-451]), (1,![5608,4789,3287,768,-3745,5481,7385]), (1,![-4824,-8144,4993,4690,-7240,1735,-2682]), (1,![-5617,-675,-7982,-4742,-2375,-2042,6168])]

theorem check301_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,13,67,68,69,74,75,76,77,80,91,95,107,109,123,126]) witness301 := by
  decide +kernel

def rows301_0 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_0

theorem check301_1 :
    Thirteen.Loss.Test (select ledger ![127,131,135,136,138,139,140,151]) witness301 := by
  decide +kernel

def rows301_1 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_1

def face301 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows301_0 rows301_1) 2857068185952252552359130335038728668757107083 (by decide +kernel)

def witness250 : List (Row 7) := [(1,![8388,7867,5534,-1688,-2123,9645,7220]), (1,![-301,-4133,4915,6363,-4584,596,1242]), (1,![1927,4579,-4235,-5810,8017,-2330,-5251]), (1,![5082,198,5222,4784,3191,-1080,-4329])]

theorem check250_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,8,9,10,12,126,127,128,129,144,151]) witness250 := by
  decide +kernel

def rows250_0 : PaidTree.Certified ledger witness250 :=
  PaidTree.certify check250_0

def face250 : Ticket ledger :=
  PaidTree.finishCover rows250_0 2876797406669326338777345644826416503402272699 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
