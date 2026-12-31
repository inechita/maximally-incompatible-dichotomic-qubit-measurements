import QubitMeasurements.Seven.TenJoint2926Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness57 : List (Row 7) := [(1,![-1049,1468,-1717,-1944,6173,7797,-4773]), (1,![2940,4070,-6147,-1894,3530,2940,2245]), (1,![-228,-8988,7695,8097,6430,4225,-4284]), (1,![9496,677,137,5200,-2837,-3559,7334])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,11,12,13,14,15,16,21,36,42,46]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 74835512392163 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![7610,5317,-1336,2937,6580,9454,-681]), (1,![343,2794,3658,-2102,-5878,-1673,-460]), (1,![-5783,3229,-444,-8629,-3862,276,-5694]), (1,![-2910,-7311,9197,3528,2682,2778,-8177])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![0,6,7,8,9,11,12,13,14,15,16,21,32,36,40,46]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 71541272476609 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-4709,-7936,257,3761,1098,-7038,2931]), (1,![2368,-2661,6420,5461,-6865,-3699,1409]), (1,![-1564,-4984,6752,3851,5064,5622,-6658]), (1,![-8351,-2250,3619,-6416,-5097,-2266,-6712])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![6,7,8,9,11,12,13,14,15,16,21,32,36,40,45,46]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 106725644565440 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![-1746,72,-7826,-2018,-4917,-8429,7747]), (1,![-7314,-5526,4321,-2943,-4211,-5349,-3536]), (1,![-4977,3608,-4244,-9052,-2078,267,-4099]), (1,![-4317,-7510,1426,2298,7330,489,-3262])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,8,9,11,12,13,14,15,21,36,40,42,46]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 75935023954913 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![-9759,-6822,758,-4609,-678,-5876,-3992]), (1,![267,-4978,9811,4927,2274,3985,-5756]), (1,![-1980,4534,731,-6503,-1618,4178,-6497]), (1,![852,-2841,1607,3484,9577,5664,-2946])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,12,13,14,15,18,21,36,42,46,47]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

def face62 : Ticket ledger :=
  PaidTree.finishCover rows62_0 215573000944627 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![2144,9041,-7936,-8186,-4321,-562,2425]), (1,![-5444,-4061,5425,804,3342,4174,-6325]), (1,![1276,-1309,2717,2049,-8178,-8428,4046]), (1,![8006,-111,-398,5300,-1799,-3345,6140])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,10,11,12,13,14,15,16,42,46,47]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 215504279174515 (by decide +kernel)

def witness65 : List (Row 7) := [(1,![-1326,1978,-8053,-3395,6572,4177,-1548]), (1,![3491,-5485,-2134,9331,3835,-3502,7119]), (1,![1998,2468,-5345,-976,-5813,-6160,6831]), (1,![-9057,-7738,-1411,640,2877,-5683,478])]

theorem check65_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,10,11,12,13,14,15,16,42,46,47]) witness65 := by
  decide +kernel

def rows65_0 : PaidTree.Certified ledger witness65 :=
  PaidTree.certify check65_0

def face65 : Ticket ledger :=
  PaidTree.finishCover rows65_0 215504279175025 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![1478,2463,-500,-1844,5133,6234,-3302]), (1,![-4598,21,8197,-4018,-1960,4903,-8481]), (1,![4811,9522,-4853,-7964,-2235,5793,-1572]), (1,![7312,1783,2997,4120,-8048,-1871,3827])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,11,12,13,14,15,16,42,46,47]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 215504279175026 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-4284,-9200,-94,5745,7333,-5955,574]), (1,![5255,3691,-4391,1056,3560,4829,9108]), (1,![-375,887,2994,-1304,-4644,-2966,-3473]), (1,![7336,-950,8467,8004,-3456,-5692,2142])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,9,10,11,12,13,14,15,18,30,31,34,57,102]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 5070602400913061721195290099663 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![7668,6445,-239,1134,-3545,-6649,6253]), (1,![1949,2725,-6824,-742,4585,1614,7258]), (1,![-190,6971,336,-6779,-7660,-4761,-2827]), (1,![-6110,1541,-7285,-7223,2763,2758,-73])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,10,11,12,13,14,15,16,30,34,58]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 288230394405453263 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![4673,-2661,8483,9772,-9098,-7683,782]), (1,![1765,423,-4622,1969,2825,-4051,9085]), (1,![2304,2393,-1452,393,-35,924,2266]), (1,![-8351,-9327,2131,-664,3038,-4864,-3417])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,8,9,10,11,12,13,14,15,16,30,34,57]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 144115206329597902 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-783,953,2541,-1607,-516,5030,-9777]), (1,![-7426,-8251,-4545,3512,8371,-1566,2016]), (1,![-4877,4711,-8031,-9216,1925,3818,486]), (1,![4519,2962,-2887,317,5091,7591,276])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,8,9,10,11,12,13,14,15,16,18,30,31,34,37,66,69]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

theorem check75_1 :
    Thirteen.Loss.Test (select ledger ![103]) witness75 := by
  decide +kernel

def rows75_1 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_1

def face75 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows75_0 rows75_1) 10141204802489917998785009942287 (by decide +kernel)

def witness220 : List (Row 7) := [(1,![2845,-1082,-3752,3768,8316,7555,-272]), (1,![-3983,-9651,-3587,5147,4473,-6350,6882]), (1,![2443,-1738,7605,3986,-3087,-1205,-3530]), (1,![8369,1618,3896,6587,-1126,-1047,6329])]

theorem check220_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,8,9,11,12,13,14,15,16,18,30,31,34,37,53,54,56]) witness220 := by
  decide +kernel

def rows220_0 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_0

theorem check220_1 :
    Thirteen.Loss.Test (select ledger ![57,66,71,102,103,105,108]) witness220 := by
  decide +kernel

def rows220_1 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_1

def face220 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows220_0 rows220_1) 380295180070904033861278340873037 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-8188,-2381,-8338,-5577,4178,-181,47]), (1,![-5170,-3108,2978,-1925,-4347,-6700,-1415]), (1,![644,8726,2189,-8052,-4597,5717,-9578]), (1,![2399,2914,4097,-569,-6516,-4728,2497])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,8,9,10,11,12,13,14,15,16,18,30,31,37,53,57,66]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 73940098822829375309 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![9818,4247,4445,2512,-6259,780,1396]), (1,![-1136,6269,410,-7176,-2832,5886,-7868]), (1,![-935,4094,-8869,-4828,6934,5868,469]), (1,![1185,5085,1175,-4341,-2163,5503,-5990])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,8,9,10,11,12,13,14,15,16,17,18,22,30,31,34,67]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

theorem check141_1 :
    Thirteen.Loss.Test (select ledger ![69,77,82,87]) witness141 := by
  decide +kernel

def rows141_1 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_1

def face141 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows141_0 rows141_1) 159730061786345848495931214 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![8594,-2933,5959,8104,-4146,-7244,5230]), (1,![3703,7554,4934,-4770,-7907,4153,-7344]), (1,![-1784,-3464,5819,2252,-3200,-4374,-2486]), (1,![-3035,-4722,2497,2543,3161,3334,-3536])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,10,11,12,13,14,15,16,18,30,31,34,37,66,69]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

theorem check138_1 :
    Thirteen.Loss.Test (select ledger ![77,88]) witness138 := by
  decide +kernel

def rows138_1 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_1

def face138 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows138_0 rows138_1) 309636789631583708755918159 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![6678,578,1076,5463,-568,-1147,5625]), (1,![-7169,-6021,6010,-444,-6252,-9413,-1559]), (1,![1326,5479,-7461,-4329,-1677,-2870,7162]), (1,![-1487,5775,2648,-7154,-7598,-1344,-3821])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,9,11,12,13,14,15,16,18,31,34,37,57,58]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

theorem check81_1 :
    Thirteen.Loss.Test (select ledger ![66,69,102,103,105,114]) witness81 := by
  decide +kernel

def rows81_1 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_1

def face81 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows81_0 rows81_1) 20824964060550017122920214796041167 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![3468,-1673,-747,5826,7630,9413,-2000]), (1,![6564,9774,-1768,-5236,-3342,2991,6560]), (1,![3818,1275,1214,2474,316,1460,1328]), (1,![-5501,-104,-9737,-5700,5521,527,7153])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,10,11,12,13,14,15,16,17,20,30,34,54,61]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

theorem check96_1 :
    Thirteen.Loss.Test (select ledger ![66,69,104,109]) witness96 := by
  decide +kernel

def rows96_1 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_1

def face96 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows96_0 rows96_1) 669319516921171530634338814394255 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![-445,6207,-8514,-4302,1976,-1432,7022]), (1,![219,7260,-1014,-4618,-5782,-6842,3260]), (1,![4803,-565,-3729,4954,7913,7146,4648]), (1,![-8754,-2898,-3542,-5965,-84,-194,-4293])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,11,12,13,14,15,16,30,34,57,58,66,69,85]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

theorem check216_1 :
    Thirteen.Loss.Test (select ledger ![102,105,107]) witness216 := by
  decide +kernel

def rows216_1 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_1

def face216 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows216_0 rows216_1) 207894737123720364645828941445583 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-5931,-4031,-1261,-2908,-1470,-6744,-47]), (1,![-6162,-8514,-516,2184,3709,-226,-6836]), (1,![-2403,-2033,-9376,-705,7876,3820,6376]), (1,![-4587,2664,-3194,-9286,-4692,-6311,3545])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,10,11,12,13,14,15,16,30,34,57,66,70,102]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 5070602402167440318205391929229 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![2390,-4843,5565,6635,3561,3028,-2325]), (1,![-977,6146,2814,-6464,-1594,7596,-9452]), (1,![3490,1375,-4944,2091,7289,5321,1928]), (1,![-9002,-6071,-6048,-3130,5619,-2195,-1232])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,9,11,12,13,14,15,16,18,30,34,59,60]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 1729382275164273489 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-172,4053,1863,-3975,-8127,-2630,-249]), (1,![-989,-2731,-3708,1548,-2708,-8333,7372]), (1,![9233,7071,-6143,2839,3707,4033,6680]), (1,![-3701,5107,-6708,-8585,-3583,-2709,961])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,9,11,12,13,14,15,16,18,34,59,60]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 1729382274090531667 (by decide +kernel)

def witness304 : List (Row 7) := [(1,![-8872,-4001,-2505,-4761,3303,340,-4649]), (1,![1246,-4928,-4460,5125,7107,-3120,7283]), (1,![-3862,-4243,3391,-69,-5701,-8097,-697]), (1,![2187,-6454,7893,7143,2457,4955,-4981])]

theorem check304_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,11,12,13,14,15,16,18,22,30,31,34,46,59,60]) witness304 := by
  decide +kernel

def rows304_0 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_0

theorem check304_1 :
    Thirteen.Loss.Test (select ledger ![61]) witness304 := by
  decide +kernel

def rows304_1 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_1

def face304 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows304_0 rows304_1) 4035295655273822551 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![-1117,-4595,-291,5058,6306,6670,-5467]), (1,![6975,2877,8860,4313,-6044,-949,-3183]), (1,![-3726,-7961,4623,6634,1484,2576,-7244]), (1,![-6015,-2682,95,-3431,-4632,-6924,2733])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,8,10,11,12,13,14,15,16,17,20,30,34,54,61]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

theorem check106_1 :
    Thirteen.Loss.Test (select ledger ![62,64,65,69,104]) witness106 := by
  decide +kernel

def rows106_1 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_1

def face106 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows106_0 rows106_1) 20282409604304242009971491077563 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![7835,5309,793,1697,1572,7588,-3468]), (1,![4553,1826,8809,2550,-8155,-5141,580]), (1,![-1816,5332,-4210,-8671,-5085,-3421,8440]), (1,![3809,6327,-1990,-3914,-2267,2069,4031])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,8,9,10,11,12,13,14,15,16,17,30,32,34,40,54,62]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

theorem check105_1 :
    Thirteen.Loss.Test (select ledger ![64,65,66,69,76,77,79,104]) witness105 := by
  decide +kernel

def rows105_1 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_1

def face105 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows105_0 rows105_1) 20282410435512224129418478747435 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-3966,-6986,5329,5507,-3822,-7961,-850]), (1,![2294,951,3572,2225,-6795,-5990,6032]), (1,![8871,5810,5590,4644,-6241,547,2468]), (1,![-217,-4058,5234,6549,445,475,-7525])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![1,5,7,8,9,10,11,12,13,14,15,16,30,54,62,64,65]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 59969932639139397538 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-4700,680,-9897,-5991,5413,3949,3150]), (1,![2308,-3066,1369,6436,6341,5841,-7162]), (1,![-7344,-5993,319,-299,-1123,-7089,-729]), (1,![4313,7360,-191,-4749,-5403,35,6182])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,11,12,13,14,15,30,34,54,62,64,65,69]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

theorem check107_1 :
    Thirteen.Loss.Test (select ledger ![104]) witness107 := by
  decide +kernel

def rows107_1 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_1

def face107 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows107_0 rows107_1) 20282409604301936166962276138923 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![7489,7355,4820,-3400,-7369,-3164,5054]), (1,![-4951,-5780,2811,5657,-1838,-6296,1317]), (1,![-1268,-2940,5498,5378,637,2280,-8406]), (1,![-4215,-1954,6213,-5243,-6471,-6716,-1420])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![0,5,7,8,9,10,11,12,13,14,15,16,54,62,64,65]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 59969932638065655713 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![3448,3710,-4961,-1244,-705,1316,2608]), (1,![-4015,-1777,1283,-1310,-6161,-8224,4684]), (1,![-237,8353,-3009,-9395,-3071,5317,-6871]), (1,![8479,3644,8041,2906,-7216,-1521,4899])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,8,9,10,11,12,13,14,15,30,31,32,34,40,46,69]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

theorem check115_1 :
    Thirteen.Loss.Test (select ledger ![76,90]) witness115 := by
  decide +kernel

def rows115_1 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_1

def face115 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows115_0 rows115_1) 1238016187444988040880127851 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![-5128,-5823,1812,2677,-568,-5980,2296]), (1,![1814,-6556,7342,8484,-3961,-6781,4527]), (1,![-8036,-4135,-5924,-1315,9056,1029,-941]), (1,![-2409,2446,2770,-4367,-1388,4144,-8561])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,9,10,11,12,13,14,15,16,17,22,30,31,32,34,46]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

theorem check113_1 :
    Thirteen.Loss.Test (select ledger ![67,69,77,81,87,90]) witness113 := by
  decide +kernel

def rows113_1 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_1

def face113 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows113_0 rows113_1) 1395252249432567238084525930 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![1958,6973,3839,-4920,-5468,719,-3821]), (1,![1685,882,6033,509,-556,5645,-6878]), (1,![8617,4901,6244,2502,-8256,-7874,4939]), (1,![4353,-5118,3141,8320,1226,-2359,3694])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,10,11,12,13,14,15,16,22,30,32,66,69,77,81,90]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 1240509670734848020812266857 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![-3362,-2937,-654,-20,-738,-5091,5900]), (1,![-8412,-7051,-9095,-493,9110,2031,-338]), (1,![-882,5821,-4081,-9907,-2527,2278,-148]), (1,![4137,2782,-413,1251,3169,8045,-8063])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,8,9,10,11,12,13,14,15,16,30,32,69,90]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 1237940629581190638973615913 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![5804,-3984,-360,8116,5945,1435,4689]), (1,![6214,6082,2760,-1125,-4869,1236,794]), (1,![-3275,2616,-9012,-4921,6395,5564,-3308]), (1,![4115,6345,3317,-2935,-160,8089,-8146])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,8,9,11,12,13,14,15,16,30,31,32,40,66,69,71,76,79]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

theorem check117_1 :
    Thirteen.Loss.Test (select ledger ![80,90]) witness117 := by
  decide +kernel

def rows117_1 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_1

def face117 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows117_0 rows117_1) 1239832011144557328379018057 (by decide +kernel)

def witness237 : List (Row 7) := [(1,![6769,-1771,6168,6917,3560,5245,-4878]), (1,![3391,5852,4950,-2805,-8455,-1751,-635]), (1,![-6320,-5434,5043,134,-3663,-5395,-3373]), (1,![-1645,5749,-3462,-6651,1542,6347,-8024])]

theorem check237_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,8,9,11,12,13,14,15,16,30,31,32,34,46,54,69]) witness237 := by
  decide +kernel

def rows237_0 : PaidTree.Certified ledger witness237 :=
  PaidTree.certify check237_0

def face237 : Ticket ledger :=
  PaidTree.finishCover rows237_0 590313895150655503147 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![4546,5640,-6673,-1766,-2887,-2198,7602]), (1,![1447,6213,-3287,-5611,-5521,-1921,2543]), (1,![2858,-3584,2362,7053,-774,-4086,5454]), (1,![8309,4086,-6247,3949,7778,8645,2441])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,11,12,13,14,15,16,31,32,34,46,66,69]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

theorem check122_1 :
    Thirteen.Loss.Test (select ledger ![70,77,102,105,107,109,111]) witness122 := by
  decide +kernel

def rows122_1 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_1

def face122 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows122_0 rows122_1) 3453080235174657291606611500071915 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![7546,4470,6400,1759,-3369,3325,-2097]), (1,![4350,4135,-609,-540,2369,6731,-3337]), (1,![-4385,-1410,-7525,-2203,8007,5091,-3119]), (1,![2204,-7803,-1416,9577,4345,-4205,8642])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,8,9,10,11,12,13,14,15,16,30,32,40,66]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 73786977399718674249 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![-1744,5231,-6922,-5887,4432,6176,-5016]), (1,![128,7412,2729,-6158,-8617,-899,-1753]), (1,![-3531,-3214,-6627,-160,-1254,-7019,7655]), (1,![9188,2707,833,5230,2118,3429,3624])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,8,9,11,12,13,14,15,16,30,32,34,40,46,66,69,70,76]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

theorem check125_1 :
    Thirteen.Loss.Test (select ledger ![77,79]) witness125 := by
  decide +kernel

def rows125_1 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_1

def face125 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows125_0 rows125_1) 832981175463919317285729 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![-6160,-1654,-6825,-2812,1013,-2778,1309]), (1,![204,-8616,2544,8234,-468,-8289,9704]), (1,![7858,2389,2391,3298,357,2884,1884]), (1,![-451,-4156,-6419,3656,9928,3902,-728])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,11,12,13,14,15,30,40,70,71,76,79]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

def face126 : Ticket ledger :=
  PaidTree.finishCover rows126_0 683562548396481730116457 (by decide +kernel)

def witness243 : List (Row 7) := [(1,![-2588,-608,-1912,-1774,5286,9698,-7607]), (1,![3859,9501,5090,-3042,-7565,-1839,488]), (1,![7491,-3030,1105,8342,3433,283,5974]), (1,![-4717,361,-8317,-4238,1735,-1560,2482])]

theorem check243_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,11,12,13,14,15,16,30,40,66,71,76,77,79,102,105]) witness243 := by
  decide +kernel

def rows243_0 : PaidTree.Certified ledger witness243 :=
  PaidTree.certify check243_0

theorem check243_1 :
    Thirteen.Loss.Test (select ledger ![107]) witness243 := by
  decide +kernel

def rows243_1 : PaidTree.Certified ledger witness243 :=
  PaidTree.certify check243_1

def face243 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows243_0 rows243_1) 207894699271001093049347129604457 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![7317,7255,2483,-849,994,8756,-7403]), (1,![4956,-5187,2763,9937,2702,-1403,6010]), (1,![-4420,-4422,-8840,552,8793,3462,-541]), (1,![-1525,-926,-2830,-435,3789,3054,-2955])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,8,9,11,12,13,14,15,30,40,66,71,76,79]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 682455743752059157019433 (by decide +kernel)

def witness233 : List (Row 7) := [(1,![-6948,3509,-4681,-9374,-3147,-1196,-3281]), (1,![1151,-35,-6678,1084,9067,7882,-3587]), (1,![-6891,-7384,-2313,-249,2082,-3172,-1420]), (1,![-1658,-5748,-5281,3263,1868,-5133,8615])]

theorem check233_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,11,12,13,14,15,16,30,31,34,40,66,70,71,76]) witness233 := by
  decide +kernel

def rows233_0 : PaidTree.Certified ledger witness233 :=
  PaidTree.certify check233_0

theorem check233_1 :
    Thirteen.Loss.Test (select ledger ![78,80,102,105,107,112]) witness233 := by
  decide +kernel

def rows233_1 : PaidTree.Certified ledger witness233 :=
  PaidTree.certify check233_1

def face233 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows233_0 rows233_1) 5400191558562587950459723431672681 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![-1285,1487,-2243,-3250,4862,8118,-9013]), (1,![2478,6990,5520,-4916,-7714,-1184,-1050]), (1,![8546,2340,5533,7790,1279,4529,270]), (1,![-4374,-6589,-5817,2132,3895,-3485,4190])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![0,5,8,9,10,11,12,13,14,15,30,40,66,71,74,76]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

def face131 : Ticket ledger :=
  PaidTree.finishCover rows131_0 96882299876223150522145 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![1310,490,6533,916,-7894,-8195,6865]), (1,![4768,-1220,1706,6501,3021,2285,1922]), (1,![-7867,-9321,-7369,900,4594,-5146,3158]), (1,![-3689,3347,46,-7480,-2730,1027,-6243])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,10,11,12,13,14,15,30,40,71,74,76]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 96808512899928312315753 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-1182,-3657,1915,3285,-1573,-5284,4399]), (1,![-6163,2010,-4348,-7722,2863,4861,-8640]), (1,![-7553,-7044,-738,1735,729,-6564,2292]), (1,![-1883,-5739,-8766,5151,9421,2308,846])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,10,11,12,13,14,15,40,66,71,76]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 77992833944743495925609 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![3317,-3374,-342,6715,-1847,-5887,7660]), (1,![-3978,-8456,-3302,6982,3596,-5331,5866]), (1,![2191,2045,-8346,-704,7379,5950,-393]), (1,![-8266,-3591,-4391,-2370,5400,1218,-2592])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,8,9,10,11,12,13,14,15,16,22,32,66,77,81]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 2569041153657386133749608 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-2610,-6896,4686,3313,-4084,-7289,3294]), (1,![8131,658,5060,6780,3148,5362,-1738]), (1,![5136,720,2153,4048,-4063,-4169,7319]), (1,![-808,-7173,-6911,5160,7542,-838,5703])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,8,9,11,12,13,14,15,16,22,30,32,66,70,71,77,81,105]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

theorem check137_1 :
    Thirteen.Loss.Test (select ledger ![107,112]) witness137 := by
  decide +kernel

def rows137_1 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_1

def face137 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows137_0 rows137_1) 5395120957143927261289508283480936 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![-785,-9349,-1874,8538,3756,-7140,9411]), (1,![7247,1988,4016,4073,-243,4250,-1117]), (1,![-6842,-2696,-5048,-3061,6250,2742,-2924]), (1,![-87,-1152,7405,1051,-6836,-4837,-1259])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,8,9,10,11,12,13,14,15,16,17,22,30,37,66,77]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

def face139 : Ticket ledger :=
  PaidTree.finishCover rows139_0 151189514428262002196300 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![-2385,-4895,3050,3577,1336,-1755,-428]), (1,![-972,6450,5085,-7793,-6298,4282,-9333]), (1,![-8951,-5421,-1683,-639,2433,-4442,56]), (1,![3635,-2235,7872,5102,-7252,-7669,3559])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,8,9,10,11,12,13,14,15,16,31,37,66,69,77,82]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

def face140 : Ticket ledger :=
  PaidTree.finishCover rows140_0 4987483088697138476089165 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
