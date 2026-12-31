import QubitMeasurements.Seven.TenJoint2143Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2143
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-5935,-4994,-4753,291,3404,-975,-2406]), (1,![5253,5612,5713,-388,779,8762,-5379]), (1,![4645,-1590,-1490,7346,-9365,-1448,2402]), (1,![-3947,-6403,-6520,6764,-229,4486,-7711])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,27,31,33]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 10871717887 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![6554,1,6864,6725,-5135,4783,566]), (1,![-1987,-5296,-488,7259,-1304,3307,-6398]), (1,![-1645,-7723,3104,1429,-7240,-8133,3898]), (1,![-7095,-3502,-6555,28,4412,-22,-6596])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,10,11,12,13,14,18,19,21,23]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 11304953 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![5139,-7803,8629,1516,-8528,-2912,6660]), (1,![8310,5239,4235,658,-277,7243,239]), (1,![1579,2759,261,194,2562,5575,-5340]), (1,![-1414,2005,2739,-9859,4538,-2820,5198])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,10,11,12,13,14,15,16,18,19,20,21,23,25]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![33]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 8635940345 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![-2482,534,2726,-8717,5806,-4251,4735]), (1,![-568,-5483,4136,1246,-2598,2420,-6682]), (1,![1445,8100,-2662,-4733,7167,705,5551]), (1,![-9560,-2003,-8266,-144,2853,-8691,-1441])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,7,8,9,10,11,12,13,14,15,16,18,19,21]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 3014585 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![7611,6590,-2162,5402,-2503,4090,5178]), (1,![3060,5057,4136,-8269,4730,1997,4161]), (1,![-5248,3286,-7730,-874,4922,-1443,-2559]), (1,![2262,-4490,4292,1276,-6862,-8784,7020])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,8,9,10,11,12,13,14,15,16,19,21,33]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 8592686937 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![7871,4700,-1139,656,-5841,-7423,9205]), (1,![5337,-1789,5529,391,-203,5739,-1964]), (1,![-80,-4759,-1185,9958,-6538,2881,-3301]), (1,![3085,-7213,8167,-469,-4803,1905,-684])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,9,10,11,12,13,14,15,16,17,19,20,21]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 3931769 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-7816,-1181,-8332,6838,2365,2939,-8798]), (1,![197,7728,-5169,395,6868,8409,-3245]), (1,![-5089,-6233,-1828,4458,-3574,-3904,-3467]), (1,![3596,57,-697,5759,-5868,2317,42])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,8,9,10,11,12,13,14,15,16,19,21,23,31,33]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 10748559221 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-2676,-2968,-2099,4123,-2974,-5545,1196]), (1,![8488,5678,567,5353,-4081,1703,9170]), (1,![-89,6473,-2253,-6503,8120,6653,-3548]), (1,![-4555,4126,-9495,3467,2921,-4695,1363])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,11,12,13,14,15,19,22]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

def face8 : Ticket ledger :=
  PaidTree.finishCover rows8_0 4784089 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-5639,6637,-7815,-8479,7746,-4215,1536]), (1,![205,-3950,3232,2897,-1535,2824,-2541]), (1,![5322,1861,5168,-3299,3302,4202,-304]), (1,![-6307,-6070,1313,2961,5166,7520,-9542])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,9,10,11,12,13,14,17,19]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 687865 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![5227,7442,-2253,-3431,1358,-5185,8878]), (1,![2680,-3864,454,8039,-8563,1909,-1367]), (1,![7149,145,7382,-1935,262,4948,733]), (1,![-3788,5444,-6340,-4452,4972,-6705,4330])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,7,9,10,11,12,13,14,15,17,19]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 720569 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-1333,-635,1131,-775,2959,3125,-3727]), (1,![5077,4189,1790,-5845,506,-3573,6624]), (1,![-7776,8969,-7084,-7186,7509,-4460,2482]), (1,![-3459,1241,-6732,3682,-5876,-7586,6004])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,10,11,12,13,14,15,17,19]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 720121 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![-9671,1727,-6271,-1441,6460,-856,-4421]), (1,![138,6258,-7424,2716,-2930,-8991,7327]), (1,![-2221,-7493,1863,9193,-6123,2978,-4163]), (1,![1216,1290,-1424,2448,-3486,-3083,3063])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,9,10,11,12,13,14,15,17,19]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 720601 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![2685,305,3372,-254,4254,7671,-5572]), (1,![7059,-661,9025,-6292,-1545,1959,3869]), (1,![-703,69,-1547,5281,2435,5498,-6246]), (1,![-6513,-9971,2177,5694,-8576,-2657,-3863])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,9,10,11,12,13,14,15,19,23,25]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 42532837 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-8072,-6716,1203,-477,2239,1218,-8053]), (1,![-4643,4054,-6608,-5366,7432,-1289,-243]), (1,![3632,6169,-2426,936,5350,9431,-4740]), (1,![226,-607,-6997,8370,-3331,2806,-3547])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,10,12,13,14,15,18,19,20]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 1898345 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-5067,-9012,4790,213,-5442,-4441,-584]), (1,![2517,2238,4327,-7457,1395,-4258,6332]), (1,![5076,-3250,7318,3734,-2975,6814,-3659]), (1,![6495,1781,-2178,5510,-7717,-3959,6792])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,9,10,11,12,13,14,15,18,19,20]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 1900137 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![-6388,-125,-7884,426,-778,-9032,2957]), (1,![-6774,-5523,3551,-7633,3350,-512,-6270]), (1,![3640,3016,1174,-2860,-377,-1453,6799]), (1,![140,7768,-4880,-5773,9380,4000,-2384])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,7,8,9,10,11,12,13,14,15,18,19]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 851913 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![7977,1774,-887,6362,-6578,360,3746]), (1,![485,-8856,9076,4808,-4429,7549,-8222]), (1,![4379,3063,4029,-5928,4415,1232,2467]), (1,![4113,2996,752,1101,4190,6428,-3499])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,7,9,10,11,12,13,14,15,18,19,24]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 17628841 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![38,8086,-5797,-9248,6164,-4320,5517]), (1,![9521,3901,1230,3643,-4481,-86,5271]), (1,![-769,-4291,3776,-75,-4293,-2317,1318]), (1,![-2952,975,-7112,1072,-4844,-8713,6325])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,9,10,11,12,13,14,18,19,24]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 17596137 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![-1211,567,2264,-4983,7605,5605,-5894]), (1,![6951,-3076,5648,7705,-4178,6045,-2879]), (1,![-144,-4452,7166,-2339,1883,5653,-5768]), (1,![-7083,-8388,3403,3208,-4597,202,-4865])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,7,9,10,11,12,13,14,15,18,19,24]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 17628873 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![2012,3292,2796,185,3091,7254,-4326]), (1,![2975,8042,4431,-4634,4493,3942,717]), (1,![-7371,-4945,-8363,2691,4939,3326,-8875]), (1,![5721,68,1602,8439,-6771,4553,-1398])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,10,11,12,13,25,27,28]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 436223993 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![-1735,1156,1032,-5319,5204,1764,-2929]), (1,![-1816,-7790,7504,-3066,1046,4104,-8277]), (1,![-3078,-5138,-4453,7259,-7875,-7214,4220]), (1,![9175,3394,4771,3095,-3121,5288,2249])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,11,12,13,15,16,25,26,27,30]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 1308737483 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![3360,8734,-4832,-545,2230,-1221,7874]), (1,![3976,-2180,2887,4794,-4823,6002,-5381]), (1,![-963,-3414,-5528,8693,-8299,-771,-2842]), (1,![-8481,-2696,-6141,-1060,1690,-7865,958])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,11,12,13,15,16,21,25,26,27,29,32]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 5068930987 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![4650,-3784,3095,6005,-7543,1452,-179]), (1,![-3959,-1482,2241,-2301,5837,5760,-7657]), (1,![1195,-245,9224,-7648,1349,-5038,6269]), (1,![-7825,-9131,-538,334,-2677,-6269,-1413])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,8,9,10,11,12,13,15,16,24,25,26,27,29]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 788643691 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![486,-2855,-326,1170,-7980,-6618,5105]), (1,![2977,9112,-1019,-763,5410,3599,1149]), (1,![4699,498,3808,301,-453,6483,-2436]), (1,![-8294,-2920,-9182,9895,-2607,1088,-8164])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,8,9,10,11,12,13,15,16,21,24,25,26,27,29]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

theorem check119_1 :
    Thirteen.Loss.Test (select ledger ![31,32,35,55,57]) witness119 := by
  decide +kernel

def rows119_1 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_1

def face119 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows119_0 rows119_1) 180144026687750119 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-5294,934,2073,-9518,6742,-3790,4038]), (1,![6063,7367,4474,-2901,3655,4691,-581]), (1,![5167,-1279,7608,-645,1832,7371,-7529]), (1,![-2904,6573,-4204,-668,6138,3042,-5160])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,10,11,12,13,15,16,26]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 67223019 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-1170,3591,-43,-2655,7704,6846,-8136]), (1,![6603,5524,5191,-4567,1723,2336,4296]), (1,![-6259,4585,-6905,-4288,6030,-4558,2795]), (1,![-3977,-5960,5033,-7326,1135,-5182,2738])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,10,11,12,13,15,16,24,25,27,28]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 453098985 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-7067,-4397,-1755,-5251,-661,-8468,4494]), (1,![5542,6052,-4662,1286,-4797,-4435,8733]), (1,![-729,-6627,-3476,8408,-8706,-1005,-1862]), (1,![-4332,301,-7942,184,846,-2751,-179])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,24,27]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 151011307 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![3414,-587,3388,3043,-2107,3090,-1249]), (1,![8219,8886,7127,-2847,4361,5657,1810]), (1,![1734,2827,5052,-7946,-101,-7143,9085]), (1,![4211,-3563,3489,4413,-8746,-2711,3544])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,8,9,10,11,12,13,24,25,27,28]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 453001185 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-9481,-1150,-7066,-642,2867,-6593,-340]), (1,![-138,-4714,3026,-1947,-4142,-7444,8016]), (1,![797,7637,1150,-7092,7359,-931,5638]), (1,![3069,4253,-6290,6743,-4520,466,1950])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,10,11,12,13,15,21,24,25,29]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 589348267 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-2795,7250,-5176,-5943,2343,-8669,7502]), (1,![-7242,-3626,-5694,5605,-3896,-1581,-2555]), (1,![-439,5636,-5647,1124,602,-2483,2247]), (1,![6286,1574,-2977,5654,-8884,-4017,5666])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,9,10,11,12,13,15,16,21,24,25,29,35,36,51]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

theorem check96_1 :
    Thirteen.Loss.Test (select ledger ![52]) witness96 := by
  decide +kernel

def rows96_1 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_1

def face96 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows96_0 rows96_1) 6755503109684971 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![2311,-2779,-3768,9682,-9067,-2587,2428]), (1,![-7758,-8474,1554,-1902,-2170,-6758,-93]), (1,![-4991,-2764,-1513,1603,3385,4837,-8871]), (1,![-3086,3577,-9003,-174,1263,-4919,3918])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,8,9,10,11,12,13,15,24,25,30]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 1124122443 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-1731,-8063,7459,799,299,6733,-9079]), (1,![8707,3393,795,6248,-3196,5528,-360]), (1,![3309,-2483,3756,427,-5387,-2524,4149]), (1,![3193,4155,5440,-7752,7787,4207,-432])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,9,10,11,12,13,15,24,25,30]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 1124122315 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![-2229,-4762,687,8022,108,5693,-8185]), (1,![2960,5324,-431,-2348,5161,4707,-705]), (1,![-8125,373,-9965,4747,5811,-1730,-5657]), (1,![4495,6985,23,-2746,6289,6512,-686])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,10,11,12,13,14,25]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 33587189 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![-7945,-3553,-8207,9060,-2403,-2835,-5151]), (1,![371,-5304,2876,-1143,-4143,-4037,3860]), (1,![5887,-5,2719,4042,-4333,6335,-3971]), (1,![-1427,7692,-4115,448,7630,5956,-6539])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,10,11,12,13,14,15,16,25,31,35,55,57]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 180144021635726837 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-3427,3868,-6895,3611,4080,3094,-4156]), (1,![-4099,3240,-2971,-5517,7545,-6294,3940]), (1,![-434,4215,-3874,2152,3339,5260,-3177]), (1,![8440,7533,5347,-7201,3903,4807,7554])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,10,11,12,13,14,15,16,31]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 2147614645 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-3441,-7691,5999,-2099,-3053,-8015,1804]), (1,![1752,-4820,3616,3375,-6597,-4320,2598]), (1,![1508,-2019,-3947,9151,-5225,3891,-4177]), (1,![9098,3674,5943,-650,-4452,-1383,8515])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,10,12,13,14,15,16,20]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 1177465 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![-128,-2150,5636,-3642,2779,5606,-3852]), (1,![2515,9599,-4683,-1814,5438,2933,1999]), (1,![-6148,-1503,-6567,5456,2395,7256,-8884]), (1,![-7471,971,-1770,-7324,7545,-2701,-1483])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,9,10,11,12,13,15,16,33]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 8590048889 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![5870,-2808,-19,7866,-9134,1641,-364]), (1,![-4188,-8395,-2352,84,-1816,-9260,7399]), (1,![-5312,4428,-7015,3350,3524,2913,-6518]), (1,![-4444,-1411,-6725,5183,-898,-1741,-1611])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,10,11,12,13,15,16]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 114173 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![3255,532,4459,-5487,-2533,-7086,9421]), (1,![-78,-6324,6682,-7943,7332,3047,-3023]), (1,![4531,5020,1594,2211,-4323,1772,1258]), (1,![-8296,-5872,-5734,-1368,4593,-6109,699])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,11,12,13,16,34,35,42,54,57,58]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 450364412323249150 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![-6744,-4383,-3061,-6874,205,-9073,2081]), (1,![-3514,5965,-9386,4031,7932,981,-3245]), (1,![126,2666,-1574,-3608,69,-4005,4797]), (1,![-6490,-6169,-118,-4842,6083,801,-7880])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,11,12,13,14,34,35,36,37,38,39,40,41,48]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

theorem check60_1 :
    Thirteen.Loss.Test (select ledger ![51]) witness60 := by
  decide +kernel

def rows60_1 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_1

def face60 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows60_0 rows60_1) 2537655657069560 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-4930,1483,135,-7235,9148,1297,-5120]), (1,![-2769,5154,-6368,3880,3402,2249,-5564]), (1,![-4158,3976,-7613,3238,1318,-2084,-615]), (1,![7121,7442,1195,4699,1720,9427,-6513])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,11,12,13,14,15,16,34,35,36,37,38,40,41,48]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

theorem check90_1 :
    Thirteen.Loss.Test (select ledger ![51]) witness90 := by
  decide +kernel

def rows90_1 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_1

def face90 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows90_0 rows90_1) 2537105901353464 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![-2308,222,2550,-6901,6643,699,-1516]), (1,![-3496,-597,-3695,3809,2459,6195,-7712]), (1,![-7031,-9366,4503,-5973,372,-7182,-2185]), (1,![-5742,3441,-7715,1470,7046,3084,-5780])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,9,11,12,13,14,15,16,20,34,35,36,37,38,41,45]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

theorem check128_1 :
    Thirteen.Loss.Test (select ledger ![48,51]) witness128 := by
  decide +kernel

def rows128_1 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_1

def face128 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows128_0 rows128_1) 2571190762863480 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![-841,-8433,6279,-2534,-5742,-2900,-332]), (1,![9792,2210,5475,2417,-6260,7765,3279]), (1,![576,1980,-5468,8702,-5027,2159,-2280]), (1,![-1741,-4476,814,3459,-1591,5156,-9160])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,8,9,11,12,13,14,15,16,20,21,34,35,36,37,41,50]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 1128356631411640 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![-4979,-9080,2670,-1299,-4363,-7147,-1239]), (1,![-6695,-1721,-1059,-8193,8332,2679,-9817]), (1,![-4924,3786,-8898,3795,3081,-4942,881]), (1,![2470,458,3540,-4092,1416,4157,-1127])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,7,8,9,11,12,13,14,15,16,34,35,37,39,41,50]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 1128837664603096 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-3776,-1496,-3522,1702,-6959,-7585,3745]), (1,![-8198,-786,-7902,8589,607,-524,-7244]), (1,![-4272,-8927,4251,-3843,-6756,-4402,-641]), (1,![488,4171,-2653,-2918,2351,-4772,5749])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,9,11,12,13,14,15,23,34,35,37,41,53,54,57]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 171139173850348516 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-3823,-6958,6901,-5199,4484,4577,-6814]), (1,![-1373,-3047,2587,-6427,-4195,-6469,6831]), (1,![1816,-6203,3134,5346,-7780,1921,-1930]), (1,![8953,-1944,5985,1744,-1311,5785,-1773])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,11,12,13,14,15,17,34,35,36,37,40,41]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 3556233115880 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![9142,5978,-1166,795,-1784,-1608,6752]), (1,![-2744,3829,-4553,-3964,755,-9520,6835]), (1,![-2872,5132,-3159,-3518,9684,2465,-2726]), (1,![779,4821,-8240,8440,-1557,822,-469])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,9,11,12,13,14,15,34,35,36,37,40,41,47]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 144293721340520 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-956,2904,-4028,6330,4266,6387,-5595]), (1,![1544,-1262,-1772,7489,-6902,-34,20]), (1,![2424,9483,-8069,306,-173,-7649,7457]), (1,![9528,60,3933,1925,-5838,818,3612])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,9,11,12,13,14,17,34,35,37,41,47]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 143125490334312 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![4015,5763,-779,-1428,7577,2659,986]), (1,![-842,6747,-7425,-1018,-1377,-8961,8180]), (1,![3309,-3172,6470,-7901,-4297,-1825,4604]), (1,![-8496,-3341,-1538,-5870,4710,-3042,-3297])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,9,11,12,13,14,17,34,35,36,37,40,41,46,48]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 355399953971936 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2143
