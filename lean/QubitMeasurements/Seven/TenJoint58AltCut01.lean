import QubitMeasurements.Seven.TenJoint58AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness114 : List (Row 7) := [(1,![-7133,7080,-9071,3206,-4891,196,-6218]), (1,![-4955,-5375,3364,6980,-5240,-7676,2439]), (1,![4870,4579,-2526,-6169,1652,5332,2315]), (1,![914,-22,53,-1708,6773,3549,-7071])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,45,47,48,50,52,54,57,59,60,63,65,68]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 343162377300854443008 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-1563,6342,-6528,-6513,3691,4286,-1041]), (1,![-2104,5538,-5787,-4878,-8144,-1938,9286]), (1,![-8136,502,-4242,112,-3665,-5683,-974]), (1,![5188,5370,-2424,-5810,2568,6750,3422])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,44,45,48,50,53,54,55,57,60,61,63,64,68]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

def face96 : Ticket ledger :=
  PaidTree.finishCover rows96_0 326485424735399185408 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-6523,-4209,2857,6981,-6572,-8865,-177]), (1,![4152,-7803,8695,4635,7360,2644,-7034]), (1,![-5854,-3936,2122,5128,678,-3549,-6690]), (1,![-2433,2427,-3423,-1860,1470,1341,-2390])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,44,47,48,50,53,54,55,60,63,64]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 28887666911873076224 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![9101,-2203,6861,-2410,4528,4421,3557]), (1,![2425,6936,-3379,-1620,3232,8017,-4186]), (1,![-1292,5320,-6142,-8168,-8238,-1203,7808]), (1,![-3099,-4325,1939,4983,1076,-3836,-2973])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,44,45,47,48,50,54,57,58,60,61,64,66,67,68]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 538866316700425391104 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![1470,-3390,3925,4618,8553,2880,-6288]), (1,![-3144,-2344,48,3103,3117,-1251,-4909]), (1,![-758,-9098,6841,8276,-1311,-7746,4233]), (1,![-9347,462,-6145,731,-3923,-5489,-4293])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,44,45,48,50,52,54,57,60,61,66,67,68]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 520135705112703142912 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![7813,3779,1048,-8199,527,5478,5602]), (1,![-1297,-3382,2259,3914,2893,-1180,-2834]), (1,![-1786,8225,-7819,-4173,1256,6189,-7105]), (1,![-5836,2572,-5714,148,-9474,-5502,3177])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,44,45,47,48,50,52,54,57,60,67,68]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 444043026546139597824 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-302,5562,-6558,-7718,6565,7519,-3600]), (1,![6268,6227,-3111,-5723,-1082,5900,5683]), (1,![2989,-5481,5568,2515,6954,2677,-4328]), (1,![-7188,468,-4036,-1154,2711,-1209,-5999])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,48,50,53,54,57,60,61,63,64,67]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 178875390572145675264 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![920,126,1997,4180,-9234,-6178,6437]), (1,![7687,1774,2848,526,-3749,2243,6681]), (1,![6315,2249,962,-1871,-24,4559,3676]), (1,![-407,9579,-9325,-8873,-817,6000,638])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,48,50,52,53,54,57,60,61,63,67]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 160433150098063494144 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-5537,-8558,7103,9863,-3431,-9023,-2539]), (1,![5141,-2890,4883,1277,-1959,-1319,5678]), (1,![-3061,4111,-3618,1031,-8905,-4094,4474]), (1,![5790,-1221,3548,-46,-2251,-239,6424])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,47,48,50,53,54,57,60,63,64,67]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 176569688300420336640 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![-5399,463,-1294,4397,-5446,-4505,-1118]), (1,![-865,-7606,6070,3204,5266,-2023,-3132]), (1,![7182,-2340,5651,538,-3714,-1833,9373]), (1,![-4301,-6037,5435,8372,-5367,-8499,1029])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,47,48,50,52,53,54,57,60,63,67]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 158127447826338155520 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![7033,-9196,9157,1940,3798,1885,1790]), (1,![6575,-1985,1442,-6730,4360,3201,6658]), (1,![-2667,-1974,2106,5654,-8073,-9182,4735]), (1,![420,2754,-3101,-4355,-1173,-1369,5480])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,43,44,45,47,48,51,52,53,54,56,58,59,60,61,62]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

theorem check145_1 :
    Thirteen.Loss.Test (select ledger ![63]) witness145 := by
  decide +kernel

def rows145_1 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_1

def face145 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows145_0 rows145_1) 18264832077138504704 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![4533,1134,1538,-5198,-2880,978,7438]), (1,![6859,4073,1162,-6391,2623,6635,3174]), (1,![-4769,8356,-9809,-5485,-5175,588,-1245]), (1,![3106,3505,-200,-1423,7617,7392,-5747])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,43,44,45,47,48,50,51,52,54,58,59,60,61]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 4349835128470506496 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![-285,6446,-6264,-5245,-1714,-4188,8726]), (1,![1972,2619,-2557,-3961,2891,1857,1851]), (1,![-5545,7165,-7353,-1826,3133,-436,-4482]), (1,![-8079,-480,376,7310,-8881,-8877,-562])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,43,45,46,47,48,49,51,53,54,55,62,69]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 594973898086578924544 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![-7424,3256,-7695,-1515,-754,-4694,1744]), (1,![1512,-5469,5717,4447,-3408,-1376,-1828]), (1,![3031,-2778,1430,-4959,-5214,-2568,9516]), (1,![5779,7194,-2456,-7302,7785,8334,1746])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,45,46,47,48,49,50,51,54,55,70]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 1180650145525555801088 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![9036,-4158,8567,6759,-1825,4455,-7638]), (1,![-3694,-4399,122,-1617,5152,-4759,-3109]), (1,![-2010,-5707,3219,4515,-5510,-5847,4610]), (1,![-801,-5547,4026,5594,-6304,-4827,3271])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,45,48,49,50,51,53,54,70,71,72,73]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

def face126 : Ticket ledger :=
  PaidTree.finishCover rows126_0 17708905602865317293056 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![-7524,-3155,-337,7440,-6356,-8343,-1137]), (1,![5465,-7817,9278,2141,7235,1824,-5564]), (1,![-3667,-1845,850,6170,440,-1882,-7252]), (1,![-241,-5051,3613,1406,-2654,-4848,3890])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,45,47,48,49,51,54,56,71,72]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 7083643081640980261888 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![1123,8509,-7171,-6095,-1857,-2102,9449]), (1,![244,4831,-6198,-5820,7596,3159,-2952]), (1,![8079,827,3098,-3707,4545,7398,1087]), (1,![5778,1886,743,-3902,4263,5555,899])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,43,46,47,48,49,50,51,53,54,55,62,69]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 594974988802113678336 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![-5908,6665,-8822,-1523,-1497,-879,722]), (1,![-945,487,480,4640,5343,2158,-9095]), (1,![-5640,-7435,3108,8568,-5977,-8136,-3525]), (1,![-5690,-197,-3501,1650,-5785,-5325,2077])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![10,11,30,31,42,43,47,48,49,50,51,54,58,71,72,73]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 16528593310877919218688 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![79,4350,-4627,-6284,2443,135,3539]), (1,![-8274,5502,-7732,1189,881,-3870,-5817]), (1,![-2929,-6984,3642,6742,-9656,-9059,4471]), (1,![4789,-1418,2349,-3692,94,1709,5798])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,45,46,47,48,51,52,54,58,61,62]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 7231070164685433856 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![3539,-6608,6634,3328,-6553,-3272,6055]), (1,![-2421,-6350,6202,8306,-2102,706,-7952]), (1,![-2347,2291,-2310,-139,-542,-1713,-258]), (1,![-8723,3277,-3488,4461,-7233,-9265,-56])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,43,45,46,47,48,51,53,54,55,61,62,69]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 597279178145839197184 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-1707,-6045,3896,5121,-6082,-4863,737]), (1,![-8523,-2241,-1901,6844,-2670,-5827,-6790]), (1,![3593,-7641,8320,4768,-5145,-1203,1613]), (1,![-3394,-188,-3460,-2043,-5421,-6397,7123])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,45,46,47,48,50,51,54,55,58,61,69,70]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 1773539466319673437184 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![1252,4396,-3522,-4438,-1261,-1568,6211]), (1,![-9540,-474,-5031,3195,-913,-6327,-5188]), (1,![878,8864,-7882,-8199,6620,3024,924]), (1,![-2574,-1363,-370,1689,-7330,-6953,5799])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,43,46,47,48,50,51,54,55,58,61,62,69]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 597559492038270921728 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![6809,5153,-699,-8699,3524,6129,6541]), (1,![-1562,7938,-6932,-4842,7061,4481,-4658]), (1,![2225,650,1741,797,5943,4970,-5763]), (1,![-6799,3161,-6957,-482,-1543,-4199,-1512])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,30,31,42,43,46,47,48,50,51,52,54,58,61]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 2620474861792799744 (by decide +kernel)

def witness159 : List (Row 7) := [(1,![-5738,-7958,-1706,236,6757,-13,-7877]), (1,![6338,-3706,5210,-2644,4915,6279,-691]), (1,![-1057,-1440,8359,9123,-3210,1996,-5899]), (1,![5076,4565,-227,-3114,4457,7521,-1630])]

theorem check159_0 :
    Thirteen.Loss.Test (select ledger ![37,76,78,79,80,81,82,86,87,89,94,103]) witness159 := by
  decide +kernel

def rows159_0 : PaidTree.Certified ledger witness159 :=
  PaidTree.certify check159_0

def face159 : Ticket ledger :=
  PaidTree.finishCover rows159_0 10161872370964375734738871123968 (by decide +kernel)

def witness160 : List (Row 7) := [(1,![4453,4885,-4622,-6433,-889,222,8094]), (1,![-687,4371,3832,7605,-8234,-1178,-813]), (1,![7089,-6193,7893,-506,513,1249,3260]), (1,![-5425,-4321,-1278,715,-5579,-9848,4815])]

theorem check160_0 :
    Thirteen.Loss.Test (select ledger ![37,76,78,79,80,85,86,87,89,94,95,103]) witness160 := by
  decide +kernel

def rows160_0 : PaidTree.Certified ledger witness160 :=
  PaidTree.certify check160_0

def face160 : Ticket ledger :=
  PaidTree.finishCover rows160_0 10201517884292817883894185459712 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![5594,6789,-7269,-8807,3019,3761,6508]), (1,![4103,6803,-2865,-2529,5156,9157,-3726]), (1,![-6006,-2493,-3973,-1853,6785,1267,-6465]), (1,![3972,1177,4811,3548,-4272,620,1397])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![37,76,78,79,80,81,85,86,87,94,95,103]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

def face161 : Ticket ledger :=
  PaidTree.finishCover rows161_0 10200901332124814423015085309952 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![-6229,-4498,-3088,-1478,-1508,-8560,1989]), (1,![-7124,-4289,-306,2383,1290,-3671,-4223]), (1,![-604,-1281,9440,9241,-687,2230,-6292]), (1,![-3173,-7727,1113,-2594,9776,2873,-6213])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![37,79,80,81,82,86,87,88,90,92,94]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 26547406535827449499399225344 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![3723,-1745,1694,-3312,7431,6974,-3996]), (1,![4386,2565,8526,5437,-1025,5972,-3559]), (1,![7972,6129,-4588,-7494,546,3835,7182]), (1,![1823,7266,-1832,1814,-6589,-986,4446])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![78,79,80,81,82,86,87,88,90,92,94]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

def face163 : Ticket ledger :=
  PaidTree.finishCover rows163_0 26547708767282353019253948416 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![471,5162,-7593,-6323,3763,4179,655]), (1,![-3797,7134,-3400,4643,-8458,-2797,639]), (1,![-9052,-4494,-5048,-1928,1903,-6247,-1744]), (1,![-1843,1500,2300,5892,3265,5972,-9803])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![37,79,80,82,85,86,87,88,90,92,94]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

def face164 : Ticket ledger :=
  PaidTree.finishCover rows164_0 26583674310415888374640410624 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![1025,5267,-4533,-2260,-5939,-3427,8319]), (1,![7230,5411,3413,700,1681,8623,-2324]), (1,![6020,-3093,-1836,-9558,7579,3212,4198]), (1,![-3227,5779,-8025,-1741,2105,1889,-2785])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![78,79,80,82,85,86,87,88,90,92,94]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 26583976541870791894495133696 (by decide +kernel)

def witness166 : List (Row 7) := [(1,![-5439,-605,-737,3984,103,-844,-4718]), (1,![-7477,-9616,-5111,-6083,8232,-4283,-2326]), (1,![3500,2612,2732,1633,-1660,2356,714]), (1,![-1495,567,-8115,-6666,-5427,-8682,8473])]

theorem check166_0 :
    Thirteen.Loss.Test (select ledger ![37,77,79,80,81,82,87,88,90,92,94]) witness166 := by
  decide +kernel

def rows166_0 : PaidTree.Certified ledger witness166 :=
  PaidTree.certify check166_0

def face166 : Ticket ledger :=
  PaidTree.finishCover rows166_0 26470186399099565060864868352 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![8744,7665,-1470,-4745,185,5504,5078]), (1,![-1021,6050,5719,8581,-8259,-1036,-367]), (1,![3177,-2148,7565,1619,5066,8224,-7092]), (1,![-3520,-95,-2808,1097,2465,990,-4875])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,81,82,87,90,92,94,97]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 184617328649261798699082711040 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![2838,1809,-8891,-7487,606,-1887,8872]), (1,![390,-4812,669,-3360,2422,-1724,2198]), (1,![5552,-4850,4526,-5387,9624,6464,-3973]), (1,![7807,7073,40,-1904,1058,7188,809])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,81,82,87,88,90,97,99]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

def face168 : Ticket ledger :=
  PaidTree.finishCover rows168_0 793993312987490239018176610304 (by decide +kernel)

def witness222 : List (Row 7) := [(1,![4232,9556,-2633,2147,-7270,2354,3454]), (1,![2004,1709,7697,7542,2497,7392,-7692]), (1,![4556,-2388,5686,-975,5872,5421,-2216]), (1,![-7570,-200,-1217,6128,-2531,-3227,-4896])]

theorem check222_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,78,79,80,81,82,87,88,90,92,99,103]) witness222 := by
  decide +kernel

def rows222_0 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_0

def face222 : Ticket ledger :=
  PaidTree.finishCover rows222_0 10781693587720870159998911512576 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![5885,-5428,2622,-6046,7568,2763,2012]), (1,![-3204,3859,-5180,-536,5680,5802,-6417]), (1,![-4357,-2375,-8070,-7896,80,-6521,6457]), (1,![-6009,-7070,1071,887,3231,-4020,-3615])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![37,77,79,80,82,85,87,88,90,92,94,95,100,103]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

def face170 : Ticket ledger :=
  PaidTree.finishCover rows170_0 11474975937484884786203206877184 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![1513,4785,-4092,-2782,2917,3435,-403]), (1,![-9851,6699,-7854,4436,-8218,-6938,-124]), (1,![362,1161,1607,1995,3640,4769,-6434]), (1,![-713,5555,4355,8282,-3270,4158,-7642])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,82,85,87,90,92,94,95]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 65811352652453731184007970816 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![6131,-7845,3873,-6794,6547,349,3638]), (1,![-4739,-4427,-3478,-2858,-4707,-9382,7604]), (1,![4666,4204,-6278,-6117,2241,3375,4616]), (1,![4261,1078,5786,2868,-5472,-672,2760])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,85,87,88,90,92,94,95]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 66116001958996617736033927168 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![861,6500,561,3636,2958,7596,-7466]), (1,![-9924,-4052,-2536,4970,-1432,-5656,-4505]), (1,![-794,-5744,-7033,-7514,8934,697,-847]), (1,![355,-2884,6616,2367,3058,3131,-4819])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,80,81,82,87,88,94,95,103]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 10201099747074958674028383961088 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![1557,1519,6240,5336,-5713,335,-1127]), (1,![5679,4537,-293,-2394,7470,8810,-3803]), (1,![3310,-148,7151,4021,814,4606,-5144]), (1,![-7372,8779,-3135,7043,-3299,1017,-7602])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,80,82,85,87,94,95,103]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 10200826529839725767834900365312 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![-7101,4820,-8072,-3117,1732,-481,270]), (1,![-125,7194,2898,7285,-8681,1005,-2808]), (1,![-6827,-4905,-4417,-3763,-4450,-9555,6734]), (1,![-1713,969,2629,4798,1347,2728,-6832])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,79,80,85,87,88,93,94,95,100,101]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

def face175 : Ticket ledger :=
  PaidTree.finishCover rows175_0 3872781396087949785445309612032 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![-4364,-1313,6165,6322,-8898,-5585,663]), (1,![1108,3247,-4833,-1866,-2114,-597,4519]), (1,![8160,-4679,5013,-5593,3976,1823,4132]), (1,![3623,8113,3673,5025,730,8069,-7877])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![76,77,78,79,80,88,94,95,98,100,101]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 4179597399931040656472194154496 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![1167,8891,1687,5946,-808,6850,-7591]), (1,![-992,-2989,5525,3097,-7601,-5278,3246]), (1,![3724,-2331,8068,2143,1347,2887,-4200]), (1,![-9152,2558,-1228,7100,-6304,-4107,-3762])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![76,77,78,79,80,85,94,95,98,100,101]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

def face178 : Ticket ledger :=
  PaidTree.finishCover rows178_0 4179326600547446979537059971072 (by decide +kernel)

def witness179 : List (Row 7) := [(1,![249,219,-8125,-7389,7444,2553,1274]), (1,![5966,1276,4554,381,6097,7952,-4966]), (1,![-7372,5228,-3598,6067,-136,2129,-8471]), (1,![3159,8425,-524,2903,-2716,5069,-1392])]

theorem check179_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,85,87,88,94,95,101,103]) witness179 := by
  decide +kernel

def rows179_0 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_0

def face179 : Ticket ledger :=
  PaidTree.finishCover rows179_0 12736431170676907842751158026240 (by decide +kernel)

def witness180 : List (Row 7) := [(1,![-237,7202,-1937,1887,808,7875,-5871]), (1,![275,5651,-3516,-2677,-5759,-1845,5956]), (1,![6269,614,5540,4286,-6497,-1317,5425]), (1,![7781,3975,7292,8419,-4893,5730,-774])]

theorem check180_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,79,81,82,83,84,85,86,87]) witness180 := by
  decide +kernel

def rows180_0 : PaidTree.Certified ledger witness180 :=
  PaidTree.certify check180_0

def face180 : Ticket ledger :=
  PaidTree.finishCover rows180_0 307898294683101005371932672 (by decide +kernel)

def witness181 : List (Row 7) := [(1,![-736,5713,6076,8543,-6955,414,-1904]), (1,![-6201,-6707,-360,2190,5091,258,-7953]), (1,![-7704,-2514,-4872,2120,-4884,-9744,2337]), (1,![1280,4005,-6261,-4208,-1352,-2192,5258])]

theorem check181_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,81,82,87,90,95,103]) witness181 := by
  decide +kernel

def rows181_0 : PaidTree.Certified ledger witness181 :=
  PaidTree.certify check181_0

def face181 : Ticket ledger :=
  PaidTree.finishCover rows181_0 10182219952550037010206997610496 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![5905,-203,-3660,-9276,2947,1242,6703]), (1,![-2244,6495,-7384,542,331,3882,-3478]), (1,![6152,2890,5314,1664,3929,9120,-4020]), (1,![4715,7028,1955,3297,-8703,-440,5175])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![37,77,78,79,81,87,88,90,94,95,103]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

def face183 : Ticket ledger :=
  PaidTree.finishCover rows183_0 10202331566927282255243086135296 (by decide +kernel)

def witness194 : List (Row 7) := [(1,![-2589,-3637,-2236,-2402,5940,569,-3626]), (1,![481,2156,5780,8061,45,6025,-8782]), (1,![-4219,-3186,776,3238,-5090,-6744,1571]), (1,![8674,-8482,7809,-4329,6227,4228,2692])]

theorem check194_0 :
    Thirteen.Loss.Test (select ledger ![37,77,78,79,82,85,86,87,90,94,95,103]) witness194 := by
  decide +kernel

def rows194_0 : PaidTree.Certified ledger witness194 :=
  PaidTree.certify check194_0

def face194 : Ticket ledger :=
  PaidTree.finishCover rows194_0 10202140556647783143833482559488 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![2547,-6081,5412,-1517,7396,3346,-3261]), (1,![-7960,-3196,1199,6187,-3426,-5972,-3702]), (1,![-2083,-6656,-3803,-7658,2591,-6136,5487]), (1,![-5079,2912,-7402,-870,5179,3933,-6748])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![37,77,78,79,85,88,90,94,95,100,103]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 11469863692425189423080668135424 (by decide +kernel)

def witness215 : List (Row 7) := [(1,![5784,5274,6892,4436,-2879,5973,169]), (1,![5290,-1710,4776,-1962,4314,6485,-641]), (1,![-5833,-8123,4460,5514,5062,1673,-9943]), (1,![-2125,1806,3126,6786,-6889,-4410,827])]

theorem check215_0 :
    Thirteen.Loss.Test (select ledger ![37,78,79,81,82,86,87,90,92,94,95,103,104,107]) witness215 := by
  decide +kernel

def rows215_0 : PaidTree.Certified ledger witness215 :=
  PaidTree.certify check215_0

def face215 : Ticket ledger :=
  PaidTree.finishCover rows215_0 192748742330779642589754452606976 (by decide +kernel)

def witness193 : List (Row 7) := [(1,![2120,-2566,6837,2874,-1745,-1458,1153]), (1,![2193,6901,3376,7080,-6970,1598,-147]), (1,![6588,1419,3579,-1210,5761,9758,-3043]), (1,![6876,6615,-5388,-6335,-3894,274,9453])]

theorem check193_0 :
    Thirteen.Loss.Test (select ledger ![37,78,79,81,86,87,88,90,94,95,103]) witness193 := by
  decide +kernel

def rows193_0 : PaidTree.Certified ledger witness193 :=
  PaidTree.certify check193_0

def face193 : Ticket ledger :=
  PaidTree.finishCover rows193_0 10202408787064010139681620492288 (by decide +kernel)

def witness195 : List (Row 7) := [(1,![-9183,-4838,-2717,1386,548,-6222,-3356]), (1,![3853,-8281,5020,-4264,6806,902,833]), (1,![-418,2780,-4506,-2743,7278,7279,-5960]), (1,![796,513,-6863,-8506,625,-2733,7246])]

theorem check195_0 :
    Thirteen.Loss.Test (select ledger ![37,78,79,85,86,87,88,90,94,95,103]) witness195 := by
  decide +kernel

def rows195_0 : PaidTree.Certified ledger witness195 :=
  PaidTree.certify check195_0

def face195 : Ticket ledger :=
  PaidTree.finishCover rows195_0 10202445054838598578556861677568 (by decide +kernel)

def witness196 : List (Row 7) := [(1,![6772,-5730,186,-9295,5403,1511,6438]), (1,![682,-5098,5653,2781,-7919,-7200,7460]), (1,![2755,-3986,5319,886,1853,3022,-1569]), (1,![6788,5027,6300,2249,-2156,6060,648])]

theorem check196_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,82,83,85,91,95,103]) witness196 := by
  decide +kernel

def rows196_0 : PaidTree.Certified ledger witness196 :=
  PaidTree.certify check196_0

def face196 : Ticket ledger :=
  PaidTree.finishCover rows196_0 10183349089265557073856173178880 (by decide +kernel)

def witness197 : List (Row 7) := [(1,![-2768,6949,-1422,5917,-8704,-3989,1304]), (1,![-954,4370,-2530,639,4461,6980,-7695]), (1,![1292,-4666,8764,7210,-2076,645,-2185]), (1,![9473,3289,3839,-3547,112,5911,5856])]

theorem check197_0 :
    Thirteen.Loss.Test (select ledger ![37,78,79,82,83,85,86,91,94,95,103]) witness197 := by
  decide +kernel

def rows197_0 : PaidTree.Certified ledger witness197 :=
  PaidTree.certify check197_0

def face197 : Ticket ledger :=
  PaidTree.finishCover rows197_0 10203233274472987316778770104320 (by decide +kernel)

def witness198 : List (Row 7) := [(1,![8374,521,2786,-5796,5836,8526,1643]), (1,![4962,-262,6339,2766,-6269,-1939,6920]), (1,![-735,3751,2954,7662,-1492,4460,-6750]), (1,![2167,-9250,6581,203,4939,1907,-1958])]

theorem check198_0 :
    Thirteen.Loss.Test (select ledger ![37,77,78,79,82,83,85,86,94,95,103]) witness198 := by
  decide +kernel

def rows198_0 : PaidTree.Certified ledger witness198 :=
  PaidTree.certify check198_0

def face198 : Ticket ledger :=
  PaidTree.finishCover rows198_0 10200757545510144008057618694144 (by decide +kernel)

def witness199 : List (Row 7) := [(1,![-5543,244,-4680,1007,3293,1115,-5721]), (1,![-1431,9116,-3691,6050,189,7821,-7951]), (1,![4052,4084,6851,7381,-8160,-68,1918]), (1,![-7126,-364,-4185,2807,-4744,-6129,-597])]

theorem check199_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,79,83,85,88,90,92,95,103,104]) witness199 := by
  decide +kernel

def rows199_0 : PaidTree.Certified ledger witness199 :=
  PaidTree.certify check199_0

def face199 : Ticket ledger :=
  PaidTree.finishCover rows199_0 30469776860110171621522854117376 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![-8929,4668,-8052,5006,-1395,-1161,-7168]), (1,![1001,5877,2031,5408,-766,5700,-5482]), (1,![-1617,-4012,-4866,-6119,8744,2199,-3364]), (1,![-4079,-5250,2708,2869,-4581,-7830,2691])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![76,77,78,79,83,85,88,90,92,95,104]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

def face201 : Ticket ledger :=
  PaidTree.finishCover rows201_0 20328572360515791313069083197440 (by decide +kernel)

def witness202 : List (Row 7) := [(1,![-4304,5261,-4336,2501,-249,1373,-5571]), (1,![-3627,-1761,3274,7047,-9012,-9139,3141]), (1,![-8261,-6372,-3468,532,4263,-3778,-6702]), (1,![235,5348,-7644,-6616,728,-558,3764])]

theorem check202_0 :
    Thirteen.Loss.Test (select ledger ![37,76,78,79,83,85,86,88,94,95,103]) witness202 := by
  decide +kernel

def rows202_0 : PaidTree.Certified ledger witness202 :=
  PaidTree.certify check202_0

def face202 : Ticket ledger :=
  PaidTree.finishCover rows202_0 10201062119258823168695321231360 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![6795,5534,-2541,-6463,1153,5751,4386]), (1,![4520,-4877,5829,-1517,-2628,-5058,8218]), (1,![5597,2239,7229,6334,-2133,4844,-804]), (1,![1430,-6368,2702,-3973,9338,4226,-3543])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![37,79,83,85,86,88,90,92,94,95,103,104]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

def face203 : Ticket ledger :=
  PaidTree.finishCover rows203_0 30489661045317601864445451042816 (by decide +kernel)

def witness204 : List (Row 7) := [(1,![4152,-7225,8059,-466,5070,2731,-711]), (1,![-2002,-6174,-105,-3294,-580,-7409,5135]), (1,![4295,1320,-4146,-9387,7174,6116,858]), (1,![7764,2814,4223,-888,-4740,473,8507])]

theorem check204_0 :
    Thirteen.Loss.Test (select ledger ![78,79,83,85,86,88,90,92,94,95,104]) witness204 := by
  decide +kernel

def rows204_0 : PaidTree.Certified ledger witness204 :=
  PaidTree.certify check204_0

def face204 : Ticket ledger :=
  PaidTree.finishCover rows204_0 20348456545723221555991680122880 (by decide +kernel)

def witness205 : List (Row 7) := [(1,![-3237,-4634,4768,4402,999,-2074,-3655]), (1,![3789,-6948,2773,-7317,3834,-2712,5593]), (1,![-702,-1974,869,-144,-7200,-8644,6878]), (1,![8640,5132,8295,5200,-5696,3687,2834])]

theorem check205_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,79,81,83,88,90,92,95,103,104]) witness205 := by
  decide +kernel

def rows205_0 : PaidTree.Certified ledger witness205 :=
  PaidTree.certify check205_0

def face205 : Ticket ledger :=
  PaidTree.finishCover rows205_0 30469740592335583182647612932096 (by decide +kernel)

def witness206 : List (Row 7) := [(1,![4666,-6130,4687,-5491,-130,-3898,8361]), (1,![-4015,-6911,-4311,-4908,8490,117,-4293]), (1,![-5337,-1074,-6401,-839,-3181,-7195,2889]), (1,![-5796,-3674,4296,6711,-4213,-5745,-1814])]

theorem check206_0 :
    Thirteen.Loss.Test (select ledger ![76,77,78,79,81,83,88,90,92,95,104]) witness206 := by
  decide +kernel

def rows206_0 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_0

def face206 : Ticket ledger :=
  PaidTree.finishCover rows206_0 20328536092741202874193842012160 (by decide +kernel)

def witness207 : List (Row 7) := [(1,![5857,-1317,707,-7067,4910,4174,3425]), (1,![-4013,-8948,3965,2178,5620,-1239,-5496]), (1,![-3767,-4261,-3632,-4662,-991,-8602,4361]), (1,![5948,-170,8400,4855,-6581,-2651,6247])]

theorem check207_0 :
    Thirteen.Loss.Test (select ledger ![37,76,79,81,83,86,88,90,92,95,103,104]) witness207 := by
  decide +kernel

def rows207_0 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_0

def face207 : Ticket ledger :=
  PaidTree.finishCover rows207_0 30469817812472311067086147289088 (by decide +kernel)

def witness208 : List (Row 7) := [(1,![-5135,2363,-9797,-3195,2028,-1395,-2483]), (1,![3343,9386,-344,3157,-4855,3751,902]), (1,![-7165,-2479,1958,7932,-780,-1772,-8061]), (1,![-3332,389,208,4109,-8467,-8990,5293])]

theorem check208_0 :
    Thirteen.Loss.Test (select ledger ![76,78,79,81,86,88,90,92,95,104,107,108]) witness208 := by
  decide +kernel

def rows208_0 : PaidTree.Certified ledger witness208 :=
  PaidTree.certify check208_0

def face208 : Ticket ledger :=
  PaidTree.finishCover rows208_0 507106434129111464016333009584128 (by decide +kernel)

def witness209 : List (Row 7) := [(1,![-3009,3062,532,6609,-1744,1882,-6144]), (1,![7138,-1063,4229,-4691,6058,8412,-302]), (1,![5954,5997,4140,2325,-7409,-234,7862]), (1,![-2128,-7315,8042,5375,-2311,-5062,578])]

theorem check209_0 :
    Thirteen.Loss.Test (select ledger ![76,78,79,81,83,86,88,90,95,107,108]) witness209 := by
  decide +kernel

def rows209_0 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_0

def face209 : Ticket ledger :=
  PaidTree.finishCover rows209_0 486819082436709208988319559450624 (by decide +kernel)

def witness211 : List (Row 7) := [(1,![4178,2437,-1482,-4086,7068,7901,-3489]), (1,![-2931,8145,2696,9059,-4711,2164,-5486]), (1,![-7172,-642,-8547,508,5276,330,-7532]), (1,![4743,5224,4180,979,30,5724,-985])]

theorem check211_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,81,82,83,94,95,103]) witness211 := by
  decide +kernel

def rows211_0 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_0

def face211 : Ticket ledger :=
  PaidTree.finishCover rows211_0 10200643982040963958829519732736 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![5015,8643,-644,676,-5168,1824,4406]), (1,![8587,322,6392,-5345,1908,4518,5118]), (1,![-984,-4858,-7575,-8115,3253,-4017,3281]), (1,![335,-1254,-1155,-2258,7684,7753,-6603])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![37,77,78,79,81,82,83,90,94,95,103]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

def face212 : Ticket ledger :=
  PaidTree.finishCover rows212_0 10201881846522385613190095437824 (by decide +kernel)

def witness213 : List (Row 7) := [(1,![-7817,-3587,673,8651,-4308,-7557,-4011]), (1,![-1043,-3713,98,-960,6839,5926,-7040]), (1,![4069,-2737,9908,4866,-1955,2647,1615]), (1,![-4607,-8114,-1161,-728,5553,-865,-5632])]

theorem check213_0 :
    Thirteen.Loss.Test (select ledger ![37,76,78,79,81,82,83,86,94,95,103]) witness213 := by
  decide +kernel

def rows213_0 : PaidTree.Certified ledger witness213 :=
  PaidTree.certify check213_0

def face213 : Ticket ledger :=
  PaidTree.finishCover rows213_0 10200721202177691843268054089728 (by decide +kernel)

def witness214 : List (Row 7) := [(1,![-906,-4747,485,-1783,3481,-494,-762]), (1,![-8155,-3743,-7761,-4636,1584,-8915,-1701]), (1,![-4934,-5940,-2897,-2773,9167,4414,-7771]), (1,![2883,5305,-5578,-8223,-1146,-877,6009])]

theorem check214_0 :
    Thirteen.Loss.Test (select ledger ![37,79,81,82,83,86,90,92,94,95,103,104]) witness214 := by
  decide +kernel

def rows214_0 : PaidTree.Certified ledger witness214 :=
  PaidTree.certify check214_0

def face214 : Ticket ledger :=
  PaidTree.finishCover rows214_0 30489320128236470539018183901184 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![-2195,-672,-8447,-6487,3960,94,-1770]), (1,![6126,-2653,5138,-5797,5133,6374,1680]), (1,![-6757,-9365,721,2153,6078,-591,-9454]), (1,![-3458,-2188,1309,4433,-4582,-7680,2154])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82,83,90,94,95,96,107,108]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

def face216 : Ticket ledger :=
  PaidTree.finishCover rows216_0 486917735543735177461577958817792 (by decide +kernel)

def witness217 : List (Row 7) := [(1,![-9091,-7716,405,6753,482,-6169,-7084]), (1,![-3040,5839,-6036,2769,-7246,-7324,3369]), (1,![-1922,-2517,-6396,-6491,5684,910,-3188]), (1,![-2095,108,-4740,-2140,3863,2731,-5319])]

theorem check217_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82,83,86,94,95,96,107,108]) witness217 := by
  decide +kernel

def rows217_0 : PaidTree.Certified ledger witness217 :=
  PaidTree.certify check217_0

def face217 : Ticket ledger :=
  PaidTree.finishCover rows217_0 486916574974948347417570240888832 (by decide +kernel)

def witness218 : List (Row 7) := [(1,![-4568,-2640,-3089,114,5382,2721,-8021]), (1,![-980,-7643,-389,-5518,7814,1468,-2845]), (1,![5652,-516,8586,1852,2698,7900,-1751]), (1,![-6798,-5859,4069,8129,-1635,-5293,-4948])]

theorem check218_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82,86,90,92,94,95,107,108]) witness218 := by
  decide +kernel

def rows218_0 : PaidTree.Certified ledger witness218 :=
  PaidTree.certify check218_0

def face218 : Ticket ledger :=
  PaidTree.finishCover rows218_0 486843526841223953064317794910208 (by decide +kernel)

def witness219 : List (Row 7) := [(1,![5413,9356,1635,6310,-7944,4968,814]), (1,![474,2624,-3390,-3968,-5107,-4735,9110]), (1,![4504,53,4491,3740,602,3912,-1749]), (1,![7083,-2356,8102,5516,3229,6130,-3641])]

theorem check219_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,79,80,81,82,84,85,86,87]) witness219 := by
  decide +kernel

def rows219_0 : PaidTree.Certified ledger witness219 :=
  PaidTree.certify check219_0

def face219 : Ticket ledger :=
  PaidTree.finishCover rows219_0 299398035013935643987279872 (by decide +kernel)

def witness220 : List (Row 7) := [(1,![-2970,-3099,915,2570,7151,5713,-9806]), (1,![-5371,2952,-7464,-4096,-2796,-2506,-1562]), (1,![1420,-5255,4664,777,4709,270,-422]), (1,![-7765,-7352,-4656,-8718,4341,-7810,-1096])]

theorem check220_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,79,81,82,83,84,85,86,87]) witness220 := by
  decide +kernel

def rows220_0 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_0

def face220 : Ticket ledger :=
  PaidTree.finishCover rows220_0 307860515751238048210223104 (by decide +kernel)

def witness221 : List (Row 7) := [(1,![-3851,-1873,-7578,-6610,-246,-5907,4466]), (1,![2794,-531,4296,1661,5405,7055,-5256]), (1,![6242,9116,-4405,-2392,-5882,2410,6536]), (1,![6195,-3619,2166,-6914,6009,3082,3113])]

theorem check221_0 :
    Thirteen.Loss.Test (select ledger ![37,75,78,79,80,81,82,86,87,88,90,103]) witness221 := by
  decide +kernel

def rows221_0 : PaidTree.Certified ledger witness221 :=
  PaidTree.certify check221_0

def face221 : Ticket ledger :=
  PaidTree.finishCover rows221_0 10142993747586341822589497769984 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![-3678,-1962,-4470,-3349,-978,-5016,2642]), (1,![5991,-6411,7823,-3364,9373,5144,-1562]), (1,![-1109,2554,4260,8685,853,5447,-8512]), (1,![7023,6965,-811,-1423,-3231,4323,4255])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,78,79,80,82,85,87,88,90,103]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

def face223 : Ticket ledger :=
  PaidTree.finishCover rows223_0 10142952795224202377026204598272 (by decide +kernel)

def witness224 : List (Row 7) := [(1,![-3799,1451,-2558,1880,590,977,-4095]), (1,![776,-9357,6126,-1971,9367,1531,-3719]), (1,![-1003,-659,-7175,-9034,-1262,-5731,8126]), (1,![9162,3145,2107,-3309,3210,7990,1831])]

theorem check224_0 :
    Thirteen.Loss.Test (select ledger ![37,75,78,79,80,82,85,86,87,88,90,103]) witness224 := by
  decide +kernel

def rows224_0 : PaidTree.Certified ledger witness224 :=
  PaidTree.certify check224_0

def face224 : Ticket ledger :=
  PaidTree.finishCover rows224_0 10143030015360930261464738955264 (by decide +kernel)

def witness225 : List (Row 7) := [(1,![8378,2199,3653,-5485,-2451,371,8510]), (1,![-84,-6547,5268,-2552,8241,2041,-2751]), (1,![568,6535,-3245,4794,-3725,3301,-1981]), (1,![5428,3095,6954,6357,3489,9207,-4008])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,78,79,81,82,85,103,105,106,110]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

def face225 : Ticket ledger :=
  PaidTree.finishCover rows225_0 1429909924092212934270084983029760 (by decide +kernel)

def witness227 : List (Row 7) := [(1,![7389,2858,3642,-3313,-1751,1789,5998]), (1,![-158,8705,-4996,8415,-5672,3777,-3275]), (1,![201,2451,-4775,-3389,-8008,-6970,7235]), (1,![-6732,-3165,-6241,-2590,-781,-5825,-972])]

theorem check227_0 :
    Thirteen.Loss.Test (select ledger ![75,77,78,79,81,82,83,85,105,106,110]) witness227 := by
  decide +kernel

def rows227_0 : PaidTree.Certified ledger witness227 :=
  PaidTree.certify check227_0

def face227 : Ticket ledger :=
  PaidTree.finishCover rows227_0 1419768728961793655975007316082688 (by decide +kernel)

def witness230 : List (Row 7) := [(1,![2951,5273,1937,4482,3675,9762,-7045]), (1,![8254,-1860,3157,-7330,3135,2095,6312]), (1,![4766,1368,7110,4764,-5441,-450,2865]), (1,![-649,8176,-5975,1861,-6858,320,1515])]

theorem check230_0 :
    Thirteen.Loss.Test (select ledger ![37,77,78,79,82,83,85,88,90,92,103,110]) witness230 := by
  decide +kernel

def rows230_0 : PaidTree.Certified ledger witness230 :=
  PaidTree.certify check230_0

def face230 : Ticket ledger :=
  PaidTree.finishCover rows230_0 1308221972871285145797662582243328 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![-2848,5501,-4238,5804,-2353,3260,-5123]), (1,![-4213,-5014,-5947,-8132,896,-7215,3352]), (1,![474,5198,-4510,380,-9241,-5163,5805]), (1,![8596,4190,5130,-156,-2873,3261,5366])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![37,77,79,81,82,83,88,90,92,103,104,110]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

def face229 : Ticket ledger :=
  PaidTree.finishCover rows229_0 1328504345904930772879077298667520 (by decide +kernel)

def witness231 : List (Row 7) := [(1,![-8784,-2977,-7790,81,2817,-2275,-6329]), (1,![-3826,2085,-483,7331,-7481,-5765,537]), (1,![1657,7610,-1034,5999,-1351,7465,-4833]), (1,![2330,5371,-6165,-3200,-5852,-2417,6023])]

theorem check231_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,81,82,83,88,90,92,104,110]) witness231 := by
  decide +kernel

def rows231_0 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_0

def face231 : Ticket ledger :=
  PaidTree.finishCover rows231_0 1318363141405336392570623527747584 (by decide +kernel)

def witness232 : List (Row 7) := [(1,![-4491,-6311,4188,8824,-1556,-6179,-2738]), (1,![-5564,7384,-7569,2127,-8526,-4196,137]), (1,![6969,1453,5015,2261,-3306,1702,5793]), (1,![-545,1875,-87,3533,3734,6427,-7675])]

theorem check232_0 :
    Thirteen.Loss.Test (select ledger ![37,75,78,79,82,83,85,86,88,103,110]) witness232 := by
  decide +kernel

def rows232_0 : PaidTree.Certified ledger witness232 :=
  PaidTree.certify check232_0

def face232 : Ticket ledger :=
  PaidTree.finishCover rows232_0 1308215860429004378643683782688768 (by decide +kernel)

def witness235 : List (Row 7) := [(1,![4045,-4640,7343,1010,6776,6197,-2375]), (1,![-781,1827,-6562,-9082,-584,-2242,3727]), (1,![1096,3743,-1689,431,-6504,-4331,5442]), (1,![-9045,-7817,382,4036,3380,-6147,-7129])]

theorem check235_0 :
    Thirteen.Loss.Test (select ledger ![37,75,78,79,81,82,86,88,103,106,108,110]) witness235 := by
  decide +kernel

def rows235_0 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_0

def face235 : Ticket ledger :=
  PaidTree.finishCover rows235_0 1713864006562856641766720169574400 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
