import QubitMeasurements.Seven.TenJoint1529AltRightBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness912 : List (Row 7) := [(1,![7306,2127,-3099,3085,-7820,5359,3384]), (1,![6498,8581,3504,-6418,5687,1534,1619]), (1,![-1084,4583,-8491,6358,-1846,-1368,4968]), (1,![1787,-902,-2450,-2976,-1751,8188,-7824])]

theorem check912_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,287,288,289,290,291,292,298,299,317,322,326,340]) witness912 := by
  decide +kernel

def rows912_0 : PaidTree.Certified ledger witness912 :=
  PaidTree.certify check912_0

def face912 : Ticket ledger :=
  PaidTree.finishCover rows912_0 2239890256296169827386407765489436577089357483310091860090960161482865919909264783662263331461418471424 (by decide +kernel)

def witness913 : List (Row 7) := [(1,![-1884,899,-6589,9311,-5479,-3861,8051]), (1,![8534,8310,1871,-3179,1274,2180,5104]), (1,![4181,-3555,351,249,-7536,6181,-2621]), (1,![2473,4181,-7276,1767,-3397,6489,-1494])]

theorem check913_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,289,290,291,292,298,317,322,326,340]) witness913 := by
  decide +kernel

def rows913_0 : PaidTree.Certified ledger witness913 :=
  PaidTree.certify check913_0

def face913 : Ticket ledger :=
  PaidTree.finishCover rows913_0 2239890256295151433729049624892962893090714830934776151008164892694477209800581816302255916241670656000 (by decide +kernel)

def witness914 : List (Row 7) := [(1,![-1082,2136,4412,-826,7941,-9295,6259]), (1,![1630,-5347,4810,-2383,-3776,1010,-1664]), (1,![-6473,-8026,4800,-5362,4003,-271,-7547]), (1,![7365,1551,5860,-8054,2575,3535,-1034])]

theorem check914_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,288,289,290,291,292,298,317,325,326,340,369]) witness914 := by
  decide +kernel

def rows914_0 : PaidTree.Certified ledger witness914 :=
  PaidTree.certify check914_0

def face914 : Ticket ledger :=
  PaidTree.finishCover rows914_0 1202453804620152676611571036105879038623764027899859407053115064482139032044317034774329114830909628865767821312 (by decide +kernel)

def witness1130 : List (Row 7) := [(1,![-3059,-7857,-455,3483,-6784,1369,-3558]), (1,![-4324,538,-4323,-1832,4253,3188,-7121]), (1,![-8160,-1969,-2938,6045,2891,-8976,2911]), (1,![-2311,-5838,8512,-6924,5245,-2715,-5305])]

theorem check1130_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,289,290,291,292,297,298,313,317,326,330,340,352,369,381]) witness1130 := by
  decide +kernel

def rows1130_0 : PaidTree.Certified ledger witness1130 :=
  PaidTree.certify check1130_0

theorem check1130_1 :
    Thirteen.Loss.Test (select ledger ![384,386]) witness1130 := by
  decide +kernel

def rows1130_1 : PaidTree.Certified ledger witness1130 :=
  PaidTree.certify check1130_1

def face1130 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1130_0 rows1130_1) 201936484219500322698482805417854502717176533020258123476339081665138397996374131615327695341427426877202136557441024 (by decide +kernel)

def witness917 : List (Row 7) := [(1,![-2298,-1380,-4653,-1755,-128,7261,-8409]), (1,![9680,5626,1830,-4086,-3924,6794,1663]), (1,![312,3187,-7132,8902,-7436,917,4933]), (1,![948,-7501,4911,-981,-5411,504,-1472])]

theorem check917_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,289,290,291,298,317,325,326,352,369]) witness917 := by
  decide +kernel

def rows917_0 : PaidTree.Certified ledger witness917 :=
  PaidTree.certify check917_0

def face917 : Ticket ledger :=
  PaidTree.finishCover rows917_0 1202462976374871894719805560321853614710129527613324307219938922867170119882409190341758605552040881829586161664 (by decide +kernel)

def witness920 : List (Row 7) := [(1,![1541,-7985,6902,-3189,-1102,-2181,366]), (1,![7157,5981,-587,-6928,276,8523,-6667]), (1,![-5654,581,703,-4502,9438,-2608,-5174]), (1,![-3797,-323,-7176,4641,-3100,3971,-5350])]

theorem check920_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,289,291,292,294,298,313,317,322,369]) witness920 := by
  decide +kernel

def rows920_0 : PaidTree.Certified ledger witness920 :=
  PaidTree.certify check920_0

def face920 : Ticket ledger :=
  PaidTree.finishCover rows920_0 1202453802380211440313890908008769226861309631059309238996863876035787808000773228561089994330253578405773594624 (by decide +kernel)

def witness922 : List (Row 7) := [(1,![-2934,6519,-7138,7488,614,-2108,4914]), (1,![4472,388,6193,-860,220,-5321,8476]), (1,![-8277,-4803,3100,709,5934,-8143,1203]), (1,![1694,5854,1037,-6532,8021,960,-1597])]

theorem check922_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,288,289,291,292,294,298,313,317,340,368,369]) witness922 := by
  decide +kernel

def rows922_0 : PaidTree.Certified ledger witness922 :=
  PaidTree.certify check922_0

def face922 : Ticket ledger :=
  PaidTree.finishCover rows922_0 1803680705810048944883258219042334001457782885801902138904070422808867232553614852157066314155683261538520551424 (by decide +kernel)

def witness207 : List (Row 7) := [(1,![3774,6254,-5845,6755,-4222,2738,4670]), (1,![2653,449,6487,-145,250,-7441,8525]), (1,![1021,7789,1165,-5422,8217,-3420,2185]), (1,![8813,8,4731,-4993,-3817,5041,848])]

theorem check207_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,288,290,291,292,294,298,312,313,317,325,330,340,343,364,366,369]) witness207 := by
  decide +kernel

def rows207_0 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_0

theorem check207_1 :
    Thirteen.Loss.Test (select ledger ![381,385,387]) witness207 := by
  decide +kernel

def rows207_1 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_1

def face207 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows207_0 rows207_1) 398946703075723264092170131790107316262333397883342337044493291604845645088214340145730508497509828292504643910520832 (by decide +kernel)

def witness924 : List (Row 7) := [(1,![1294,6549,-8129,1544,-980,6556,-2821]), (1,![-2620,-1925,-5227,8614,-7310,-175,1684]), (1,![-6061,-7170,-510,-2080,491,2554,-8952]), (1,![-7397,1404,-2513,4366,6733,-7102,3007])]

theorem check924_0 :
    Thirteen.Loss.Test (select ledger ![14,285,286,288,289,291,294,298,312,313,317,325,340,369,370]) witness924 := by
  decide +kernel

def rows924_0 : PaidTree.Certified ledger witness924 :=
  PaidTree.certify check924_0

def face924 : Ticket ledger :=
  PaidTree.finishCover rows924_0 3607361409380421223831220188393453931946183562640001684685358234991504194215236680900327638691461308247015702528 (by decide +kernel)

def witness925 : List (Row 7) := [(1,![1532,3416,-5793,7692,-6472,667,4208]), (1,![-9579,-4501,-2792,4844,-669,-2459,-3100]), (1,![-1970,-2995,6003,91,4169,-8986,6061]), (1,![1411,-7686,4752,-4164,-6345,3569,-5993])]

theorem check925_0 :
    Thirteen.Loss.Test (select ledger ![14,285,286,288,289,291,292,294,298,312,313,317,325,340,370]) witness925 := by
  decide +kernel

def rows925_0 : PaidTree.Certified ledger witness925 :=
  PaidTree.certify check925_0

def face925 : Ticket ledger :=
  PaidTree.finishCover rows925_0 2404907607000218611151814080009095930516108583714912260016666864865425930920036205270544042070411932828673523712 (by decide +kernel)

def witness926 : List (Row 7) := [(1,![588,-2415,6788,-9228,7324,-251,-4859]), (1,![5011,8927,-975,-160,1491,122,5593]), (1,![7621,2341,210,-3836,-5632,8934,-2588]), (1,![-4055,2996,-7274,267,3521,4481,-6196])]

theorem check926_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,289,291,294,298,313,317,325,352,369]) witness926 := by
  decide +kernel

def rows926_0 : PaidTree.Certified ledger witness926 :=
  PaidTree.certify check926_0

def face926 : Ticket ledger :=
  PaidTree.finishCover rows926_0 1202462976374735208236935179602874939230571078662504438714543205370291115293817557229013841787914461312945508352 (by decide +kernel)

def witness927 : List (Row 7) := [(1,![3311,-3630,286,1745,-8171,3153,-190]), (1,![-5136,-8636,5851,-3574,4958,-5504,-2935]), (1,![6973,-2438,8102,-5241,-872,-1827,4067]), (1,![-3744,-2506,-152,7529,-2804,-7511,8648])]

theorem check927_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,286,287,288,289,291,294,297,298,313,317,352,369]) witness927 := by
  decide +kernel

def rows927_0 : PaidTree.Certified ledger witness927 :=
  PaidTree.certify check927_0

def face927 : Ticket ledger :=
  PaidTree.finishCover rows927_0 1202462976374666856652040339977280109296757208705888324439959226030861051993696763753958158952784143614436462592 (by decide +kernel)

def witness928 : List (Row 7) := [(1,![1666,-7053,3997,-2361,-4144,1346,-3125]), (1,![-5766,-6981,5558,330,3905,-9736,3773]), (1,![7480,-1151,7154,-6620,291,69,1918]), (1,![2830,423,-1389,7104,-8214,-1838,8503])]

theorem check928_0 :
    Thirteen.Loss.Test (select ledger ![12,14,285,287,288,289,291,292,294,297,298,313,317,352,369]) witness928 := by
  decide +kernel

def rows928_0 : PaidTree.Certified ledger witness928 :=
  PaidTree.certify check928_0

def face928 : Ticket ledger :=
  PaidTree.finishCover rows928_0 1202462976374666856652048172818253563436371155976296636868190808215236110220246451061594226214862091015101108224 (by decide +kernel)

def witness929 : List (Row 7) := [(1,![-425,-5654,2257,8997,-7407,-4398,6282]), (1,![4703,-1369,9686,-4351,-1917,-857,3086]), (1,![-3364,-6736,-658,294,-1749,2416,-6342]), (1,![-8146,-4558,793,84,6196,-8606,-3282])]

theorem check929_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,284,287,288,290,291,294,296,302,303,311,326,333]) witness929 := by
  decide +kernel

def rows929_0 : PaidTree.Certified ledger witness929 :=
  PaidTree.certify check929_0

def face929 : Ticket ledger :=
  PaidTree.finishCover rows929_0 17634713165023033271339576375957895072626414229077424625311792122628306491362870408185432891623233536 (by decide +kernel)

def witness930 : List (Row 7) := [(1,![2387,2921,-4599,-1454,-2308,8293,-3633]), (1,![-4037,-8279,1999,3332,-1258,-4635,-1155]), (1,![977,3617,2777,-9023,7201,1602,-5298]), (1,![8776,3134,8193,-2313,-6420,2677,7575])]

theorem check930_0 :
    Thirteen.Loss.Test (select ledger ![11,12,14,284,286,287,288,290,291,294,296,302,303,311,333]) witness930 := by
  decide +kernel

def rows930_0 : PaidTree.Certified ledger witness930 :=
  PaidTree.certify check930_0

def face930 : Ticket ledger :=
  PaidTree.finishCover rows930_0 17498009994724219356875397433423582582853877844856623962072880796657044544907132702858216451403175936 (by decide +kernel)

def witness933 : List (Row 7) := [(1,![1468,-4650,6227,-583,-2723,-3225,3310]), (1,![219,2555,-6479,1352,-1516,7514,-4555]), (1,![-6227,-8029,-3536,9634,-3596,-3477,-460]), (1,![-7681,-2712,-2595,-2236,8794,-4586,-8250])]

theorem check933_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,14,284,286,287,288,290,291,294,301,311,313,345]) witness933 := by
  decide +kernel

def rows933_0 : PaidTree.Certified ledger witness933 :=
  PaidTree.certify check933_0

def face933 : Ticket ledger :=
  PaidTree.finishCover rows933_0 71671831770553095905420292610274730356262690961494544721470404228475953696155925523337535617175067319296 (by decide +kernel)

def witness935 : List (Row 7) := [(1,![-6415,233,-9358,6314,2741,138,-3857]), (1,![-1164,-2989,3063,6410,-3266,-7714,6943]), (1,![3591,-2405,1553,4108,-8840,3775,3635]), (1,![-6676,-9231,787,1466,1912,-5119,-4866])]

theorem check935_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,286,287,288,290,291,294,301,309,311,313]) witness935 := by
  decide +kernel

def rows935_0 : PaidTree.Certified ledger witness935 :=
  PaidTree.certify check935_0

def face935 : Ticket ledger :=
  PaidTree.finishCover rows935_0 21906323556382694232642292514124246159267808915949202933126085388431219940805815662766203108352 (by decide +kernel)

def witness1196 : List (Row 7) := [(1,![-8074,-9929,-1664,7087,-143,-7053,-340]), (1,![-2336,830,4049,-445,6375,-6748,3333]), (1,![-4657,-319,-3676,-4746,7281,2027,-9415]), (1,![-2765,-777,-8204,5200,-2510,766,-345])]

theorem check1196_0 :
    Thirteen.Loss.Test (select ledger ![12,14,284,286,287,288,289,290,291,294,295,296,301,304,309,311,312,333,347,350]) witness1196 := by
  decide +kernel

def rows1196_0 : PaidTree.Certified ledger witness1196 :=
  PaidTree.certify check1196_0

def face1196 : Ticket ledger :=
  PaidTree.finishCover rows1196_0 2580203441008224123428358434686587320584731596613961809056423750706723311937728427639316377657011815337984 (by decide +kernel)

def witness943 : List (Row 7) := [(1,![-508,-8650,4600,5918,-7289,-1680,2206]), (1,![4325,1488,8685,-5177,411,-2855,4245]), (1,![6244,4354,1833,4639,-5496,57,8621]), (1,![6483,1997,188,-4080,-4058,9434,-1666])]

theorem check943_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,284,287,288,290,294,304,311,313,326,333,345]) witness943 := by
  decide +kernel

def rows943_0 : PaidTree.Certified ledger witness943 :=
  PaidTree.certify check943_0

def face943 : Ticket ledger :=
  PaidTree.finishCover rows943_0 71689466479550173339812528333948826636255034973013910975487166033380371024675122461349361552651035113472 (by decide +kernel)

def witness944 : List (Row 7) := [(1,![-9039,-4335,-5713,385,7122,-3512,-8538]), (1,![-418,-6029,7307,1755,-2706,-7419,4543]), (1,![-4031,-375,-3457,7290,213,-4871,2472]), (1,![1363,6685,1414,-6604,6472,-2980,575])]

theorem check944_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,284,286,287,288,290,294,295,304,311,313,333,338,345,347]) witness944 := by
  decide +kernel

def rows944_0 : PaidTree.Certified ledger witness944 :=
  PaidTree.certify check944_0

def face944 : Ticket ledger :=
  PaidTree.finishCover rows944_0 358936592960683328187264297090599466881794060250041025884134831381168539620973350293157190452566495886336 (by decide +kernel)

def witness938 : List (Row 7) := [(1,![-2790,-2935,1467,6734,-1134,-7773,5904]), (1,![2262,8559,-2589,-4689,4429,2933,-775]), (1,![3948,2579,8412,-5693,1859,-3064,3827]), (1,![8455,3385,4513,492,-8696,4644,7063])]

theorem check938_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,284,286,287,288,290,294,295,296,304,309,311,312,333,345,347,350]) witness938 := by
  decide +kernel

def rows938_0 : PaidTree.Certified ledger witness938 :=
  PaidTree.certify check938_0

def face938 : Ticket ledger :=
  PaidTree.finishCover rows938_0 2651875272757909779121011554594738579039424952300940090231874562091586205129955100197309960642957120927744 (by decide +kernel)

def witness1034 : List (Row 7) := [(1,![-1797,-5410,3442,3814,-2227,-6386,4514]), (1,![355,2044,518,-8108,6226,2494,-7065]), (1,![7691,6505,192,-2059,-4813,7244,3631]), (1,![-6121,4921,-9372,3931,5753,711,-4063])]

theorem check1034_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,282,283,286,287,288,289,291,294,295,300,313,316,358,364]) witness1034 := by
  decide +kernel

def rows1034_0 : PaidTree.Certified ledger witness1034 :=
  PaidTree.certify check1034_0

def face1034 : Ticket ledger :=
  PaidTree.finishCover rows1034_0 38163816970074940141930911784596581918175012321405430691104022532819248033214327212504857089172227757740948480 (by decide +kernel)

def witness954 : List (Row 7) := [(1,![7155,7840,-1018,2733,-5605,4880,6634]), (1,![-6414,1865,-7558,4513,5838,-308,-3549]), (1,![2587,-2842,2765,-8277,-219,6805,-5209]), (1,![978,-5192,5846,1906,-5868,-5455,4030])]

theorem check954_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,41,44,45,47,48,49,51,58,61,69,81,126,283,286,287,288]) witness954 := by
  decide +kernel

def rows954_0 : PaidTree.Certified ledger witness954 :=
  PaidTree.certify check954_0

theorem check954_1 :
    Thirteen.Loss.Test (select ledger ![289,290,291,294,295,296,313,411,452,453]) witness954 := by
  decide +kernel

def rows954_1 : PaidTree.Certified ledger witness954 :=
  PaidTree.certify check954_1

def face954 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows954_0 rows954_1) 34888258766194419194117864767415832971439064168939261455321438882664168342704533652363981515564000378012456784491679870110058912178795520 (by decide +kernel)

def witness955 : List (Row 7) := [(1,![3947,2357,460,4983,-6777,2827,6682]), (1,![2160,-6141,6868,-3352,-4333,203,-518]), (1,![-8917,-5574,-5044,6244,3417,-5607,-4824]), (1,![478,5065,-5211,-4993,4857,7779,-5639])]

theorem check955_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,283,286,287,288,290,291,294,295,296,313]) witness955 := by
  decide +kernel

def rows955_0 : PaidTree.Certified ledger witness955 :=
  PaidTree.certify check955_0

def face955 : Ticket ledger :=
  PaidTree.finishCover rows955_0 16687628372677873375498954894558402944444696719678235152936906865366921301970234115982211709952 (by decide +kernel)

def witness966 : List (Row 7) := [(1,![-4350,4149,-9632,1809,5573,1278,-4373]), (1,![-5472,-7520,907,9154,-3097,-6496,1131]), (1,![1186,-3126,-1492,1159,-4784,7088,-3391]), (1,![7051,4056,2038,3402,-6036,2429,8251])]

theorem check966_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,283,284,287,288,290,294,295,301,309,312,313,326,333,338,345]) witness966 := by
  decide +kernel

def rows966_0 : PaidTree.Certified ledger witness966 :=
  PaidTree.certify check966_0

theorem check966_1 :
    Thirteen.Loss.Test (select ledger ![347]) witness966 := by
  decide +kernel

def rows966_1 : PaidTree.Certified ledger witness966 :=
  PaidTree.certify check966_1

def face966 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows966_0 rows966_1) 358936729669039920612467713982987296484329804839050436468210798699031240636990560097971207204591313648640 (by decide +kernel)

def witness963 : List (Row 7) := [(1,![-4911,1936,-8035,7070,2023,-1376,-450]), (1,![2804,-3829,3042,5865,-9379,350,5504]), (1,![-2274,-1512,-5105,-1462,1166,6291,-7724]), (1,![-7927,-8904,316,3669,2560,-7641,-3134])]

theorem check963_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,286,287,288,290,294,295,301,309,326,347]) witness963 := by
  decide +kernel

def rows963_0 : PaidTree.Certified ledger witness963 :=
  PaidTree.certify check963_0

def face963 : Ticket ledger :=
  PaidTree.finishCover rows963_0 286687463702976372727103811077800529761587949627726155912523992942366360175842633580116409903792552705024 (by decide +kernel)

def witness967 : List (Row 7) := [(1,![6312,3637,842,2106,-6637,6873,6700]), (1,![-1286,5822,-7297,-3677,6246,6032,-6627]), (1,![3293,-2999,5573,-2842,-3919,1732,1094]), (1,![-6902,-6622,-3869,8599,-1247,-3654,-3159])]

theorem check967_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,14,283,284,286,287,288,290,294,301,313,333,338,347]) witness967 := by
  decide +kernel

def rows967_0 : PaidTree.Certified ledger witness967 :=
  PaidTree.certify check967_0

def face967 : Ticket ledger :=
  PaidTree.finishCover rows967_0 287264761206793161624391524487639351650829199031964731334347972253424761927264922754352727057094502538240 (by decide +kernel)

def witness968 : List (Row 7) := [(1,![-1537,7793,-7872,-560,6575,2864,-2836]), (1,![3160,1024,4503,2161,-3755,-4102,7557]), (1,![9313,6179,3954,-6649,-3630,8380,4135]), (1,![-953,-183,1450,-7126,5429,-2174,-4212])]

theorem check968_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,283,286,287,288,290,294,301,313,333,338,347]) witness968 := by
  decide +kernel

def rows968_0 : PaidTree.Certified ledger witness968 :=
  PaidTree.certify check968_0

def face968 : Ticket ledger :=
  PaidTree.finishCover rows968_0 287264761206793161593308822212027686516117808522788428828069462828590529587235924198530258493811166575616 (by decide +kernel)

def witness969 : List (Row 7) := [(1,![-7432,326,-8549,-2308,8913,-483,-8689]), (1,![6072,7263,-3428,-6269,-435,9481,-1302]), (1,![-2561,-3126,-3260,7393,-3082,-1661,654]), (1,![1146,6111,-2127,835,3295,-2664,4728])]

theorem check969_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,14,283,284,287,288,289,290,294,307,309,312,314,325,326,333,339,347]) witness969 := by
  decide +kernel

def rows969_0 : PaidTree.Certified ledger witness969 :=
  PaidTree.certify check969_0

theorem check969_1 :
    Thirteen.Loss.Test (select ledger ![348,360,374,375,376,391]) witness969 := by
  decide +kernel

def rows969_1 : PaidTree.Certified ledger witness969 :=
  PaidTree.certify check969_1

def face969 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows969_0 rows969_1) 5043726145139630286887261491125435258574212935818365722210957769809209904522686799625617930331888418157978776523271168 (by decide +kernel)

def witness971 : List (Row 7) := [(1,![-6239,-7163,-3911,7411,-1553,-2988,-3461]), (1,![-6983,2096,-7243,-1929,9658,-2042,-7332]), (1,![2140,2192,-2511,-2383,-1340,5214,-2944]), (1,![-2777,-6282,5092,5971,-1581,-7726,5057])]

theorem check971_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,283,284,287,288,289,294,307,312,321,325,333,348,391]) witness971 := by
  decide +kernel

def rows971_0 : PaidTree.Certified ledger witness971 :=
  PaidTree.certify check971_0

def face971 : Ticket ledger :=
  PaidTree.finishCover rows971_0 5043456793139066731396352612655271589435783117063290219515547479493247522403534864258627100943568071235849887844150272 (by decide +kernel)

def witness973 : List (Row 7) := [(1,![1386,-955,1618,433,-2755,529,1184]), (1,![-6492,-8140,1905,6350,2596,-9816,2128]), (1,![4468,-2616,6195,4162,-9229,-1562,8964]), (1,![5996,5095,7440,-6492,689,949,3701])]

theorem check973_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,287,288,289,293,294,307,312,321,325,333,348,373,391]) witness973 := by
  decide +kernel

def rows973_0 : PaidTree.Certified ledger witness973 :=
  PaidTree.certify check973_0

def face973 : Ticket ledger :=
  PaidTree.finishCover rows973_0 5043476032399904814638155483296188207196411133706001041326862816050341493321246478740580759328510209462621268468575232 (by decide +kernel)

def witness974 : List (Row 7) := [(1,![5207,-2405,7459,2064,-8384,-2165,8258]), (1,![6937,2672,5567,-5251,-2657,3125,2514]), (1,![-760,-3012,2877,-4819,3782,-2541,-4355]), (1,![-4916,-8831,2255,6702,-2886,-8892,2547])]

theorem check974_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,283,284,286,287,289,294,307,312,325,333,348,371,391]) witness974 := by
  decide +kernel

def rows974_0 : PaidTree.Certified ledger witness974 :=
  PaidTree.certify check974_0

def face974 : Ticket ledger :=
  PaidTree.finishCover rows974_0 5043461602954276252202531356239319001405917799067194742839327163350368572714626204972994527164885612519348373041458176 (by decide +kernel)

def witness975 : List (Row 7) := [(1,![-7316,939,-9776,1770,8129,-288,-8830]), (1,![2411,3165,793,-4609,1240,2569,-744]), (1,![-5986,-9429,1733,7834,-981,-9494,979]), (1,![-2193,424,-886,-3771,5604,-1776,-4528])]

theorem check975_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,283,284,286,293,294,307,312,325,333,348,371,374,391]) witness975 := by
  decide +kernel

def rows975_0 : PaidTree.Certified ledger witness975 :=
  PaidTree.certify check975_0

def face975 : Ticket ledger :=
  PaidTree.finishCover rows975_0 5043500081475952418686137097504087833377863028193659833072420046388609612875815440382225923727623353731648582842330112 (by decide +kernel)

def witness976 : List (Row 7) := [(1,![-4537,-5810,-710,8394,-1962,-6655,3280]), (1,![218,7553,-6037,-3722,5767,4960,-3425]), (1,![-543,219,2560,214,3278,-4840,3812]), (1,![-8891,-3022,-7515,3951,7220,-2770,-7935])]

theorem check976_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,283,284,286,289,293,294,307,312,325,333,348,374,391]) witness976 := by
  decide +kernel

def rows976_0 : PaidTree.Certified ledger witness976 :=
  PaidTree.certify check976_0

def face976 : Ticket ledger :=
  PaidTree.finishCover rows976_0 5043495271660742897875686379848820255288450536080110433329618479536900827213326701099014638025860980719369840190565376 (by decide +kernel)

def witness979 : List (Row 7) := [(1,![7227,7142,3119,-6930,-790,5061,3578]), (1,![3578,6179,-150,-4493,2224,2500,2239]), (1,![5799,-2108,6680,-1571,-9082,4445,1667]), (1,![-1149,2518,-6753,-5413,3455,6954,-8910])]

theorem check979_0 :
    Thirteen.Loss.Test (select ledger ![11,13,283,284,288,289,293,307,308,309,312,325,333,339,374,375,376]) witness979 := by
  decide +kernel

def rows979_0 : PaidTree.Certified ledger witness979 :=
  PaidTree.certify check979_0

def face979 : Ticket ledger :=
  PaidTree.finishCover rows979_0 269349651734302823978829967401170905093060094721834091404749760319479423500605911084039371730060855721025995810816 (by decide +kernel)

def witness997 : List (Row 7) := [(1,![208,-2190,802,3494,-3839,-25,2053]), (1,![-5443,-9541,2184,6512,-1709,-8474,-756]), (1,![4874,2031,4146,-6662,-1437,5293,-197]), (1,![-6823,184,-8796,-993,8959,-393,-9754])]

theorem check997_0 :
    Thirteen.Loss.Test (select ledger ![11,13,283,284,286,287,288,290,293,307,309,310,312,325,333,339,347,348,374,375]) witness997 := by
  decide +kernel

def rows997_0 : PaidTree.Certified ledger witness997 :=
  PaidTree.certify check997_0

theorem check997_1 :
    Thirteen.Loss.Test (select ledger ![376,391,392]) witness997 := by
  decide +kernel

def rows997_1 : PaidTree.Certified ledger witness997 :=
  PaidTree.certify check997_1

def face997 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows997_0 rows997_1) 15130639729068074382320128069684400393676892389988468066039318967250080825346932771551521843151858330742257287037986816 (by decide +kernel)

def witness989 : List (Row 7) := [(1,![2710,6437,-3185,-9215,5701,9087,-6011]), (1,![-7795,-6716,-5032,2656,2535,-1294,-6390]), (1,![-5271,2258,-7962,2390,7806,-3113,-1124]), (1,![-2023,-2888,-1059,-1517,348,2459,-4664])]

theorem check989_0 :
    Thirteen.Loss.Test (select ledger ![11,13,283,284,286,287,289,307,308,309,312,325,333,339,375,376,391]) witness989 := by
  decide +kernel

def rows989_0 : PaidTree.Certified ledger witness989 :=
  PaidTree.certify check989_0

def face989 : Ticket ledger :=
  PaidTree.finishCover rows989_0 5043687664268551475512090221519647267083227544321906616173289665155254571599261622539917447497805333049884732171495424 (by decide +kernel)

def witness984 : List (Row 7) := [(1,![8315,4273,5486,-8532,-3808,8081,244]), (1,![2807,8510,-2127,-4583,6298,2225,2359]), (1,![-4566,-748,-4286,-2170,6257,1326,-8210]), (1,![1456,-2956,6855,1215,-2581,-5288,5190])]

theorem check984_0 :
    Thirteen.Loss.Test (select ledger ![11,13,283,284,286,293,307,308,309,312,325,333,339,348,374,375,391]) witness984 := by
  decide +kernel

def rows984_0 : PaidTree.Certified ledger witness984 :=
  PaidTree.certify check984_0

def face984 : Ticket ledger :=
  PaidTree.finishCover rows984_0 5043572228704096350715270515661927618287572202452045592002627945453319674119627677689220128285002434698740572503418880 (by decide +kernel)

def witness985 : List (Row 7) := [(1,![4656,-3345,8914,-1959,-6601,-403,3876]), (1,![-8848,-8637,-3106,5584,1395,-6937,-5287]), (1,![50,-3529,3280,7681,-7371,-6462,6946]), (1,![27,-1319,342,-2442,341,3153,-2960])]

theorem check985_0 :
    Thirteen.Loss.Test (select ledger ![11,13,283,284,286,287,289,290,307,309,312,333,339,348,373,376,391]) witness985 := by
  decide +kernel

def rows985_0 : PaidTree.Certified ledger witness985 :=
  PaidTree.certify check985_0

def face985 : Ticket ledger :=
  PaidTree.finishCover rows985_0 5043629946486610600372327020893713506240828648531883415075930742522352750725311033209328794794217934585635114529597440 (by decide +kernel)

def witness993 : List (Row 7) := [(1,![-1393,5690,-2810,-5540,8877,110,-3269]), (1,![2226,4091,-4184,1065,-2029,3426,1699]), (1,![-5579,-5055,-815,7969,817,-9383,3857]), (1,![-7872,-5032,-8597,2156,4049,-444,-8457])]

theorem check993_0 :
    Thirteen.Loss.Test (select ledger ![11,13,284,286,287,288,289,290,293,307,309,312,333,339,348,373,376,391,392]) witness993 := by
  decide +kernel

def rows993_0 : PaidTree.Certified ledger witness993 :=
  PaidTree.certify check993_0

def face993 : Ticket ledger :=
  PaidTree.finishCover rows993_0 15130543532763597278715761286546874765791627055129598020564284353581319437950197007290746252782952690799263839772747776 (by decide +kernel)

def witness991 : List (Row 7) := [(1,![-7514,-611,-9511,1361,8577,-614,-8069]), (1,![-1615,1855,-2884,1017,3818,-1958,804]), (1,![6267,9097,140,-9685,3320,9546,-1151]), (1,![1279,3663,-1087,1816,900,-2154,5736])]

theorem check991_0 :
    Thirteen.Loss.Test (select ledger ![11,13,283,284,286,290,293,307,308,309,312,333,339,348,374,376,392]) witness991 := by
  decide +kernel

def rows991_0 : PaidTree.Certified ledger witness991 :=
  PaidTree.certify check991_0

def face991 : Ticket ledger :=
  PaidTree.finishCover rows991_0 10087105978885942022785847545833025948642490327408581254650833576352316164261489650859172452081642849210165252428146688 (by decide +kernel)

def witness992 : List (Row 7) := [(1,![8373,7173,1592,-2212,-2869,4728,7890]), (1,![574,6482,-6580,-8376,6922,6623,-5810]), (1,![-4972,1951,-6490,4940,5271,-5708,591]), (1,![-2197,1645,-3467,-720,4006,-1081,-1902])]

theorem check992_0 :
    Thirteen.Loss.Test (select ledger ![11,13,283,284,287,288,289,290,307,309,312,333,339,348,372,376,391,392]) witness992 := by
  decide +kernel

def rows992_0 : PaidTree.Certified ledger witness992 :=
  PaidTree.certify check992_0

def face992 : Ticket ledger :=
  PaidTree.finishCover rows992_0 15130533913133178237094859851218327183644085110956933970278613552575513470413528091083276876716328824242283661274130432 (by decide +kernel)

def witness1001 : List (Row 7) := [(1,![-5454,232,-7510,7475,2061,-1621,-1647]), (1,![-5421,-4268,301,3418,2759,-8992,-460]), (1,![-5761,-7550,-628,1169,1479,-2800,-6242]), (1,![2766,-4971,6565,5574,-9270,-2942,7622])]

theorem check1001_0 :
    Thirteen.Loss.Test (select ledger ![10,11,12,13,14,283,286,287,288,290,294,307,309,310,312,314,325,333,338,347]) witness1001 := by
  decide +kernel

def rows1001_0 : PaidTree.Certified ledger witness1001 :=
  PaidTree.certify check1001_0

theorem check1001_1 :
    Thirteen.Loss.Test (select ledger ![377]) witness1001 := by
  decide +kernel

def rows1001_1 : PaidTree.Certified ledger witness1001 :=
  PaidTree.certify check1001_1

def face1001 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1001_0 rows1001_1) 307828173696596698432724963714669522608352564345607603249347170553267613170118097068434723427014809723658123115520 (by decide +kernel)

def witness999 : List (Row 7) := [(1,![1186,2419,569,-6435,3446,2753,-3188]), (1,![-8093,-2570,-6189,1277,7997,-4673,-8456]), (1,![4863,8965,-2198,-7345,2886,8183,-636]), (1,![-3072,2675,-7518,1732,3977,1896,-4232])]

theorem check999_0 :
    Thirteen.Loss.Test (select ledger ![10,11,13,14,283,284,286,287,288,290,294,314,333,338,347,360,377]) witness999 := by
  decide +kernel

def rows999_0 : PaidTree.Certified ledger witness999 :=
  PaidTree.certify check999_0

def face999 : Ticket ledger :=
  PaidTree.finishCover rows999_0 307830522239179403902634376533539737723390760571962216584193006990113223694981824717594724414701242893241340161024 (by decide +kernel)

def witness1003 : List (Row 7) := [(1,![-3470,-9787,6851,2877,-4614,-6188,-302]), (1,![-2791,330,-4614,9324,-1774,-2524,2737]), (1,![8549,1447,5632,2102,-7774,2030,9455]), (1,![2657,-1414,177,-591,-3886,7155,-1734])]

theorem check1003_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,283,287,288,290,291,294,300,312,313,319,325,356,358]) witness1003 := by
  decide +kernel

def rows1003_0 : PaidTree.Certified ledger witness1003 :=
  PaidTree.certify check1003_0

def face1003 : Ticket ledger :=
  PaidTree.finishCover rows1003_0 733919557186267495556563530846916450034085583033292221326747895259185105350325368370567318768521753565100032 (by decide +kernel)

def witness1006 : List (Row 7) := [(1,![-7629,-584,-6399,-2133,9112,-2029,-9341]), (1,![1250,6493,-2517,-879,3683,-936,2277]), (1,![-3608,-7486,4595,1177,-941,-8104,-694]), (1,![-5215,-1200,-5620,9658,-1578,-5414,2658])]

theorem check1006_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,283,286,287,288,290,291,296,298,300,312,313,358,359]) witness1006 := by
  decide +kernel

def rows1006_0 : PaidTree.Certified ledger witness1006 :=
  PaidTree.certify check1006_0

def face1006 : Ticket ledger :=
  PaidTree.finishCover rows1006_0 1761406937080399954695651100547816197581919913764665114556776273688521862920708733194370050927605511308212224 (by decide +kernel)

def witness1138 : List (Row 7) := [(1,![-3416,-451,-7722,1940,532,3141,-4468]), (1,![447,5437,-2917,-9316,7091,5121,-5974]), (1,![3144,8138,-5556,2931,1380,-1302,5742]), (1,![-8844,-1997,-980,-918,6892,-7886,-3368])]

theorem check1138_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,283,287,288,289,290,291,294,295,296,298,299,300,313,317,319,325]) witness1138 := by
  decide +kernel

def rows1138_0 : PaidTree.Certified ledger witness1138 :=
  PaidTree.certify check1138_0

theorem check1138_1 :
    Thirteen.Loss.Test (select ledger ![326,328,330,335,343,344,349,359,362,364,366]) witness1138 := by
  decide +kernel

def rows1138_1 : PaidTree.Certified ledger witness1138 :=
  PaidTree.certify check1138_1

def face1138 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1138_0 rows1138_1) 198453048820503208097293029591980924799946238387859529911595783739097221507139757208583125628116857986719184896 (by decide +kernel)

def witness1008 : List (Row 7) := [(1,![-8713,-448,-6265,2470,8169,-5913,-5618]), (1,![4246,9699,-3298,-773,1873,3665,3600]), (1,![1350,918,1865,-9638,4895,2420,-4960]), (1,![2053,-2205,6810,-628,-2402,-6762,5555])]

theorem check1008_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,283,286,287,288,290,291,294,300,313,335,359]) witness1008 := by
  decide +kernel

def rows1008_0 : PaidTree.Certified ledger witness1008 :=
  PaidTree.certify check1008_0

def face1008 : Ticket ledger :=
  PaidTree.finishCover rows1008_0 1174271361378956496475558409741243296087398429279525127086056361385671581721667845260589065489445888444102656 (by decide +kernel)

def witness1009 : List (Row 7) := [(1,![-6706,-9197,3234,2462,786,-8528,-2682]), (1,![1054,-936,-504,6159,-6723,-236,4386]), (1,![7286,-2032,9095,-3449,-7359,-117,5700]), (1,![-901,3223,-2560,6640,-5,-5214,6408])]

theorem check1009_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,283,286,287,288,290,291,294,296,312,313,317,325,352,359]) witness1009 := by
  decide +kernel

def rows1009_0 : PaidTree.Certified ledger witness1009 :=
  PaidTree.certify check1009_0

def face1009 : Ticket ledger :=
  PaidTree.finishCover rows1009_0 1183445285919520514784217188040749098074269751545543986607705057966175950418713503079614036317972748644151296 (by decide +kernel)

def witness1144 : List (Row 7) := [(1,![5159,1579,4291,3644,-6756,-1901,9717]), (1,![7739,2039,6354,-8764,-2553,5913,969]), (1,![2221,-1827,946,2915,-6403,3366,2067]), (1,![2922,9486,-6348,-1184,2611,7077,587])]

theorem check1144_0 :
    Thirteen.Loss.Test (select ledger ![11,12,13,14,283,286,287,288,290,291,294,295,296,298,305,307,312,313,325,326]) witness1144 := by
  decide +kernel

def rows1144_0 : PaidTree.Certified ledger witness1144 :=
  PaidTree.certify check1144_0

theorem check1144_1 :
    Thirteen.Loss.Test (select ledger ![330,335,338,342,343,347,349,359,362,364,366,368,369,391]) witness1144 := by
  decide +kernel

def rows1144_1 : PaidTree.Certified ledger witness1144 :=
  PaidTree.certify check1144_1

def face1144 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1144_0 rows1144_1) 5043458795272506099756983412447475245419798989869992871590835907499463422692606214571736392166346049497665000628582400 (by decide +kernel)

def witness1013 : List (Row 7) := [(1,![-2975,-3252,1116,9018,-2890,-6756,4658]), (1,![-4460,-3256,3170,1825,924,-6292,130]), (1,![-8281,-4038,2261,-3865,4366,-3823,-8704]), (1,![-1628,7906,-9142,-615,8468,-361,1582])]

theorem check1013_0 :
    Thirteen.Loss.Test (select ledger ![14,283,287,288,289,290,291,292,294,300,312,313,356,357,358]) witness1013 := by
  decide +kernel

def rows1013_0 : PaidTree.Certified ledger witness1013 :=
  PaidTree.certify check1013_0

def face1013 : Ticket ledger :=
  PaidTree.finishCover rows1013_0 1027487379963577070384270846023121532564332338388887083310376262391784640149357634299735746637097174378233856 (by decide +kernel)

def witness1014 : List (Row 7) := [(1,![5602,-5479,8288,635,-9145,1717,3657]), (1,![8243,8287,-5524,2286,-1321,7498,4849]), (1,![778,1073,-875,7543,-2977,-4428,6098]), (1,![212,363,-78,6120,-2395,-4605,5090])]

theorem check1014_0 :
    Thirteen.Loss.Test (select ledger ![13,14,283,287,288,289,290,291,292,294,300,312,313,356,357]) witness1014 := by
  decide +kernel

def rows1014_0 : PaidTree.Certified ledger witness1014 :=
  PaidTree.certify check1014_0

def face1014 : Ticket ledger :=
  PaidTree.finishCover rows1014_0 440351734270118763411900696825787275720411701161807115633553519508732383870705523433810997040904998620258304 (by decide +kernel)

def witness1015 : List (Row 7) := [(1,![-4833,5339,-4978,-748,8587,-5013,-283]), (1,![-3136,-4191,6657,-7307,3922,-3364,-4447]), (1,![3087,-383,5557,2627,-2619,-5999,8631]), (1,![7567,7332,13,-6255,2000,5249,2372])]

theorem check1015_0 :
    Thirteen.Loss.Test (select ledger ![12,14,283,287,288,290,291,292,294,298,299,300,312,313,319,325,356,357,358]) witness1015 := by
  decide +kernel

def rows1015_0 : PaidTree.Certified ledger witness1015 :=
  PaidTree.certify check1015_0

def face1015 : Ticket ledger :=
  PaidTree.finishCover rows1015_0 1027487380032996650578482759479004729431866283924214959395367860362920984945804184449606220341320905090158592 (by decide +kernel)

def witness1016 : List (Row 7) := [(1,![-7708,-68,-4966,-4291,7997,572,-8735]), (1,![-2711,2404,-889,-2566,5724,-4795,-750]), (1,![3948,259,2283,-7848,1053,7207,-3618]), (1,![-4200,-9702,8326,-3659,-1468,-4972,-3167])]

theorem check1016_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,283,287,288,290,291,292,294,300,312,313,356,357]) witness1016 := by
  decide +kernel

def rows1016_0 : PaidTree.Certified ledger witness1016 :=
  PaidTree.certify check1016_0

def face1016 : Ticket ledger :=
  PaidTree.finishCover rows1016_0 440351734270118763410906050352967702436100936665513473953352607207137688435824595480024678046879931869196288 (by decide +kernel)

def witness1026 : List (Row 7) := [(1,![-560,1785,-5749,3476,-2008,4256,-1059]), (1,![-312,-5531,2677,6201,-8354,-4000,4034]), (1,![7658,-1691,5995,-6057,-4961,7854,-1803]), (1,![6397,7959,-4880,3572,-1243,2045,8907])]

theorem check1026_0 :
    Thirteen.Loss.Test (select ledger ![14,283,287,288,289,290,291,292,297,298,300,312,313,327,352,358,359,365,379]) witness1026 := by
  decide +kernel

def rows1026_0 : PaidTree.Certified ledger witness1026 :=
  PaidTree.certify check1026_0

def face1026 : Ticket ledger :=
  PaidTree.finishCover rows1026_0 1231389617580908055813593942621695832960034898888345095285869693071822716112909374710697659907629776539876881088512 (by decide +kernel)

def witness1126 : List (Row 7) := [(1,![-3384,4535,-6748,-1569,7096,2136,-4413]), (1,![2188,-4304,7043,-7967,-546,5741,-7555]), (1,![3918,5531,1824,-5799,5493,1003,1469]), (1,![-8270,-5504,1228,645,4376,-7840,-4612])]

theorem check1126_0 :
    Thirteen.Loss.Test (select ledger ![14,283,286,287,288,289,290,291,292,295,296,297,298,300,307,312,313,319,322,326]) witness1126 := by
  decide +kernel

def rows1126_0 : PaidTree.Certified ledger witness1126 :=
  PaidTree.certify check1126_0

theorem check1126_1 :
    Thirteen.Loss.Test (select ledger ![327,328,330,342,358,363,364,365,369,379]) witness1126 := by
  decide +kernel

def rows1126_1 : PaidTree.Certified ledger witness1126 :=
  PaidTree.certify check1126_1

def face1126 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1126_0 rows1126_1) 1232647252968950838894332800928893225218450969714283918460018345077248270208571911402054579419402257841649421926400 (by decide +kernel)

def witness1019 : List (Row 7) := [(1,![8395,3116,1302,-1142,-5605,8901,3863]), (1,![3342,5908,-1248,2988,-63,-3412,8536]), (1,![-1344,-5893,1292,7290,-7982,-2858,3471]), (1,![4067,-4543,9750,-6050,-2204,-967,383])]

theorem check1019_0 :
    Thirteen.Loss.Test (select ledger ![12,14,283,286,287,288,290,291,292,297,298,300,312,313,327,352,358,359]) witness1019 := by
  decide +kernel

def rows1019_0 : PaidTree.Certified ledger witness1019 :=
  PaidTree.certify check1019_0

def face1019 : Ticket ledger :=
  PaidTree.finishCover rows1019_0 1770580931817766581475242794979049290401072815886419686420702256616169459370112999041511498730394239327293440 (by decide +kernel)

def witness1059 : List (Row 7) := [(1,![-2433,6858,-6046,-2278,7206,5930,-7051]), (1,![-6979,418,-1814,4840,5136,-7474,3033]), (1,![-6624,-1479,-2977,2283,2881,-793,-4671]), (1,![1214,7112,-7161,8133,-3658,2886,4387])]

theorem check1059_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,41,44,45,47,49,50,51,56,69,126,283,286,287,288,289,291,292]) witness1059 := by
  decide +kernel

def rows1059_0 : PaidTree.Certified ledger witness1059 :=
  PaidTree.certify check1059_0

theorem check1059_1 :
    Thirteen.Loss.Test (select ledger ![294,297,300,313,352,359,411,452,453]) witness1059 := by
  decide +kernel

def rows1059_1 : PaidTree.Certified ledger witness1059 :=
  PaidTree.certify check1059_1

def face1059 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1059_0 rows1059_1) 34888258766194419194117864768599278257289941071037106266729171960285395080265299790878109611465217513151920351572815218699574520452247552 (by decide +kernel)

def witness1022 : List (Row 7) := [(1,![2382,-3691,5485,5273,-7655,-5888,8960]), (1,![9156,5926,2299,-4191,-5116,6159,3762]), (1,![2298,-7144,7945,-7384,-1489,-976,-1829]), (1,![-2279,-462,1217,301,3604,-5141,1483])]

theorem check1022_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,283,286,287,288,289,291,294,313,317,325,352,359]) witness1022 := by
  decide +kernel

def rows1022_0 : PaidTree.Certified ledger witness1022 :=
  PaidTree.certify check1022_0

def face1022 : Ticket ledger :=
  PaidTree.finishCover rows1022_0 1183445285919512170956548726992014788844641406710716543047246915385577633687793241495375055461590610560970752 (by decide +kernel)

def witness1023 : List (Row 7) := [(1,![2597,7705,-6633,-408,639,9136,-2518]), (1,![7251,4756,2761,-118,-4348,985,8333]), (1,![1759,-3153,1259,5977,-8271,-91,4811]), (1,![-6129,2838,-6839,8004,3502,-3941,1031])]

theorem check1023_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,283,286,287,288,291,294,300,313,317,325,352,359]) witness1023 := by
  decide +kernel

def rows1023_0 : PaidTree.Certified ledger witness1023 :=
  PaidTree.certify check1023_0

def face1023 : Ticket ledger :=
  PaidTree.finishCover rows1023_0 1183445285919512172992590056853681301828776330623801062418514396749919188889052762895970036230902249993302016 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
