import QubitMeasurements.Seven.TenEnd837Book0
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-6461,6706,-6856,-735,9361,1536,-7975]), (1,![-5619,-5795,2493,-8312,2098,-5577,4152]), (1,![-2465,-4150,1609,-4024,-1026,-4666,3982]), (1,![-4535,-2044,-6645,3761,-2622,-6689,-1805])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,9,10,11,12,13,15,17,34,44,71,72]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 7083549741913833914107 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-8327,-6152,4974,-9202,4847,-1889,-2279]), (1,![682,-5870,6960,-2022,-7605,-7408,5130]), (1,![2308,-1023,5130,-3261,-4294,-6345,6858]), (1,![-4984,-5159,-679,759,-446,-1124,-4629])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,8,9,10,11,12,13,15,17,34,44,70,71,72,96]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

theorem check1_1 :
    Thirteen.Loss.Test (select ledger ![99]) witness1 := by
  decide +kernel

def rows1_1 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_1

def face1 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1_0 rows1_1) 713053470892520400973140770747 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![6190,-1720,7606,3912,-4266,7756,-412]), (1,![-6242,-6902,722,-7158,1980,-3517,-2495]), (1,![875,-4625,6424,-5630,-7547,-4804,6492]), (1,![-4681,-5290,-569,-1314,4571,2086,-7171])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,11,12,15,23]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 8428539 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![-5896,-6288,-597,-4064,5330,2487,-7855]), (1,![6079,6232,-329,8064,1289,8746,-1558]), (1,![5315,-4633,9855,-2270,-7776,2459,5901]), (1,![11,340,1538,-3642,3069,3351,-1003])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,15,19,21,22,23,25,30,31,32]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

theorem check25_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,39,40,44,48,52,54,55]) witness25 := by
  decide +kernel

def rows25_1 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_1

def face25 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows25_0 rows25_1) 58847579280547819 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-1709,4000,-4684,245,1321,-4641,1388]), (1,![-979,3082,-1462,-5027,-1995,-8308,6268]), (1,![9735,3888,5677,4307,-8731,2269,7272]), (1,![1143,7704,-6607,7489,4243,2061,-2422])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,9,11,12,15,21,23]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 10525563 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-5769,-6784,3628,-6571,27,-7381,1391]), (1,![1728,3800,3271,-7295,5641,-2218,7630]), (1,![-7726,1735,-7623,-397,8255,-5447,-4764]), (1,![-1997,-6040,4241,-1849,9,3300,-4138])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,13,15,21,25,26,27]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 237019611 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![7825,-1523,5551,4110,-9340,6509,2147]), (1,![-3552,-4071,2012,-4322,-1825,-7544,3010]), (1,![5111,8015,-90,-2567,2917,-825,8529]), (1,![-33,4102,-8068,7603,-936,-35,-3681])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,13,15,16,19,20,21,22,24,25,26,27,29,47,71]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

theorem check90_1 :
    Thirteen.Loss.Test (select ledger ![87,88]) witness90 := by
  decide +kernel

def rows90_1 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_1

def face90 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows90_0 rows90_1) 464229875915399776194634201 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-9321,-5059,-3013,-5235,7771,-5370,-5243]), (1,![2265,-6308,7387,-1066,-4697,5400,-613]), (1,![-2498,-5880,2277,-2184,-3976,-4299,586]), (1,![1307,78,5580,-8164,-1305,-4845,8471])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,9,11,12,14,15,18,19,20,21,24,25,26,28]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

theorem check8_1 :
    Thirteen.Loss.Test (select ledger ![47,48,52]) witness8 := by
  decide +kernel

def rows8_1 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_1

def face8 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows8_0 rows8_1) 4925812482300891 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-2958,6437,-7686,1568,8163,-1706,-2436]), (1,![3089,578,5961,-6901,1624,459,6262]), (1,![7197,1408,1114,6984,-5467,9521,-1360]), (1,![5465,7497,-2030,1051,-896,-2489,7277])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,8,13,14,15,18,21,24,28]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 287629659 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![924,-1478,7337,-8655,2917,3495,4110]), (1,![-4804,-4567,1113,-4132,-1377,-9047,2039]), (1,![-6464,-7378,492,-1271,1085,-448,-7833]), (1,![-5852,4742,-6681,-2522,9401,-2386,-4190])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,12,13,14,15,17,21,24,25,28,34,44]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 17609686972363 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![3693,-1048,412,7672,-5722,8850,-5026]), (1,![3864,9658,-6201,5979,2467,2396,1090]), (1,![7537,2091,5576,-773,-7211,2285,7943]), (1,![3819,-1097,5500,-2183,-3023,3266,3227])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,15,16,19,20,24,25,47,71]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 2361183382172362965467 (by decide +kernel)

def witness14 : List (Row 7) := [(1,![-7416,-8830,-681,775,-6531,-9261,-1313]), (1,![-204,-4478,3910,-2454,-2820,-418,764]), (1,![-3601,1287,-7902,9614,-617,-2460,-5147]), (1,![-5653,528,-4666,950,6998,2823,-8436])]

theorem check14_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,12,13,15,35,44]) witness14 := by
  decide +kernel

def rows14_0 : PaidTree.Certified ledger witness14 :=
  PaidTree.certify check14_0

def face14 : Ticket ledger :=
  PaidTree.finishCover rows14_0 17626545829859 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-8755,-5561,-2813,-1366,2942,-2039,-8450]), (1,![2082,-7463,9568,-4448,-3863,3718,945]), (1,![-3644,850,615,-8848,6800,1178,-1968]), (1,![2387,3551,342,-155,5490,8977,-4877])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,12,13,15,17,35,36,37,44]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 17832704391011 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-873,-9311,7138,-3942,-6059,-1400,1267]), (1,![-6598,-2718,-6651,7256,-2645,-6086,-4477]), (1,![-7347,-1905,-1769,-4735,7319,1457,-6760]), (1,![1295,-1498,1279,3058,1638,7670,-5710])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,12,13,15,34,36,41,44,48,57]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

def face17 : Ticket ledger :=
  PaidTree.finishCover rows17_0 144416540161259363 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![4395,8053,-4522,3721,-3122,-6788,8831]), (1,![7075,-2013,8250,-2571,-2986,5542,3504]), (1,![2450,4702,-2625,3720,3362,4795,-2564]), (1,![-4958,2992,-2133,-8103,8366,-430,-1765])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,13,15,17,32,34,38]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

def face18 : Ticket ledger :=
  PaidTree.finishCover rows18_0 296352917347 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![3990,-4361,7699,-2095,-7838,-1145,5836]), (1,![5416,-1611,4361,6516,-2444,8799,-3050]), (1,![7088,8450,-1921,7285,-5475,-2772,7512]), (1,![-2113,2634,-4240,213,1606,-3679,417])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,8,9,10,11,15,17,19,21,25,32,34,37,38,43,44]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![45,48,50,51,55,56,61]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 rows26_1) 2417650581447020395 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![8665,2872,4121,7499,-8790,444,9242]), (1,![2305,-3906,5976,240,-1233,6307,-2737]), (1,![4351,6194,275,992,3813,7658,-938]), (1,![793,6172,-6870,6533,2577,1155,-2485])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,8,9,10,12,15,17,34,35,37,44,45]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 52965536864107 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![-9590,-4050,-5674,3742,547,-3736,-6974]), (1,![1765,7782,-3745,1932,9842,7253,-3870]), (1,![1510,-4294,6948,-6220,1292,4658,-117]), (1,![-1614,-2134,-2336,6598,-1057,3420,-6028])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,12,13,15,16,18,19,20,21,39,40,41,47]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

theorem check23_1 :
    Thirteen.Loss.Test (select ledger ![49,52,53,55,60,69,70,71,72,73,76,87,89,93,95,96,109,117,129,132]) witness23 := by
  decide +kernel

def rows23_1 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_1

theorem check23_2 :
    Thirteen.Loss.Test (select ledger ![138,140,141,143,148,149]) witness23 := by
  decide +kernel

def rows23_2 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_2

def face23 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows23_0 (PaidTree.union rows23_1 rows23_2)) 1086122106246593998182450925776980129638889443 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![8336,8101,-1268,7969,-4919,4656,4357]), (1,![-752,2424,989,-5869,820,-6904,6868]), (1,![4319,-5292,8824,-564,-8651,1203,5482]), (1,![-3354,-671,-4417,1297,492,-5400,-1939])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,11,12,15,17,44]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 17592186216395 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![4354,-707,7387,-8802,1115,954,5710]), (1,![3008,-784,3341,-3866,-8406,-5698,7719]), (1,![348,7797,-5401,1570,4671,-2711,2192]), (1,![-8475,-6169,-2251,-2252,-2496,-7696,-1726])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,12,15,16,18,19,21,47,49,52,55,67]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

theorem check27_1 :
    Thirteen.Loss.Test (select ledger ![71,73,87]) witness27 := by
  decide +kernel

def rows27_1 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_1

def face27 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows27_0 rows27_1) 154754458442068382242937843 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-1940,-6293,4004,-3911,2488,5255,-4448]), (1,![-9588,-4267,-6025,22,3460,-6736,-6079]), (1,![-587,6491,-6883,7582,8161,5162,-6574]), (1,![1980,139,-500,5213,-3897,575,-127])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,7,8,9,10,11,12,15,16,18,19,21]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 2990051 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![510,-5115,5630,-3129,-719,3304,-1243]), (1,![-9873,-5460,-6125,5434,-3661,-5692,-5386]), (1,![1195,-2474,5079,-7532,-5260,-7220,8330]), (1,![895,6154,-2225,-1979,7640,2124,-120])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,10,12,13,15,19,46,47]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 211106233103857 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-1672,1582,-3608,981,-3924,-7021,3685]), (1,![8867,3500,6234,-4371,826,3676,5988]), (1,![2695,-84,5779,-8681,597,-2770,6922]), (1,![3357,9230,-3831,2128,9139,5430,-1619])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,13,15,16,19,46,47,71,73,76,83,87,89,93]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![96,108,142,144]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 27875931498487887395732198005397300519220720 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![6975,-3833,5515,3992,-5626,5302,180]), (1,![5929,1060,6092,-2939,-2504,934,7405]), (1,![459,-2257,-2440,4973,-7368,-5258,3321]), (1,![3993,8891,-5145,7117,2786,6583,-5837])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,9,10,11,12,13,15,43,50,51]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 3386495813598835 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![2962,1202,4951,-8349,3948,948,3515]), (1,![6735,3274,1172,4797,3311,9199,-5032]), (1,![5688,-7278,8187,-2244,-8176,-267,4808]), (1,![3672,5902,-2656,1484,-2562,-3790,6259])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,9,11,13,15,49,50,51,55]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 39969446692956787 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness33 : List (Row 7) := [(1,![-687,4142,-5445,7557,4353,5383,-7649]), (1,![-2843,-8732,2409,-971,-8550,-6668,3457]), (1,![3288,2505,3092,-4727,2704,1910,2771]), (1,![8977,525,7412,-4423,-775,4783,4673])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,9,11,12,13,15,49,51,55]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 38843546786118259 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-478,1062,549,-2073,7576,8137,-6436]), (1,![6346,-1979,8559,-5876,-2366,3678,4663]), (1,![6538,8679,-3590,4684,-820,-1152,5824]), (1,![-4089,4427,-3677,-6261,6024,-4346,1696])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,13,15,43,50,57,58]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 433480260227475299 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![6019,-675,7999,-4405,-2549,3222,5927]), (1,![-3309,-3945,3743,-6148,5595,5744,-8036]), (1,![-7109,-6449,682,-5109,-1582,-7510,105]), (1,![-1499,6507,-4636,-4081,7724,426,-490])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,12,13,15,43,50,58]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 289365072151623523 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![476,-4259,6876,-6520,3728,8270,-3786]), (1,![-8445,2387,-6612,-2535,8085,-1482,-5568]), (1,![-1952,-3699,2982,-5229,-3142,-5417,3886]), (1,![4961,7902,278,-4867,3288,-188,6287])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,8,9,10,13,15,41,43,48,57,59]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 720868410472310625 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![2164,8394,-1817,-4293,7808,4219,586]), (1,![34,3775,-4849,3113,-3185,-8194,5548]), (1,![-9753,-1867,-5703,-2545,5188,-3237,-7018]), (1,![397,-3429,6374,-8085,-1392,-2130,4425])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,8,9,10,12,13,15,43,48,57,59]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 720866211449059169 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![4253,6609,-2896,7943,1431,5078,-1476]), (1,![-8212,-3898,-4206,-5039,9062,1624,-9336]), (1,![-2405,5361,-7228,2378,3841,-3299,-1567]), (1,![2941,-3514,4652,2415,-1021,7788,-2857])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,11,12,15,19,41,43,55,57]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

def face39 : Ticket ledger :=
  PaidTree.finishCover rows39_0 180154980211662691 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![-6769,-901,-5443,1647,-3329,-9170,1208]), (1,![4030,-645,6062,-8362,-2438,-2860,7673]), (1,![5835,7223,-3331,4320,-2573,-2735,6294]), (1,![-1963,6824,-4743,-2942,8736,-469,-117])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,10,13,15,49,50,53,55,60]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 1199646350740858211 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![-7915,-8417,-1816,1581,-5208,-6031,-3293]), (1,![4136,-289,1514,3983,-5534,1119,1636]), (1,![-4482,4293,-9491,8940,5362,699,-6817]), (1,![337,3257,-2071,-1293,-3669,-7864,6322])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,6,8,9,10,11,12,15,19,20,21,49,52,60,67,72,109,148]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 356811923177139007371893216914363609649815395 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![1513,-5124,3438,5977,-3726,6269,-5303]), (1,![-6766,-8288,2506,-5618,-1701,-3433,-2205]), (1,![-3679,-394,-1596,539,8995,5514,-7715]), (1,![-6193,2206,-8906,5691,1509,-4298,-2729])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,11,15,49,51,52,56,61]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 2385218952646134643 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-6297,-2572,-3887,3442,6227,3112,-8534]), (1,![-2135,-7082,5749,-4991,3049,4935,-4900]), (1,![-3008,6291,-6839,-347,6979,-2765,-18]), (1,![-6834,-1902,-2243,-7943,1781,-7634,1765])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,11,15,21,48,50,51,55,56,61,65]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 39311076722389060467 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-8904,60,-6276,-341,8591,-1013,-5718]), (1,![569,-4655,1646,7085,-717,7370,-7255]), (1,![4490,6930,-2742,4858,1776,2485,506]), (1,![-453,5501,-7096,5104,-4742,-6200,3792])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,11,15,49,50,56,62]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 4685432462325616498 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![-2089,7883,-7956,396,2667,-6146,3593]), (1,![-7763,-5275,-3215,-918,-1947,-5883,-1605]), (1,![-5353,-1421,-3218,2164,8572,4782,-8959]), (1,![-2584,-2824,3996,-9710,3946,-2171,2050])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,11,15,18,19,41,49,50,52,53,62,70,71,76]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

theorem check45_1 :
    Thirteen.Loss.Test (select ledger ![83,87,95,96,98,99,109,117,119,128,132,133,138,139,143,145,147]) witness45 := by
  decide +kernel

def rows45_1 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_1

def face45 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows45_0 rows45_1) 235219846683149396148170466332671082471657330 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![-1676,-2639,2380,-4279,3031,1574,-1866]), (1,![-403,8691,-7489,-67,1601,-7051,5644]), (1,![9809,2742,5042,4647,-8040,3053,5493]), (1,![878,3154,-3578,7749,4855,6201,-5870])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,11,15,50,52,54,55]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 59672695062694771 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![1564,-4144,3453,4722,1417,9259,-6811]), (1,![-5681,-1303,-4226,332,6827,1207,-6409]), (1,![-7815,-1436,-4566,-4899,6804,-3559,-3492]), (1,![-2040,-8890,7024,-7318,-2246,321,-549])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,9,11,15,21,25,48,52,54,55,65]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 36952316417587317627 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![3956,4614,390,-1615,-6425,-7288,9861]), (1,![4912,-1466,6422,89,-3027,4290,1292]), (1,![-5649,4153,-6690,-5606,7016,-4759,86]), (1,![-5317,-7699,3718,-8119,542,-2406,-1022])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,11,15,21,25,43,48,50,55]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 37444968031226745 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-4744,-4342,197,-6648,-1536,-8524,5682]), (1,![-4439,-1172,-2074,-4940,2510,-4602,1330]), (1,![-7337,408,-6718,-3625,9539,-592,-7240]), (1,![1982,8921,-7105,4267,-559,-2398,3674])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,9,11,12,15,20,25,43,55,63]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 9259409630001404539 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![-1535,-3385,2653,-5568,-3229,-4675,3813]), (1,![8864,6290,1788,5802,-7651,629,7838]), (1,![-2550,6859,-9349,734,5304,-4075,1266]), (1,![-3540,-1376,-1522,-5896,-1694,-7817,4732])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,9,11,12,15,20,25,55,63]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 9259400833908382587 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-5289,-5561,423,522,3185,4144,-8128]), (1,![6667,231,1861,6204,-5128,8573,-2128]), (1,![1326,8217,-4866,1386,7868,1373,205]), (1,![-5077,1213,-8523,7699,-1272,-2720,-5416])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,13,15,48,51,64,66,67,68]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 534958111412367434067 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![3552,6576,-5469,7882,310,2346,-690]), (1,![5616,6539,1483,-6092,4026,-2183,8079]), (1,![5592,-2956,7056,-816,618,9304,-2545]), (1,![4952,-2284,4250,-250,-9125,-1770,5267])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,13,15,49,51,64,66,67,68]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 534958392887344144723 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![9040,6921,902,2774,-1276,5594,4535]), (1,![-2846,1885,-7093,8123,2711,4559,-8571]), (1,![2067,-6750,4171,3062,-9156,4322,-2382]), (1,![-2424,1718,-5607,4113,-2674,-5404,-511])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,13,15,18,21,48,51,52,66,67,68]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 516515870938287612243 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![1996,9663,-6830,3489,6512,1685,30]), (1,![-259,684,139,-2796,-2429,-8003,5988]), (1,![8231,1330,2996,4423,-6807,4578,3749]), (1,![5307,2087,6657,-7772,2306,3480,7075])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,8,9,10,12,13,15,18,19,20,21,48,51,52,63,66,67,69]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

theorem check60_1 :
    Thirteen.Loss.Test (select ledger ![72,139,147]) witness60 := by
  decide +kernel

def rows60_1 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_1

def face60 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows60_0 rows60_1) 179102859875699067105464280630838177486911299 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![3623,1832,-764,6557,77,8477,-4041]), (1,![-3339,1610,-726,-5777,7426,-2031,507]), (1,![7266,-2119,9430,-4468,-6594,3120,6652]), (1,![4784,9461,-3150,1907,-1151,-3773,6254])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,9,10,15,18,48,52,66,67]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 221365713959118997331 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![7230,197,7512,-7192,-3748,-1343,9295]), (1,![1527,-1865,5224,-5194,4201,4876,-543]), (1,![-1036,-8213,4028,1962,-7568,2152,-3468]), (1,![6655,5385,-164,4172,3315,8352,-1115])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,13,15,18,19,21,49,52,53,67,71,87,93,96,140,141]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

theorem check57_1 :
    Thirteen.Loss.Test (select ledger ![143]) witness57 := by
  decide +kernel

def rows57_1 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_1

def face57 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows57_0 rows57_1) 15331762323989892696233648541765848972173651 (by decide +kernel)

def witness59 : List (Row 7) := [(1,![-500,4038,125,-5460,8477,-1688,3235]), (1,![-1353,-1065,-3048,5588,190,5291,-7371]), (1,![5200,-3939,9480,-4667,-5285,3430,5209]), (1,![-8417,-8185,882,-4141,-368,-7573,-2833])]

theorem check59_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,12,13,15,18,19,21,48,52]) witness59 := by
  decide +kernel

def rows59_0 : PaidTree.Certified ledger witness59 :=
  PaidTree.certify check59_0

def face59 : Ticket ledger :=
  PaidTree.finishCover rows59_0 4785074607010131 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![2962,-3389,2323,4056,-8898,-758,1576]), (1,![-1527,-1950,4536,-9042,138,-6732,6129]), (1,![-9219,-5687,-3433,866,1063,-3571,-7433]), (1,![-1965,7234,-7887,1002,4430,-6428,2158])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,11,13,15,43,48,50,51,52,64,66]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 92241891938965432657 (by decide +kernel)

def witness62 : List (Row 7) := [(1,![7620,-713,7465,-1451,-70,8359,450]), (1,![1700,7562,-1814,-4778,8639,-326,3476]), (1,![6224,4712,-14,670,-4351,-3041,7640]), (1,![514,4479,-6399,8636,2526,4554,-5413])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,13,15,49,50,51,52,64,66,69]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

def face62 : Ticket ledger :=
  PaidTree.finishCover rows62_0 682537974976554770769 (by decide +kernel)

def witness63 : List (Row 7) := [(1,![-533,9007,-7396,1842,7294,-366,-306]), (1,![5654,3981,4038,-7118,-985,-4466,9931]), (1,![-4152,-646,1056,-6698,6357,-218,-1113]), (1,![7104,1603,5275,-1018,2317,8935,65])]

theorem check63_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,11,13,15,49,50,51,52,66,69]) witness63 := by
  decide +kernel

def rows63_0 : PaidTree.Certified ledger witness63 :=
  PaidTree.certify check63_0

def face63 : Ticket ledger :=
  PaidTree.finishCover rows63_0 664091230902845221201 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![-887,-7499,7429,-4823,-1761,2604,-707]), (1,![-5152,2358,-5562,704,8141,1668,-5901]), (1,![-6928,-1031,-1716,-6082,3806,-9507,1368]), (1,![4964,6091,3301,-6262,4012,-84,7922])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,10,11,13,15,18,25,43,48,51,52,66]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 73794021965382856017 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![-934,6066,-2308,-4126,6451,-1089,1730]), (1,![8513,7135,633,5406,-5302,3005,5276]), (1,![-5031,3454,-9447,2874,5442,-3987,-4690]), (1,![1144,-565,-2231,6742,782,8593,-6865])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,9,10,11,12,15,18,43,48,52,66]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

def face67 : Ticket ledger :=
  PaidTree.finishCover rows67_0 73791770165535612753 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![700,6512,-5575,2219,5735,2351,-959]), (1,![7329,3522,5956,-4794,-1566,1586,9885]), (1,![6764,632,629,8439,-5689,9524,-1032]), (1,![-32,6690,-5745,917,5679,-1101,514])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,11,12,13,15,18,25,43,48,52]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 4793870730967377 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness190 : List (Row 7) := [(1,![1916,-5152,8359,-5228,-402,2677,1943]), (1,![-8488,444,-3097,-8252,4779,-8132,2942]), (1,![-215,-8156,4444,-617,-6420,-3851,3934]), (1,![4919,2588,865,2036,-5978,-3439,8488])]

theorem check190_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,9,10,11,13,15,20,43,63,70,71,76,82,83,94]) witness190 := by
  decide +kernel

def rows190_0 : PaidTree.Certified ledger witness190 :=
  PaidTree.certify check190_0

theorem check190_1 :
    Thirteen.Loss.Test (select ledger ![96,99,112,139,146,147]) witness190 := by
  decide +kernel

def rows190_1 : PaidTree.Certified ledger witness190 :=
  PaidTree.certify check190_1

def face190 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows190_0 rows190_1) 268305840675014589405225913738798285582282363 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![2208,2074,1671,-2799,-3379,-8871,9073]), (1,![5607,9392,-8702,7746,498,3065,646]), (1,![1373,-2707,1627,2751,-4508,264,-54]), (1,![7859,-350,4336,4956,-8245,3436,4151])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,8,9,10,11,13,15,20,63,70,71,96,99,112,139,146]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

theorem check69_1 :
    Thirteen.Loss.Test (select ledger ![147]) witness69 := by
  decide +kernel

def rows69_1 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_1

def face69 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows69_0 rows69_1) 268305840675014569583602617473603626683379515 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![-3417,-6256,3070,-2419,59,-280,-2523]), (1,![-7977,1602,-6573,-6788,8126,-5895,-1453]), (1,![-4740,-5932,1907,-2265,5095,5704,-8049]), (1,![1476,4803,-6610,6550,2822,5709,-5166])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,8,9,10,11,15,20,25,43]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 8796127661883 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![-8184,-9598,860,-5802,9122,-1530,-4084]), (1,![1781,-2640,7542,-7931,-1469,-3267,8479]), (1,![-436,731,122,-1811,-398,-2529,2693]), (1,![5443,568,6506,-342,3800,8975,-2032])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,15,21,70,72,73,75,78,83,88,93,99]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

theorem check116_1 :
    Thirteen.Loss.Test (select ledger ![102,105,121,122,124]) witness116 := by
  decide +kernel

def rows116_1 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_1

def face116 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows116_0 rows116_1) 29243062186738089622996050197954463230 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![9207,8199,3587,3988,-5118,5548,3297]), (1,![1814,150,6083,-5740,-1433,-2392,7575]), (1,![-299,1928,-6540,4166,-8425,-5657,3363]), (1,![-3437,-5385,2706,-5809,-856,-5608,4515])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,12,15,73,75]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 47223664828696452175358 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![2150,6963,-6864,9743,-1121,3047,-4824]), (1,![1154,-3482,2861,1333,4517,8584,-5866]), (1,![5643,1317,4109,1538,-7634,596,4601]), (1,![7884,6133,5270,947,-4475,4078,4595])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,11,12,14,15,18,19,20,22,25,26,29]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

theorem check73_1 :
    Thirteen.Loss.Test (select ledger ![41,42,47,59,70,71,72,73,76,78,79,80,81,83,84,85,87,88,89,95]) witness73 := by
  decide +kernel

def rows73_1 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_1

def face73 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows73_0 rows73_1) 40769605376543495393495539706 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![-40,904,-1452,1017,1467,2320,-2067]), (1,![8286,9944,-5157,5658,781,7387,-212]), (1,![2763,291,-5449,7501,-8136,-3198,245]), (1,![-4865,-408,-6447,3262,5567,5457,-9777])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,12,13,15,70,71,83,99,104]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 20916244578714116903881234495422 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-280,7633,-7872,7968,2327,3678,-8993]), (1,![-2337,-5254,1737,-2907,298,-1558,819]), (1,![-7950,-2488,-5793,-1261,112,-8969,232]), (1,![-5587,2812,-1191,-5141,9718,1888,-4285])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,9,10,13,15,70,71,72,73,74]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 36598340242239750448890 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![-4521,-977,-4140,-134,-1199,-6942,1333]), (1,![7711,6800,-4524,7500,-7728,261,1542]), (1,![4469,329,620,2787,-4799,557,1684]), (1,![295,7257,-7872,5994,3971,7168,-9642])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,10,13,15,71,72,74]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

def face76 : Ticket ledger :=
  PaidTree.finishCover rows76_0 25973015655783048718014 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![2514,-2171,4180,-2316,616,2400,1455]), (1,![-8268,-8214,1141,-6303,1262,-7414,3223]), (1,![-3570,-883,-7479,6830,-6606,-4755,-3112]), (1,![-3539,5195,-5025,2863,7372,4075,-8819])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,10,13,15,70,72,73,74]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 34237157000804927841526 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-5712,1855,-8183,2421,335,-7348,-1242]), (1,![-8048,-6460,25,-3933,4976,284,-8240]), (1,![1049,-333,-4995,8852,-5472,-1067,-2722]), (1,![1210,7394,-2837,518,6719,6689,-4807])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,12,13,15,21,72,80,121,122,124]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 29243015907269362852069852824989644782 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![3263,6868,-4617,7763,432,5623,-5843]), (1,![6400,6498,4351,-1403,-774,3078,5649]), (1,![-4799,1655,-7614,2828,-434,-6448,-1760]), (1,![5032,2797,-1319,5453,-9949,-4158,5551])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,12,15,73,78,80]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 1520602007484025758849006 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-687,4199,-302,-5530,4387,-1604,3709]), (1,![-6138,2481,-9301,3214,3615,-3406,-5850]), (1,![7025,8410,-1263,3740,2093,7104,321]), (1,![-3530,-2335,3431,-6713,7954,5943,-7202])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,9,10,12,13,15,59,80,81,82,83,85]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

def face83 : Ticket ledger :=
  PaidTree.finishCover rows83_0 56819514098348323514660842 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![3864,2094,-339,4926,1269,7265,-4023]), (1,![6079,7766,320,-1741,952,34,7001]), (1,![-5238,-211,416,-7314,9460,4040,-5646]), (1,![4544,-5934,9978,-4378,-2820,5555,1700])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,9,10,13,15,59,70,77,78,79,81,82,83,84,86,99]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 633939998132418720161016620906 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![-7168,-7251,-1587,-3788,3572,-3241,-3353]), (1,![2644,-5445,9669,-4942,-2723,1774,3238]), (1,![1219,3847,-1287,-1697,-6224,-8023,8826]), (1,![-6332,-1712,-1513,-7636,6407,-4683,577])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,10,11,14,15,18,19,20,21,22,25,26,28,41]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

theorem check183_1 :
    Thirteen.Loss.Test (select ledger ![53,59,63,70,71,72,73,74,76,77,78,79,82,83,84,86,87,93,94,95]) witness183 := by
  decide +kernel

def rows183_1 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_1

theorem check183_2 :
    Thirteen.Loss.Test (select ledger ![96,99,101,102,111,112,116,117,119,123,129,131,139,140,141,142,146,147]) witness183 := by
  decide +kernel

def rows183_2 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_2

def face183 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows183_0 (PaidTree.union rows183_1 rows183_2)) 278065831073312963898756862409712433205399418 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![897,-2934,-3283,8463,-6799,5403,-8104]), (1,![-7775,-6036,-2434,-1273,-1260,-8016,-1825]), (1,![-6088,-2638,-1232,-2241,7045,-56,-5329]), (1,![-1280,6925,-9041,4657,1587,-2550,-1595])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,10,13,15,16,73,90,91,121,122,124,125]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 71778311776099286699394687819126515164 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-6025,1629,-5715,-542,8048,-1334,-5292]), (1,![7892,6952,1321,1741,593,7354,3282]), (1,![578,5737,-7987,6076,-610,-1432,-1339]), (1,![-1015,4008,1330,-7728,5871,-6484,7706])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,7,8,10,13,15,16,71,73,88,90,91]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 4023316933593693067535295960 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![4459,7549,1232,-4307,2733,-3135,9117]), (1,![-8305,-2935,181,-7035,7538,-6513,474]), (1,![-3065,2901,-7935,4507,-3541,-6662,50]), (1,![1309,-5094,5953,-3406,-4809,-1824,4076])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,10,13,15,16,73,89,90,92]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 6808679660802557251235718492 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![2351,-1603,-1938,8954,-5241,7440,-6688]), (1,![-7180,-1963,-2646,-1526,7735,252,-6434]), (1,![5546,-2186,7883,-3266,-1288,6651,2205]), (1,![-3483,-9421,5201,-2607,-3315,549,-2996])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,10,13,15,16,18,19,26,28,70,71,73,83,87,89,90]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

theorem check104_1 :
    Thirteen.Loss.Test (select ledger ![91,92,95,99,102,105,106,110,111,112,113,114,115,116]) witness104 := by
  decide +kernel

def rows104_1 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_1

def face104 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows104_0 rows104_1) 164982873206862164008631995261101402 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![610,-6190,7445,-5012,-5170,-2014,3749]), (1,![977,6598,-907,-6096,4972,-5972,8219]), (1,![7191,93,6433,-552,-1763,7750,2150]), (1,![6850,4255,-1522,6113,-6738,412,3705])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,10,13,15,16,18,19,70,71,73,87,88,90,91,94,95,96]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

theorem check158_1 :
    Thirteen.Loss.Test (select ledger ![99,117,118,119,121,127,128,129,131,132]) witness158 := by
  decide +kernel

def rows158_1 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_1

def face158 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows158_0 rows158_1) 9361586621590342023510573427528295097688 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![7382,2073,6080,-1146,-1211,7270,4029]), (1,![-3125,-9729,5871,-2377,-3379,738,-3191]), (1,![-2987,668,3075,-9641,5830,-6766,6202]), (1,![-5175,750,-4367,-218,7286,888,-5923])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,10,13,15,16,19,22,25,26,29,71,72,87,88,95,96,121]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![127,129]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 853364373413222468773922380998494496088 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![2228,6719,-3922,1140,-3588,-5279,6548]), (1,![9315,2701,6652,-41,-3898,6595,4316]), (1,![2409,3224,-6037,9930,-5540,4746,-6199]), (1,![1555,6093,-1970,217,6419,2465,-168])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,10,15,16,73,90,91]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 3713829562589106563987899870 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
