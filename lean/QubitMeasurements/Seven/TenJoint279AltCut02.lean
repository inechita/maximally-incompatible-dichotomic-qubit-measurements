import QubitMeasurements.Seven.TenJoint279AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness362 : List (Row 7) := [(1,![8811,5466,-631,-2833,-6149,-2389,5289]), (1,![-434,1171,4046,7110,-6033,463,-1210]), (1,![3307,4482,2948,6164,-4749,7253,-3537]), (1,![-3351,6974,-8633,1844,1791,-6438,-7617])]

theorem check362_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,42,43,44,46,47,49,88,113,114,119,120,121,123,124,126,136,141]) witness362 := by
  decide +kernel

def rows362_0 : PaidTree.Certified ledger witness362 :=
  PaidTree.certify check362_0

theorem check362_1 :
    Thirteen.Loss.Test (select ledger ![143,144,146,205,206,208,209,210,211,212,213,214,215,216]) witness362 := by
  decide +kernel

def rows362_1 : PaidTree.Certified ledger witness362 :=
  PaidTree.certify check362_1

def face362 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows362_0 rows362_1) 210367473250032934951874870358249460532584919707567804125970173440 (by decide +kernel)

def witness228 : List (Row 7) := [(1,![-8691,-3805,-7240,-1465,1468,-7796,800]), (1,![2104,-62,-6716,-7579,5403,-1480,3021]), (1,![-4346,-4368,1560,2142,8182,6017,-7842]), (1,![1066,-8150,177,-5984,1299,-899,5359])]

theorem check228_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,47,88,119,120,124,126,136,144,147,148,149,150]) witness228 := by
  decide +kernel

def rows228_0 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_0

def face228 : Ticket ledger :=
  PaidTree.finishCover rows228_0 2698477389640218817152597186371851833388826624 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![-9207,-3603,-590,4335,2524,-764,-5884]), (1,![-3484,-1070,-9607,-7333,4033,-6781,3760]), (1,![176,-135,-471,-683,8005,6538,-6573]), (1,![1742,-9265,2668,-5191,3642,3267,2831])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,47,88,119,120,123,124,126,136,141,143]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

def face229 : Ticket ledger :=
  PaidTree.finishCover rows229_0 14025197000919022769562082532182634511990784 (by decide +kernel)

def witness231 : List (Row 7) := [(1,![4839,5354,1729,1293,-9114,-3845,5841]), (1,![6673,3155,4681,1509,1931,7603,-3544]), (1,![-5215,5848,1958,9161,-2484,263,-7223]), (1,![2200,-5211,8441,3480,-2649,5226,-1061])]

theorem check231_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,88,123,124,126,136,141,144,146]) witness231 := by
  decide +kernel

def rows231_0 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_0

def face231 : Ticket ledger :=
  PaidTree.finishCover rows231_0 114378548400464833229099005403460039612563456 (by decide +kernel)

def witness232 : List (Row 7) := [(1,![-2501,-6646,-5901,-8261,4636,-3990,4856]), (1,![5998,-4891,5324,-2913,4922,8821,-1235]), (1,![2473,5553,-5905,-3474,4264,21,-973]), (1,![7186,1025,1396,-3344,-6006,-2500,8598])]

theorem check232_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,47,88,119,123,124,126,136,141,146]) witness232 := by
  decide +kernel

def rows232_0 : PaidTree.Certified ledger witness232 :=
  PaidTree.certify check232_0

def face232 : Ticket ledger :=
  PaidTree.finishCover rows232_0 92077803866548207980021223582715208246755328 (by decide +kernel)

def witness234 : List (Row 7) := [(1,![-3616,-4432,8,-703,9427,4692,-5564]), (1,![-5169,345,-8467,-2677,2613,-7220,628]), (1,![-6326,-2136,5313,8908,-2003,1534,-6410]), (1,![4490,8698,-263,3601,522,4847,-5247])]

theorem check234_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,49,88,119,120,121,123,124,125,126,136,137,144,147,148,150,153,160]) witness234 := by
  decide +kernel

def rows234_0 : PaidTree.Certified ledger witness234 :=
  PaidTree.certify check234_0

def face234 : Ticket ledger :=
  PaidTree.finishCover rows234_0 1474904646696237275472234334583285334054965084160 (by decide +kernel)

def witness248 : List (Row 7) := [(1,![8709,4887,-5421,-6313,2653,23,4344]), (1,![284,6572,-4453,1787,-4340,-5061,197]), (1,![-224,2992,1816,4167,6576,6541,-8104]), (1,![4899,4894,6889,6290,-5555,5620,-3923])]

theorem check248_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,120,123,124,126,147,148,149,150,152,153,156]) witness248 := by
  decide +kernel

def rows248_0 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_0

def face248 : Ticket ledger :=
  PaidTree.finishCover rows248_0 111146914188442531360473475505592196804877746176 (by decide +kernel)

def witness265 : List (Row 7) := [(1,![-8920,-3193,-444,3609,3766,-862,-5236]), (1,![401,-1794,-8456,-9068,5847,-4621,5739]), (1,![3498,9244,-3226,2040,2117,1333,-3964]), (1,![-2831,1058,-4228,-747,-6865,-8724,4891])]

theorem check265_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,120,123,124,126,136,137,147,148,149,152,153,160]) witness265 := by
  decide +kernel

def rows265_0 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_0

def face265 : Ticket ledger :=
  PaidTree.finishCover rows265_0 1479877712830315852576109660079356540193918156800 (by decide +kernel)

def witness251 : List (Row 7) := [(1,![3780,8220,1246,6138,-8155,486,-2774]), (1,![1554,1691,6472,4891,4449,9982,-8223]), (1,![6235,1763,-1972,-4083,-597,291,4438]), (1,![6664,5142,-7257,-4660,3652,-98,2231])]

theorem check251_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,120,125,126,127,133,155,156]) witness251 := by
  decide +kernel

def rows251_0 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_0

def face251 : Ticket ledger :=
  PaidTree.finishCover rows251_0 137015789688548803101434298244769494166524657664 (by decide +kernel)

def witness254 : List (Row 7) := [(1,![3779,5794,6786,6656,340,8731,-8449]), (1,![5551,2345,-2330,-3263,406,592,3299]), (1,![5758,7637,-6270,-1203,-4476,-3349,3816]), (1,![4661,-1608,-3031,-6602,8925,3492,1772])]

theorem check254_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,49,88,123,125,126,131,133,155,156]) witness254 := by
  decide +kernel

def rows254_0 : PaidTree.Certified ledger witness254 :=
  PaidTree.certify check254_0

def face254 : Ticket ledger :=
  PaidTree.finishCover rows254_0 137015792249306536981074727393953800194654994432 (by decide +kernel)

def witness357 : List (Row 7) := [(1,![1110,-6440,9501,2796,237,7701,509]), (1,![8260,7041,-644,6361,1104,5935,-9199]), (1,![-464,-747,-43,-1362,2850,1772,-1706]), (1,![5504,2893,3048,7060,-9517,-1521,3490])]

theorem check357_0 :
    Thirteen.Loss.Test (select ledger ![42,45,46,49,88,119,120,125,126,136,145,153,154,160,191,192,194,195,196,197]) witness357 := by
  decide +kernel

def rows357_0 : PaidTree.Certified ledger witness357 :=
  PaidTree.certify check357_0

theorem check357_1 :
    Thirteen.Loss.Test (select ledger ![198,199,200,201,202,203,204]) witness357 := by
  decide +kernel

def rows357_1 : PaidTree.Certified ledger witness357 :=
  PaidTree.certify check357_1

def face357 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows357_0 rows357_1) 51406324661950717915703885610037129066866901371346742610493440 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![4747,-2569,-5559,-9864,4360,-1792,7839]), (1,![6409,1313,6501,1102,3702,9531,-4208]), (1,![-60,2295,-3982,-1069,7354,2304,-4401]), (1,![6031,9295,-3310,565,-3630,-784,1210])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,120,125,133,136,137,155,158,160]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

def face259 : Ticket ledger :=
  PaidTree.finishCover rows259_0 1872549245100642038558346129369523132032104792064 (by decide +kernel)

def witness266 : List (Row 7) := [(1,![-1380,-2889,-6881,-8379,4987,-4527,4625]), (1,![8650,2611,220,-4697,5131,7085,-389]), (1,![-3074,5312,-5122,2486,5114,671,-7839]), (1,![-3715,-7524,5134,1238,4758,5370,-4123])]

theorem check266_0 :
    Thirteen.Loss.Test (select ledger ![44,45,49,88,119,120,121,125,126,136,141,147,148,156,157]) witness266 := by
  decide +kernel

def rows266_0 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_0

def face266 : Ticket ledger :=
  PaidTree.finishCover rows266_0 274569649722002965787635716325280973732611883008 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![-3047,-4808,1804,156,7674,6059,-5546]), (1,![-949,539,8191,9223,-5173,4084,-5007]), (1,![4244,-7384,5159,-3804,-2902,1894,6313]), (1,![8471,4695,1732,-638,2426,6556,-2069])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,88,119,120,121,126,136,141,147,148,149,157]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

def face267 : Ticket ledger :=
  PaidTree.finishCover rows267_0 183939421192639217475317249332315714062127202304 (by decide +kernel)

def witness268 : List (Row 7) := [(1,![7591,2579,-3975,-6980,-1516,-2758,7381]), (1,![2688,-6705,7937,42,-1804,5581,1517]), (1,![-2409,18,2881,4499,-9717,-4325,2133]), (1,![-5415,-6955,-3589,-5569,88,-6521,6217])]

theorem check268_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,120,121,126,136,141,147,149,157]) witness268 := by
  decide +kernel

def rows268_0 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_0

def face268 : Ticket ledger :=
  PaidTree.finishCover rows268_0 183582609269462727505052677839953903227984936960 (by decide +kernel)

def witness272 : List (Row 7) := [(1,![-7748,-650,2503,6590,-304,408,-7093]), (1,![-1627,-1134,-8594,-6844,4734,-5111,4461]), (1,![597,-8012,4428,-3110,6292,5906,-847]), (1,![6077,5838,-505,226,6155,6230,-5389])]

theorem check272_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,120,125,126,133,136,137,141,156]) witness272 := by
  decide +kernel

def rows272_0 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_0

def face272 : Ticket ledger :=
  PaidTree.finishCover rows272_0 91346912281824515055732547327180934729567305728 (by decide +kernel)

def witness342 : List (Row 7) := [(1,![2559,-7016,796,-6727,7091,3918,748]), (1,![-8973,675,-2563,4581,-5448,-8012,673]), (1,![3578,5024,-8892,-5764,2431,-3786,5527]), (1,![341,5006,-3704,726,3756,2470,-8272])]

theorem check342_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,49,88,103,104,106,107,123,125,133,136,137,141,156,157,164,166,169]) witness342 := by
  decide +kernel

def rows342_0 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_0

theorem check342_1 :
    Thirteen.Loss.Test (select ledger ![173,177,178,179,181,185,186,187]) witness342 := by
  decide +kernel

def rows342_1 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_1

def face342 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows342_0 rows342_1) 347697763938365466263040526838387113885844159594496000000 (by decide +kernel)

def witness274 : List (Row 7) := [(1,![-3507,-1239,9103,7527,-3059,4130,-7949]), (1,![-8846,-2199,-278,3892,-7320,-6899,1866]), (1,![2801,3089,2381,1994,2489,4836,-5553]), (1,![-1261,9169,-3371,4920,-5554,-3455,-1575])]

theorem check274_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,49,88,103,104,106,107,108,123,125,133,136,137,141,157,166,176]) witness274 := by
  decide +kernel

def rows274_0 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_0

theorem check274_1 :
    Thirteen.Loss.Test (select ledger ![177,178,179,180,181,189]) witness274 := by
  decide +kernel

def rows274_1 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_1

def face274 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows274_0 rows274_1) 790672011834290086575622370373105432669663702165187723264 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![9198,4421,-520,-2361,1281,3630,433]), (1,![-3552,7607,-4521,4449,2485,-940,-7192]), (1,![-1385,-2960,-6169,-7840,8514,-570,1205]), (1,![919,3716,-6420,-3626,-4435,-9252,6828])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,88,113,119,120,121,125,126,141,148,149]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

def face275 : Ticket ledger :=
  PaidTree.finishCover rows275_0 1073223494947856413312090460878534102055124992 (by decide +kernel)

def witness276 : List (Row 7) := [(1,![-1787,7253,-4066,3936,-6385,-6853,0]), (1,![-1854,1402,-7408,-4365,6703,-2647,-165]), (1,![-5488,-6334,-904,-3352,-3691,-6347,7129]), (1,![7952,2299,-5267,-7362,812,-2391,7009])]

theorem check276_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,113,119,120,121,123,125,126,141,147,149,157]) witness276 := by
  decide +kernel

def rows276_0 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_0

def face276 : Ticket ledger :=
  PaidTree.finishCover rows276_0 183582522210356300169919735787463744099195027456 (by decide +kernel)

def witness277 : List (Row 7) := [(1,![3740,5840,2328,5535,-7936,-735,-111]), (1,![5697,-4776,5265,-3571,-660,4419,4831]), (1,![4628,4163,-8007,-7483,-38,-6265,6917]), (1,![-5668,-5072,1653,769,-6047,-6377,5364])]

theorem check277_0 :
    Thirteen.Loss.Test (select ledger ![44,45,49,88,113,119,120,123,125,126,141,147,148,156,157]) witness277 := by
  decide +kernel

def rows277_0 : PaidTree.Certified ledger witness277 :=
  PaidTree.certify check277_0

def face277 : Ticket ledger :=
  PaidTree.finishCover rows277_0 274569562617702786595815634594061374554290257920 (by decide +kernel)

def witness278 : List (Row 7) := [(1,![4011,879,6067,3658,-4456,3674,-937]), (1,![-7468,-5066,2204,1650,-6693,-5522,4098]), (1,![4511,3413,-7420,-5861,-1855,-6473,8045]), (1,![-2788,7867,-1803,7037,-5647,-3753,-4195])]

theorem check278_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,113,119,120,123,125,126,133,137,141,156]) witness278 := by
  decide +kernel

def rows278_0 : PaidTree.Certified ledger witness278 :=
  PaidTree.certify check278_0

def face278 : Ticket ledger :=
  PaidTree.finishCover rows278_0 91346825180182791855482297341768949671806369792 (by decide +kernel)

def witness279 : List (Row 7) := [(1,![6108,-6121,3023,-6875,6804,6667,2493]), (1,![7548,7774,-3388,7,1602,2878,-2960]), (1,![-490,-166,-1974,-1471,6863,3658,-5701]), (1,![2338,1432,-8687,-7110,2002,-5819,7246])]

theorem check279_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,49,88,113,120,123,125,126,133,141,156]) witness279 := by
  decide +kernel

def rows279_0 : PaidTree.Certified ledger witness279 :=
  PaidTree.certify check279_0

def face279 : Ticket ledger :=
  PaidTree.finishCover rows279_0 91346650954946314337096546157517975105644265472 (by decide +kernel)

def witness280 : List (Row 7) := [(1,![-6387,-5760,7413,4384,-104,3645,-5345]), (1,![6985,108,-319,-3879,9186,7006,-3124]), (1,![1140,-8161,270,-7103,3906,626,6225]), (1,![-3017,-428,-6698,-3906,579,-6100,4786])]

theorem check280_0 :
    Thirteen.Loss.Test (select ledger ![42,44,45,46,49,88,113,123,125,133,137,141,156]) witness280 := by
  decide +kernel

def rows280_0 : PaidTree.Certified ledger witness280 :=
  PaidTree.certify check280_0

def face280 : Ticket ledger :=
  PaidTree.finishCover rows280_0 91346825093118358131570307666569591621490311168 (by decide +kernel)

def witness282 : List (Row 7) := [(1,![6495,-3779,-360,-6121,-1867,-1462,7961]), (1,![4021,1105,7135,6044,-1624,7091,-5534]), (1,![-2674,-4989,-1516,-4818,9680,4715,-1914]), (1,![5872,7719,-6830,-1666,-384,-5032,1524])]

theorem check282_0 :
    Thirteen.Loss.Test (select ledger ![42,43,44,45,46,88,113,122,123,124,126,133,144]) witness282 := by
  decide +kernel

def rows282_0 : PaidTree.Certified ledger witness282 :=
  PaidTree.certify check282_0

def face282 : Ticket ledger :=
  PaidTree.finishCover rows282_0 22311756533632299411181518488878124705513472 (by decide +kernel)

def witness284 : List (Row 7) := [(1,![-1372,-2488,-169,-2043,6180,3712,-1494]), (1,![-1625,3589,5692,9356,-212,7300,-9631]), (1,![195,-3986,7290,2861,-5845,3416,821]), (1,![-9768,-8063,3795,-299,5252,4610,-2076])]

theorem check284_0 :
    Thirteen.Loss.Test (select ledger ![43,44,45,46,88,122,123,124,126,127,148,156,159]) witness284 := by
  decide +kernel

def rows284_0 : PaidTree.Certified ledger witness284 :=
  PaidTree.certify check284_0

def face284 : Ticket ledger :=
  PaidTree.finishCover rows284_0 822451483214239540532828266943930602612353662976 (by decide +kernel)

def witness286 : List (Row 7) := [(1,![6331,4611,5270,4670,454,8097,-5762]), (1,![2895,-6135,1275,-6007,1759,1566,5458]), (1,![-280,247,3605,3515,-9775,-2711,2158]), (1,![7172,6405,-7589,-5453,-1064,-4962,5686])]

theorem check286_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,122,123,124,126,148,151,156]) witness286 := by
  decide +kernel

def rows286_0 : PaidTree.Certified ledger witness286 :=
  PaidTree.certify check286_0

def face286 : Ticket ledger :=
  PaidTree.finishCover rows286_0 94555159764723431730525648729453237025269350400 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![7724,3627,-4107,-5750,-7220,-2755,6873]), (1,![2308,-101,-841,-3093,-1778,-839,3245]), (1,![-2843,-6072,8010,130,5469,6153,-1369]), (1,![5187,7067,4271,7572,-3843,7337,-6351])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,119,122,123,124,126,127,132,151,156]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

def face287 : Ticket ledger :=
  PaidTree.finishCover rows287_0 94198353456205995955436239372950540796624371712 (by decide +kernel)

def witness288 : List (Row 7) := [(1,![3715,9165,-1260,5452,-4450,-372,-4137]), (1,![6037,2162,2951,802,4712,8201,-4080]), (1,![-2358,-1206,7080,5855,-7040,1624,-2234]), (1,![6646,3138,-6289,-5944,-2900,-5473,7825])]

theorem check288_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,49,88,119,122,123,124,126,132,151,156]) witness288 := by
  decide +kernel

def rows288_0 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_0

def face288 : Ticket ledger :=
  PaidTree.finishCover rows288_0 94198353286064812495276492651084582149465047040 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![-2951,-7323,5720,-1045,5017,4883,-614]), (1,![-2399,-341,-1198,1381,-2139,-4366,1596]), (1,![5105,4959,-1151,-4,-8373,-5385,5769]), (1,![7711,-4652,8031,-9848,-364,5299,7986])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,40,42,43,44,45,46,47,49,50,51,113,114]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

def face296 : Ticket ledger :=
  PaidTree.finishCover rows296_0 31153781151208965775401804091100672 (by decide +kernel)

def witness321 : List (Row 7) := [(1,![5338,-3858,-2310,-9439,4042,1166,5073]), (1,![3281,-3414,6612,1438,-7845,-3657,8579]), (1,![-1110,8392,-5199,2775,-4329,-7520,566]), (1,![-7713,-1734,-4888,-1052,1833,-5357,-578])]

theorem check321_0 :
    Thirteen.Loss.Test (select ledger ![10,11,101,103,104,106,107,108,114,164,165,168,169,174,181]) witness321 := by
  decide +kernel

def rows321_0 : PaidTree.Certified ledger witness321 :=
  PaidTree.certify check321_0

def face321 : Ticket ledger :=
  PaidTree.finishCover rows321_0 3090128909893869246931167487241985926425991706742623232 (by decide +kernel)

def witness298 : List (Row 7) := [(1,![9546,1016,6207,-1818,-4076,3991,6035]), (1,![-2015,-1854,858,1762,4670,7285,-6508]), (1,![894,-7201,7745,2718,-3336,951,4523]), (1,![1997,-6607,-851,-9283,7101,5484,867])]

theorem check298_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,101,103,104,106,107,114,164,165,168,169,170,174,181]) witness298 := by
  decide +kernel

def rows298_0 : PaidTree.Certified ledger witness298 :=
  PaidTree.certify check298_0

def face298 : Ticket ledger :=
  PaidTree.finishCover rows298_0 3091625487570496091519083541957028973511336225646054912 (by decide +kernel)

def witness310 : List (Row 7) := [(1,![-4487,-6217,6587,2522,-3973,-2598,4902]), (1,![-17,-4905,2368,-3223,4430,6763,-822]), (1,![8818,-6032,4979,-7099,612,5142,7580]), (1,![1446,941,5119,5730,-8012,-4588,4220])]

theorem check310_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,101,103,104,106,107,108,110,111,114,164,167,168,169,172,173,174,177]) witness310 := by
  decide +kernel

def rows310_0 : PaidTree.Certified ledger witness310 :=
  PaidTree.certify check310_0

theorem check310_1 :
    Thirteen.Loss.Test (select ledger ![181,182,186,188]) witness310 := by
  decide +kernel

def rows310_1 : PaidTree.Certified ledger witness310 :=
  PaidTree.certify check310_1

def face310 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows310_0 rows310_1) 499828345329326801364073326317948209636486626625361808896 (by decide +kernel)

def witness318 : List (Row 7) := [(1,![5593,5846,-3006,138,-2573,-917,2257]), (1,![-2492,506,3481,5150,-537,4094,-7925]), (1,![7056,3062,-6327,-6684,8521,5847,-4063]), (1,![-3564,7494,-6229,5364,-4523,-6942,-3945])]

theorem check318_0 :
    Thirteen.Loss.Test (select ledger ![101,102,103,104,106,107,110,164,166,167,169,170,173,174,175,177]) witness318 := by
  decide +kernel

def rows318_0 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_0

def face318 : Ticket ledger :=
  PaidTree.finishCover rows318_0 277919151354844498927192200437212752852037024566214656 (by decide +kernel)

def witness304 : List (Row 7) := [(1,![3861,-9252,5441,-7026,4920,7057,4692]), (1,![475,749,-197,456,3203,4311,-5403]), (1,![-3755,-676,3648,3923,241,4120,-5921]), (1,![8411,3656,-7552,-5917,8091,3823,-3703])]

theorem check304_0 :
    Thirteen.Loss.Test (select ledger ![101,102,103,104,106,107,108,110,164,167,171,173,174,177,181,182,188]) witness304 := by
  decide +kernel

def rows304_0 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_0

def face304 : Ticket ledger :=
  PaidTree.finishCover rows304_0 401744515125299190606498094738578487020493190452901576704 (by decide +kernel)

def witness337 : List (Row 7) := [(1,![-874,4581,2237,6543,-1602,3652,-9185]), (1,![794,-5295,5725,-1537,4426,6661,-3137]), (1,![-2901,-7083,6957,-198,-934,1181,2403]), (1,![-9496,-889,3715,7400,-8773,-6393,-21])]

theorem check337_0 :
    Thirteen.Loss.Test (select ledger ![102,103,104,106,107,108,110,166,167,171,173,174,177,181,183,187,188]) witness337 := by
  decide +kernel

def rows337_0 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_0

def face337 : Ticket ledger :=
  PaidTree.finishCover rows337_0 604033996671675111793139973563990069183292895072492716032 (by decide +kernel)

def witness307 : List (Row 7) := [(1,![5058,-3118,946,-7276,8063,8577,357]), (1,![1185,6296,-8853,-2400,5390,-730,-5767]), (1,![4801,5938,-692,2883,-1594,3474,-3883]), (1,![-7067,-3918,4498,5741,1835,3718,-7177])]

theorem check307_0 :
    Thirteen.Loss.Test (select ledger ![9,101,102,104,106,107,110,164,166,167,169,170,174,175]) witness307 := by
  decide +kernel

def rows307_0 : PaidTree.Certified ledger witness307 :=
  PaidTree.certify check307_0

def face307 : Ticket ledger :=
  PaidTree.finishCover rows307_0 74384587333593634926464094689010488567461261275562496 (by decide +kernel)

def witness309 : List (Row 7) := [(1,![-1243,-7558,5336,-1534,-1446,-906,6203]), (1,![-8477,3128,-2919,6591,-2129,-6137,-4715]), (1,![-333,1200,-7927,-7117,5344,-2517,-203]), (1,![5144,5625,-403,1881,-8050,-7427,6263])]

theorem check309_0 :
    Thirteen.Loss.Test (select ledger ![9,101,103,104,106,107,110,114,164,167,169,170,172]) witness309 := by
  decide +kernel

def rows309_0 : PaidTree.Certified ledger witness309 :=
  PaidTree.certify check309_0

def face309 : Ticket ledger :=
  PaidTree.finishCover rows309_0 8441633457223295277888093073392022152313557066187264 (by decide +kernel)

def witness319 : List (Row 7) := [(1,![-304,-329,7406,6345,-8020,-888,1898]), (1,![-7810,-7098,4285,283,-884,-2745,3139]), (1,![-6123,2461,384,6758,971,2610,-9299]), (1,![-1178,6591,-5159,3739,-5825,-9211,218])]

theorem check319_0 :
    Thirteen.Loss.Test (select ledger ![9,101,102,103,104,106,107,108,110,111,164,167,169]) witness319 := by
  decide +kernel

def rows319_0 : PaidTree.Certified ledger witness319 :=
  PaidTree.certify check319_0

def face319 : Ticket ledger :=
  PaidTree.finishCover rows319_0 958745074089072318841776881072096036207588127277568 (by decide +kernel)

def witness323 : List (Row 7) := [(1,![-3233,2386,333,5489,-8160,-9278,3569]), (1,![-4670,-4677,4733,4922,-1253,1253,-1258]), (1,![4860,2835,4902,5016,-4544,3019,-228]), (1,![6641,-8023,7310,-4522,-3343,1792,9252])]

theorem check323_0 :
    Thirteen.Loss.Test (select ledger ![10,101,104,106,107,108,110,114,164,165,169,174,181]) witness323 := by
  decide +kernel

def rows323_0 : PaidTree.Certified ledger witness323 :=
  PaidTree.certify check323_0

def face323 : Ticket ledger :=
  PaidTree.finishCover rows323_0 3089754765474712535785395276934642439044880438468281344 (by decide +kernel)

def witness324 : List (Row 7) := [(1,![-2015,-1549,5620,8036,-6970,-2992,2124]), (1,![6031,-1060,1908,-4737,4541,8998,-1268]), (1,![-1453,9761,-6154,2986,-562,-3168,-5013]), (1,![7579,-1087,5184,-2011,-5519,-161,8290])]

theorem check324_0 :
    Thirteen.Loss.Test (select ledger ![9,10,101,104,106,107,110,114,164,165,169,174,181]) witness324 := by
  decide +kernel

def rows324_0 : PaidTree.Certified ledger witness324 :=
  PaidTree.certify check324_0

def face324 : Ticket ledger :=
  PaidTree.finishCover rows324_0 3089754765474712535785070758380984012318097282447705600 (by decide +kernel)

def witness325 : List (Row 7) := [(1,![6808,577,-2508,-6480,5934,5216,-692]), (1,![7275,-3958,8509,581,-5846,2222,6765]), (1,![686,4393,-4609,-1220,-4309,-8222,5182]), (1,![488,-8042,222,-7494,3469,485,5184])]

theorem check325_0 :
    Thirteen.Loss.Test (select ledger ![101,103,104,106,107,108,114,164,165,169,170,174,181]) witness325 := by
  decide +kernel

def rows325_0 : PaidTree.Certified ledger witness325 :=
  PaidTree.certify check325_0

def face325 : Ticket ledger :=
  PaidTree.finishCover rows325_0 3091251343151339380372347917193512031785087462935625728 (by decide +kernel)

def witness326 : List (Row 7) := [(1,![6750,733,222,-4800,-2811,-1774,5294]), (1,![356,-4893,7423,5244,-9332,-4322,6669]), (1,![-3717,8661,-4318,6904,-2101,-4838,-5236]), (1,![-6362,693,-5117,-1330,765,-7399,263])]

theorem check326_0 :
    Thirteen.Loss.Test (select ledger ![9,101,104,106,107,108,110,114,164,165,169,170,181]) witness326 := by
  decide +kernel

def rows326_0 : PaidTree.Certified ledger witness326 :=
  PaidTree.certify check326_0

def face326 : Ticket ledger :=
  PaidTree.finishCover rows326_0 3067306100325309866961786677904120331862965314608169472 (by decide +kernel)

def witness327 : List (Row 7) := [(1,![-6619,258,-4770,58,-2222,-8043,2202]), (1,![3749,4308,-5189,-4706,9457,4784,-5453]), (1,![-648,-7442,6997,1222,-1524,3137,1598]), (1,![6458,-5096,1160,-8737,1809,1601,7927])]

theorem check327_0 :
    Thirteen.Loss.Test (select ledger ![101,104,106,107,108,110,164,165,166,169,170,174,179,181,190]) witness327 := by
  decide +kernel

def rows327_0 : PaidTree.Certified ledger witness327 :=
  PaidTree.certify check327_0

def face327 : Ticket ledger :=
  PaidTree.finishCover rows327_0 1573133026496359263946266161014090257061854374784858587136 (by decide +kernel)

def witness328 : List (Row 7) := [(1,![-4806,-68,3616,7051,-9311,-6372,3969]), (1,![1485,796,5616,5293,-876,5499,-5008]), (1,![-1144,8165,-3921,2800,-2895,-4257,-643]), (1,![8565,-5717,6324,-3796,-2036,3321,7664])]

theorem check328_0 :
    Thirteen.Loss.Test (select ledger ![101,103,104,106,107,108,164,165,169,170,174,178,181]) witness328 := by
  decide +kernel

def rows328_0 : PaidTree.Certified ledger witness328 :=
  PaidTree.certify check328_0

def face328 : Ticket ledger :=
  PaidTree.finishCover rows328_0 3474375228367811594941165486546950017175650258164645888 (by decide +kernel)

def witness332 : List (Row 7) := [(1,![6695,-6566,3272,-8336,7019,7751,4089]), (1,![1955,4681,-6888,-2551,1340,-3118,1098]), (1,![6178,5468,-4708,-2783,410,-417,3922]), (1,![-3629,-2247,4435,4029,-6981,-5478,8166])]

theorem check332_0 :
    Thirteen.Loss.Test (select ledger ![101,103,104,106,107,164,166,169,173,177,179,181,185]) witness332 := by
  decide +kernel

def rows332_0 : PaidTree.Certified ledger witness332 :=
  PaidTree.certify check332_0

def face332 : Ticket ledger :=
  PaidTree.finishCover rows332_0 53075495932863716371891543330480885066853026098363498496 (by decide +kernel)

def witness333 : List (Row 7) := [(1,![6612,976,826,-314,1776,4436,-2515]), (1,![4977,-5190,3099,-6095,6297,8802,-1045]), (1,![5611,5134,1631,7667,-3359,1677,-4507]), (1,![10,6763,-9329,-1989,6774,-85,-8500])]

theorem check333_0 :
    Thirteen.Loss.Test (select ledger ![101,103,104,107,108,164,166,173,174,177,178,179,181,185,186]) witness333 := by
  decide +kernel

def rows333_0 : PaidTree.Certified ledger witness333 :=
  PaidTree.certify check333_0

def face333 : Ticket ledger :=
  PaidTree.finishCover rows333_0 151561531387484791612533312099468366778490081026997485568 (by decide +kernel)

def witness343 : List (Row 7) := [(1,![6450,767,2868,-928,5425,8109,-5327]), (1,![5624,-3545,-630,-6681,7851,4860,878]), (1,![2184,-5131,-1567,-6729,2170,-1691,8224]), (1,![4688,7778,-9429,-3034,2048,-2781,1787])]

theorem check343_0 :
    Thirteen.Loss.Test (select ledger ![103,104,106,107,108,164,166,173,177,179,180,181,187]) witness343 := by
  decide +kernel

def rows343_0 : PaidTree.Certified ledger witness343 :=
  PaidTree.certify check343_0

def face343 : Ticket ledger :=
  PaidTree.finishCover rows343_0 201726815108016622210357406660678983111232637275325071360 (by decide +kernel)

def witness347 : List (Row 7) := [(1,![-5725,2469,-214,8820,-5241,-5004,-2648]), (1,![5748,-1771,4004,-2416,-5656,-479,7863]), (1,![1001,9392,-8897,-3813,4954,-1631,-4417]), (1,![-5759,-1593,-2178,1347,-3997,-8488,3410])]

theorem check347_0 :
    Thirteen.Loss.Test (select ledger ![9,101,104,106,107,110,164,165,166,169,170,174,190]) witness347 := by
  decide +kernel

def rows347_0 : PaidTree.Certified ledger witness347 :=
  PaidTree.certify check347_0

def face347 : Ticket ledger :=
  PaidTree.finishCover rows347_0 1569301787644194541800369968927660825676080743823379005952 (by decide +kernel)

def witness350 : List (Row 7) := [(1,![4960,-6090,3680,-6717,1789,3047,6649]), (1,![5773,-1427,6005,-596,1763,8645,-1210]), (1,![4789,5061,994,668,-6698,-2737,6835]), (1,![4373,5936,-7028,-7352,6986,2909,-2754])]

theorem check350_0 :
    Thirteen.Loss.Test (select ledger ![9,101,104,106,107,110,164,165,166,169,170,175,179,181,190]) witness350 := by
  decide +kernel

def rows350_0 : PaidTree.Certified ledger witness350 :=
  PaidTree.certify check350_0

def face350 : Ticket ledger :=
  PaidTree.finishCover rows350_0 1573156971739185293459677685667835822216121634427622130176 (by decide +kernel)

def witness352 : List (Row 7) := [(1,![4286,-5059,2434,-5372,3338,3518,4516]), (1,![5759,-2744,5564,-1420,-941,4146,6020]), (1,![6543,718,-4121,-8241,9143,6450,-4162]), (1,![-2372,-8145,6790,1090,2087,5368,-5102])]

theorem check352_0 :
    Thirteen.Loss.Test (select ledger ![103,104,106,107,164,166,169,170,175,178,179,181,184]) witness352 := by
  decide +kernel

def rows352_0 : PaidTree.Certified ledger witness352 :=
  PaidTree.certify check352_0

def face352 : Ticket ledger :=
  PaidTree.finishCover rows352_0 28784543663533401860158796070886063165749931413392588800 (by decide +kernel)

def witness353 : List (Row 7) := [(1,![-9385,774,325,7871,-5111,-5695,-5122]), (1,![2910,4481,-7077,-4599,5144,825,-3781]), (1,![-1278,7511,-4046,4109,-6675,-7997,5428]), (1,![-1344,4783,-5781,-1,1689,-1707,-5476])]

theorem check353_0 :
    Thirteen.Loss.Test (select ledger ![101,103,104,106,107,164,166,169,170,175,179,181,184]) witness353 := by
  decide +kernel

def rows353_0 : PaidTree.Certified ledger witness353 :=
  PaidTree.certify check353_0

def face353 : Ticket ledger :=
  PaidTree.finishCover rows353_0 28401419778316929645569211849399686326304049626253099008 (by decide +kernel)

def witness354 : List (Row 7) := [(1,![-2900,-6445,4599,1013,4908,8008,-2685]), (1,![-8463,1959,-8582,-3646,6770,-3161,-5555]), (1,![-618,3822,-1876,3724,3336,4793,-7203]), (1,![4422,6324,1286,8473,-4350,1699,-3167])]

theorem check354_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,114,191,192,194,195,196,197,198,199,201,202]) witness354 := by
  decide +kernel

def rows354_0 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_0

def face354 : Ticket ledger :=
  PaidTree.finishCover rows354_0 11232873555474465226884145193599306485754475581990375077711360 (by decide +kernel)

def witness356 : List (Row 7) := [(1,![-4933,-6670,6790,712,-854,1639,3951]), (1,![-514,-390,-4381,-6879,-1790,-9730,7623]), (1,![7455,3566,3702,6700,-9722,-1242,2593]), (1,![-4451,-6529,4580,-2693,1235,1034,4420])]

theorem check356_0 :
    Thirteen.Loss.Test (select ledger ![9,191,192,193,194,195,196,197,198,200,201,202,203]) witness356 := by
  decide +kernel

def rows356_0 : PaidTree.Certified ledger witness356 :=
  PaidTree.certify check356_0

def face356 : Ticket ledger :=
  PaidTree.finishCover rows356_0 24904401135146655930518494536576416505886095225911056929915392 (by decide +kernel)

def witness358 : List (Row 7) := [(1,![8147,-178,6319,1753,-6978,1344,7261]), (1,![1817,5582,-1999,5427,-7123,-6099,2293]), (1,![665,5616,-7481,-5291,615,-4707,-1018]), (1,![5465,6104,287,6282,-412,6231,-6401])]

theorem check358_0 :
    Thirteen.Loss.Test (select ledger ![9,191,192,194,195,196,197,199,200,201,202,203,204]) witness358 := by
  decide +kernel

def rows358_0 : PaidTree.Certified ledger witness358 :=
  PaidTree.certify check358_0

def face358 : Ticket ledger :=
  PaidTree.finishCover rows358_0 51004590150884474546547706958273893464039689163992512434536960 (by decide +kernel)

def witness359 : List (Row 7) := [(1,![5491,7303,-1038,6199,-3129,1288,-3771]), (1,![-3979,2518,-8062,-6694,816,-9130,2023]), (1,![6464,-1526,5428,658,-8600,-2997,8969]), (1,![-3494,-6162,2108,-4039,3945,2447,1108])]

theorem check359_0 :
    Thirteen.Loss.Test (select ledger ![9,114,191,192,194,195,196,197,198,199,201,202,203]) witness359 := by
  decide +kernel

def rows359_0 : PaidTree.Certified ledger witness359 :=
  PaidTree.certify check359_0

def face359 : Ticket ledger :=
  PaidTree.finishCover rows359_0 24088377909546387431219841932328607305932099532252717760119296 (by decide +kernel)

def witness363 : List (Row 7) := [(1,![171,-7895,7989,-1728,-770,6628,7404]), (1,![4186,-111,-4288,-8921,4124,-2437,5810]), (1,![-6842,-5363,2473,511,6124,5883,-3377]), (1,![5968,2979,3414,4142,-6699,3936,12])]

theorem check363_0 :
    Thirteen.Loss.Test (select ledger ![9,114,205,206,207,208,209,210,211,212,214,215,216]) witness363 := by
  decide +kernel

def rows363_0 : PaidTree.Certified ledger witness363 :=
  PaidTree.certify check363_0

def face363 : Ticket ledger :=
  PaidTree.finishCover rows363_0 197409124861128437369778959119947912582081732690742656216420319744 (by decide +kernel)

def witness364 : List (Row 7) := [(1,![6686,5019,3356,5168,-9954,-5394,2339]), (1,![-7257,-1356,5171,8155,-457,7830,-6056]), (1,![-1436,-2190,2464,614,611,3093,108]), (1,![-730,-8255,7476,-2528,-553,140,7603])]

theorem check364_0 :
    Thirteen.Loss.Test (select ledger ![9,191,192,193,194,195,196,197,198,201,202,203,217]) witness364 := by
  decide +kernel

def rows364_0 : PaidTree.Certified ledger witness364 :=
  PaidTree.certify check364_0

def face364 : Ticket ledger :=
  PaidTree.finishCover rows364_0 210647880800205261061491031899785099891693554693330350772716569088 (by decide +kernel)

def witness365 : List (Row 7) := [(1,![-2220,8791,-5521,5726,-703,-1713,-7802]), (1,![609,-603,7261,7158,-3929,5877,-1150]), (1,![370,-148,3850,3991,-3971,-1203,1081]), (1,![-9723,-4723,-1393,151,8263,7814,-6051])]

theorem check365_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,114,191,192,194,195,196,197,198,201,202,203,217]) witness365 := by
  decide +kernel

def rows365_0 : PaidTree.Certified ledger witness365 :=
  PaidTree.certify check365_0

def face365 : Ticket ledger :=
  PaidTree.finishCover rows365_0 210647868246001790288129504228227022663794861799133583829964426752 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
