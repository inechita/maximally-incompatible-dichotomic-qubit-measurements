import QubitMeasurements.Seven.TenJoint1529AltLeftBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness225 : List (Row 7) := [(1,![-8663,-6053,-3020,5667,7111,-686,-7912]), (1,![3591,1259,7080,4744,-3852,5660,-778]), (1,![-3468,-232,-1958,4231,-3049,-6432,-182]), (1,![-87,-7855,6075,5240,-5027,-5109,6061])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![12,47,49,50,52,54,55,57,67,77,82,84,102,124,132]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

def face225 : Ticket ledger :=
  PaidTree.finishCover rows225_0 5465785523738200800073270426431987388416 (by decide +kernel)

def witness240 : List (Row 7) := [(1,![5049,6456,3865,-49,-1073,8772,-2330]), (1,![-7468,1158,-8072,2188,6880,-6,-9256]), (1,![4091,7304,-1456,-4327,-3478,-657,2596]), (1,![1410,1901,-4215,-8745,6276,4753,-1463])]

theorem check240_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,49,50,52,54,55,57,67,68,77,82,84,102,108,116,124,128,132]) witness240 := by
  decide +kernel

def rows240_0 : PaidTree.Certified ledger witness240 :=
  PaidTree.certify check240_0

def face240 : Ticket ledger :=
  PaidTree.finishCover rows240_0 5806151291927429479500576069402908192768 (by decide +kernel)

def witness227 : List (Row 7) := [(1,![-4266,2401,-7849,-1960,1488,-5958,-1497]), (1,![5381,-1683,1624,-7498,-2236,-2369,8295]), (1,![-6239,-9416,-523,3927,1471,-6636,1083]), (1,![3729,1649,5955,4949,-9518,-3851,5269])]

theorem check227_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,49,50,52,54,55,57,59,77,84,102,121]) witness227 := by
  decide +kernel

def rows227_0 : PaidTree.Certified ledger witness227 :=
  PaidTree.certify check227_0

def face227 : Ticket ledger :=
  PaidTree.finishCover rows227_0 2658461062191726588347317588211037184 (by decide +kernel)

def witness266 : List (Row 7) := [(1,![-4031,4929,-9323,-2027,4681,4217,-8844]), (1,![4709,4322,-3469,-6151,1306,7535,-242]), (1,![-2608,-6472,23,-4519,8417,4580,881]), (1,![-7399,-3887,1014,6133,2350,-2108,-4575])]

theorem check266_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,34,37,38,39,40,41,44,45,47,49,50,51,52,54,57,75]) witness266 := by
  decide +kernel

def rows266_0 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_0

theorem check266_1 :
    Thirteen.Loss.Test (select ledger ![80,85,103,108,116,118,134,166]) witness266 := by
  decide +kernel

def rows266_1 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_1

def face266 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows266_0 rows266_1) 93536104810956273966384372134292082485796479726592 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![-4259,-2807,1257,6845,-1295,-2594,-4084]), (1,![-5542,3865,-9820,-2877,3399,-4270,-5152]), (1,![-5905,-6235,151,6386,-945,-6379,-1241]), (1,![4033,6188,1396,2017,-9266,-5858,7431])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,49,50,51,52,54,55,57,75,85,103,108,128]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

def face229 : Ticket ledger :=
  PaidTree.finishCover rows229_0 340282701580735647121302877022560736256 (by decide +kernel)

def witness230 : List (Row 7) := [(1,![-2177,6051,-1713,3361,671,4115,-7590]), (1,![2569,-2274,8877,8044,-6057,1453,1605]), (1,![5908,7622,17,-1694,-7673,-3702,6022]), (1,![7330,-311,4272,-4594,1989,8199,1878])]

theorem check230_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,49,52,54,55,57,75,85,92,102,108,116,118]) witness230 := by
  decide +kernel

def rows230_0 : PaidTree.Certified ledger witness230 :=
  PaidTree.certify check230_0

def face230 : Ticket ledger :=
  PaidTree.finishCover rows230_0 415713342829329112431105972704924672 (by decide +kernel)

def witness231 : List (Row 7) := [(1,![6514,-3833,5334,-1749,-4052,-1284,9218]), (1,![4599,-929,7809,4490,-2108,7746,-1183]), (1,![113,-4038,-1186,-5626,8745,6040,-2346]), (1,![-6032,-8253,3024,6716,1626,-1360,-2848])]

theorem check231_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,49,52,54,55,57,75,85,92,102,108,116]) witness231 := by
  decide +kernel

def rows231_0 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_0

def face231 : Ticket ledger :=
  PaidTree.finishCover rows231_0 83406343883100144205294945123193856 (by decide +kernel)

def witness232 : List (Row 7) := [(1,![8697,7002,1174,-6051,-4016,2005,6093]), (1,![2228,346,4076,855,2910,9350,-4757]), (1,![519,4640,3007,7496,-7725,-2897,-145]), (1,![4372,-5413,8541,2538,-3963,387,6341])]

theorem check232_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,49,50,52,54,55,57,75,80,85,108,116,118]) witness232 := by
  decide +kernel

def rows232_0 : PaidTree.Certified ledger witness232 :=
  PaidTree.certify check232_0

def face232 : Ticket ledger :=
  PaidTree.finishCover rows232_0 415708267276376968192719415377155072 (by decide +kernel)

def witness234 : List (Row 7) := [(1,![-2635,-4146,4527,9061,-5137,-4579,1091]), (1,![4001,6657,2127,1970,-4356,3341,-892]), (1,![-8651,893,-7501,1497,5472,-2580,-8610]), (1,![-1480,-6137,4323,3428,4968,7823,-4885])]

theorem check234_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,49,50,52,54,55,57,80,85,103,108,118]) witness234 := by
  decide +kernel

def rows234_0 : PaidTree.Certified ledger witness234 :=
  PaidTree.certify check234_0

def face234 : Ticket ledger :=
  PaidTree.finishCover rows234_0 332641658744583773039721228061922304 (by decide +kernel)

def witness235 : List (Row 7) := [(1,![-5637,856,-9223,-3509,3485,-6277,-1752]), (1,![3262,-4838,3347,-2450,-3512,-4773,8798]), (1,![625,-2953,-1906,-7091,7710,5898,-1532]), (1,![-7562,-8193,-289,5602,4005,-1733,-4142])]

theorem check235_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,49,50,52,54,55,57,75,80,102,108,116,128]) witness235 := by
  decide +kernel

def rows235_0 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_0

def face235 : Ticket ledger :=
  PaidTree.finishCover rows235_0 340365773259832326750031312935297504256 (by decide +kernel)

def witness236 : List (Row 7) := [(1,![-3988,-7029,3865,8449,-3579,-5848,1456]), (1,![-4668,-91,-7814,-2843,1641,-7758,611]), (1,![-7181,388,-4748,3905,5469,1436,-9708]), (1,![-3275,-7101,-1203,-2296,7387,1880,-1799])]

theorem check236_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,49,50,52,54,55,57,67,77,80,102,108,116,128]) witness236 := by
  decide +kernel

def rows236_0 : PaidTree.Certified ledger witness236 :=
  PaidTree.certify check236_0

def face236 : Ticket ledger :=
  PaidTree.finishCover rows236_0 340365773259832440234400854396459045888 (by decide +kernel)

def witness237 : List (Row 7) := [(1,![7201,7203,-1639,-8051,-3521,-53,6151]), (1,![6672,-301,8412,1516,-2571,7937,1775]), (1,![63,6612,-1050,2767,-2795,1132,-3819]), (1,![1901,-2070,5043,5020,-8553,-5975,6664])]

theorem check237_0 :
    Thirteen.Loss.Test (select ledger ![10,12,47,49,50,52,54,55,57,67,77,80,102,103,108]) witness237 := by
  decide +kernel

def rows237_0 : PaidTree.Certified ledger witness237 :=
  PaidTree.certify check237_0

def face237 : Ticket ledger :=
  PaidTree.finishCover rows237_0 339730362221354805111734537294848 (by decide +kernel)

def witness238 : List (Row 7) := [(1,![-423,-367,-3003,-4933,4767,2576,-1473]), (1,![1056,-7451,7684,4842,-1473,2760,2303]), (1,![-9684,-6633,-4592,6542,3531,-6443,-6404]), (1,![-2217,-570,-3292,-3067,7913,6649,-7176])]

theorem check238_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,47,49,50,51,52,54,55,57,67,103,108,128]) witness238 := by
  decide +kernel

def rows238_0 : PaidTree.Certified ledger witness238 :=
  PaidTree.certify check238_0

def face238 : Ticket ledger :=
  PaidTree.finishCover rows238_0 340282701580696923863717298521484841984 (by decide +kernel)

def witness239 : List (Row 7) := [(1,![-8280,126,-8902,951,8168,210,-9336]), (1,![4266,3426,-2070,-9431,3913,5947,235]), (1,![2119,2039,4023,3107,420,8035,-3509]), (1,![-2955,-9169,517,-688,4217,-74,664])]

theorem check239_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,49,50,52,54,55,57,70,75,84,102,108,116,128]) witness239 := by
  decide +kernel

def rows239_0 : PaidTree.Certified ledger witness239 :=
  PaidTree.certify check239_0

def face239 : Ticket ledger :=
  PaidTree.finishCover rows239_0 340365773259850461817917153090329408512 (by decide +kernel)

def witness242 : List (Row 7) := [(1,![-4830,-6925,2332,7049,2004,-255,-4319]), (1,![-7546,-4368,-7943,-637,7344,-3234,-5412]), (1,![-4289,2009,-4291,3882,-843,-4441,-3958]), (1,![-1144,-5376,3611,5901,-6428,-8350,6031])]

theorem check242_0 :
    Thirteen.Loss.Test (select ledger ![12,14,49,50,51,52,54,55,57,67,68,84,108,116,128]) witness242 := by
  decide +kernel

def rows242_0 : PaidTree.Certified ledger witness242 :=
  PaidTree.certify check242_0

def face242 : Ticket ledger :=
  PaidTree.finishCover rows242_0 340365768189248022388200172997786488832 (by decide +kernel)

def witness243 : List (Row 7) := [(1,![-6482,-4651,-7608,-3663,6853,-4748,-2022]), (1,![-7112,-145,-3462,7433,1362,-3037,-6288]), (1,![-1752,1018,-2070,-698,7115,8166,-7306]), (1,![2076,8791,-5083,-5552,732,1237,-1728])]

theorem check243_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,49,50,52,54,55,57,67,84,102,108,128]) witness243 := by
  decide +kernel

def rows243_0 : PaidTree.Certified ledger witness243 :=
  PaidTree.certify check243_0

def face243 : Ticket ledger :=
  PaidTree.finishCover rows243_0 340282696510113865763911134064165286912 (by decide +kernel)

def witness252 : List (Row 7) := [(1,![3099,9853,-5200,-1632,-4494,-417,-3986]), (1,![-7576,171,-7703,-2573,6114,-1461,-7454]), (1,![5248,1267,3589,-1475,-1683,4025,1755]), (1,![2330,1122,-850,-9408,6291,9026,-5045])]

theorem check252_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,57,137,140,141,142,143,144,145,146,147,149,150]) witness252 := by
  decide +kernel

def rows252_0 : PaidTree.Certified ledger witness252 :=
  PaidTree.certify check252_0

def face252 : Ticket ledger :=
  PaidTree.finishCover rows252_0 2496463890232385148398947712087696219475833856 (by decide +kernel)

def witness254 : List (Row 7) := [(1,![-5160,-1367,-3820,-2435,5919,781,-5290]), (1,![-7752,314,-6909,1258,2485,-5349,-4583]), (1,![-3175,-9845,6069,3735,4186,7,4492]), (1,![-1784,-1040,906,8861,-6423,-8412,5551])]

theorem check254_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,57,137,138,141,142,143,144,145,146,147,148,149]) witness254 := by
  decide +kernel

def rows254_0 : PaidTree.Certified ledger witness254 :=
  PaidTree.certify check254_0

def face254 : Ticket ledger :=
  PaidTree.finishCover rows254_0 1424982773271734114645473748206544475243172864 (by decide +kernel)

def witness255 : List (Row 7) := [(1,![-2809,-9239,6901,5129,3289,-613,6000]), (1,![-9300,-1767,-5918,-545,5343,-2962,-5781]), (1,![-1125,-1266,1052,6827,-4799,-6001,5340]), (1,![2081,-3146,4028,-5174,6130,7404,-1430])]

theorem check255_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,137,138,139,141,142,143,144,145,146,147,148,149]) witness255 := by
  decide +kernel

def rows255_0 : PaidTree.Certified ledger witness255 :=
  PaidTree.certify check255_0

def face255 : Ticket ledger :=
  PaidTree.finishCover rows255_0 1425679671559188196618646739258449548464378880 (by decide +kernel)

def witness256 : List (Row 7) := [(1,![1192,2935,-829,2821,-7267,-7054,1776]), (1,![4451,9486,-7988,-6205,-2825,4433,-4467]), (1,![4233,-55,4586,2536,-6259,-1849,4940]), (1,![-7800,1171,-3801,6862,-111,-5210,-7243])]

theorem check256_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,57,151,152,153,155,156,157,158,160,161,162]) witness256 := by
  decide +kernel

def rows256_0 : PaidTree.Certified ledger witness256 :=
  PaidTree.certify check256_0

def face256 : Ticket ledger :=
  PaidTree.finishCover rows256_0 10935571821513064608668587097922175850152680518656 (by decide +kernel)

def witness257 : List (Row 7) := [(1,![9937,3605,2385,-6252,-4637,6576,6366]), (1,![-864,2276,-5620,-7615,6340,4701,-4771]), (1,![395,-6478,6017,1037,2976,2384,4879]), (1,![585,-6311,5148,-1354,5425,5380,3589])]

theorem check257_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,57,151,152,153,155,156,157,159,160,161,162,165]) witness257 := by
  decide +kernel

def rows257_0 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_0

def face257 : Ticket ledger :=
  PaidTree.finishCover rows257_0 58068999625434683720737422953022303234056505021440 (by decide +kernel)

def witness261 : List (Row 7) := [(1,![853,3206,-3267,-3351,1871,4001,-2710]), (1,![5289,2839,5676,4669,-9571,493,3492]), (1,![-3466,-8956,6216,5010,2073,-2909,2988]), (1,![-7699,1198,-4296,6469,-758,-8676,-8457])]

theorem check261_0 :
    Thirteen.Loss.Test (select ledger ![10,12,14,57,151,152,154,155,156,157,159,160,161,162,163,164,165]) witness261 := by
  decide +kernel

def rows261_0 : PaidTree.Certified ledger witness261 :=
  PaidTree.certify check261_0

def face261 : Ticket ledger :=
  PaidTree.finishCover rows261_0 93156456902918001436674325225968691666889948025856 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![6912,7585,-217,-3315,-7857,1907,1862]), (1,![5841,1931,1855,-8906,3427,9807,2729]), (1,![-2817,-207,-2885,-443,3622,-147,-3151]), (1,![-3186,6219,-9390,-3078,3658,386,-8896])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,57,151,152,155,156,157,159,160,162,163,165]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

def face259 : Ticket ledger :=
  PaidTree.finishCover rows259_0 66826591467878453550911065661564405390901038314496 (by decide +kernel)

def witness260 : List (Row 7) := [(1,![5780,-3671,6519,-2959,-697,4463,7999]), (1,![-4174,-8039,2901,784,4599,-4986,3106]), (1,![-6972,-4067,-630,3570,4830,-1719,-4527]), (1,![-727,-2310,6976,8824,-7417,-7228,2420])]

theorem check260_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,57,151,152,154,155,156,157,158,160,161,162]) witness260 := by
  decide +kernel

def rows260_0 : PaidTree.Certified ledger witness260 :=
  PaidTree.certify check260_0

def face260 : Ticket ledger :=
  PaidTree.finishCover rows260_0 10946989803054712287717053385677771811243742491648 (by decide +kernel)

def witness263 : List (Row 7) := [(1,![4933,8412,-1193,-2483,-3505,5615,-1630]), (1,![-1597,5225,-5909,-893,834,-1014,-5022]), (1,![1707,-140,6176,7439,-8793,-5040,3575]), (1,![8378,1376,5049,-6139,-3110,6483,7702])]

theorem check263_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,57,151,154,155,156,157,159,160,162,163,164]) witness263 := by
  decide +kernel

def rows263_0 : PaidTree.Certified ledger witness263 :=
  PaidTree.certify check263_0

def face263 : Ticket ledger :=
  PaidTree.finishCover rows263_0 43459692242896478378224807769737271018042710586368 (by decide +kernel)

def witness264 : List (Row 7) := [(1,![4991,-708,1494,-5499,1032,3458,3616]), (1,![4890,-4241,7628,974,-4513,-4715,9272]), (1,![1793,-623,-1209,-6717,5933,7963,-963]), (1,![-6924,-9006,6173,4866,6584,1546,89])]

theorem check264_0 :
    Thirteen.Loss.Test (select ledger ![10,12,13,14,34,35,37,38,39,40,41,43,45,57,134,166]) witness264 := by
  decide +kernel

def rows264_0 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_0

def face264 : Ticket ledger :=
  PaidTree.finishCover rows264_0 93536104810955858247975890955498232297093536445440 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
