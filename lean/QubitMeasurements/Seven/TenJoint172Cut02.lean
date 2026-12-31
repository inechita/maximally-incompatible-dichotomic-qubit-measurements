import QubitMeasurements.Seven.TenJoint172Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness109 : List (Row 7) := [(1,![2424,1661,6268,-2491,1537,7152,-4896]), (1,![3807,1969,-6124,6067,8835,5840,-4293]), (1,![6956,-4427,4599,7418,2359,3067,7098]), (1,![-5587,-8588,-1427,1393,3740,-2305,-2684])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,12,13,15,16,17,18,19,20,21,35,37,40]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

theorem check109_1 :
    Thirteen.Loss.Test (select ledger ![50,52]) witness109 := by
  decide +kernel

def rows109_1 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_1

def face109 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows109_0 rows109_1) 5630770848709884 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![5500,789,6878,1493,35,5583,2824]), (1,![5146,8564,-6628,286,1797,4634,-3506]), (1,![2851,4299,-2955,250,-5505,-3950,8627]), (1,![5925,-2744,-76,9880,8152,5633,2299])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,11,12,13,15,16,17,18,19,20,21,23,25,35,37,40]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

theorem check120_1 :
    Thirteen.Loss.Test (select ledger ![42,44,47,55,56]) witness120 := by
  decide +kernel

def rows120_1 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_1

def face120 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows120_0 rows120_1) 108250390134241524 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![3658,-1554,5514,-636,-2474,2707,5347]), (1,![12,9778,-7004,-2603,-4486,-6914,2806]), (1,![6888,1388,-4528,8249,8474,6427,-2980]), (1,![-6257,167,-141,-4975,-1389,-1878,-7391])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,12,13,15,16,17,18,19,20,21,23,25,35,37,47]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

theorem check116_1 :
    Thirteen.Loss.Test (select ledger ![55,56]) witness116 := by
  decide +kernel

def rows116_1 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_1

def face116 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows116_0 rows116_1) 108227300390056188 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![3900,8587,-9514,648,-712,-1443,1058]), (1,![6245,2520,-763,4009,4904,8720,-2219]), (1,![-335,-4459,-2927,6409,8419,3693,-4956]), (1,![6757,-72,550,6512,2133,2868,8329])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,12,13,15,16,17,18,19,20,21,23,25,35,37,42]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

theorem check118_1 :
    Thirteen.Loss.Test (select ledger ![51,56]) witness118 := by
  decide +kernel

def rows118_1 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_1

def face118 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows118_0 rows118_1) 74313963742933244 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![4671,-2566,1516,5753,6041,6591,-475]), (1,![-5500,3994,-6808,-5174,831,-604,-9407]), (1,![3239,218,-7017,6308,7921,4931,-3226]), (1,![-6117,-8798,1449,561,210,-5644,929])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,11,12,13,15,16,17,18,19,20,21,35,37,44,47]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

theorem check122_1 :
    Thirteen.Loss.Test (select ledger ![53,55]) witness122 := by
  decide +kernel

def rows122_1 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_1

def face122 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows122_0 rows122_1) 45194497750972668 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![1639,-5399,9873,-2433,-1402,5141,-310]), (1,![-6393,-4474,-1026,-1882,3567,127,-8959]), (1,![-843,7127,-733,-5527,-3441,-240,-3674]), (1,![7464,133,-954,7744,8570,8572,-2474])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,12,13,15,16,17,18,19,20,21,23,25,35,37]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

theorem check125_1 :
    Thirteen.Loss.Test (select ledger ![40,55,59,61]) witness125 := by
  decide +kernel

def rows125_1 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_1

def face125 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows125_0 rows125_1) 2918333829892519164 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![-452,1329,1375,-2185,-6476,-5892,7359]), (1,![-1320,-4345,-3637,4325,3283,-2364,1612]), (1,![-8185,-3899,4806,-7030,-6592,-6441,288]), (1,![-5572,8008,-7859,-5204,-1954,-4265,-6568])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,12,13,15,16,17,18,19,20,21,35,37,40,55,58]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

theorem check130_1 :
    Thirteen.Loss.Test (select ledger ![59,61]) witness130 := by
  decide +kernel

def rows130_1 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_1

def face130 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows130_0 rows130_1) 3206564206002286844 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![-360,-5404,-4961,6753,4520,-2344,3246]), (1,![5568,2211,5745,959,-3074,2661,6185]), (1,![-6943,-331,-1077,-6745,-8070,-9175,2932]), (1,![-4543,-8110,6419,-2821,2231,1797,-6526])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,13,15,16,17,18,19,20,21,23,25,29,35]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

theorem check135_1 :
    Thirteen.Loss.Test (select ledger ![37,42,46,62]) witness135 := by
  decide +kernel

def rows135_1 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_1

def face135 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows135_0 rows135_1) 4611760957599755516 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![-5643,-6853,670,-1357,4541,974,-7132]), (1,![-3908,-1656,5609,-6429,-8354,-5151,3124]), (1,![-2286,6768,-68,-7497,-2758,1273,-6264]), (1,![6902,2114,8250,773,1402,8419,-354])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,13,15,16,17,18,19,20,21,28,35,37,40]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

theorem check140_1 :
    Thirteen.Loss.Test (select ledger ![42,58,62]) witness140 := by
  decide +kernel

def rows140_1 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_1

def face140 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows140_0 rows140_1) 4899922064208538876 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![-5648,5307,-1726,-7955,-3270,-1820,-7125]), (1,![460,4025,2506,-4173,-8805,-4687,6791]), (1,![7432,3592,5307,841,1913,8643,-1469]), (1,![3555,6536,-7909,4310,2846,-50,970])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,13,15,16,17,18,19,20,21,28,35,37,40,49,58]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

theorem check141_1 :
    Thirteen.Loss.Test (select ledger ![60,62]) witness141 := by
  decide +kernel

def rows141_1 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_1

def face141 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows141_0 rows141_1) 6053402120722292988 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![2374,-360,2166,938,-4529,-3257,9764]), (1,![-7562,-594,4190,-9678,-8084,-5433,-1650]), (1,![-4162,-9216,1914,2143,3306,-788,-1293]), (1,![4454,-3816,8606,917,1773,7696,-492])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,13,15,16,17,18,19,20,21,23,25,28,35,37,49]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

theorem check142_1 :
    Thirteen.Loss.Test (select ledger ![60,62]) witness142 := by
  decide +kernel

def rows142_1 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_1

def face142 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows142_0 rows142_1) 5765170645100896508 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![6206,-3149,7653,5067,3297,9462,4713]), (1,![-682,-632,-1505,3356,5535,1189,-5084]), (1,![-2800,-1124,-2678,2141,5423,-680,-7184]), (1,![-7292,-9402,5655,-7646,-5391,-2927,-555])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,23,25]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

theorem check155_1 :
    Thirteen.Loss.Test (select ledger ![32,34,35,50]) witness155 := by
  decide +kernel

def rows155_1 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_1

def face155 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows155_0 rows155_1) 1125955787554281 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![-3742,4,-6930,1055,3505,-2838,-5820]), (1,![5392,6516,916,397,-4225,500,8127]), (1,![-4551,4424,-4700,-6558,-6075,-8114,172]), (1,![-6015,-6161,5387,-7462,-5738,-5084,161])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,23,25,32]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

theorem check149_1 :
    Thirteen.Loss.Test (select ledger ![40,50]) witness149 := by
  decide +kernel

def rows149_1 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_1

def face149 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows149_0 rows149_1) 1127003759574504 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![8095,6992,169,3768,-433,4869,6666]), (1,![1522,-3419,7486,-959,-3023,2160,5214]), (1,![4141,3223,-3731,6092,7645,5480,-4978]), (1,![-3871,5386,-5476,-6910,-5676,-6448,-1889])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,23,25,32,34]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

theorem check150_1 :
    Thirteen.Loss.Test (select ledger ![35,43]) witness150 := by
  decide +kernel

def rows150_1 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_1

def face150 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows150_0 rows150_1) 8851973733856 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-3380,3402,-3685,-6605,-3609,-3312,-5300]), (1,![8453,2717,5066,4180,1170,7781,5346]), (1,![-1830,-8248,6004,3472,5285,2730,-2506]), (1,![-3708,-3606,4969,-5179,-7593,-4584,6084])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,10,11,12,13,15,16,17,18,19,20,21,23,25,32,34]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

theorem check151_1 :
    Thirteen.Loss.Test (select ledger ![35,43]) witness151 := by
  decide +kernel

def rows151_1 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_1

def face151 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows151_0 rows151_1) 8851973717476 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![8434,4628,2286,3752,-801,4670,7674]), (1,![1187,-4734,7887,-242,-1718,2001,4055]), (1,![3698,-6914,4158,7959,7503,6789,-273]), (1,![-3709,-2890,3907,-4743,-6332,-5299,4956])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,10,12,13,14,15,16,17,18,19,20,21,23,25,32,34]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

theorem check152_1 :
    Thirteen.Loss.Test (select ledger ![40,43]) witness152 := by
  decide +kernel

def rows152_1 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_1

def face152 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows152_0 rows152_1) 9917125621220 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![-8413,-7678,2237,-2860,335,-4727,-4272]), (1,![1120,4801,-5112,-969,-188,67,-2263]), (1,![338,-272,-4738,5175,8451,5020,-7551]), (1,![5275,-4231,6811,8005,5330,7241,4426])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,23,25,26,32]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

theorem check153_1 :
    Thirteen.Loss.Test (select ledger ![34,54]) witness153 := by
  decide +kernel

def rows153_1 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_1

def face153 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows153_0 rows153_1) 18014420097563108 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![1320,-7740,7817,2160,2782,6873,-148]), (1,![-4482,-2378,5122,-7941,-6612,-4472,999]), (1,![8267,2823,2842,4274,-30,4464,6888]), (1,![3130,5142,2136,-3740,-6966,-3581,7177])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19,20,21,22]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

theorem check157_1 :
    Thirteen.Loss.Test (select ledger ![23,64,67,70]) witness157 := by
  decide +kernel

def rows157_1 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_1

def face157 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows157_0 rows157_1) 1346612317380814042109 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![-5307,-1451,-2178,-6983,-4242,-7920,-2365]), (1,![-5686,-9071,6605,-4129,2168,5220,-1392]), (1,![695,-3758,5986,-5616,-7711,-2990,6296]), (1,![-6245,-1215,-3973,-1624,4222,-1031,-7267])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,12,13,14,15,16,17,18,19,20,21,22,23]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

theorem check161_1 :
    Thirteen.Loss.Test (select ledger ![34,70]) witness161 := by
  decide +kernel

def rows161_1 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_1

def face161 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows161_0 rows161_1) 1180591620734607946745 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![390,-3062,4861,318,1505,4367,2092]), (1,![-7229,-8846,5034,-9828,-5157,-6403,526]), (1,![-3364,2119,-6709,-1599,441,-5041,-5512]), (1,![6021,2805,2450,-603,-8422,-3808,8059])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

theorem check162_1 :
    Thirteen.Loss.Test (select ledger ![23,34,64,68]) witness162 := by
  decide +kernel

def rows162_1 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_1

def face162 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows162_0 rows162_1) 313594649270259022842 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![370,-5359,5325,4865,3127,1727,3133]), (1,![9446,5189,953,4598,-298,4266,7983]), (1,![2798,5683,-7764,2177,3105,5277,-2813]), (1,![1672,3470,3231,-7102,-8971,-7139,4304])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

theorem check163_1 :
    Thirteen.Loss.Test (select ledger ![22,64,67]) witness163 := by
  decide +kernel

def rows163_1 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_1

def face163 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows163_0 rows163_1) 166020696663394352126 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![2508,-3663,8798,-2281,-6514,-5097,8213]), (1,![7855,3457,232,8713,4877,7666,5343]), (1,![-359,-586,1844,-3352,-3817,-3512,1273]), (1,![5644,8618,-4373,-2760,-4380,-1703,1535])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22,34]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

theorem check164_1 :
    Thirteen.Loss.Test (select ledger ![66,68]) witness164 := by
  decide +kernel

def rows164_1 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_1

def face164 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows164_0 rows164_1) 368934881491379288570 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![6582,5548,-4941,5929,3209,3845,3043]), (1,![-7368,-3188,887,-6359,-4043,-7054,-2985]), (1,![-1530,-594,-6071,3506,7318,3047,-8945]), (1,![-184,-7661,6159,3478,4449,5114,-1340])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,23,68]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

theorem check168_1 :
    Thirteen.Loss.Test (select ledger ![69,71]) witness168 := by
  decide +kernel

def rows168_1 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_1

def face168 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows168_0 rows168_1) 3246626956972897859834 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
