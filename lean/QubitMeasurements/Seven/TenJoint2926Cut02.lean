import QubitMeasurements.Seven.TenJoint2926Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness142 : List (Row 7) := [(1,![5878,8780,3995,-4290,-333,8680,-9059]), (1,![-2682,3407,2736,-6031,-5059,-1180,-3125]), (1,![-5259,-2956,-5825,-1438,7072,3172,-1434]), (1,![-5528,1591,-6525,-6566,4924,3628,-2465])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![3,5,8,9,10,11,12,13,14,15,16,17,22,30,66,77]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

def face142 : Ticket ledger :=
  PaidTree.finishCover rows142_0 151189514428124563242792 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![6909,-1405,4714,8018,-4790,-3555,568]), (1,![-2780,-7585,-2969,5769,-764,-6417,6994]), (1,![365,-904,-2641,1366,-1969,-5950,6641]), (1,![6661,6296,7871,-717,-8518,-3276,-2572])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,8,10,11,12,13,14,15,16,17,22,30,66,77]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 151189514428124563242284 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![1530,4565,-3878,-4553,-3242,-7478,8074]), (1,![9334,6815,5872,1801,-5621,701,-3755]), (1,![2226,-4134,3544,8276,-5680,-6323,2561]), (1,![2355,3948,-6154,-2736,5060,1892,3756])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,8,10,11,12,13,14,15,16,17,30,67,69,77,87]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 154894358507887312465296702 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![4551,4257,1554,-700,-1625,7116,-3598]), (1,![-6376,-7719,1919,2778,4152,-3128,-2908]), (1,![-2542,180,-9028,-2224,8638,5305,4100]), (1,![-5670,4714,-3518,-9317,-2337,3378,-7858])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,9,10,11,12,13,14,15,30,69,82]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 4836293574268876478283599 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![-6489,-3907,-4151,-498,1606,-6098,4943]), (1,![-5826,-3338,-4489,-541,7451,4226,-2421]), (1,![4684,-7164,1011,9384,4091,-3938,7928]), (1,![1403,4716,-7846,-3372,5013,5424,2611])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,11,12,13,14,15,16,30,69,82,88]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

def face148 : Ticket ledger :=
  PaidTree.finishCover rows148_0 314321303395613945203128655 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![9,3910,1811,-4216,-4961,7,-2747]), (1,![-7075,-7285,-1696,77,6278,596,-5382]), (1,![6673,-973,7518,8405,4547,8579,-7836]), (1,![2316,5536,-6105,-3394,3904,5100,1427])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,8,9,11,12,13,14,15,16,17,24,30,31,34,40,62,73]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

theorem check275_1 :
    Thirteen.Loss.Test (select ledger ![91,103]) witness275 := by
  decide +kernel

def rows275_1 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_1

def face275 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows275_0 rows275_1) 10143680691353750625401071467315 (by decide +kernel)

def witness278 : List (Row 7) := [(1,![-4834,-6491,7915,542,3881,1787,-8161]), (1,![7067,1930,5609,6411,-588,1419,4266]), (1,![-4365,1777,-2418,-6773,-9194,-7413,2370]), (1,![-2755,-7138,93,3562,-75,-6310,3092])]

theorem check278_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,12,13,14,15,30,31,32,34,40,62,72]) witness278 := by
  decide +kernel

def rows278_0 : PaidTree.Certified ledger witness278 :=
  PaidTree.certify check278_0

theorem check278_1 :
    Thirteen.Loss.Test (select ledger ![73,89,91,103]) witness278 := by
  decide +kernel

def rows278_1 : PaidTree.Certified ledger witness278 :=
  PaidTree.certify check278_1

def face278 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows278_0 rows278_1) 10144299666095759798412444236787 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![2903,1153,5767,1786,-28,4697,-2899]), (1,![-6800,-5239,-5444,-1429,2869,-6976,1771]), (1,![4723,7438,-4183,-3121,-9378,-1587,4857]), (1,![4734,-3953,4414,9206,-1889,-5172,8023])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,10,11,12,13,14,15,24,30,31,43,75,83,89]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 628679205131478927340011379 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![4729,4761,-3848,308,-2470,-1304,5313]), (1,![-5657,1685,-3734,-7004,7885,4188,-5607]), (1,![4988,-1716,8082,6371,-5424,1619,-1110]), (1,![4552,8456,2425,-3196,-1503,8838,-6249])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,11,12,13,14,15,16,17,22,24,30,31,32,37]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

theorem check156_1 :
    Thirteen.Loss.Test (select ledger ![73]) witness156 := by
  decide +kernel

def rows156_1 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_1

def face156 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows156_0 rows156_1) 9444732965884266807154 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![2641,-3392,5260,6370,7139,7397,-9005]), (1,![-8583,-5593,-6314,-2945,4487,-4220,1443]), (1,![-4336,-4662,-2332,467,5198,-382,-1512]), (1,![711,-5953,5196,7107,-1360,-5223,3808])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,8,9,11,12,13,14,15,17,18,24,31,73]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 9444732965741455145779 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![-7318,-7117,3411,537,6018,462,-4785]), (1,![156,5592,3657,-5868,-249,8453,-8735]), (1,![-3651,-3551,4698,302,-7550,-5192,-482]), (1,![-5749,2331,-7272,-8072,2586,-1156,-727])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,11,12,13,14,15,17,18,24,31,73]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 9444732965741455145842 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![-2237,-3258,4153,651,4727,3166,-6211]), (1,![6515,-1211,8250,7506,3658,5626,-576]), (1,![-7244,-6232,-3553,-1690,8008,-2301,-2915]), (1,![195,-7002,1425,6350,323,-7278,7249])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,10,11,12,13,14,15,30,32,73,89]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 618979464375655882108764019 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![8787,1701,6297,4217,-5477,17,1337]), (1,![-2861,-7353,3278,5006,6474,2209,-2463]), (1,![-1642,-4164,-6156,2817,4114,-5584,6973]), (1,![-3446,5067,-3416,-7013,3336,7994,-6594])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,10,11,12,13,14,15,16,22,24,30,31,32,37,43]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

theorem check161_1 :
    Thirteen.Loss.Test (select ledger ![73,75,83]) witness161 := by
  decide +kernel

def rows161_1 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_1

def face161 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows161_0 rows161_1) 9718630221754670919056755 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![-1526,-2022,-814,773,-3568,-7213,6953]), (1,![7577,-1588,8922,7746,-723,4022,-5129]), (1,![-6205,-6427,-4205,1355,9269,2218,-1354]), (1,![1308,7215,-1421,-6126,-888,5180,-4846])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,8,10,11,12,13,14,15,16,17,30,31,32,69,73,85]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

def face158 : Ticket ledger :=
  PaidTree.finishCover rows158_0 38695661256444239103130931 (by decide +kernel)

def witness160 : List (Row 7) := [(1,![9720,6886,-5956,1567,2074,4476,4643]), (1,![-1206,-333,-868,-874,8235,6632,-4395]), (1,![2001,388,-7412,1703,-538,-5687,7394]), (1,![162,-7231,2968,9688,5249,-1900,2103])]

theorem check160_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,11,12,13,14,15,16,17,24,43,75,83,89]) witness160 := by
  decide +kernel

def rows160_0 : PaidTree.Certified ledger witness160 :=
  PaidTree.certify check160_0

def face160 : Ticket ledger :=
  PaidTree.finishCover rows160_0 628679205131478924118981491 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![3095,-727,-3513,4500,1512,-4960,8068]), (1,![-6012,-4786,5975,-686,-6021,-6554,-4187]), (1,![-6087,-8387,-115,3911,7767,195,-1927]), (1,![-4146,2486,-7205,-7997,-1049,-5690,3691])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,9,11,12,13,14,15,16,17,24,31,34,46,66,68]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

theorem check164_1 :
    Thirteen.Loss.Test (select ledger ![72,81,94,117]) witness164 := by
  decide +kernel

def rows164_1 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_1

def face164 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows164_0 rows164_1) 166153519282578055619724271195257751 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![8430,8273,1260,-495,-2894,5741,-740]), (1,![3650,-3518,4929,6735,-3027,-4211,4139]), (1,![62,2767,-8607,-2660,1026,-3714,9069]), (1,![-3945,3389,-85,-6876,-9021,-5956,-174])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,8,9,11,12,13,14,15,16,17,24,30,31,68,81,94]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 19809458775353218839326489363 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![4019,3905,-7302,-34,-968,-3372,8240]), (1,![5426,4395,6635,837,-7640,301,-433]), (1,![-5482,4544,-1328,-9771,-5417,-273,-4309]), (1,![-4929,-6689,919,1945,-3364,-9403,3647])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,9,11,12,13,14,15,16,17,24,46,68,81,91,92,94]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 27237099011065570854244186961 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![-4746,-6024,-1088,1733,-1422,-9772,4044]), (1,![-7305,349,3067,-7944,-3875,732,-8104]), (1,![-96,4942,-8889,-5529,1173,-1215,4101]), (1,![4905,6255,3217,-1815,-9030,-1566,1057])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,8,9,11,12,13,14,15,16,17,18,22,24,31,46,68,81]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

theorem check172_1 :
    Thirteen.Loss.Test (select ledger ![82,94,95]) witness172 := by
  decide +kernel

def rows172_1 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_1

def face172 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows172_0 rows172_1) 59428375735763916520472181589 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![-9524,-3283,-574,-5915,2521,-210,-5708]), (1,![1672,-1487,-382,3224,8132,5750,-772]), (1,![-2384,-8369,136,6511,2307,-7942,5097]), (1,![-877,-4114,9973,3491,-4707,1943,-6388])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,9,11,12,13,14,15,16,17,18,22,24,31,34,41,46]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

theorem check170_1 :
    Thirteen.Loss.Test (select ledger ![68,72,91]) witness170 := by
  decide +kernel

def rows170_1 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_1

def face170 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows170_0 rows170_1) 2475885096085221185912568662 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![-2775,-9043,1491,7377,5948,-4943,2837]), (1,![-8865,-2686,2309,-4982,822,1813,-7906]), (1,![-2092,2457,-8270,-4541,7957,2693,1117]), (1,![-3048,-2221,-4901,-302,773,-8061,5307])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,9,11,12,13,14,15,19,24,68,81,82,91]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 2483133928636353504216677206 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![-6847,-6916,2710,1291,-1845,-6907,-129]), (1,![-5361,2165,419,-6408,2430,6814,-8831]), (1,![-4416,2616,-9102,-6100,4414,-1166,2358]), (1,![-2200,-6372,-3096,4474,8436,-2110,4050])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![1,2,6,8,9,11,12,13,14,15,17,19,24,68,81,82,91]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

def face175 : Ticket ledger :=
  PaidTree.finishCover rows175_0 2483133928636353504216808262 (by decide +kernel)

def witness176 : List (Row 7) := [(1,![-4452,3665,-7687,-7788,3655,2629,-1783]), (1,![7936,8925,2075,-2876,-4795,6745,-1907]), (1,![4139,-1322,-5617,5025,2356,-5504,9627]), (1,![93,2268,2236,-2400,-7621,-4151,633])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,8,9,11,12,13,14,15,17,31,46,81,91,92]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

def face176 : Ticket ledger :=
  PaidTree.finishCover rows176_0 7430058087351581278636014421 (by decide +kernel)

def witness179 : List (Row 7) := [(1,![1585,453,136,899,6289,7625,-3837]), (1,![1127,-3284,-6886,3931,6645,-3783,8792]), (1,![-5375,-9322,1695,3964,2391,-5209,639]), (1,![8203,-1446,7048,8247,-3247,-634,2745])]

theorem check179_0 :
    Thirteen.Loss.Test (select ledger ![2,6,8,9,11,12,13,14,15,17,30,41,46,68,81,93]) witness179 := by
  decide +kernel

def rows179_0 : PaidTree.Certified ledger witness179 :=
  PaidTree.certify check179_0

def face179 : Ticket ledger :=
  PaidTree.finishCover rows179_0 9905938461070249205736602436 (by decide +kernel)

def witness180 : List (Row 7) := [(1,![-7245,-5806,-691,-2394,-3807,-9351,1139]), (1,![3635,3917,6155,289,-8666,10,-2116]), (1,![-3404,-3794,6686,-294,-546,3480,-9031]), (1,![-4760,6042,-4111,-9698,-3175,640,-3556])]

theorem check180_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,8,9,11,12,13,14,15,17,30,41,46,81,93]) witness180 := by
  decide +kernel

def rows180_0 : PaidTree.Certified ledger witness180 :=
  PaidTree.certify check180_0

def face180 : Ticket ledger :=
  PaidTree.finishCover rows180_0 9905938165922344026383776596 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![4736,2351,-3579,2205,-1784,-5505,8381]), (1,![-4887,-272,1724,-4355,-5472,-4458,-4151]), (1,![-5165,-9253,-1028,3919,7265,-6765,3380]), (1,![5193,-2956,9117,7796,-3750,2002,-1031])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,9,10,11,12,13,14,18,23,24,30,84,96,97]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 237703830355906846848526352215 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![-1256,3708,-8917,-4723,4121,1520,4853]), (1,![-2004,5388,-2262,-7027,-512,9157,-6738]), (1,![-8995,-3558,-1228,-3876,328,-3573,-4498]), (1,![3669,6672,3721,-3642,-9090,1021,-3283])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,8,9,10,11,12,13,14,15,18,20,23,24,30,31,97,98]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 475368975085586025564511469383 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![2033,7126,-7282,-5267,3986,5059,2269]), (1,![7283,6161,6202,437,-8776,4875,-4077]), (1,![6391,-2686,1439,8452,-1713,-6918,8697]), (1,![1357,1984,-2516,-753,2006,1651,1598])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![1,2,6,8,9,11,12,13,14,18,20,24,30,84,96,97]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

def face187 : Ticket ledger :=
  PaidTree.finishCover rows187_0 237703830355906846848519011142 (by decide +kernel)

def witness191 : List (Row 7) := [(1,![169,1224,2611,-1309,-9020,-5616,577]), (1,![2612,3972,-9479,-1995,1663,-4655,8023]), (1,![-4600,-9001,1811,5956,3700,-6637,1660]), (1,![8483,1292,89,7668,1466,1646,5702])]

theorem check191_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,9,11,12,13,14,15,18,20,21,24,31,98]) witness191 := by
  decide +kernel

def rows191_0 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_0

def face191 : Ticket ledger :=
  PaidTree.finishCover rows191_0 316912650057057350376343534419 (by decide +kernel)

def witness192 : List (Row 7) := [(1,![3471,5768,-3162,-2766,-2147,3908,1491]), (1,![-8397,-6741,-2235,-1350,9035,-2261,-3532]), (1,![3971,-4588,3801,9333,1947,-4590,6182]), (1,![-1279,438,-8398,-1840,3150,-7649,6860])]

theorem check192_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,9,11,12,13,14,15,18,24,30,31,98]) witness192 := by
  decide +kernel

def rows192_0 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_0

def face192 : Ticket ledger :=
  PaidTree.finishCover rows192_0 316912650057057350377414130515 (by decide +kernel)

def witness194 : List (Row 7) := [(1,![-6688,-5040,5046,-369,4357,3982,-7731]), (1,![4449,-265,-5976,4469,8903,3252,4753]), (1,![5404,6904,1069,-3017,-1215,8332,-3891]), (1,![-2497,5180,-6135,-8411,478,2027,-1567])]

theorem check194_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,8,9,11,12,13,14,15,16,18,20,21,24,31]) witness194 := by
  decide +kernel

def rows194_0 : PaidTree.Certified ledger witness194 :=
  PaidTree.certify check194_0

def face194 : Ticket ledger :=
  PaidTree.finishCover rows194_0 2167798595 (by decide +kernel)

def witness196 : List (Row 7) := [(1,![-3953,-5738,-6456,2129,7761,-2279,6319]), (1,![-6008,3742,-6449,-8952,1507,1317,-878]), (1,![188,-3831,2771,3910,5635,8013,-7018]), (1,![6942,6193,-3002,68,2388,5369,3163])]

theorem check196_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,11,12,13,14,15,16,17,18,24,30,31,85]) witness196 := by
  decide +kernel

def rows196_0 : PaidTree.Certified ledger witness196 :=
  PaidTree.certify check196_0

def face196 : Ticket ledger :=
  PaidTree.finishCover rows196_0 38685626227668136829122839 (by decide +kernel)

def witness197 : List (Row 7) := [(1,![-1469,-5334,-5271,3626,6981,-2428,6039]), (1,![-5575,757,-2286,-5965,-6545,-9461,3041]), (1,![-7816,-6668,3172,-1105,901,14,-7246]), (1,![-2374,5145,-7543,-7072,2752,2134,1320])]

theorem check197_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,11,12,13,14,15,16,17,18,21,31,34,46,61,62,66]) witness197 := by
  decide +kernel

def rows197_0 : PaidTree.Certified ledger witness197 :=
  PaidTree.certify check197_0

theorem check197_1 :
    Thirteen.Loss.Test (select ledger ![85,105]) witness197 := by
  decide +kernel

def rows197_1 : PaidTree.Certified ledger witness197 :=
  PaidTree.certify check197_1

def face197 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows197_0 rows197_1) 40564857893010273091738646608151 (by decide +kernel)

def witness198 : List (Row 7) := [(1,![4456,8786,-1108,-4726,-1703,5240,-2604]), (1,![871,-1311,2617,1922,4876,8316,-6304]), (1,![-8377,1834,-3760,-8462,1573,1726,-4338]), (1,![-3024,-4204,-8816,1525,8414,-576,5885])]

theorem check198_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,8,10,11,12,13,14,15,16,17,18,22,30,68,69,82,85,86]) witness198 := by
  decide +kernel

def rows198_0 : PaidTree.Certified ledger witness198 :=
  PaidTree.certify check198_0

theorem check198_1 :
    Thirteen.Loss.Test (select ledger ![95]) witness198 := by
  decide +kernel

def rows198_1 : PaidTree.Certified ledger witness198 :=
  PaidTree.certify check198_1

def face198 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows198_0 rows198_1) 39734974724537347253379530005 (by decide +kernel)

def witness199 : List (Row 7) := [(1,![-6112,-4990,-6352,298,6847,-5127,4224]), (1,![171,-7756,6834,8077,-1424,-5375,1000]), (1,![-7409,-2730,3261,-3080,2407,5837,-8647]), (1,![2770,-2729,-1511,5015,6728,3273,2520])]

theorem check199_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,10,11,12,13,14,15,16,22,46,82,85]) witness199 := by
  decide +kernel

def rows199_0 : PaidTree.Certified ledger witness199 :=
  PaidTree.certify check199_0

def face199 : Ticket ledger :=
  PaidTree.finishCover rows199_0 43521329506197019037924631 (by decide +kernel)

def witness200 : List (Row 7) := [(1,![4813,-5080,5758,9727,1230,1279,682]), (1,![5741,7163,2712,-1315,-5923,3223,-1652]), (1,![-5556,-3866,7342,-1725,-2133,3040,-9743]), (1,![3601,2813,-2356,814,7669,8871,-1361])]

theorem check200_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,8,11,12,13,14,15,16,17,18,22,46,82,85]) witness200 := by
  decide +kernel

def rows200_0 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_0

def face200 : Ticket ledger :=
  PaidTree.finishCover rows200_0 43521329506197019038316822 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![3875,4918,2948,-2767,-8034,-1666,-712]), (1,![7475,6638,-2659,-2193,-567,2971,1420]), (1,![4559,-2283,9054,5548,-5789,28,-3148]), (1,![2879,-5148,-1491,7531,-1258,-9400,9356])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,8,10,11,12,13,14,15,16,17,18,22,68,69,82,85,91]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

def face201 : Ticket ledger :=
  PaidTree.finishCover rows201_0 2519402293520602738150866198 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![979,-7740,6413,8500,3963,3068,-2800]), (1,![-2201,-579,-3980,-665,8499,8236,-3538]), (1,![1626,-4012,4768,5086,-95,-281,-607]), (1,![9562,4853,-4497,1144,-3427,-4738,8883])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,8,10,11,12,13,14,15,16,22,32,69,82,85]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

def face203 : Ticket ledger :=
  PaidTree.finishCover rows203_0 43521919801937013294366003 (by decide +kernel)

def witness204 : List (Row 7) := [(1,![-1843,-7292,4853,6375,3257,1448,-2692]), (1,![355,-5602,-2354,6293,-1262,-8925,9435]), (1,![-7550,-1457,927,-4312,-2710,-3647,-1521]), (1,![6269,3621,8359,999,-8965,-2124,-1028])]

theorem check204_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,8,10,11,12,13,14,15,16,17,22,32,69,82,85]) witness204 := by
  decide +kernel

def rows204_0 : PaidTree.Certified ledger witness204 :=
  PaidTree.certify check204_0

def face204 : Ticket ledger :=
  PaidTree.finishCover rows204_0 43521919801937013294497073 (by decide +kernel)

def witness205 : List (Row 7) := [(1,![-5213,-6146,690,3394,6922,2864,-2917]), (1,![6417,4626,6281,-861,-3705,5655,-5825]), (1,![3900,-6196,4885,9316,-5177,-7713,5480]), (1,![-4050,-1547,6014,-959,-3392,513,-5241])]

theorem check205_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,8,10,11,12,13,14,15,16,17,22,32,69,82,85]) witness205 := by
  decide +kernel

def rows205_0 : PaidTree.Certified ledger witness205 :=
  PaidTree.certify check205_0

def face205 : Ticket ledger :=
  PaidTree.finishCover rows205_0 43521919801937013294497074 (by decide +kernel)

def witness206 : List (Row 7) := [(1,![-2930,-856,7857,-2011,-4439,1051,-5667]), (1,![8179,6910,-5646,-156,-5001,-1440,6550]), (1,![3336,-4456,2057,9221,5536,1325,2278]), (1,![3653,5623,-1458,-3296,4960,9748,-4443])]

theorem check206_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,11,12,13,14,15,16,17,22,24,32]) witness206 := by
  decide +kernel

def rows206_0 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_0

def face206 : Ticket ledger :=
  PaidTree.finishCover rows206_0 4316199283 (by decide +kernel)

def witness207 : List (Row 7) := [(1,![2264,-6159,6890,8483,3856,3898,-3444]), (1,![7239,6793,-417,16,-4014,459,2940]), (1,![-602,3138,2422,-3771,2215,7608,-7942]), (1,![-6485,-2456,6816,-3712,-8004,-5164,-4046])]

theorem check207_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,8,11,12,13,14,15,16,17,22,31,32,37]) witness207 := by
  decide +kernel

def rows207_0 : PaidTree.Certified ledger witness207 :=
  PaidTree.certify check207_0

def face207 : Ticket ledger :=
  PaidTree.finishCover rows207_0 143885859123 (by decide +kernel)

def witness208 : List (Row 7) := [(1,![8450,-944,7557,6991,-5871,-3763,2369]), (1,![-4808,-9240,-6028,5684,3315,-6743,8527]), (1,![2001,-2484,-2452,3925,5618,3584,77]), (1,![-1187,-2741,717,1841,4791,5245,-4653])]

theorem check208_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,8,10,11,12,13,14,15,16,17,22,30,66,69,84,86,99]) witness208 := by
  decide +kernel

def rows208_0 : PaidTree.Certified ledger witness208 :=
  PaidTree.certify check208_0

def face208 : Ticket ledger :=
  PaidTree.finishCover rows208_0 633922014843766657736950152497 (by decide +kernel)

def witness210 : List (Row 7) := [(1,![-2342,1928,-6559,-4007,3632,-1424,5641]), (1,![-5179,-2008,-7209,-3690,6245,1620,3949]), (1,![4535,-4544,-2228,8297,758,-1163,2402]), (1,![-6711,-8372,-19,-5,6869,9693,-6838])]

theorem check210_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,8,10,11,12,13,14,15,16,22,30,66,84,99]) witness210 := by
  decide +kernel

def rows210_0 : PaidTree.Certified ledger witness210 :=
  PaidTree.certify check210_0

def face210 : Ticket ledger :=
  PaidTree.finishCover rows210_0 633844643001015511111063174452 (by decide +kernel)

def witness211 : List (Row 7) := [(1,![-9146,-6231,-5828,-655,7511,-411,1947]), (1,![-1156,7718,-7072,-9535,5274,4582,-534]), (1,![1397,-860,-2912,2048,-3908,-8489,8548]), (1,![3561,829,-2673,1962,-453,-2590,4715])]

theorem check211_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,8,10,11,12,13,14,15,16,17,22,30,69,87]) witness211 := by
  decide +kernel

def rows211_0 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_0

def face211 : Ticket ledger :=
  PaidTree.finishCover rows211_0 154743095206482894146239794 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![-6219,-359,-7540,-5684,4130,-2996,5023]), (1,![231,7447,-519,-7998,1325,7297,-5816]), (1,![-4827,-5300,5762,1090,-2500,48,-5709]), (1,![6158,4034,3106,1583,-8654,-6142,2882])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,8,10,11,12,13,14,15,16,17,22,30,69,87,91]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

def face212 : Ticket ledger :=
  PaidTree.finishCover rows212_0 2630623173777243443944488214 (by decide +kernel)

def witness213 : List (Row 7) := [(1,![6066,2415,6882,3357,-6993,-1851,-745]), (1,![-5831,-8495,3124,2505,-880,-5456,-1548]), (1,![5099,-4644,2829,9015,6743,7072,-2062]), (1,![1778,622,-5902,1072,2194,-4093,9631])]

theorem check213_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,8,11,12,13,14,15,16,17,30,68,69,100]) witness213 := by
  decide +kernel

def rows213_0 : PaidTree.Certified ledger witness213 :=
  PaidTree.certify check213_0

def face213 : Ticket ledger :=
  PaidTree.finishCover rows213_0 1267650601113673117035835685143 (by decide +kernel)

def witness254 : List (Row 7) := [(1,![-34,6066,905,-4307,-5353,-5,-1580]), (1,![-1580,2312,194,-3233,2384,7129,-6973]), (1,![-61,-6355,9906,4420,-7594,-6078,-2732]), (1,![-9872,-4175,-992,-7171,-2821,-3494,-6432])]

theorem check254_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,8,9,11,12,13,14,15,16,17,30,34,57,71,72,85]) witness254 := by
  decide +kernel

def rows254_0 : PaidTree.Certified ledger witness254 :=
  PaidTree.certify check254_0

theorem check254_1 :
    Thirteen.Loss.Test (select ledger ![102,103,107,113,116]) witness254 := by
  decide +kernel

def rows254_1 : PaidTree.Certified ledger witness254 :=
  PaidTree.certify check254_1

def face254 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows254_0 rows254_1) 93638814576351559351266116762860494 (by decide +kernel)

def witness217 : List (Row 7) := [(1,![3852,8671,570,-4713,-5543,-117,2870]), (1,![-2359,-2276,-1714,-152,3694,3709,-3553]), (1,![8357,2660,-1228,5779,6974,9265,2464]), (1,![-3118,3539,-9757,-6659,2636,-599,8545])]

theorem check217_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,7,8,9,11,12,13,14,15,16,30,31,34,66,102,105]) witness217 := by
  decide +kernel

def rows217_0 : PaidTree.Certified ledger witness217 :=
  PaidTree.certify check217_0

def face217 : Ticket ledger :=
  PaidTree.finishCover rows217_0 45635421608290045430196554824590 (by decide +kernel)

def witness218 : List (Row 7) := [(1,![-8124,-5243,3169,-2748,-1739,-1691,-8146]), (1,![2784,-6984,3552,8608,4242,-34,1748]), (1,![-253,-4230,5906,3484,-8051,-8741,1761]), (1,![-5101,-2414,-6511,-2487,3743,-4542,5229])]

theorem check218_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,8,9,11,12,13,14,15,16,30,34,69,77,85,102,107]) witness218 := by
  decide +kernel

def rows218_0 : PaidTree.Certified ledger witness218 :=
  PaidTree.certify check218_0

def face218 : Ticket ledger :=
  PaidTree.finishCover rows218_0 167329918067458531927904019938126 (by decide +kernel)

def witness219 : List (Row 7) := [(1,![-7218,-4220,3674,-3321,-6326,-8243,-3630]), (1,![-2333,4080,3776,-4522,-4287,2510,-8169]), (1,![2991,5995,1226,-1242,-6444,-4959,4150]), (1,![-5784,5439,-8407,-8180,101,-1047,1680])]

theorem check219_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,11,12,13,14,15,16,30,34,37,66,69,71,102,105]) witness219 := by
  decide +kernel

def rows219_0 : PaidTree.Certified ledger witness219 :=
  PaidTree.certify check219_0

theorem check219_1 :
    Thirteen.Loss.Test (select ledger ![108]) witness219 := by
  decide +kernel

def rows219_1 : PaidTree.Certified ledger witness219 :=
  PaidTree.certify check219_1

def face219 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows219_0 rows219_1) 370153975269668251265281395128655 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
