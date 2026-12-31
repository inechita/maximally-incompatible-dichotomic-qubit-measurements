import QubitMeasurements.Seven.TenJoint152Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness297 : List (Row 7) := [(1,![2680,5205,-223,-4353,-6664,-7060,1659]), (1,![-8687,-3760,-374,-1934,5101,4478,-7377]), (1,![1702,7093,-9931,3189,2203,-3536,-5488]), (1,![3797,-2899,-1057,8192,4969,4190,3559])]

theorem check297_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,10,11,14,19,72,74,161,162]) witness297 := by
  decide +kernel

def rows297_0 : PaidTree.Certified ledger witness297 :=
  PaidTree.certify check297_0

def face297 : Ticket ledger :=
  PaidTree.finishCover rows297_0 8769009823985417509222109019909530532283821870239 (by decide +kernel)

def witness298 : List (Row 7) := [(1,![-3830,7321,-8827,-1067,1156,-5691,-6955]), (1,![-3067,-2150,-3875,4535,6770,5455,-4024]), (1,![-1826,2723,2600,-8526,-4881,-1855,-2122]), (1,![8517,5858,-507,2354,-5383,-5863,5557])]

theorem check298_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,10,11,12,14,19,72,74,161,162]) witness298 := by
  decide +kernel

def rows298_0 : PaidTree.Certified ledger witness298 :=
  PaidTree.certify check298_0

def face298 : Ticket ledger :=
  PaidTree.finishCover rows298_0 8769009823985417509222109019909530532283821874366 (by decide +kernel)

def witness299 : List (Row 7) := [(1,![-3392,2092,-5501,1772,4938,688,-7870]), (1,![-8591,-272,2913,-9010,-4558,-2521,-3923]), (1,![-494,-5365,6823,-1639,-1346,3739,3575]), (1,![-3796,-8169,3830,3599,7280,8896,-3139])]

theorem check299_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,11,14,24,69,72,161,162]) witness299 := by
  decide +kernel

def rows299_0 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_0

def face299 : Ticket ledger :=
  PaidTree.finishCover rows299_0 8769009823985417509222109001610360411163962919071 (by decide +kernel)

def witness300 : List (Row 7) := [(1,![-4083,-8357,9397,-3142,-854,3949,2633]), (1,![5884,3767,776,-1753,-7638,-4148,8943]), (1,![-1590,-276,1524,-3139,-2778,-1637,1083]), (1,![-6791,3982,-2954,-8784,-5760,-8031,-3446])]

theorem check300_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,11,14,15,24,25,61,67,69,72,161,162]) witness300 := by
  decide +kernel

def rows300_0 : PaidTree.Certified ledger witness300 :=
  PaidTree.certify check300_0

def face300 : Ticket ledger :=
  PaidTree.finishCover rows300_0 8769009823985417509222109001760240206762886613147 (by decide +kernel)

def witness301 : List (Row 7) := [(1,![-5269,2697,-711,-8036,-7481,-9298,502]), (1,![-386,-7604,9715,-2911,-3302,2946,6262]), (1,![-6849,-3715,2215,-4974,1209,1151,-6167]), (1,![-5014,-4589,-402,1473,5625,1875,-4740])]

theorem check301_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,11,14,15,24,69,72,161,162]) witness301 := by
  decide +kernel

def rows301_0 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_0

def face301 : Ticket ledger :=
  PaidTree.finishCover rows301_0 8769009823985417509222109001610360411163962951837 (by decide +kernel)

def witness313 : List (Row 7) := [(1,![-2767,7984,-8663,2169,1957,-4568,-4249]), (1,![4672,1576,4170,-1917,-3810,1649,3175]), (1,![3273,-5271,-204,9016,7573,8412,-899]), (1,![-7730,-2439,-2736,-3207,4925,2368,-8427])]

theorem check313_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,11,12,14,19,20,24,25,67,72,78,161,162]) witness313 := by
  decide +kernel

def rows313_0 : PaidTree.Certified ledger witness313 :=
  PaidTree.certify check313_0

def face313 : Ticket ledger :=
  PaidTree.finishCover rows313_0 8769009823985417509222109303399093457052262488510 (by decide +kernel)

def witness302 : List (Row 7) := [(1,![4092,4581,2125,-3258,-8821,-4934,7826]), (1,![-6235,-2397,-223,-4629,51,-2786,-3798]), (1,![-5196,5890,-6945,-4014,-1781,-8085,-4442]), (1,![-4163,-6208,6868,-7198,-4356,-1576,2138])]

theorem check302_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,7,11,14,15,19,24,72,78,161,162]) witness302 := by
  decide +kernel

def rows302_0 : PaidTree.Certified ledger witness302 :=
  PaidTree.certify check302_0

def face302 : Ticket ledger :=
  PaidTree.finishCover rows302_0 8769009823985417509222109303251519504462551500956 (by decide +kernel)

def witness317 : List (Row 7) := [(1,![-4183,-8637,6052,-3581,3038,5797,-5764]), (1,![1112,-4861,-967,7945,8393,6096,-3174]), (1,![-2182,-1293,2784,-4898,-1767,545,-2092]), (1,![8744,259,7393,151,-4143,5376,7231])]

theorem check317_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,11,14,15,19,20,24,78,161,162]) witness317 := by
  decide +kernel

def rows317_0 : PaidTree.Certified ledger witness317 :=
  PaidTree.certify check317_0

def face317 : Ticket ledger :=
  PaidTree.finishCover rows317_0 8769009823985417509222109298529153021592907336190 (by decide +kernel)

def witness304 : List (Row 7) := [(1,![4759,-5714,4384,5332,2844,5952,4435]), (1,![-468,5894,-7884,1788,1880,-3012,-4007]), (1,![2292,-1456,-4162,8010,8337,6661,-3785]), (1,![-8476,-5517,1123,-2042,4340,3333,-7064])]

theorem check304_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,11,14,20,25,61,67,72,161,162,165]) witness304 := by
  decide +kernel

def rows304_0 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_0

def face304 : Ticket ledger :=
  PaidTree.finishCover rows304_0 55537062218574310891740023648091001025394006575294 (by decide +kernel)

def witness305 : List (Row 7) := [(1,![5670,4315,-6783,8064,5894,2167,-958]), (1,![7686,-131,5605,583,-3215,5157,6857]), (1,![2656,3439,-816,-777,-5203,-5310,6556]), (1,![-1301,8337,-4679,-5831,-5274,-6362,-3008])]

theorem check305_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,11,14,15,25,61,67,72,161,162]) witness305 := by
  decide +kernel

def rows305_0 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_0

def face305 : Ticket ledger :=
  PaidTree.finishCover rows305_0 8769009823985417509222109001169944396404164184214 (by decide +kernel)

def witness306 : List (Row 7) := [(1,![-1730,-802,-2142,1670,3862,1366,-3938]), (1,![3266,-8404,8455,2452,1965,7961,3674]), (1,![-9123,-5080,2945,-8175,-2341,-3699,-3686]), (1,![1753,1699,3901,-4932,-8701,-4587,7574])]

theorem check306_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,11,14,15,25,61,67,72,161,162,165]) witness306 := by
  decide +kernel

def rows306_0 : PaidTree.Certified ledger witness306 :=
  PaidTree.certify check306_0

def face306 : Ticket ledger :=
  PaidTree.finishCover rows306_0 55537062218574310891740023648091001025394005559484 (by decide +kernel)

def witness307 : List (Row 7) := [(1,![-6101,6399,-7482,-4795,-2356,-8583,-4442]), (1,![4198,4857,1313,-3978,-4691,395,1747]), (1,![-1049,-847,-3675,4952,8281,5100,-8644]), (1,![-6634,-5891,5361,-6052,-1955,-347,-1568])]

theorem check307_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,11,14,15,20,72,161,162,165]) witness307 := by
  decide +kernel

def rows307_0 : PaidTree.Certified ledger witness307 :=
  PaidTree.certify check307_0

def face307 : Ticket ledger :=
  PaidTree.finishCover rows307_0 55537062218574310891740023647941121229795082946734 (by decide +kernel)

def witness308 : List (Row 7) := [(1,![4957,-6883,8112,6052,3462,7441,5078]), (1,![7782,2984,-918,5619,-825,753,5684]), (1,![-2149,-4636,198,4270,8997,6603,-6112]), (1,![3196,4710,-5768,3677,2520,661,-2124])]

theorem check308_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,11,14,15,20,72,161,162,165]) witness308 := by
  decide +kernel

def rows308_0 : PaidTree.Certified ledger witness308 :=
  PaidTree.certify check308_0

def face308 : Ticket ledger :=
  PaidTree.finishCover rows308_0 55537062218574310891740023647941121229795082946746 (by decide +kernel)

def witness311 : List (Row 7) := [(1,![713,7083,-3551,-6790,-7826,-7348,2249]), (1,![-9782,-2554,-3922,-4936,5408,-974,-9655]), (1,![-1318,-2608,4458,-5155,-1538,1098,459]), (1,![1423,-6040,7218,1708,2662,6619,1209])]

theorem check311_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,12,14,15,78,161,162]) witness311 := by
  decide +kernel

def rows311_0 : PaidTree.Certified ledger witness311 :=
  PaidTree.certify check311_0

def face311 : Ticket ledger :=
  PaidTree.finishCover rows311_0 8769009823985417509222109298529153021592888990202 (by decide +kernel)

def witness312 : List (Row 7) := [(1,![4354,-3434,8969,-3239,-3556,4638,6370]), (1,![-5445,1525,-2574,-7513,-3462,-7654,-689]), (1,![-3951,-5524,3538,-3538,-419,-1206,1662]), (1,![5979,7439,617,-4525,-8669,-4295,7494])]

theorem check312_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,11,12,14,15,78,161,162]) witness312 := by
  decide +kernel

def rows312_0 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_0

def face312 : Ticket ledger :=
  PaidTree.finishCover rows312_0 8769009823985417509222109298529153021592888990190 (by decide +kernel)

def witness314 : List (Row 7) := [(1,![3195,-6321,5713,1920,1735,7027,1659]), (1,![-8829,-5016,-5182,244,8030,1639,-9852]), (1,![267,5355,-6190,4205,760,-4202,313]), (1,![-3423,2484,1469,-8862,-5648,-5499,-218])]

theorem check314_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,11,12,14,20,78,161,162]) witness314 := by
  decide +kernel

def rows314_0 : PaidTree.Certified ledger witness314 :=
  PaidTree.certify check314_0

def face314 : Ticket ledger :=
  PaidTree.finishCover rows314_0 8769009823985417509222109298529153021592890006014 (by decide +kernel)

def witness315 : List (Row 7) := [(1,![-8800,-6076,791,-6818,456,-2664,-5371]), (1,![-2364,3287,-7258,3782,7393,1421,-8086]), (1,![290,-210,-3046,4831,5064,1985,-2368]), (1,![-4104,7225,-6113,-3978,-4411,-9322,-342])]

theorem check315_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,8,11,14,15,67,72,78,161,162]) witness315 := by
  decide +kernel

def rows315_0 : PaidTree.Certified ledger witness315 :=
  PaidTree.certify check315_0

def face315 : Ticket ledger :=
  PaidTree.finishCover rows315_0 8769009823985417509222109303399093457052210612668 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
