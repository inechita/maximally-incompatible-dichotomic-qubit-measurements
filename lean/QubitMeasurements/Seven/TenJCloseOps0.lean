import QubitMeasurements.Seven.TenJLastCut00
import QubitMeasurements.Seven.TenJCloseCut1
import QubitMeasurements.Seven.TenJCloseCut7
import QubitMeasurements.Seven.TenJCloseCut13
import QubitMeasurements.Seven.TenJCloseCut19
import QubitMeasurements.Seven.TenJCloseCut25
import QubitMeasurements.Seven.TenJCloseCut31
import QubitMeasurements.Seven.TenJLastRule00
import QubitMeasurements.Seven.TenJCloseRule1
import QubitMeasurements.Seven.TenJCloseRule5
import QubitMeasurements.Seven.TenJCloseRule9

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector0 : Fin 12 → Fin 579 := ![17,18,12,21,4,5,6,7,8,9,10,11]

def test0 : PaidTree.Plan ledger 12 :=
  (.fork r39 9 7 (.fork r9 7 3 (.fork r7 11 0 (.fork r6 8 3 (.endCut face433) (.fork r25 9 2 (.fork r24 3 2 (.fork r23 9 3 (.fork r4 10 5 (.fork r21 11 3 (.fork r20 9 3 (.fork r3 10 5 (.endCut face64) (.endCut face74)) (.endCut face212)) (.endCut face212)) (.fork r22 11 2 (.endCut face74) (.endCut face74))) (.endCut face212)) (.fork r4 10 5 (.endCut face72) (.endCut face281))) (.fork r4 10 5 (.endCut face77) (.endCut face281)))) (.fork r30 11 3 (.fork r6 8 3 (.endCut face433) (.fork r25 9 2 (.fork r24 3 2 (.fork r28 11 3 (.fork r23 9 3 (.fork r4 10 5 (.fork r27 3 0 (.endCut face212) (.fork r20 9 3 (.fork r3 10 5 (.fork r26 11 3 (.endCut face64) (.endCut face212)) (.endCut face74)) (.endCut face212))) (.endCut face74)) (.endCut face212)) (.endCut face285)) (.fork r4 10 5 (.endCut face326) (.endCut face281))) (.fork r4 10 5 (.endCut face326) (.endCut face281)))) (.fork r29 3 2 (.endCut face285) (.endCut face285)))) (.fork r7 11 0 (.endCut face288) (.endCut face285))) (.fork r38 9 2 (.fork r7 11 0 (.fork r6 8 3 (.endCut face433) (.fork r34 9 2 (.fork r25 7 2 (.fork r33 9 5 (.fork r24 3 2 (.fork r23 7 3 (.fork r4 10 5 (.fork r21 11 3 (.fork r32 9 3 (.fork r20 7 3 (.fork r31 9 3 (.fork r3 10 5 (.endCut face64) (.endCut face74)) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face74)) (.endCut face212)) (.fork r4 10 5 (.endCut face72) (.endCut face74))) (.endCut face74)) (.fork r4 10 5 (.endCut face77) (.endCut face281))) (.fork r4 10 5 (.endCut face77) (.endCut face281)))) (.fork r30 11 3 (.fork r6 8 3 (.endCut face433) (.fork r34 9 2 (.fork r25 7 2 (.fork r24 3 2 (.fork r36 9 3 (.fork r28 11 3 (.fork r23 7 3 (.fork r4 10 5 (.fork r27 3 0 (.endCut face89) (.fork r35 9 5 (.fork r20 7 3 (.fork r31 9 3 (.fork r3 10 5 (.fork r26 11 3 (.endCut face64) (.endCut face212)) (.endCut face74)) (.endCut face212)) (.endCut face212)) (.endCut face74))) (.endCut face74)) (.endCut face89)) (.fork r29 11 2 (.endCut face89) (.endCut face18))) (.fork r29 11 2 (.endCut face89) (.endCut face18))) (.fork r4 10 5 (.endCut face326) (.endCut face281))) (.fork r4 10 5 (.endCut face326) (.endCut face281))) (.fork r4 10 5 (.endCut face97) (.endCut face281)))) (.fork r37 11 2 (.fork r34 9 2 (.fork r29 3 2 (.endCut face89) (.endCut face18)) (.endCut face18)) (.endCut face18)))) (.fork r8 11 10 (.fork r4 10 5 (.fork r3 10 5 (.fork r6 8 3 (.endCut face433) (.endCut face108)) (.endCut face281)) (.endCut face281)) (.fork r7 11 0 (.fork r6 8 3 (.endCut face433) (.endCut face108)) (.endCut face1)))))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 12 → Fin 579 := ![17,20,12,19,4,5,6,36,8,53,10,30]

def test1 : PaidTree.Plan ledger 12 :=
  (.fork r64 11 3 (.fork r0 6 1 (.endCut face33) (.fork r57 8 3 (.endCut face433) (.fork r6 8 1 (.endCut face433) (.fork r56 9 2 (.fork r55 11 0 (.fork r4 10 5 (.fork r45 9 5 (.fork r44 2 1 (.endCut face201) (.fork r43 6 3 (.endCut face33) (.fork r42 11 0 (.fork r40 9 1 (.endCut face115) (.endCut face116)) (.fork r41 3 2 (.endCut face185) (.endCut face201))))) (.endCut face444)) (.endCut face444)) (.fork r54 11 3 (.fork r44 2 1 (.endCut face303) (.fork r43 6 3 (.endCut face33) (.fork r4 10 5 (.fork r49 9 1 (.fork r47 11 1 (.fork r46 1 0 (.fork r41 3 2 (.endCut face185) (.endCut face303)) (.fork r41 3 2 (.endCut face185) (.endCut face303))) (.fork r41 3 2 (.endCut face127) (.endCut face303))) (.fork r41 3 2 (.fork r48 11 3 (.endCut face129) (.endCut face143)) (.endCut face303))) (.endCut face444)))) (.fork r44 2 1 (.endCut face303) (.fork r53 11 10 (.fork r4 10 5 (.fork r47 3 1 (.fork r49 9 1 (.fork r50 2 1 (.endCut face267) (.endCut face140)) (.endCut face143)) (.endCut face143)) (.endCut face444)) (.fork r52 11 1 (.fork r47 3 1 (.fork r49 9 1 (.fork r50 2 1 (.endCut face267) (.endCut face140)) (.endCut face143)) (.endCut face143)) (.fork r51 11 2 (.endCut face143) (.endCut face303))))))) (.endCut face286))))) (.fork r0 6 1 (.endCut face33) (.fork r63 11 0 (.fork r6 8 1 (.endCut face433) (.fork r44 2 1 (.fork r4 10 5 (.endCut face201) (.endCut face444)) (.fork r52 3 1 (.fork r4 10 5 (.fork r59 9 1 (.fork r58 11 1 (.fork r50 2 1 (.endCut face231) (.endCut face204)) (.endCut face209)) (.endCut face209)) (.endCut face444)) (.fork r55 3 0 (.endCut face209) (.fork r51 3 2 (.endCut face209) (.endCut face303)))))) (.fork r6 8 1 (.endCut face433) (.fork r62 11 2 (.fork r44 2 1 (.endCut face303) (.fork r59 9 1 (.fork r52 3 1 (.fork r4 10 5 (.fork r61 11 1 (.fork r60 1 0 (.endCut face209) (.fork r50 2 1 (.endCut face267) (.endCut face204))) (.endCut face209)) (.endCut face444)) (.fork r51 3 2 (.endCut face209) (.endCut face303))) (.fork r51 3 2 (.endCut face209) (.endCut face303)))) (.endCut face303))))))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector2 : Fin 12 → Fin 579 := ![17,20,12,19,4,5,6,53,8,34,10,30]

def test2 : PaidTree.Plan ledger 12 :=
  (.fork r83 9 3 (.fork r57 8 3 (.endCut face433) (.fork r0 6 1 (.endCut face33) (.fork r6 8 1 (.endCut face433) (.fork r80 11 3 (.fork r74 9 2 (.fork r73 9 5 (.fork r56 7 2 (.fork r72 11 0 (.fork r4 10 5 (.fork r66 9 2 (.fork r45 7 5 (.fork r43 6 3 (.endCut face33) (.fork r44 2 1 (.endCut face201) (.fork r41 3 2 (.fork r65 11 1 (.fork r50 2 1 (.endCut face231) (.endCut face177)) (.endCut face434)) (.endCut face201)))) (.endCut face444)) (.endCut face201)) (.endCut face444)) (.fork r43 6 3 (.endCut face33) (.fork r44 2 1 (.endCut face303) (.fork r71 11 2 (.fork r70 9 1 (.fork r4 10 5 (.fork r49 7 1 (.fork r67 11 1 (.fork r41 3 2 (.endCut face185) (.endCut face303)) (.fork r41 3 2 (.endCut face435) (.endCut face303))) (.fork r41 3 2 (.fork r68 7 3 (.endCut face435) (.endCut face209)) (.endCut face303))) (.endCut face444)) (.fork r41 3 2 (.fork r69 9 3 (.fork r68 7 3 (.endCut face435) (.endCut face209)) (.endCut face209)) (.endCut face303))) (.endCut face303))))) (.endCut face286)) (.endCut face444)) (.endCut face286)) (.fork r44 2 1 (.fork r4 10 5 (.endCut face201) (.endCut face281)) (.fork r79 11 1 (.fork r78 9 1 (.fork r77 3 1 (.fork r4 10 5 (.fork r59 7 1 (.fork r76 9 1 (.fork r75 11 1 (.fork r50 2 1 (.endCut face231) (.endCut face204)) (.endCut face209)) (.endCut face209)) (.endCut face209)) (.endCut face444)) (.fork r72 3 0 (.endCut face209) (.fork r71 3 2 (.endCut face209) (.endCut face303)))) (.fork r72 3 0 (.fork r74 9 2 (.endCut face209) (.endCut face286)) (.fork r71 3 2 (.fork r74 9 2 (.endCut face209) (.endCut face303)) (.endCut face303)))) (.fork r63 11 0 (.fork r72 3 0 (.fork r74 9 2 (.endCut face209) (.endCut face286)) (.fork r71 3 2 (.fork r74 9 2 (.endCut face209) (.endCut face303)) (.endCut face303))) (.fork r71 3 2 (.fork r62 11 2 (.fork r74 9 2 (.endCut face209) (.endCut face303)) (.endCut face303)) (.endCut face303))))))))) (.fork r0 6 1 (.endCut face33) (.fork r6 8 1 (.endCut face433) (.fork r25 9 2 (.fork r74 3 2 (.fork r63 11 0 (.fork r44 2 1 (.fork r4 10 5 (.endCut face201) (.endCut face281)) (.fork r23 9 1 (.fork r4 10 5 (.fork r82 3 1 (.fork r59 7 1 (.fork r58 11 1 (.fork r20 9 1 (.fork r81 5 3 (.endCut face74) (.fork r50 2 1 (.endCut face231) (.endCut face204))) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face444)) (.endCut face212))) (.fork r44 2 1 (.endCut face303) (.fork r79 11 1 (.fork r23 9 1 (.fork r82 3 1 (.fork r4 10 5 (.fork r59 7 1 (.fork r60 1 0 (.endCut face212) (.fork r20 9 1 (.fork r81 5 3 (.endCut face74) (.fork r50 2 1 (.endCut face267) (.endCut face284))) (.endCut face212))) (.endCut face212)) (.endCut face444)) (.endCut face212)) (.endCut face212)) (.fork r62 11 2 (.endCut face212) (.endCut face303))))) (.fork r4 10 5 (.endCut face201) (.endCut face281))) (.fork r4 10 5 (.endCut face201) (.endCut face281))))))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 12 → Fin 579 := ![17,20,12,30,4,5,6,31,8,34,10,11]

def test3 : PaidTree.Plan ledger 12 :=
  (.fork r93 11 7 (.fork r14 7 6 (.fork r0 6 1 (.endCut face33) (.fork r6 8 1 (.endCut face433) (.fork r25 9 2 (.fork r63 3 0 (.fork r44 2 1 (.fork r4 10 5 (.endCut face201) (.endCut face281)) (.fork r23 9 1 (.fork r4 10 5 (.fork r85 11 1 (.fork r58 3 1 (.fork r20 9 1 (.fork r3 10 5 (.endCut face283) (.endCut face74)) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face444)) (.endCut face212))) (.fork r44 2 1 (.endCut face303) (.fork r79 3 1 (.fork r23 9 1 (.fork r4 10 5 (.fork r50 2 1 (.endCut face267) (.fork r87 1 0 (.endCut face284) (.fork r86 9 1 (.endCut face284) (.endCut face284)))) (.endCut face444)) (.endCut face212)) (.fork r88 7 3 (.endCut face273) (.endCut face212))))) (.fork r4 10 5 (.endCut face201) (.endCut face281))))) (.endCut face33)) (.fork r7 11 0 (.fork r0 6 1 (.endCut face33) (.fork r6 8 1 (.endCut face433) (.fork r25 9 2 (.fork r63 3 0 (.fork r44 2 1 (.fork r4 10 5 (.endCut face201) (.endCut face281)) (.fork r23 9 1 (.fork r90 11 10 (.fork r4 10 5 (.fork r85 7 1 (.fork r58 3 1 (.fork r89 11 1 (.fork r20 9 1 (.fork r3 10 5 (.endCut face283) (.endCut face74)) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face444)) (.fork r21 11 1 (.fork r85 7 1 (.fork r58 3 1 (.fork r89 10 1 (.fork r20 9 1 (.endCut face283) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face212)) (.endCut face212))) (.endCut face212))) (.fork r44 2 1 (.endCut face303) (.fork r79 3 1 (.fork r23 9 1 (.fork r21 11 1 (.fork r4 10 5 (.fork r50 2 1 (.endCut face267) (.endCut face284)) (.endCut face444)) (.endCut face212)) (.endCut face212)) (.endCut face273)))) (.fork r4 10 5 (.endCut face201) (.endCut face281))))) (.fork r92 11 1 (.fork r0 6 1 (.endCut face33) (.fork r6 8 1 (.endCut face433) (.fork r25 9 2 (.fork r44 2 1 (.endCut face303) (.fork r91 11 1 (.fork r79 3 1 (.fork r23 9 1 (.fork r27 1 0 (.endCut face273) (.fork r4 10 5 (.fork r50 2 1 (.endCut face267) (.endCut face284)) (.endCut face444))) (.endCut face273)) (.endCut face273)) (.endCut face273))) (.endCut face303)))) (.fork r62 3 2 (.endCut face285) (.endCut face303)))))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector4 : Fin 12 → Fin 579 := ![19,20,12,3,4,5,6,36,8,108,10,30]

def test4 : PaidTree.Plan ledger 12 :=
  (.fork r64 11 0 (.fork r0 6 1 (.endCut face33) (.fork r122 9 0 (.fork r57 8 0 (.endCut face433) (.fork r106 9 5 (.fork r6 8 1 (.endCut face433) (.fork r105 9 5 (.fork r104 9 2 (.fork r51 11 2 (.fork r103 9 5 (.fork r44 2 1 (.endCut face303) (.fork r102 9 2 (.fork r101 3 2 (.fork r100 11 3 (.fork r4 10 5 (.fork r98 6 3 (.endCut face452) (.endCut face290)) (.endCut face444)) (.fork r99 11 0 (.fork r4 10 5 (.endCut face290) (.endCut face444)) (.fork r4 10 5 (.endCut face299) (.endCut face444)))) (.endCut face303)) (.endCut face303))) (.endCut face448)) (.endCut face303)) (.endCut face303)) (.endCut face444))) (.endCut face444))) (.fork r121 9 5 (.fork r120 5 0 (.endCut face444) (.fork r119 9 5 (.fork r6 8 1 (.endCut face433) (.fork r118 9 2 (.fork r117 5 0 (.endCut face444) (.fork r116 9 2 (.fork r115 2 0 (.endCut face303) (.fork r51 11 2 (.fork r114 9 5 (.fork r113 5 0 (.endCut face448) (.fork r4 10 5 (.fork r112 9 2 (.fork r111 2 0 (.endCut face303) (.fork r110 3 1 (.fork r44 2 1 (.endCut face303) (.fork r108 11 2 (.fork r107 3 2 (.endCut face299) (.endCut face303)) (.endCut face303))) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r108 11 2 (.fork r109 2 1 (.endCut face303) (.endCut face300)) (.endCut face303))) (.endCut face303)))) (.endCut face303)) (.endCut face448))) (.endCut face448)) (.endCut face303))) (.endCut face303))) (.endCut face303))) (.endCut face444))) (.endCut face444)))) (.fork r0 6 1 (.endCut face33) (.fork r121 9 5 (.fork r62 11 2 (.fork r119 9 5 (.fork r118 9 2 (.fork r6 8 1 (.endCut face147) (.fork r116 9 2 (.fork r126 11 2 (.fork r125 2 0 (.endCut face303) (.fork r114 9 5 (.fork r4 10 5 (.fork r112 9 2 (.fork r110 3 1 (.fork r44 2 1 (.endCut face303) (.fork r107 3 2 (.endCut face299) (.endCut face303))) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r124 2 0 (.endCut face303) (.fork r123 11 7 (.fork r109 2 1 (.endCut face303) (.endCut face300)) (.fork r109 2 1 (.endCut face303) (.endCut face300))))) (.endCut face303))) (.endCut face303)) (.endCut face448)) (.endCut face448))) (.endCut face303)) (.endCut face303))) (.endCut face303)) (.endCut face301)) (.endCut face303)) (.endCut face301))))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 12 → Fin 579 := ![19,108,12,3,4,5,6,36,8,107,10,54]

def test5 : PaidTree.Plan ledger 12 :=
  (.fork r122 1 0 (.fork r140 9 0 (.fork r120 5 1 (.endCut face444) (.fork r130 9 5 (.fork r57 8 0 (.endCut face433) (.fork r117 5 1 (.endCut face444) (.fork r129 9 5 (.fork r115 2 1 (.endCut face303) (.fork r51 11 2 (.fork r128 9 2 (.fork r113 5 1 (.endCut face448) (.fork r127 9 5 (.fork r111 2 1 (.endCut face303) (.fork r101 3 2 (.fork r100 11 3 (.fork r98 6 3 (.endCut face452) (.fork r4 10 5 (.endCut face290) (.endCut face444))) (.fork r99 11 0 (.fork r4 10 5 (.endCut face290) (.endCut face444)) (.endCut face439))) (.endCut face303))) (.endCut face448))) (.endCut face303)) (.endCut face303))) (.endCut face444)))) (.endCut face444))) (.fork r139 9 5 (.fork r120 5 1 (.endCut face444) (.fork r138 5 0 (.endCut face444) (.fork r137 9 5 (.fork r117 5 1 (.endCut face444) (.fork r136 9 2 (.fork r135 5 0 (.endCut face444) (.fork r115 2 1 (.endCut face303) (.fork r51 11 2 (.fork r134 9 2 (.fork r133 2 0 (.endCut face303) (.fork r113 5 1 (.endCut face448) (.fork r132 9 5 (.fork r131 5 0 (.endCut face448) (.fork r111 2 1 (.endCut face303) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face439)) (.endCut face303)))) (.endCut face448)))) (.endCut face303)) (.endCut face303)))) (.endCut face303))) (.endCut face444)))) (.endCut face444))) (.fork r146 5 1 (.endCut face444) (.fork r139 9 5 (.fork r120 5 0 (.endCut face444) (.fork r145 2 1 (.endCut face303) (.fork r137 9 5 (.fork r144 5 1 (.endCut face448) (.fork r117 5 0 (.endCut face444) (.fork r136 9 2 (.fork r143 2 1 (.endCut face303) (.fork r115 2 0 (.endCut face303) (.fork r134 9 2 (.fork r51 11 2 (.fork r142 5 1 (.endCut face448) (.fork r113 5 0 (.endCut face448) (.fork r132 9 5 (.fork r141 2 1 (.endCut face303) (.fork r111 2 0 (.endCut face303) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face439)) (.endCut face303)))) (.endCut face448)))) (.endCut face303)) (.endCut face303)))) (.endCut face303)))) (.endCut face448)))) (.endCut face444))))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector6 : Fin 12 → Fin 579 := ![30,20,12,3,4,5,6,36,8,39,10,11]

def test6 : PaidTree.Plan ledger 12 :=
  (.fork r92 11 1 (.fork r161 9 2 (.fork r160 9 1 (.fork r0 6 1 (.endCut face33) (.fork r121 9 5 (.fork r165 11 2 (.fork r164 2 0 (.endCut face303) (.fork r119 9 5 (.fork r6 8 1 (.endCut face147) (.fork r118 9 2 (.fork r163 11 2 (.fork r116 9 2 (.fork r162 2 0 (.endCut face303) (.fork r114 9 5 (.fork r4 10 5 (.fork r110 3 1 (.fork r44 2 1 (.endCut face303) (.fork r107 3 2 (.endCut face299) (.endCut face303))) (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.fork r109 2 1 (.endCut face303) (.endCut face300))) (.endCut face303))) (.endCut face448)) (.endCut face448))) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face301))) (.endCut face303)) (.endCut face301))) (.fork r158 9 5 (.fork r146 5 1 (.endCut face301) (.fork r157 9 2 (.fork r165 11 2 (.fork r164 2 0 (.endCut face303) (.fork r145 2 1 (.endCut face303) (.fork r155 9 5 (.fork r144 5 1 (.endCut face448) (.fork r153 9 2 (.fork r163 11 2 (.fork r143 2 1 (.endCut face303) (.fork r151 9 2 (.fork r162 2 0 (.endCut face303) (.fork r142 5 1 (.endCut face448) (.fork r149 9 5 (.fork r141 2 1 (.endCut face303) (.fork r167 11 2 (.fork r166 9 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face439)) (.endCut face303)) (.endCut face303)) (.endCut face303))) (.endCut face448)))) (.endCut face303))) (.endCut face303)) (.endCut face303))) (.endCut face448)))) (.endCut face303)) (.endCut face303))) (.endCut face301))) (.endCut face303)) (.fork r161 9 2 (.fork r37 11 2 (.fork r158 9 5 (.fork r157 9 2 (.fork r172 2 1 (.endCut face303) (.fork r171 11 2 (.fork r155 9 5 (.fork r164 2 0 (.endCut face303) (.fork r153 9 2 (.fork r170 2 1 (.endCut face303) (.fork r151 9 2 (.fork r169 11 9 (.fork r162 2 0 (.endCut face303) (.fork r149 9 5 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face439)) (.endCut face303)) (.endCut face448))) (.fork r162 2 0 (.endCut face303) (.fork r168 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face439)) (.endCut face303)) (.endCut face303)))) (.endCut face303))) (.endCut face303))) (.endCut face448)) (.endCut face303))) (.endCut face303)) (.fork r171 11 2 (.endCut face301) (.endCut face303))) (.endCut face303)) (.endCut face303)))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 12 → Fin 579 := ![36,23,12,3,4,5,6,7,8,154,10,11]

def test7 : PaidTree.Plan ledger 12 :=
  (.fork r199 9 7 (.fork r197 11 7 (.fork r101 3 2 (.fork r98 6 3 (.endCut face304) (.fork r147 8 3 (.endCut face305) (.fork r186 3 2 (.endCut face440) (.endCut face440)))) (.endCut face308)) (.fork r37 11 2 (.fork r196 9 2 (.fork r195 9 7 (.fork r189 7 2 (.fork r171 11 2 (.fork r188 9 2 (.fork r187 9 2 (.fork r168 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.fork r194 11 9 (.fork r192 9 5 (.fork r191 9 2 (.fork r188 7 2 (.fork r190 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.fork r171 11 2 (.fork r188 7 2 (.fork r190 9 2 (.fork r187 7 2 (.fork r193 9 2 (.fork r168 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)))) (.endCut face303)) (.endCut face303))) (.fork r37 11 2 (.fork r178 9 2 (.fork r196 7 2 (.fork r177 9 5 (.fork r183 11 9 (.fork r192 7 5 (.fork r176 9 2 (.fork r182 11 2 (.fork r191 7 2 (.fork r175 9 5 (.fork r181 11 2 (.fork r173 9 2 (.fork r198 7 5 (.fork r179 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face439)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.fork r194 11 7 (.fork r192 7 5 (.fork r182 9 2 (.fork r191 7 2 (.fork r190 11 2 (.fork r181 9 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face448)) (.fork r171 11 2 (.fork r182 9 2 (.fork r190 7 2 (.fork r181 9 2 (.fork r193 7 2 (.fork r179 9 2 (.fork r168 11 2 (.fork r101 3 2 (.fork r98 6 3 (.endCut face452) (.endCut face354)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)) (.endCut face303)))) (.fork r171 11 2 (.endCut face448) (.endCut face303))) (.endCut face303)) (.endCut face303)) (.endCut face303)))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
