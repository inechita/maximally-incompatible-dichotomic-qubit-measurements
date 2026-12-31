import QubitMeasurements.Seven.TenJoint279AltCut00
import QubitMeasurements.Seven.TenJoint279AltCut01
import QubitMeasurements.Seven.TenJoint279AltCut02
import QubitMeasurements.Seven.TenJoint279AltRule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector0 : Fin 13 → Fin 218 := ![0,1,2,3,4,5,6,7,8,9,10,11,12]

def test0 : PaidTree.Plan ledger 13 :=
  (.fork r34 7 0 (.fork r19 7 11 (.fork r4 10 0 (.fork r3 11 0 (.fork r2 12 0 (.fork r0 1 7 (.endCut face17) (.endCut face1)) (.fork r1 7 1 (.endCut face23) (.endCut face23))) (.endCut face4)) (.endCut face4)) (.fork r18 10 7 (.fork r17 12 7 (.fork r13 9 1 (.fork r10 12 1 (.fork r0 1 11 (.fork r5 10 6 (.endCut face12) (.endCut face13)) (.fork r9 6 10 (.endCut face7) (.fork r8 7 8 (.endCut face16) (.fork r7 7 3 (.endCut face16) (.fork r6 5 3 (.endCut face10) (.endCut face39)))))) (.fork r5 10 6 (.endCut face12) (.endCut face13))) (.fork r12 6 9 (.endCut face13) (.fork r11 6 12 (.endCut face13) (.endCut face15)))) (.fork r2 12 0 (.fork r14 7 6 (.fork r13 9 1 (.endCut face16) (.endCut face17)) (.endCut face18)) (.fork r16 1 7 (.endCut face19) (.fork r15 12 1 (.endCut face23) (.endCut face23))))) (.fork r4 10 0 (.fork r2 12 0 (.fork r9 6 7 (.endCut face18) (.fork r1 11 1 (.endCut face1) (.endCut face17))) (.endCut face23)) (.endCut face4)))) (.fork r33 0 10 (.fork r13 9 1 (.endCut face27) (.endCut face26)) (.fork r19 0 11 (.fork r13 9 1 (.endCut face27) (.endCut face26)) (.fork r32 0 12 (.fork r13 9 1 (.endCut face28) (.endCut face26)) (.fork r31 9 0 (.fork r28 6 9 (.fork r20 6 1 (.endCut face29) (.endCut face30)) (.fork r27 0 7 (.fork r14 12 6 (.endCut face31) (.endCut face32)) (.fork r26 7 3 (.fork r23 5 7 (.endCut face38) (.fork r11 6 12 (.endCut face42) (.fork r22 2 7 (.endCut face35) (.fork r1 11 1 (.fork r5 10 6 (.fork r8 0 8 (.endCut face16) (.fork r7 0 3 (.endCut face16) (.fork r21 1 7 (.endCut face247) (.fork r6 5 3 (.endCut face38) (.endCut face39))))) (.endCut face42)) (.endCut face41))))) (.fork r23 5 3 (.endCut face38) (.fork r11 6 12 (.endCut face42) (.fork r22 2 3 (.endCut face35) (.fork r9 6 10 (.endCut face42) (.fork r0 1 11 (.endCut face44) (.fork r21 1 3 (.endCut face44) (.fork r25 6 3 (.endCut face42) (.fork r24 7 8 (.endCut face165) (.endCut face47)))))))))))) (.fork r30 0 6 (.fork r13 9 1 (.endCut face28) (.endCut face26)) (.fork r13 9 1 (.fork r29 1 6 (.endCut face51) (.endCut face29)) (.endCut face51))))))))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 13 → Fin 218 := ![40,41,42,43,44,45,46,47,48,9,10,11,12]

def test1 : PaidTree.Plan ledger 13 :=
  (.fork r43 1 10 (.endCut face52) (.fork r42 1 12 (.fork r37 1 11 (.endCut face52) (.fork r36 12 1 (.fork r35 9 2 (.endCut face54) (.endCut face55)) (.endCut face52))) (.fork r41 11 1 (.fork r38 7 1 (.endCut face57) (.fork r35 9 2 (.endCut face54) (.endCut face55))) (.fork r40 11 12 (.fork r39 7 12 (.endCut face57) (.endCut face52)) (.endCut face52)))))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 13 → Fin 218 := ![57,13,1,2,4,5,6,32,38,23,17,16,18]

def test2 : PaidTree.Plan ledger 13 :=
  (.fork r76 0 8 (.fork r58 5 0 (.endCut face171) (.fork r11 6 12 (.fork r62 4 0 (.endCut face113) (.fork r61 2 6 (.endCut face114) (.fork r60 1 0 (.endCut face115) (.endCut face116)))) (.fork r62 4 0 (.endCut face113) (.fork r65 6 0 (.fork r61 2 12 (.endCut face114) (.fork r63 2 6 (.endCut face114) (.fork r60 1 0 (.endCut face112) (.endCut face116)))) (.fork r64 6 9 (.endCut face121) (.fork r9 6 10 (.endCut face121) (.fork r0 2 11 (.endCut face44) (.fork r63 2 0 (.endCut face44) (.endCut face47))))))))) (.fork r14 12 6 (.fork r58 5 8 (.endCut face99) (.fork r72 7 0 (.fork r62 4 8 (.endCut face113) (.fork r70 5 7 (.endCut face99) (.fork r69 8 6 (.fork r46 1 0 (.endCut face127) (.fork r0 2 11 (.endCut face87) (.fork r67 4 7 (.endCut face113) (.fork r5 10 6 (.fork r66 6 7 (.endCut face130) (.fork r45 5 0 (.endCut face99) (.endCut face132))) (.endCut face130))))) (.fork r61 2 12 (.endCut face142) (.fork r68 0 8 (.endCut face133) (.endCut face134)))))) (.fork r70 5 0 (.endCut face99) (.fork r62 4 8 (.endCut face113) (.fork r65 6 8 (.fork r61 2 12 (.endCut face142) (.fork r63 2 6 (.endCut face142) (.endCut face136))) (.fork r64 6 9 (.fork r61 2 12 (.endCut face142) (.fork r63 2 8 (.endCut face142) (.endCut face136))) (.fork r67 4 0 (.endCut face113) (.fork r0 2 11 (.endCut face340) (.fork r9 6 10 (.endCut face138) (.fork r66 6 0 (.endCut face138) (.fork r71 2 0 (.endCut face340) (.fork r63 2 8 (.endCut face340) (.endCut face47))))))))))))) (.fork r75 4 8 (.endCut face113) (.fork r61 2 6 (.endCut face142) (.fork r74 5 8 (.endCut face99) (.fork r16 2 12 (.endCut face142) (.fork r46 1 0 (.endCut face144) (.fork r73 8 0 (.fork r0 2 11 (.endCut face142) (.fork r45 5 0 (.endCut face99) (.endCut face147))) (.endCut face136)))))))))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 13 → Fin 218 := ![57,13,1,2,4,5,6,7,8,23,17,16,18]

def test3 : PaidTree.Plan ledger 13 :=
  (.fork r27 1 7 (.fork r24 1 8 (.fork r16 2 12 (.endCut face106) (.fork r57 10 0 (.fork r1 11 2 (.endCut face107) (.endCut face106)) (.endCut face108))) (.fork r16 2 12 (.endCut face109) (.fork r59 8 0 (.fork r58 5 8 (.endCut face171) (.endCut face111)) (.fork r58 5 0 (.endCut face171) (.endCut face112))))) (.fork r86 8 7 (.proved selector2 node2) (.fork r59 7 0 (.fork r75 4 7 (.endCut face113) (.fork r16 2 12 (.endCut face62) (.fork r8 1 8 (.fork r0 2 11 (.endCut face62) (.fork r5 10 6 (.endCut face151) (.fork r78 7 5 (.fork r77 5 10 (.endCut face90) (.endCut face90)) (.endCut face171)))) (.fork r74 5 7 (.endCut face171) (.fork r65 6 7 (.fork r68 0 7 (.fork r0 2 11 (.endCut face62) (.fork r79 8 0 (.endCut face154) (.endCut face155))) (.fork r0 2 11 (.endCut face62) (.fork r47 0 8 (.fork r44 4 0 (.endCut face113) (.fork r79 8 7 (.endCut face154) (.endCut face156))) (.fork r44 4 8 (.endCut face113) (.endCut face134))))) (.fork r5 10 6 (.fork r0 2 11 (.endCut face62) (.fork r47 0 8 (.fork r44 4 0 (.endCut face113) (.endCut face157)) (.fork r44 4 8 (.endCut face113) (.fork r46 1 0 (.endCut face67) (.fork r45 5 0 (.endCut face99) (.endCut face158)))))) (.fork r0 2 11 (.endCut face62) (.fork r80 8 0 (.fork r44 4 8 (.endCut face113) (.endCut face134)) (.fork r44 4 0 (.endCut face113) (.endCut face156)))))))))) (.fork r58 5 0 (.endCut face171) (.fork r62 4 0 (.endCut face113) (.fork r11 6 12 (.fork r60 1 0 (.endCut face159) (.endCut face160)) (.fork r85 2 0 (.endCut face161) (.fork r84 6 0 (.fork r83 12 0 (.fork r82 0 11 (.endCut face160) (.fork r81 3 0 (.endCut face54) (.endCut face160))) (.endCut face160)) (.fork r9 6 10 (.endCut face160) (.fork r0 2 11 (.endCut face161) (.endCut face165)))))))))))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 13 → Fin 218 := ![57,0,1,2,4,5,6,7,8,9,10,11,12]

def test4 : PaidTree.Plan ledger 13 :=
  (.fork r34 7 1 (.fork r4 10 1 (.fork r49 11 7 (.fork r17 12 7 (.fork r13 9 2 (.fork r16 2 12 (.endCut face62) (.fork r0 2 11 (.endCut face62) (.fork r8 7 8 (.endCut face64) (.fork r47 0 8 (.fork r44 4 0 (.endCut face167) (.endCut face157)) (.fork r44 4 8 (.endCut face167) (.fork r46 7 0 (.endCut face67) (.fork r45 5 0 (.endCut face68) (.endCut face158)))))))) (.endCut face87)) (.fork r2 12 1 (.fork r10 7 2 (.fork r0 2 11 (.endCut face73) (.endCut face72)) (.endCut face73)) (.fork r10 7 2 (.fork r0 2 11 (.endCut face74) (.endCut face75)) (.endCut face74)))) (.fork r3 11 1 (.fork r15 12 2 (.fork r0 2 7 (.endCut face76) (.endCut face72)) (.fork r48 2 1 (.endCut face78) (.endCut face83))) (.fork r1 7 2 (.endCut face83) (.endCut face83)))) (.fork r33 7 10 (.fork r13 9 2 (.fork r50 7 2 (.endCut face83) (.endCut face83)) (.endCut face83)) (.fork r19 7 11 (.endCut face83) (.fork r32 7 12 (.fork r51 9 6 (.fork r10 7 2 (.endCut face83) (.endCut face74)) (.fork r16 2 7 (.endCut face74) (.endCut face83))) (.fork r53 2 9 (.endCut face87) (.fork r16 2 12 (.endCut face62) (.fork r8 7 8 (.fork r0 2 11 (.endCut face62) (.fork r5 10 6 (.endCut face64) (.endCut face90))) (.fork r9 6 10 (.fork r0 2 11 (.endCut face62) (.fork r52 0 10 (.endCut face92) (.fork r47 0 8 (.endCut face93) (.endCut face94)))) (.fork r0 2 11 (.endCut face62) (.fork r47 0 8 (.fork r44 4 0 (.endCut face113) (.endCut face157)) (.fork r44 4 8 (.endCut face113) (.fork r46 7 0 (.endCut face67) (.fork r45 5 0 (.endCut face99) (.endCut face158)))))))))))))) (.fork r33 1 10 (.fork r13 9 2 (.endCut face101) (.endCut face102)) (.fork r19 1 11 (.fork r13 9 2 (.endCut face101) (.endCut face102)) (.fork r32 1 12 (.fork r13 9 2 (.fork r10 1 2 (.endCut face101) (.endCut face102)) (.endCut face102)) (.fork r53 2 9 (.fork r56 8 1 (.fork r55 2 6 (.endCut face103) (.fork r54 2 1 (.endCut face104) (.endCut face105))) (.fork r55 2 6 (.endCut face103) (.endCut face105))) (.proved selector3 node3))))))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 13 → Fin 218 := ![40,41,42,88,43,45,46,47,48,9,10,11,12]

def test5 : PaidTree.Plan ledger 13 :=
  (.fork r88 1 11 (.endCut face168) (.fork r87 10 1 (.fork r38 7 1 (.endCut face167) (.endCut face168)) (.endCut face168)))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 13 → Fin 218 := ![89,90,91,92,93,94,95,96,97,9,10,11,12]

def test6 : PaidTree.Plan ledger 13 :=
  (.fork r91 1 10 (.endCut face171) (.fork r90 1 11 (.endCut face171) (.fork r89 1 7 (.endCut face171) (.endCut face172))))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 13 → Fin 218 := ![101,102,103,104,105,106,107,108,109,9,10,11,12]

def test7 : PaidTree.Plan ledger 13 :=
  (.fork r94 10 1 (.fork r93 11 1 (.fork r92 12 1 (.endCut face173) (.endCut face174)) (.endCut face174)) (.endCut face174))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 13 → Fin 218 := ![141,49,42,88,43,44,45,46,136,121,126,120,119]

def test8 : PaidTree.Plan ledger 13 :=
  (.fork r127 0 4 (.fork r148 2 9 (.fork r125 6 0 (.endCut face38) (.fork r98 7 9 (.endCut face234) (.fork r135 7 2 (.endCut face234) (.fork r134 3 0 (.endCut face236) (.fork r133 4 0 (.fork r130 1 0 (.endCut face228) (.fork r129 8 4 (.endCut face248) (.endCut face265))) (.fork r95 7 11 (.endCut face234) (.fork r132 4 8 (.fork r131 6 4 (.endCut face38) (.fork r129 8 0 (.endCut face248) (.endCut face265))) (.fork r131 6 8 (.endCut face38) (.endCut face247))))))))) (.fork r147 3 0 (.endCut face236) (.fork r146 8 4 (.fork r139 6 0 (.endCut face38) (.fork r131 6 8 (.endCut face38) (.fork r138 2 0 (.fork r135 7 9 (.endCut face281) (.fork r136 0 4 (.endCut face247) (.endCut face248))) (.fork r137 3 8 (.endCut face236) (.fork r102 1 4 (.endCut face16) (.fork r118 2 12 (.endCut face251) (.fork r95 7 11 (.endCut face281) (.fork r101 6 4 (.endCut face38) (.endCut face254))))))))) (.fork r131 6 4 (.endCut face38) (.fork r145 0 2 (.fork r144 5 0 (.endCut face357) (.fork r143 2 10 (.fork r135 7 9 (.endCut face234) (.endCut face265)) (.fork r137 3 4 (.endCut face236) (.fork r142 2 4 (.endCut face259) (.fork r118 2 12 (.endCut face259) (.fork r95 7 11 (.endCut face42) (.fork r141 7 4 (.endCut face42) (.fork r140 7 0 (.endCut face42) (.endCut face47))))))))) (.fork r144 5 2 (.endCut face357) (.fork r139 6 0 (.endCut face38) (.fork r135 7 9 (.endCut face234) (.endCut face265))))))))) (.fork r125 6 4 (.endCut face362) (.fork r134 3 4 (.endCut face236) (.fork r148 2 9 (.fork r135 7 2 (.endCut face266) (.fork r130 1 4 (.endCut face267) (.endCut face268))) (.fork r138 2 4 (.fork r135 7 9 (.endCut face266) (.fork r149 7 2 (.endCut face266) (.fork r130 1 4 (.endCut face267) (.endCut face268)))) (.fork r143 2 10 (.endCut face272) (.fork r118 2 12 (.endCut face272) (.fork r97 11 7 (.fork r149 7 4 (.endCut face342) (.endCut face274)) (.endCut face136)))))))))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 13 → Fin 218 := ![113,49,42,88,43,44,45,46,47,121,9,120,119]

def test9 : PaidTree.Plan ledger 13 :=
  (.fork r105 7 10 (.fork r122 7 2 (.endCut face216) (.fork r121 1 7 (.fork r119 5 1 (.endCut face217) (.endCut face218)) (.fork r120 10 7 (.fork r119 5 7 (.endCut face219) (.endCut face220)) (.endCut face221)))) (.fork r156 1 8 (.fork r98 7 9 (.fork r123 1 10 (.endCut face222) (.endCut face223)) (.fork r128 1 0 (.fork r124 12 4 (.fork r97 11 7 (.endCut face224) (.endCut face222)) (.endCut face226)) (.fork r127 0 4 (.fork r125 6 0 (.endCut face362) (.endCut face228)) (.fork r95 7 11 (.endCut face229) (.fork r126 12 4 (.fork r125 6 4 (.endCut face362) (.endCut face231)) (.endCut face232)))))) (.fork r155 0 8 (.proved selector8 node8) (.fork r154 4 8 (.fork r125 6 4 (.endCut face362) (.fork r134 3 4 (.endCut face236) (.fork r148 2 9 (.fork r130 1 4 (.endCut face275) (.endCut face276)) (.fork r138 2 4 (.fork r135 7 9 (.endCut face277) (.fork r149 7 2 (.endCut face277) (.fork r95 7 11 (.endCut face277) (.fork r130 1 4 (.endCut face226) (.endCut face276))))) (.fork r118 2 12 (.endCut face278) (.fork r95 7 11 (.endCut face279) (.fork r143 2 10 (.endCut face278) (.endCut face280)))))))) (.fork r125 6 8 (.endCut face362) (.fork r98 7 9 (.endCut face281) (.fork r104 1 0 (.fork r95 7 11 (.endCut face281) (.fork r109 12 2 (.endCut face282) (.endCut face283))) (.fork r134 3 8 (.endCut face236) (.fork r138 2 8 (.fork r95 7 11 (.endCut face281) (.fork r102 1 4 (.fork r150 12 1 (.endCut face284) (.endCut face283)) (.fork r152 4 8 (.endCut face286) (.fork r151 3 4 (.endCut face287) (.endCut face288))))) (.fork r118 2 12 (.fork r95 7 11 (.endCut face281) (.fork r149 7 8 (.endCut face281) (.fork r103 4 0 (.endCut face208) (.fork r153 12 0 (.endCut face209) (.endCut face247))))) (.fork r95 7 11 (.endCut face281) (.fork r103 4 0 (.fork r100 3 4 (.endCut face236) (.endCut face292)) (.fork r100 3 0 (.endCut face236) (.fork r102 1 4 (.endCut face176) (.fork r101 6 4 (.endCut face38) (.endCut face293))))))))))))))))

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 13 → Fin 218 := ![113,41,42,88,43,44,45,46,47,114,9,10,11]

def test10 : PaidTree.Plan ledger 13 :=
  (.fork r38 8 1 (.fork r41 12 1 (.fork r107 11 8 (.fork r106 8 9 (.fork r99 9 1 (.fork r96 8 7 (.fork r95 7 11 (.endCut face177) (.endCut face176)) (.endCut face177)) (.fork r98 7 8 (.endCut face178) (.fork r97 11 7 (.endCut face179) (.endCut face178)))) (.fork r105 7 10 (.endCut face180) (.fork r98 7 9 (.endCut face281) (.fork r95 7 11 (.endCut face281) (.fork r104 8 0 (.endCut face182) (.fork r103 4 0 (.fork r100 3 4 (.endCut face295) (.endCut face292)) (.fork r100 3 0 (.endCut face295) (.fork r102 8 4 (.endCut face176) (.fork r101 6 4 (.endCut face10) (.endCut face293)))))))))) (.fork r87 11 1 (.fork r95 7 8 (.endCut face188) (.fork r99 9 1 (.endCut face176) (.endCut face190))) (.fork r97 8 7 (.endCut face190) (.endCut face198)))) (.fork r114 8 12 (.fork r109 8 2 (.endCut face190) (.fork r108 0 11 (.endCut face193) (.endCut face194))) (.fork r113 8 11 (.fork r95 7 8 (.endCut face198) (.fork r111 7 11 (.endCut face198) (.fork r110 9 7 (.endCut face197) (.endCut face198)))) (.fork r106 8 9 (.fork r98 7 8 (.endCut face198) (.fork r95 7 11 (.endCut face198) (.fork r112 7 9 (.endCut face198) (.endCut face197)))) (.fork r105 7 10 (.endCut face180) (.fork r98 7 9 (.endCut face281) (.fork r95 7 11 (.endCut face281) (.fork r109 12 2 (.fork r104 8 0 (.endCut face182) (.fork r103 4 0 (.fork r100 3 4 (.endCut face236) (.endCut face292)) (.fork r100 3 0 (.endCut face236) (.fork r102 8 4 (.endCut face176) (.fork r101 6 4 (.endCut face38) (.endCut face293)))))) (.fork r104 8 0 (.endCut face283) (.fork r103 4 0 (.endCut face208) (.endCut face209))))))))))) (.fork r114 1 12 (.fork r116 10 7 (.fork r115 1 7 (.endCut face210) (.endCut face211)) (.endCut face212)) (.fork r113 1 11 (.fork r116 10 7 (.fork r115 12 7 (.fork r97 1 7 (.endCut face210) (.endCut face211)) (.endCut face211)) (.endCut face212)) (.fork r106 1 9 (.fork r105 7 10 (.endCut face212) (.fork r96 1 7 (.fork r95 7 11 (.endCut face211) (.fork r118 2 12 (.fork r117 4 12 (.endCut face213) (.endCut face210)) (.endCut face210))) (.endCut face222))) (.proved selector9 node9)))))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 13 → Fin 218 := ![40,113,41,42,43,44,45,46,47,114,9,10,11]

def test11 : PaidTree.Plan ledger 13 :=
  (.fork r43 2 11 (.endCut face296) (.fork r41 12 2 (.fork r38 8 2 (.endCut face295) (.endCut face296)) (.endCut face296)))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 13 → Fin 218 := ![101,164,102,103,104,106,107,108,165,114,9,10,110]

def test12 : PaidTree.Plan ledger 13 :=
  (.fork r184 8 2 (.fork r169 11 8 (.fork r168 9 2 (.fork r157 10 7 (.fork r163 7 11 (.endCut face318) (.fork r162 8 1 (.endCut face304) (.fork r161 8 0 (.endCut face304) (.fork r160 6 0 (.endCut face68) (.endCut face337))))) (.fork r164 3 10 (.endCut face307) (.endCut face318))) (.fork r167 8 9 (.fork r165 7 8 (.endCut face309) (.endCut face310)) (.fork r157 10 7 (.fork r166 3 9 (.endCut face340) (.fork r163 7 11 (.endCut face318) (.fork r162 8 1 (.endCut face304) (.fork r161 8 0 (.endCut face304) (.fork r160 6 0 (.endCut face99) (.endCut face337)))))) (.fork r164 3 10 (.endCut face307) (.endCut face318))))) (.fork r168 9 2 (.fork r94 11 2 (.endCut face319) (.endCut face310)) (.endCut face310))) (.fork r183 2 11 (.fork r159 12 3 (.fork r157 10 7 (.endCut face321) (.endCut face298)) (.fork r157 10 7 (.endCut face323) (.endCut face324))) (.fork r167 2 9 (.fork r159 12 3 (.fork r157 10 7 (.endCut face325) (.endCut face298)) (.endCut face326)) (.fork r157 10 7 (.fork r180 3 12 (.endCut face327) (.fork r179 2 8 (.endCut face328) (.fork r178 8 0 (.fork r174 6 8 (.endCut face99) (.fork r166 3 9 (.endCut face340) (.fork r163 7 11 (.fork r170 3 10 (.endCut face340) (.endCut face332)) (.fork r173 5 8 (.endCut face333) (.fork r172 1 8 (.fork r161 2 0 (.endCut face310) (.fork r171 7 8 (.endCut face130) (.fork r160 6 0 (.endCut face99) (.endCut face337)))) (.fork r162 2 1 (.endCut face304) (.fork r161 2 0 (.endCut face304) (.fork r160 6 0 (.endCut face99) (.endCut face337))))))))) (.fork r170 3 10 (.endCut face340) (.fork r174 6 0 (.endCut face99) (.fork r166 3 9 (.endCut face340) (.fork r163 7 11 (.endCut face342) (.fork r173 5 0 (.endCut face333) (.fork r171 7 0 (.endCut face342) (.fork r177 8 1 (.endCut face343) (.fork r176 3 0 (.endCut face340) (.fork r175 7 9 (.endCut face136) (.endCut face274))))))))))))) (.fork r164 3 10 (.fork r181 3 7 (.endCut face347) (.endCut face350)) (.fork r170 3 7 (.fork r181 10 7 (.endCut face327) (.endCut face350)) (.fork r180 3 12 (.endCut face350) (.fork r179 2 8 (.endCut face144) (.fork r182 0 8 (.endCut face352) (.endCut face353))))))))))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 13 → Fin 218 := ![101,164,102,103,104,106,107,108,165,114,9,10,11]

def test13 : PaidTree.Plan ledger 13 :=
  (.fork r185 2 12 (.fork r159 2 3 (.fork r157 10 7 (.endCut face321) (.endCut face298)) (.fork r158 8 2 (.endCut face310) (.fork r157 10 7 (.endCut face321) (.endCut face298)))) (.proved selector12 node12))

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 13 → Fin 218 := ![191,192,193,194,195,196,197,198,199,114,9,10,11]

def test14 : PaidTree.Plan ledger 13 :=
  (.fork r190 2 12 (.endCut face354) (.fork r189 2 11 (.endCut face354) (.fork r188 9 2 (.fork r187 8 2 (.endCut face356) (.fork r186 10 7 (.endCut face357) (.endCut face358))) (.endCut face359))))

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 13 → Fin 218 := ![205,206,207,208,209,210,211,212,213,114,9,10,11]

def test15 : PaidTree.Plan ledger 13 :=
  (.fork r193 2 12 (.endCut face362) (.fork r192 2 11 (.endCut face362) (.fork r191 2 8 (.endCut face362) (.endCut face363))))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 13 → Fin 218 := ![191,192,193,194,195,196,217,197,198,114,9,10,11]

def test16 : PaidTree.Plan ledger 13 :=
  (.fork r195 12 2 (.fork r194 11 2 (.fork r188 9 2 (.endCut face364) (.endCut face365)) (.endCut face365)) (.endCut face365))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint279Alt
