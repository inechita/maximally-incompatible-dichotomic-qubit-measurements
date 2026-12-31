import QubitMeasurements.Seven.TenJoint944AltCut00
import QubitMeasurements.Seven.TenJoint944AltCut01
import QubitMeasurements.Seven.TenJoint944AltCut02
import QubitMeasurements.Seven.TenJoint944AltRule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector0 : Fin 13 → Fin 225 := ![0,1,2,3,4,5,6,7,8,9,10,11,12]

def test0 : PaidTree.Plan ledger 13 :=
  (.fork r11 1 0 (.fork r4 1 10 (.fork r1 12 0 (.fork r0 10 0 (.endCut face146) (.endCut face147)) (.endCut face147)) (.fork r3 12 1 (.fork r2 9 7 (.endCut face2) (.endCut face3)) (.fork r1 12 0 (.endCut face146) (.endCut face147)))) (.fork r4 0 10 (.fork r2 9 7 (.endCut face8) (.endCut face7)) (.fork r10 0 12 (.fork r5 9 2 (.endCut face8) (.endCut face126)) (.fork r9 2 9 (.fork r6 7 2 (.endCut face155) (.endCut face11)) (.fork r8 0 2 (.fork r7 5 0 (.endCut face12) (.endCut face8)) (.fork r6 7 9 (.endCut face155) (.fork r7 5 2 (.endCut face12) (.endCut face15))))))))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 13 → Fin 225 := ![23,24,25,26,27,28,29,30,31,9,10,11,12]

def test1 : PaidTree.Plan ledger 13 :=
  (.fork r16 3 12 (.fork r13 12 0 (.fork r12 11 0 (.endCut face20) (.endCut face21)) (.endCut face21)) (.fork r15 1 3 (.fork r14 10 0 (.endCut face18) (.endCut face19)) (.fork r12 11 0 (.endCut face20) (.endCut face21))))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 13 → Fin 225 := ![37,38,39,40,41,42,43,44,45,9,10,11,12]

def test2 : PaidTree.Plan ledger 13 :=
  (.fork r24 0 12 (.fork r17 4 1 (.endCut face22) (.endCut face23)) (.fork r23 10 0 (.fork r21 1 4 (.fork r18 2 0 (.endCut face24) (.endCut face25)) (.fork r20 11 0 (.fork r19 0 2 (.endCut face28) (.endCut face27)) (.endCut face28))) (.fork r22 4 9 (.endCut face29) (.fork r17 4 1 (.endCut face29) (.endCut face23)))))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 13 → Fin 225 := ![52,53,54,55,56,57,58,59,60,9,10,11,12]

def test3 : PaidTree.Plan ledger 13 :=
  (.fork r28 4 12 (.fork r26 0 2 (.endCut face34) (.fork r25 0 12 (.endCut face34) (.endCut face33))) (.fork r27 4 1 (.fork r26 0 2 (.endCut face34) (.endCut face33)) (.fork r26 0 2 (.endCut face36) (.endCut face37))))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 13 → Fin 225 := ![0,65,1,2,3,4,5,7,8,9,10,11,12]

def test4 : PaidTree.Plan ledger 13 :=
  (.fork r36 0 10 (.fork r30 9 4 (.fork r29 1 4 (.endCut face38) (.endCut face39)) (.endCut face40)) (.fork r1 12 0 (.fork r11 2 0 (.fork r34 4 9 (.fork r32 11 0 (.endCut face43) (.fork r31 2 11 (.endCut face42) (.endCut face43))) (.fork r29 1 4 (.endCut face44) (.fork r33 11 2 (.endCut face43) (.fork r32 11 0 (.endCut face43) (.endCut face46))))) (.fork r30 9 4 (.fork r29 1 4 (.endCut face45) (.endCut face46)) (.fork r2 9 7 (.endCut face46) (.endCut face168)))) (.fork r30 9 4 (.fork r35 4 12 (.endCut face39) (.fork r29 1 4 (.endCut face38) (.endCut face39))) (.fork r5 9 3 (.endCut face39) (.endCut face40)))))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 13 → Fin 225 := ![23,24,72,25,26,27,28,29,30,9,10,11,12]

def test5 : PaidTree.Plan ledger 13 :=
  (.fork r16 4 12 (.fork r49 2 12 (.fork r13 12 0 (.fork r37 0 10 (.endCut face53) (.fork r12 11 0 (.endCut face54) (.endCut face53))) (.endCut face53)) (.fork r48 2 10 (.fork r37 0 10 (.endCut face53) (.fork r12 11 0 (.endCut face54) (.endCut face53))) (.fork r47 8 11 (.fork r38 2 8 (.endCut face58) (.endCut face59)) (.fork r46 9 3 (.fork r44 3 12 (.fork r41 8 10 (.endCut face60) (.fork r40 2 4 (.endCut face54) (.fork r38 2 11 (.endCut face54) (.fork r39 8 9 (.endCut face59) (.endCut face63))))) (.fork r38 2 11 (.endCut face65) (.fork r43 2 3 (.endCut face65) (.fork r42 6 3 (.endCut face81) (.fork r41 8 10 (.endCut face59) (.fork r40 2 4 (.endCut face65) (.fork r39 8 9 (.endCut face267) (.endCut face244)))))))) (.fork r45 8 9 (.endCut face60) (.fork r41 8 10 (.endCut face60) (.fork r39 8 3 (.endCut face60) (.fork r40 2 4 (.endCut face54) (.endCut face72))))))))) (.fork r53 4 10 (.fork r48 2 10 (.fork r12 11 0 (.endCut face73) (.endCut face53)) (.fork r47 8 11 (.fork r38 2 8 (.endCut face58) (.endCut face59)) (.fork r45 8 9 (.fork r38 2 11 (.endCut face58) (.endCut face77)) (.fork r51 2 4 (.endCut face65) (.fork r38 2 11 (.endCut face65) (.fork r40 2 12 (.endCut face65) (.fork r41 8 10 (.endCut face179) (.fork r43 2 3 (.endCut face65) (.fork r42 6 3 (.endCut face81) (.fork r50 8 4 (.endCut face267) (.endCut face244))))))))))) (.fork r15 1 4 (.fork r52 3 9 (.endCut face84) (.endCut face85)) (.fork r47 8 11 (.fork r38 2 8 (.endCut face58) (.endCut face59)) (.fork r45 8 9 (.fork r38 2 11 (.endCut face58) (.endCut face77)) (.fork r51 2 10 (.endCut face65) (.fork r38 2 11 (.endCut face65) (.fork r40 2 12 (.endCut face65) (.fork r43 2 3 (.endCut face65) (.fork r42 6 3 (.endCut face81) (.fork r50 8 10 (.endCut face267) (.endCut face113))))))))))))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 13 → Fin 225 := ![72,24,71,25,26,27,28,29,30,9,10,11,12]

def test6 : PaidTree.Plan ledger 13 :=
  (.fork r68 4 1 (.fork r48 0 10 (.fork r54 9 8 (.endCut face95) (.endCut face94)) (.fork r49 0 12 (.fork r54 9 8 (.endCut face95) (.endCut face94)) (.fork r52 3 9 (.fork r45 8 9 (.endCut face96) (.fork r47 8 11 (.endCut face96) (.fork r58 0 1 (.endCut face97) (.fork r39 8 3 (.endCut face96) (.fork r41 8 10 (.endCut face96) (.fork r57 0 2 (.endCut face99) (.fork r56 5 1 (.endCut face100) (.fork r55 6 1 (.endCut face101) (.endCut face102))))))))) (.fork r47 8 11 (.fork r38 0 8 (.endCut face95) (.endCut face103)) (.fork r57 0 2 (.fork r39 8 9 (.endCut face104) (.fork r44 3 12 (.endCut face105) (.endCut face220))) (.fork r65 2 3 (.fork r62 6 2 (.endCut face117) (.fork r44 3 12 (.fork r41 8 10 (.endCut face96) (.fork r39 8 9 (.endCut face96) (.fork r61 1 2 (.endCut face124) (.fork r38 0 11 (.endCut face95) (.fork r60 12 4 (.endCut face113) (.fork r59 2 12 (.endCut face63) (.endCut face244))))))) (.fork r38 0 11 (.endCut face95) (.fork r41 8 10 (.endCut face59) (.fork r43 0 3 (.endCut face116) (.fork r42 6 3 (.endCut face117) (.fork r39 8 9 (.endCut face267) (.fork r61 1 2 (.endCut face124) (.endCut face113))))))))) (.fork r62 6 3 (.endCut face117) (.fork r39 8 9 (.endCut face96) (.fork r41 8 10 (.endCut face96) (.fork r61 1 3 (.endCut face124) (.fork r64 2 1 (.fork r63 5 2 (.endCut face100) (.fork r38 0 11 (.endCut face95) (.fork r60 12 4 (.endCut face113) (.fork r59 3 12 (.endCut face72) (.endCut face244))))) (.fork r63 5 1 (.endCut face100) (.endCut face124))))))))))))) (.fork r48 0 10 (.fork r66 9 1 (.endCut face127) (.fork r46 9 3 (.endCut face127) (.endCut face126))) (.fork r49 0 12 (.fork r66 9 1 (.endCut face127) (.fork r46 9 3 (.endCut face127) (.endCut face126))) (.fork r52 3 9 (.fork r66 9 1 (.fork r39 8 3 (.endCut face133) (.fork r41 8 10 (.endCut face133) (.fork r57 0 2 (.endCut face129) (.endCut face130)))) (.fork r39 8 3 (.endCut face155) (.endCut face132))) (.fork r39 8 9 (.endCut face133) (.fork r44 3 12 (.fork r41 8 10 (.endCut face133) (.endCut face134)) (.fork r41 8 10 (.endCut face133) (.fork r47 8 11 (.endCut face133) (.fork r57 0 2 (.endCut face135) (.fork r67 3 2 (.endCut face136) (.endCut face137)))))))))))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 13 → Fin 225 := ![23,24,71,25,26,27,28,29,30,9,10,11,12]

def test7 : PaidTree.Plan ledger 13 :=
  (.fork r69 2 0 (.proved selector5 node5) (.proved selector6 node6))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 13 → Fin 225 := ![0,100,1,2,4,5,6,7,8,9,101,10,12]

def test8 : PaidTree.Plan ledger 13 :=
  (.fork r11 2 0 (.fork r4 2 11 (.fork r1 12 0 (.fork r71 10 0 (.fork r70 11 7 (.endCut face146) (.endCut face139)) (.endCut face147)) (.endCut face147)) (.fork r3 12 2 (.fork r74 10 7 (.fork r72 3 10 (.endCut face141) (.fork r2 9 7 (.endCut face2) (.endCut face3))) (.fork r73 2 7 (.endCut face144) (.endCut face145))) (.fork r1 12 0 (.fork r71 10 0 (.endCut face146) (.endCut face147)) (.endCut face147)))) (.fork r4 0 11 (.fork r2 9 7 (.endCut face8) (.endCut face7)) (.fork r10 0 12 (.fork r2 9 7 (.endCut face8) (.endCut face7)) (.fork r2 9 7 (.fork r76 0 10 (.endCut face150) (.fork r75 3 9 (.endCut face15) (.fork r8 0 3 (.fork r7 5 0 (.endCut face12) (.endCut face150)) (.fork r7 5 3 (.endCut face12) (.endCut face15))))) (.fork r77 7 3 (.endCut face155) (.endCut face156))))))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 13 → Fin 225 := ![23,24,108,25,27,28,29,30,31,9,101,10,12]

def test9 : PaidTree.Plan ledger 13 :=
  (.fork r13 12 0 (.fork r78 10 0 (.endCut face157) (.endCut face158)) (.endCut face158))

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 13 → Fin 225 := ![110,111,112,113,114,115,116,117,118,9,101,10,12]

def test10 : PaidTree.Plan ledger 13 :=
  (.fork r81 0 11 (.endCut face161) (.fork r80 0 12 (.endCut face161) (.fork r79 0 3 (.endCut face161) (.endCut face162))))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 13 → Fin 225 := ![52,53,122,54,55,57,58,59,60,9,101,10,12]

def test11 : PaidTree.Plan ledger 13 :=
  (.fork r26 0 3 (.endCut face34) (.fork r25 0 12 (.endCut face34) (.endCut face165)))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 13 → Fin 225 := ![123,124,125,126,127,128,129,130,131,9,101,10,12]

def test12 : PaidTree.Plan ledger 13 :=
  (.fork r90 0 3 (.fork r85 0 11 (.endCut face169) (.fork r84 12 0 (.fork r83 10 0 (.fork r82 9 7 (.endCut face167) (.endCut face168)) (.endCut face169)) (.endCut face169))) (.fork r89 11 0 (.fork r84 12 3 (.fork r87 10 0 (.fork r86 9 4 (.endCut face172) (.endCut face172)) (.fork r83 10 3 (.endCut face172) (.endCut face173))) (.fork r88 12 0 (.fork r87 10 0 (.endCut face172) (.endCut face173)) (.endCut face173))) (.fork r85 3 11 (.endCut face173) (.fork r84 12 3 (.fork r83 10 3 (.endCut face172) (.endCut face173)) (.endCut face173)))))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 13 → Fin 225 := ![150,142,179,166,145,146,147,148,149,161,156,154,153]

def test13 : PaidTree.Plan ledger 13 :=
  (.fork r140 1 2 (.fork r98 0 4 (.fork r103 8 10 (.endCut face224) (.fork r97 6 0 (.endCut face117) (.fork r101 12 4 (.fork r117 6 1 (.endCut face117) (.endCut face223)) (.fork r115 5 1 (.endCut face100) (.endCut face225))))) (.fork r97 6 4 (.endCut face117) (.fork r115 5 1 (.endCut face100) (.fork r122 6 1 (.endCut face117) (.fork r121 0 1 (.endCut face227) (.endCut face228)))))) (.fork r139 4 10 (.fork r94 8 4 (.endCut face229) (.fork r117 6 2 (.endCut face117) (.fork r103 8 10 (.endCut face229) (.fork r128 5 2 (.endCut face100) (.fork r127 6 4 (.endCut face117) (.fork r96 8 11 (.endCut face229) (.fork r126 1 2 (.fork r123 3 1 (.endCut face270) (.endCut face259)) (.fork r125 3 1 (.fork r124 5 3 (.endCut face100) (.endCut face244)) (.fork r124 5 1 (.endCut face100) (.fork r123 3 2 (.endCut face237) (.endCut face259))))))))))) (.fork r138 3 4 (.fork r136 6 3 (.endCut face117) (.fork r117 6 2 (.endCut face117) (.fork r135 4 2 (.fork r128 5 2 (.endCut face100) (.fork r132 3 2 (.fork r121 0 2 (.endCut face207) (.fork r129 6 4 (.endCut face117) (.fork r96 8 11 (.endCut face267) (.fork r94 8 10 (.endCut face267) (.endCut face244))))) (.fork r131 0 3 (.endCut face207) (.fork r129 6 4 (.endCut face117) (.fork r130 0 1 (.endCut face247) (.fork r94 8 10 (.endCut face267) (.endCut face249))))))) (.fork r101 12 4 (.fork r98 0 4 (.endCut face250) (.fork r97 6 4 (.endCut face117) (.fork r94 8 10 (.endCut face267) (.fork r133 1 3 (.endCut face257) (.fork r96 8 11 (.endCut face267) (.fork r129 6 2 (.endCut face117) (.endCut face244))))))) (.fork r94 8 10 (.endCut face267) (.fork r134 3 1 (.fork r96 8 11 (.endCut face267) (.fork r129 6 2 (.endCut face117) (.endCut face244))) (.endCut face257))))))) (.fork r136 6 4 (.endCut face117) (.fork r115 5 2 (.endCut face100) (.fork r94 8 10 (.endCut face229) (.fork r122 6 2 (.endCut face117) (.fork r137 1 3 (.fork r124 5 1 (.endCut face100) (.endCut face259)) (.fork r96 8 11 (.endCut face229) (.fork r124 5 3 (.endCut face100) (.fork r133 1 4 (.fork r121 0 2 (.endCut face207) (.endCut face261)) (.fork r121 0 2 (.endCut face207) (.endCut face244)))))))))))))

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 13 → Fin 225 := ![150,142,143,144,145,146,147,148,149,161,156,154,153]

def test14 : PaidTree.Plan ledger 13 :=
  (.fork r150 0 3 (.fork r120 0 2 (.fork r107 10 8 (.fork r114 8 12 (.endCut face212) (.endCut face213)) (.endCut face212)) (.fork r103 8 10 (.endCut face214) (.fork r119 2 1 (.fork r101 12 4 (.fork r118 4 10 (.fork r115 5 2 (.endCut face100) (.endCut face216)) (.fork r117 6 2 (.endCut face117) (.fork r116 4 9 (.endCut face216) (.fork r96 8 11 (.endCut face103) (.endCut face220))))) (.fork r117 6 2 (.endCut face117) (.endCut face216))) (.fork r115 5 1 (.endCut face161) (.fork r114 8 12 (.endCut face214) (.endCut face223)))))) (.fork r149 2 3 (.proved selector13 node13) (.fork r119 3 1 (.fork r117 6 3 (.endCut face117) (.fork r104 10 4 (.fork r98 0 4 (.fork r97 6 0 (.endCut face117) (.fork r101 12 4 (.endCut face207) (.endCut face207))) (.fork r99 0 2 (.fork r97 6 4 (.endCut face117) (.endCut face265)) (.fork r128 5 3 (.endCut face161) (.fork r114 8 12 (.endCut face267) (.fork r97 6 4 (.endCut face117) (.fork r126 1 3 (.fork r142 2 1 (.fork r141 3 10 (.endCut face268) (.fork r96 8 11 (.endCut face267) (.endCut face270))) (.endCut face271)) (.fork r96 8 11 (.endCut face267) (.fork r94 8 10 (.endCut face267) (.fork r144 2 1 (.fork r102 6 2 (.endCut face117) (.endCut face244)) (.fork r143 3 2 (.endCut face189) (.fork r102 6 1 (.endCut face117) (.endCut face268)))))))))))) (.fork r99 0 2 (.fork r103 8 10 (.endCut face179) (.endCut face265)) (.fork r128 5 3 (.endCut face161) (.fork r103 8 10 (.endCut face267) (.fork r126 1 3 (.fork r142 2 1 (.fork r141 3 4 (.endCut face268) (.endCut face270)) (.endCut face271)) (.fork r96 8 11 (.endCut face267) (.fork r148 0 2 (.fork r100 1 12 (.endCut face275) (.endCut face276)) (.fork r100 1 12 (.fork r145 3 2 (.endCut face188) (.endCut face268)) (.fork r94 8 4 (.endCut face267) (.fork r147 1 2 (.fork r146 0 3 (.endCut face276) (.endCut face281)) (.endCut face282)))))))))))) (.fork r117 6 1 (.endCut face117) (.fork r135 4 1 (.fork r128 5 1 (.endCut face161) (.fork r121 0 1 (.endCut face283) (.endCut face284))) (.fork r104 10 4 (.fork r101 12 4 (.endCut face285) (.endCut face284)) (.endCut face284)))))))

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 13 → Fin 225 := ![141,142,143,144,145,146,147,148,149,9,101,10,12]

def test15 : PaidTree.Plan ledger 13 :=
  (.fork r153 3 0 (.fork r110 3 11 (.fork r93 12 0 (.fork r92 10 0 (.fork r91 8 11 (.endCut face176) (.endCut face177)) (.endCut face201)) (.endCut face201)) (.fork r109 12 3 (.fork r108 10 3 (.fork r105 8 9 (.endCut face179) (.fork r104 10 4 (.fork r101 12 4 (.fork r99 3 2 (.endCut face181) (.fork r98 3 4 (.endCut face181) (.fork r97 6 4 (.endCut face81) (.fork r96 8 11 (.endCut face267) (.fork r95 1 2 (.endCut face189) (.fork r94 8 10 (.endCut face267) (.endCut face186))))))) (.fork r99 3 2 (.endCut face187) (.fork r96 8 11 (.endCut face267) (.fork r100 1 12 (.endCut face188) (.fork r95 1 2 (.endCut face189) (.fork r94 8 10 (.endCut face267) (.endCut face186))))))) (.fork r103 8 10 (.endCut face179) (.fork r99 3 2 (.endCut face187) (.fork r96 8 11 (.endCut face267) (.fork r95 1 2 (.fork r102 6 1 (.endCut face81) (.endCut face188)) (.fork r94 8 4 (.endCut face267) (.fork r102 6 2 (.endCut face81) (.endCut face244))))))))) (.fork r92 10 0 (.fork r103 8 3 (.endCut face179) (.fork r101 12 4 (.fork r106 0 11 (.endCut face177) (.endCut face177)) (.endCut face200))) (.fork r107 3 8 (.endCut face201) (.endCut face202)))) (.fork r93 12 0 (.fork r92 10 0 (.fork r101 3 4 (.endCut face177) (.endCut face200)) (.endCut face201)) (.endCut face201)))) (.fork r110 0 11 (.fork r111 9 8 (.endCut face207) (.endCut face205)) (.fork r152 0 12 (.fork r111 9 8 (.fork r101 0 4 (.endCut face207) (.endCut face207)) (.endCut face205)) (.fork r151 0 10 (.fork r111 9 8 (.fork r103 8 0 (.endCut face205) (.endCut face207)) (.endCut face205)) (.fork r105 8 9 (.fork r113 0 8 (.fork r112 0 4 (.endCut face205) (.endCut face209)) (.fork r112 8 4 (.endCut face103) (.endCut face211))) (.proved selector14 node14))))))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 13 → Fin 225 := ![52,200,54,56,57,201,58,59,60,9,202,11,12]

def test16 : PaidTree.Plan ledger 13 :=
  (.fork r26 0 2 (.endCut face330) (.fork r25 0 12 (.endCut face330) (.endCut face312)))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 13 → Fin 225 := ![110,111,203,204,205,115,116,117,118,9,202,11,12]

def test17 : PaidTree.Plan ledger 13 :=
  (.fork r157 3 12 (.fork r155 12 0 (.fork r154 11 0 (.endCut face292) (.endCut face293)) (.endCut face293)) (.fork r156 1 3 (.endCut face312) (.fork r154 11 0 (.endCut face292) (.endCut face293))))

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 13 → Fin 225 := ![52,53,200,54,56,201,58,59,60,9,202,11,12]

def test18 : PaidTree.Plan ledger 13 :=
  (.fork r27 4 1 (.fork r25 0 12 (.endCut face295) (.fork r26 0 3 (.endCut face295) (.fork r158 0 11 (.endCut face295) (.endCut face297)))) (.fork r25 0 12 (.endCut face299) (.fork r26 0 3 (.endCut face299) (.endCut face312))))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 13 → Fin 225 := ![110,111,203,113,204,205,116,117,118,9,202,11,12]

def test19 : PaidTree.Plan ledger 13 :=
  (.fork r79 0 3 (.fork r159 4 1 (.endCut face301) (.endCut face302)) (.fork r156 1 4 (.fork r155 12 0 (.endCut face312) (.endCut face302)) (.fork r155 12 0 (.fork r154 11 0 (.endCut face305) (.endCut face301)) (.endCut face301))))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 13 → Fin 225 := ![37,38,210,39,41,211,42,44,45,9,202,11,12]

def test20 : PaidTree.Plan ledger 13 :=
  (.fork r160 12 0 (.fork r19 0 3 (.fork r17 4 1 (.endCut face307) (.endCut face308)) (.fork r21 1 4 (.endCut face312) (.fork r20 11 0 (.endCut face310) (.endCut face311)))) (.fork r17 4 1 (.endCut face307) (.endCut face308)))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 13 → Fin 225 := ![141,142,212,144,213,146,147,148,149,9,202,11,12]

def test21 : PaidTree.Plan ledger 13 :=
  (.fork r153 3 0 (.fork r168 12 4 (.fork r165 1 4 (.endCut face312) (.fork r164 11 8 (.fork r162 10 8 (.fork r105 8 9 (.endCut face316) (.fork r161 1 12 (.endCut face312) (.endCut face351))) (.endCut face316)) (.fork r163 11 3 (.endCut face316) (.endCut face318)))) (.fork r93 12 0 (.fork r163 11 3 (.fork r166 8 10 (.endCut face316) (.fork r105 8 9 (.endCut face316) (.fork r161 1 4 (.endCut face312) (.endCut face72)))) (.fork r164 11 8 (.endCut face322) (.endCut face318))) (.fork r167 3 11 (.endCut face324) (.fork r152 3 12 (.endCut face324) (.fork r105 8 9 (.endCut face316) (.fork r161 1 4 (.endCut face312) (.fork r166 8 10 (.endCut face316) (.endCut face72)))))))) (.fork r172 4 12 (.fork r167 0 11 (.endCut face329) (.fork r161 1 4 (.endCut face330) (.fork r152 0 12 (.endCut face329) (.fork r105 8 9 (.endCut face339) (.fork r150 0 3 (.endCut face332) (.fork r166 8 10 (.endCut face339) (.fork r137 1 3 (.endCut face334) (.fork r124 5 3 (.endCut face100) (.endCut face72))))))))) (.fork r171 4 9 (.fork r167 0 11 (.fork r111 9 8 (.endCut face337) (.endCut face338)) (.fork r105 8 9 (.endCut face339) (.fork r170 8 4 (.endCut face340) (.fork r161 1 12 (.endCut face330) (.fork r166 8 10 (.endCut face340) (.fork r150 0 3 (.endCut face332) (.fork r169 1 4 (.endCut face124) (.fork r137 1 3 (.endCut face334) (.endCut face345))))))))) (.fork r165 1 4 (.fork r162 10 8 (.endCut face134) (.endCut face347)) (.fork r167 0 11 (.endCut face337) (.fork r170 8 9 (.endCut face348) (.fork r166 8 10 (.endCut face348) (.fork r161 1 12 (.endCut face134) (.fork r150 0 3 (.endCut face349) (.fork r125 3 1 (.fork r124 5 3 (.endCut face350) (.endCut face351)) (.fork r124 5 1 (.endCut face350) (.endCut face124))))))))))))

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 10 → Fin 225 := ![52,122,54,55,56,57,201,58,59,60]

def test22 : PaidTree.Plan ledger 10 :=
  (.fork r175 2 0 (.endCut face2) (.fork r174 0 3 (.endCut face354) (.fork r173 6 3 (.endCut face12) (.endCut face15))))

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
