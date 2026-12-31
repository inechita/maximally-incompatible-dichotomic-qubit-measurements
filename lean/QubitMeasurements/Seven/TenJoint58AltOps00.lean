import QubitMeasurements.Seven.TenJoint58AltCut00
import QubitMeasurements.Seven.TenJoint58AltCut01
import QubitMeasurements.Seven.TenJoint58AltCut02
import QubitMeasurements.Seven.TenJoint58AltCut03
import QubitMeasurements.Seven.TenJoint58AltRule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector0 : Fin 14 → Fin 121 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def test0 : PaidTree.Plan ledger 14 :=
  (.fork r4 0 7 (.fork r2 2 1 (.fork r1 4 9 (.fork r0 8 6 (.endCut face0) (.endCut face25)) (.fork r0 8 6 (.endCut face2) (.endCut face3))) (.fork r0 8 6 (.fork r1 4 9 (.endCut face158) (.endCut face5)) (.fork r1 4 9 (.endCut face25) (.endCut face7)))) (.fork r2 2 1 (.fork r1 4 9 (.fork r0 8 6 (.endCut face8) (.endCut face9)) (.fork r0 8 6 (.endCut face10) (.endCut face11))) (.fork r3 6 8 (.fork r1 4 9 (.endCut face12) (.endCut face13)) (.fork r1 4 9 (.endCut face253) (.endCut face15)))))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 14 → Fin 121 := ![0,1,18,3,4,5,6,7,8,9,10,11,12,13]

def test1 : PaidTree.Plan ledger 14 :=
  (.fork r4 0 7 (.fork r1 4 9 (.fork r0 8 6 (.endCut face0) (.endCut face25)) (.fork r0 8 6 (.endCut face2) (.endCut face3))) (.fork r1 4 9 (.fork r0 8 6 (.endCut face8) (.endCut face9)) (.fork r0 8 6 (.endCut face10) (.endCut face11))))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 14 → Fin 121 := ![0,1,18,2,3,5,6,7,8,9,10,11,12,13]

def test2 : PaidTree.Plan ledger 14 :=
  (.fork r4 0 7 (.fork r0 8 6 (.endCut face24) (.endCut face25)) (.fork r0 8 6 (.endCut face26) (.fork r5 1 3 (.endCut face12) (.endCut face9))))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 14 → Fin 121 := ![0,1,18,2,3,4,6,7,8,9,10,11,12,13]

def test3 : PaidTree.Plan ledger 14 :=
  (.fork r4 0 7 (.endCut face29) (.endCut face30))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 14 → Fin 121 := ![0,1,18,2,3,4,5,6,8,9,10,11,12,13]

def test4 : PaidTree.Plan ledger 14 :=
  (.fork r5 1 3 (.endCut face31) (.endCut face32))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 14 → Fin 121 := ![0,1,18,2,3,4,5,6,7,8,10,11,12,13]

def test5 : PaidTree.Plan ledger 14 :=
  (.fork r4 0 8 (.fork r2 3 1 (.fork r0 9 7 (.endCut face2) (.endCut face3)) (.fork r0 9 7 (.endCut face5) (.endCut face7))) (.fork r2 3 1 (.fork r0 9 7 (.endCut face10) (.endCut face11)) (.fork r0 9 7 (.endCut face15) (.endCut face13))))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 16 → Fin 121 := ![19,20,21,22,23,24,25,26,27,28,29,10,30,11,13,31]

def test6 : PaidTree.Plan ledger 16 :=
  (.fork r11 3 2 (.fork r10 8 0 (.fork r8 4 10 (.fork r7 9 6 (.endCut face70) (.fork r6 2 14 (.endCut face65) (.endCut face43))) (.fork r7 9 6 (.endCut face44) (.fork r6 2 14 (.endCut face45) (.endCut face80)))) (.fork r8 4 10 (.fork r7 9 6 (.endCut face70) (.endCut face48)) (.fork r7 9 6 (.endCut face115) (.fork r6 2 14 (.endCut face50) (.fork r9 9 6 (.endCut face115) (.endCut face52)))))) (.fork r10 8 0 (.fork r8 4 10 (.fork r7 9 6 (.endCut face53) (.endCut face65)) (.fork r7 9 6 (.endCut face54) (.endCut face45))) (.fork r8 4 10 (.fork r7 9 6 (.endCut face55) (.endCut face65)) (.fork r7 9 6 (.endCut face57) (.fork r9 9 6 (.endCut face57) (.endCut face58))))))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 16 → Fin 121 := ![0,38,1,18,4,5,6,39,7,8,9,10,30,11,13,31]

def test7 : PaidTree.Plan ledger 16 :=
  (.fork r1 4 10 (.fork r0 9 6 (.endCut face70) (.endCut face60)) (.fork r0 9 6 (.endCut face61) (.fork r12 2 14 (.endCut face62) (.endCut face63))))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 16 → Fin 121 := ![19,20,21,41,22,24,25,26,27,28,29,10,30,11,13,31]

def test8 : PaidTree.Plan ledger 16 :=
  (.fork r14 2 4 (.fork r7 9 6 (.endCut face64) (.endCut face65)) (.fork r7 9 6 (.endCut face70) (.fork r13 0 8 (.fork r9 9 6 (.endCut face70) (.fork r6 2 14 (.endCut face65) (.endCut face69))) (.fork r9 9 6 (.endCut face70) (.fork r6 2 14 (.endCut face65) (.endCut face69))))))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 16 → Fin 121 := ![0,38,1,18,2,4,6,39,7,8,9,10,30,11,13,31]

def test9 : PaidTree.Plan ledger 16 :=
  (.fork r5 2 4 (.endCut face71) (.endCut face72))

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 16 → Fin 121 := ![0,38,1,18,2,4,5,6,39,8,9,10,30,11,13,31]

def test10 : PaidTree.Plan ledger 16 :=
  (.fork r5 2 4 (.fork r15 8 3 (.endCut face73) (.fork r1 5 10 (.fork r0 9 7 (.endCut face53) (.endCut face42)) (.fork r0 9 7 (.endCut face54) (.endCut face45)))) (.fork r15 8 3 (.endCut face78) (.fork r16 10 5 (.fork r0 9 7 (.endCut face44) (.fork r12 2 14 (.endCut face45) (.endCut face80))) (.fork r0 9 7 (.endCut face70) (.fork r12 2 14 (.endCut face42) (.endCut face43))))))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 16 → Fin 121 := ![42,43,44,45,46,47,48,49,50,51,52,10,30,11,13,31]

def test11 : PaidTree.Plan ledger 16 :=
  (.fork r45 4 2 (.fork r35 10 7 (.fork r19 8 3 (.fork r18 0 4 (.endCut face149) (.fork r17 9 4 (.endCut face78) (.endCut face88))) (.fork r18 0 4 (.endCut face115) (.fork r17 9 4 (.endCut face44) (.endCut face88)))) (.fork r34 9 0 (.fork r31 2 14 (.fork r24 10 7 (.fork r22 3 4 (.endCut face89) (.fork r21 4 10 (.endCut face62) (.fork r20 8 4 (.endCut face73) (.endCut face88)))) (.fork r23 4 14 (.endCut face62) (.fork r22 3 4 (.endCut face94) (.fork r21 4 7 (.endCut face62) (.endCut face114))))) (.fork r24 10 7 (.fork r25 5 10 (.endCut face96) (.fork r22 3 4 (.endCut face97) (.fork r20 8 4 (.endCut face78) (.endCut face88)))) (.fork r30 4 2 (.fork r27 10 7 (.endCut face100) (.fork r26 5 7 (.endCut face107) (.endCut face102))) (.fork r25 5 7 (.fork r29 10 5 (.fork r22 3 4 (.endCut face103) (.fork r28 4 10 (.endCut face100) (.endCut face96))) (.fork r22 3 4 (.endCut face106) (.fork r28 4 5 (.endCut face107) (.endCut face69)))) (.fork r29 10 7 (.fork r22 3 4 (.endCut face109) (.fork r28 4 10 (.endCut face100) (.fork r20 8 4 (.endCut face78) (.endCut face100)))) (.fork r22 3 4 (.endCut face112) (.fork r28 4 7 (.endCut face102) (.endCut face114)))))))) (.fork r24 10 7 (.fork r22 3 4 (.endCut face115) (.fork r21 4 10 (.endCut face61) (.fork r20 8 4 (.endCut face149) (.endCut face88)))) (.fork r33 14 2 (.fork r22 3 4 (.fork r20 8 3 (.endCut face145) (.endCut face52)) (.fork r20 8 4 (.endCut face145) (.endCut face121))) (.fork r23 4 14 (.endCut face62) (.fork r32 4 3 (.fork r20 8 4 (.endCut face145) (.endCut face121)) (.fork r20 8 3 (.endCut face145) (.endCut face50)))))))) (.fork r35 10 7 (.fork r19 8 3 (.fork r40 2 4 (.fork r37 0 2 (.endCut face122) (.fork r36 9 2 (.endCut face73) (.endCut face124))) (.fork r37 0 4 (.endCut face122) (.fork r36 9 4 (.endCut face73) (.fork r39 10 4 (.fork r38 5 4 (.endCut face126) (.fork r18 0 2 (.endCut face149) (.endCut face128))) (.fork r18 0 2 (.endCut face149) (.fork r17 9 2 (.endCut face73) (.endCut face88))))))) (.fork r40 2 4 (.fork r37 0 2 (.endCut face134) (.fork r36 9 2 (.endCut face54) (.endCut face124))) (.fork r37 0 4 (.endCut face134) (.fork r36 9 4 (.endCut face54) (.fork r42 4 10 (.fork r18 0 2 (.endCut face115) (.fork r17 9 2 (.endCut face54) (.endCut face88))) (.fork r41 4 14 (.fork r23 2 14 (.endCut face88) (.fork r18 0 2 (.endCut face115) (.fork r17 9 2 (.endCut face54) (.endCut face88)))) (.fork r38 5 4 (.endCut face126) (.fork r18 0 2 (.endCut face115) (.fork r17 9 2 (.endCut face54) (.endCut face143)))))))))) (.fork r19 8 3 (.fork r43 7 10 (.fork r40 2 4 (.endCut face144) (.fork r18 0 2 (.endCut face145) (.fork r17 9 2 (.endCut face73) (.endCut face144)))) (.fork r40 2 4 (.fork r37 0 2 (.endCut face147) (.endCut face151)) (.fork r37 0 4 (.endCut face147) (.fork r36 9 4 (.endCut face73) (.fork r18 0 2 (.endCut face149) (.fork r17 9 2 (.endCut face73) (.endCut face151))))))) (.fork r24 10 7 (.fork r40 2 4 (.fork r37 0 2 (.endCut face150) (.endCut face151)) (.fork r18 0 2 (.fork r17 9 0 (.endCut face54) (.endCut face50)) (.fork r17 9 2 (.endCut face54) (.fork r37 0 4 (.endCut face150) (.endCut face151))))) (.fork r44 2 0 (.fork r17 9 2 (.endCut face45) (.endCut face155)) (.fork r17 9 0 (.endCut face45) (.endCut face58)))))))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 11 → Fin 121 := ![85,86,76,77,78,79,80,81,82,83,84]

def test12 : PaidTree.Plan ledger 11 :=
  (.fork r71 9 6 (.fork r60 4 10 (.endCut face158) (.fork r59 3 1 (.fork r50 3 2 (.fork r47 0 8 (.endCut face159) (.fork r46 7 8 (.endCut face160) (.endCut face161))) (.fork r49 0 7 (.fork r48 4 10 (.endCut face162) (.endCut face163)) (.fork r48 4 10 (.endCut face164) (.endCut face165)))) (.fork r58 2 1 (.fork r49 0 7 (.fork r48 4 10 (.endCut face166) (.fork r52 0 2 (.endCut face167) (.fork r51 10 2 (.endCut face168) (.endCut face222)))) (.fork r48 4 10 (.endCut face170) (.fork r53 7 8 (.endCut face171) (.endCut face172)))) (.fork r49 0 7 (.endCut face173) (.fork r53 7 8 (.endCut face174) (.fork r57 10 6 (.fork r56 4 9 (.endCut face175) (.fork r55 4 10 (.endCut face175) (.fork r54 0 7 (.endCut face177) (.endCut face178)))) (.fork r55 4 6 (.endCut face175) (.endCut face179)))))))) (.fork r60 4 10 (.endCut face180) (.fork r70 9 6 (.fork r61 1 3 (.fork r49 0 7 (.fork r53 0 8 (.endCut face181) (.fork r50 1 2 (.endCut face173) (.endCut face183))) (.fork r50 1 2 (.fork r53 7 8 (.endCut face174) (.endCut face179)) (.fork r53 7 8 (.endCut face194) (.fork r56 4 6 (.endCut face170) (.endCut face188))))) (.fork r50 3 2 (.fork r47 0 8 (.endCut face159) (.fork r46 7 8 (.endCut face160) (.endCut face161))) (.fork r49 0 7 (.fork r53 0 8 (.endCut face215) (.endCut face193)) (.fork r53 7 8 (.endCut face194) (.endCut face195))))) (.fork r69 7 0 (.fork r53 7 8 (.fork r63 1 2 (.endCut face196) (.fork r62 3 2 (.endCut face197) (.endCut face198))) (.fork r61 1 3 (.fork r48 4 10 (.endCut face199) (.fork r64 4 6 (.endCut face199) (.endCut face201))) (.fork r50 3 2 (.endCut face202) (.fork r48 4 10 (.endCut face203) (.fork r64 4 6 (.endCut face203) (.endCut face204)))))) (.fork r68 8 0 (.fork r61 1 3 (.fork r48 4 10 (.endCut face205) (.fork r64 4 6 (.endCut face205) (.endCut face206))) (.fork r48 4 10 (.endCut face207) (.fork r64 4 6 (.endCut face207) (.fork r66 9 6 (.endCut face208) (.fork r65 10 9 (.endCut face209) (.endCut face208)))))) (.fork r61 1 3 (.fork r50 1 2 (.endCut face211) (.endCut face212)) (.fork r50 3 2 (.endCut face213) (.fork r48 4 10 (.endCut face214) (.fork r64 4 6 (.endCut face214) (.fork r66 9 6 (.endCut face215) (.fork r65 10 9 (.fork r67 1 3 (.endCut face216) (.endCut face217)) (.endCut face218))))))))))))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 11 → Fin 121 := ![74,75,86,77,78,79,87,81,85,83,37]

def test13 : PaidTree.Plan ledger 11 :=
  (.fork r70 9 6 (.fork r69 7 8 (.fork r59 3 2 (.fork r48 4 10 (.endCut face310) (.fork r64 4 9 (.endCut face310) (.endCut face311))) (.fork r83 7 0 (.endCut face312) (.fork r48 4 10 (.endCut face296) (.fork r64 4 9 (.endCut face296) (.fork r94 9 6 (.endCut face294) (.endCut face314)))))) (.fork r48 4 10 (.fork r83 8 0 (.fork r59 3 2 (.endCut face303) (.fork r74 2 1 (.fork r96 4 10 (.endCut face309) (.fork r95 9 4 (.endCut face315) (.endCut face309))) (.endCut face305))) (.fork r59 3 2 (.endCut face297) (.endCut face317))) (.fork r64 4 9 (.fork r93 0 8 (.fork r59 3 2 (.endCut face297) (.endCut face317)) (.fork r59 3 2 (.endCut face303) (.fork r92 1 2 (.endCut face305) (.fork r97 10 6 (.endCut face309) (.endCut face318))))) (.fork r83 8 0 (.fork r59 3 2 (.endCut face319) (.fork r85 6 4 (.endCut face320) (.endCut face321))) (.fork r59 3 2 (.endCut face297) (.endCut face322)))))) (.fork r59 3 2 (.fork r74 3 1 (.fork r69 7 8 (.endCut face323) (.fork r98 10 9 (.fork r72 9 6 (.endCut face324) (.endCut face325)) (.endCut face324))) (.fork r69 7 8 (.endCut face326) (.fork r48 4 10 (.endCut face327) (.fork r101 6 1 (.fork r100 8 6 (.fork r99 5 6 (.endCut face328) (.endCut face329)) (.endCut face330)) (.fork r100 8 1 (.endCut face331) (.endCut face278)))))) (.fork r92 1 2 (.fork r48 4 10 (.fork r69 7 8 (.endCut face333) (.fork r83 8 0 (.endCut face334) (.fork r65 4 9 (.endCut face338) (.endCut face338)))) (.fork r69 7 8 (.fork r64 4 6 (.endCut face333) (.endCut face337)) (.fork r64 4 6 (.fork r83 8 0 (.endCut face334) (.endCut face338)) (.fork r102 6 9 (.endCut face339) (.endCut face340))))) (.fork r48 4 10 (.fork r69 7 8 (.endCut face341) (.fork r65 4 9 (.endCut face342) (.fork r93 0 8 (.endCut face343) (.endCut face344)))) (.fork r64 4 6 (.fork r69 7 8 (.endCut face341) (.fork r72 9 6 (.fork r93 0 8 (.endCut face343) (.endCut face344)) (.fork r66 9 4 (.endCut face345) (.endCut face346)))) (.fork r102 6 9 (.endCut face347) (.fork r69 7 8 (.endCut face348) (.endCut face349))))))))

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 11 → Fin 121 := ![74,75,76,77,78,79,80,81,85,83,84]

def test14 : PaidTree.Plan ledger 11 :=
  (.fork r81 1 2 (.fork r71 9 6 (.fork r60 4 10 (.endCut face253) (.fork r48 4 10 (.fork r59 3 1 (.fork r49 8 7 (.endCut face254) (.endCut face255)) (.fork r84 4 6 (.fork r82 8 0 (.endCut face256) (.endCut face257)) (.fork r49 8 7 (.endCut face258) (.fork r83 7 0 (.endCut face259) (.endCut face260))))) (.fork r49 8 7 (.fork r83 8 0 (.endCut face261) (.fork r59 3 1 (.endCut face262) (.endCut face263))) (.fork r83 7 0 (.fork r84 10 6 (.fork r56 4 9 (.endCut face264) (.endCut face265)) (.fork r85 9 4 (.endCut face266) (.endCut face267))) (.fork r59 3 1 (.endCut face268) (.fork r58 2 1 (.fork r84 10 6 (.fork r56 4 9 (.endCut face269) (.endCut face270)) (.fork r56 4 9 (.endCut face260) (.endCut face271))) (.fork r56 4 9 (.endCut face272) (.fork r86 6 10 (.endCut face273) (.endCut face274))))))))) (.fork r60 4 10 (.endCut face275) (.fork r87 6 9 (.fork r61 1 3 (.fork r69 7 8 (.endCut face276) (.endCut face277)) (.fork r49 8 7 (.endCut face278) (.endCut face279))) (.fork r49 8 7 (.fork r59 3 1 (.endCut face280) (.fork r56 4 6 (.endCut face258) (.fork r83 8 0 (.endCut face281) (.endCut face282)))) (.fork r59 3 1 (.fork r56 4 6 (.endCut face255) (.endCut face283)) (.fork r56 4 6 (.endCut face284) (.fork r83 7 0 (.endCut face285) (.fork r50 1 2 (.endCut face286) (.endCut face287))))))))) (.fork r60 4 10 (.fork r71 9 6 (.endCut face288) (.fork r70 9 6 (.endCut face288) (.endCut face289))) (.fork r71 9 6 (.fork r69 7 8 (.fork r83 7 0 (.fork r88 10 4 (.endCut face290) (.fork r59 3 2 (.endCut face291) (.endCut face292))) (.fork r88 10 4 (.fork r59 3 2 (.endCut face293) (.endCut face294)) (.fork r59 3 2 (.endCut face295) (.endCut face296)))) (.fork r93 0 8 (.fork r59 3 2 (.endCut face297) (.fork r88 10 4 (.endCut face298) (.fork r74 2 1 (.endCut face299) (.endCut face300)))) (.fork r88 10 4 (.fork r59 3 2 (.endCut face319) (.endCut face302)) (.fork r59 3 2 (.endCut face303) (.fork r84 4 6 (.endCut face304) (.fork r92 1 2 (.endCut face305) (.fork r91 10 6 (.fork r89 9 4 (.endCut face315) (.endCut face315)) (.fork r90 10 4 (.endCut face315) (.endCut face309))))))))) (.proved selector13 node13))))

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 11 → Fin 121 := ![74,75,76,77,78,79,80,81,82,83,84]

def test15 : PaidTree.Plan ledger 11 :=
  (.fork r103 0 8 (.fork r81 1 2 (.proved selector12 node12) (.fork r60 4 10 (.fork r71 9 6 (.endCut face219) (.endCut face220)) (.fork r71 9 6 (.fork r49 0 7 (.fork r59 3 2 (.endCut face221) (.endCut face222)) (.fork r61 2 3 (.endCut face223) (.endCut face224))) (.fork r70 9 6 (.fork r49 0 7 (.fork r59 3 2 (.endCut face221) (.endCut face222)) (.fork r61 2 3 (.endCut face223) (.endCut face224))) (.fork r61 2 3 (.fork r74 2 1 (.fork r73 9 10 (.endCut face225) (.fork r72 9 6 (.endCut face225) (.endCut face227))) (.fork r48 4 10 (.fork r69 7 0 (.endCut face230) (.endCut face229)) (.fork r69 7 0 (.endCut face230) (.fork r64 4 6 (.endCut face229) (.endCut face231))))) (.fork r74 3 1 (.fork r69 7 0 (.endCut face232) (.fork r73 9 10 (.fork r75 9 4 (.endCut face235) (.endCut face239)) (.fork r72 9 6 (.fork r75 10 4 (.endCut face235) (.endCut face239)) (.fork r77 4 6 (.endCut face239) (.fork r75 10 4 (.fork r76 2 3 (.endCut face237) (.endCut face238)) (.endCut face239)))))) (.fork r69 7 0 (.fork r48 4 10 (.endCut face240) (.fork r64 4 6 (.endCut face240) (.endCut face241))) (.fork r68 8 0 (.fork r48 4 10 (.endCut face242) (.fork r64 4 6 (.endCut face242) (.fork r66 9 6 (.endCut face243) (.fork r79 9 10 (.endCut face243) (.fork r78 8 1 (.endCut face244) (.endCut face245)))))) (.fork r48 4 10 (.endCut face246) (.fork r64 4 6 (.endCut face246) (.fork r66 9 6 (.endCut face248) (.fork r79 9 10 (.endCut face248) (.fork r76 2 1 (.endCut face249) (.fork r80 4 6 (.endCut face246) (.fork r67 2 3 (.endCut face251) (.endCut face252)))))))))))))))) (.proved selector14 node14))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
