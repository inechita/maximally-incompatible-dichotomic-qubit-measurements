import QubitMeasurements.Seven.TenJoint1529AltLeftCut00
import QubitMeasurements.Seven.TenJoint1529AltLeftCut01
import QubitMeasurements.Seven.TenJoint1529AltLeftCut02
import QubitMeasurements.Seven.TenJoint1529AltLeftRule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 15 → Fin 167 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test0 : PaidTree.Plan ledger 15 :=
  (.fork r21 1 0 (.fork r4 8 6 (.endCut face0) (.fork r3 1 13 (.endCut face1) (.fork r2 1 12 (.endCut face1) (.fork r1 1 3 (.fork r0 1 6 (.endCut face1) (.endCut face4)) (.fork r0 3 6 (.endCut face5) (.endCut face6)))))) (.fork r4 8 6 (.fork r9 1 9 (.endCut face0) (.fork r2 0 12 (.endCut face8) (.fork r8 4 11 (.endCut face9) (.fork r7 4 10 (.fork r5 1 0 (.endCut face9) (.endCut face9)) (.fork r6 0 1 (.endCut face12) (.endCut face13)))))) (.fork r6 0 1 (.fork r15 3 0 (.fork r11 5 3 (.endCut face14) (.fork r10 3 13 (.endCut face34) (.endCut face21))) (.fork r14 0 6 (.fork r12 10 1 (.endCut face17) (.endCut face18)) (.fork r13 0 13 (.endCut face19) (.endCut face20)))) (.fork r15 3 1 (.fork r11 5 3 (.endCut face14) (.fork r16 13 0 (.endCut face21) (.fork r10 3 13 (.endCut face34) (.endCut face21)))) (.fork r20 6 1 (.fork r3 0 13 (.fork r13 1 13 (.endCut face18) (.endCut face22)) (.fork r17 6 4 (.endCut face23) (.endCut face24))) (.fork r3 0 13 (.endCut face18) (.fork r2 0 12 (.endCut face18) (.fork r19 6 8 (.fork r1 0 3 (.fork r18 0 6 (.endCut face18) (.fork r17 1 4 (.endCut face4) (.endCut face24))) (.fork r18 3 6 (.endCut face21) (.endCut face29))) (.fork r1 0 3 (.fork r18 0 8 (.endCut face18) (.endCut face30)) (.fork r18 3 8 (.endCut face21) (.endCut face31)))))))))))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 15 → Fin 167 := ![34,35,36,37,38,39,40,41,42,43,10,11,12,13,14]

def test1 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 15 → Fin 167 := ![34,35,44,36,38,39,40,41,42,43,10,11,12,13,14]

def test2 : PaidTree.Plan ledger 15 :=
  (.fork r22 2 1 (.endCut face5) (.endCut face34))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 15 → Fin 167 := ![34,35,44,36,37,38,40,41,42,43,10,11,12,13,14]

def test3 : PaidTree.Plan ledger 15 :=
  (.fork r24 1 2 (.endCut face35) (.fork r23 1 13 (.endCut face35) (.endCut face37)))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 15 → Fin 167 := ![34,35,44,36,37,38,39,40,42,43,10,11,12,13,14]

def test4 : PaidTree.Plan ledger 15 :=
  (.fork r22 2 1 (.endCut face38) (.endCut face39))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 15 → Fin 167 := ![34,35,44,36,37,38,39,40,41,43,10,11,12,13,14]

def test5 : PaidTree.Plan ledger 15 :=
  (.fork r22 2 1 (.endCut face0) (.endCut face41))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 15 → Fin 167 := ![87,58,74,50,51,52,65,54,55,56,57,10,12,13,14]

def test6 : PaidTree.Plan ledger 15 :=
  (.fork r65 6 0 (.fork r68 13 1 (.fork r53 6 9 (.endCut face120) (.endCut face119)) (.fork r67 13 2 (.fork r53 6 9 (.endCut face120) (.endCut face121)) (.fork r42 13 0 (.endCut face122) (.fork r66 13 4 (.endCut face123) (.endCut face124))))) (.fork r30 1 10 (.fork r80 2 10 (.fork r72 2 9 (.fork r69 1 4 (.endCut face125) (.endCut face139)) (.fork r71 2 4 (.fork r70 13 1 (.endCut face127) (.endCut face128)) (.endCut face129))) (.fork r57 3 2 (.fork r74 3 13 (.endCut face153) (.fork r73 5 3 (.endCut face14) (.endCut face132))) (.fork r54 2 6 (.fork r77 3 10 (.endCut face153) (.fork r76 4 1 (.endCut face139) (.fork r75 4 10 (.endCut face139) (.fork r63 4 0 (.endCut face139) (.endCut face157))))) (.fork r79 13 2 (.fork r63 4 0 (.endCut face137) (.endCut face138)) (.fork r71 10 4 (.fork r76 4 1 (.endCut face139) (.fork r63 4 0 (.endCut face139) (.fork r78 2 0 (.endCut face157) (.endCut face157)))) (.fork r72 10 9 (.endCut face139) (.endCut face129))))))) (.fork r35 1 13 (.fork r57 3 2 (.fork r74 3 13 (.endCut face153) (.fork r54 3 6 (.endCut face153) (.endCut face142))) (.fork r54 2 6 (.fork r76 4 10 (.endCut face139) (.fork r63 4 0 (.endCut face139) (.endCut face157))) (.fork r79 13 2 (.fork r63 4 0 (.endCut face137) (.endCut face138)) (.fork r69 10 4 (.fork r81 0 4 (.endCut face157) (.endCut face139)) (.endCut face139))))) (.fork r57 3 2 (.fork r54 3 6 (.endCut face249) (.endCut face142)) (.fork r64 6 2 (.fork r59 4 6 (.endCut face137) (.endCut face144)) (.fork r63 4 0 (.fork r25 1 12 (.endCut face139) (.fork r61 1 4 (.endCut face145) (.endCut face146))) (.fork r25 1 12 (.endCut face147) (.fork r29 3 1 (.fork r28 3 6 (.endCut face248) (.endCut face148)) (.fork r28 1 6 (.endCut face147) (.endCut face149))))))))))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 15 → Fin 167 := ![47,58,74,50,51,52,59,54,55,56,57,10,12,13,14]

def test7 : PaidTree.Plan ledger 15 :=
  (.fork r82 2 0 (.fork r50 3 2 (.fork r42 13 3 (.endCut face67) (.endCut face249)) (.fork r35 1 13 (.fork r46 6 2 (.fork r42 13 2 (.endCut face69) (.fork r43 13 6 (.endCut face69) (.fork r26 13 0 (.endCut face69) (.endCut face71)))) (.fork r45 2 13 (.fork r26 13 0 (.endCut face72) (.endCut face71)) (.fork r44 3 2 (.endCut face73) (.endCut face72)))) (.fork r46 6 2 (.fork r44 3 6 (.endCut face75) (.endCut face144)) (.fork r34 8 6 (.fork r25 1 12 (.endCut face78) (.fork r30 1 10 (.endCut face78) (.fork r29 3 1 (.fork r28 3 8 (.endCut face248) (.endCut face50)) (.fork r28 1 8 (.endCut face78) (.endCut face52))))) (.fork r25 1 12 (.fork r44 3 2 (.endCut face73) (.endCut face72)) (.fork r30 1 10 (.fork r47 4 2 (.endCut face155) (.endCut face72)) (.fork r29 3 1 (.fork r28 3 6 (.endCut face248) (.endCut face85)) (.fork r28 1 6 (.fork r48 2 4 (.endCut face72) (.endCut face155)) (.fork r49 5 1 (.endCut face86) (.endCut face70)))))))))) (.fork r34 8 6 (.fork r50 3 0 (.endCut face88) (.fork r65 8 0 (.fork r53 8 9 (.fork r51 10 2 (.fork r25 1 12 (.endCut face89) (.endCut face90)) (.fork r25 1 12 (.endCut face91) (.endCut face92))) (.fork r25 1 12 (.endCut face93) (.fork r30 1 10 (.endCut face93) (.fork r52 2 14 (.endCut face109) (.endCut face95))))) (.fork r30 1 10 (.fork r57 3 2 (.fork r54 3 8 (.endCut face153) (.endCut face97)) (.fork r54 2 8 (.endCut face98) (.fork r56 2 10 (.endCut face98) (.fork r55 2 9 (.endCut face98) (.endCut face101))))) (.fork r57 3 2 (.fork r54 3 8 (.endCut face249) (.endCut face97)) (.fork r64 8 2 (.fork r59 4 8 (.fork r25 1 12 (.fork r55 2 9 (.endCut face139) (.endCut face101)) (.fork r55 2 9 (.endCut face105) (.endCut face106))) (.fork r58 6 2 (.endCut face107) (.fork r25 1 12 (.endCut face98) (.endCut face109)))) (.fork r35 1 13 (.endCut face98) (.fork r63 4 0 (.fork r25 1 12 (.endCut face139) (.fork r61 1 4 (.endCut face98) (.fork r60 3 4 (.endCut face248) (.endCut face113)))) (.fork r25 1 12 (.endCut face98) (.fork r29 3 1 (.fork r28 3 8 (.endCut face248) (.endCut face115)) (.fork r28 1 8 (.endCut face98) (.fork r62 1 6 (.endCut face98) (.endCut face117)))))))))))) (.fork r50 3 0 (.fork r42 13 3 (.endCut face67) (.endCut face249)) (.proved selector6 node6))))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 15 → Fin 167 := ![47,116,49,50,51,127,59,54,65,121,57,84,12,13,77]

def test8 : PaidTree.Plan ledger 15 :=
  (.endCut face253)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 15 → Fin 167 := ![47,116,49,127,51,52,59,54,65,121,57,84,12,13,77]

def test9 : PaidTree.Plan ledger 15 :=
  (.endCut face153)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 15 → Fin 167 := ![47,116,49,50,127,52,59,54,65,121,57,84,12,13,77]

def test10 : PaidTree.Plan ledger 15 :=
  (.endCut face191)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 15 → Fin 167 := ![47,116,127,50,51,52,59,54,65,121,57,84,12,13,77]

def test11 : PaidTree.Plan ledger 15 :=
  (.endCut face78)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 15 → Fin 167 := ![47,116,49,50,51,52,59,54,127,121,57,84,12,13,77]

def test12 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 15 → Fin 167 := ![127,116,49,50,51,52,59,54,65,121,57,84,12,13,77]

def test13 : PaidTree.Plan ledger 15 :=
  (.endCut face196)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 15 → Fin 167 := ![47,116,49,50,51,52,59,127,65,121,57,84,12,13,77]

def test14 : PaidTree.Plan ledger 15 :=
  (.endCut face203)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 15 → Fin 167 := ![47,116,49,50,51,52,59,54,65,121,57,84,12,13,77]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {5,3,4,2,8,0,7}) (t := 127) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 127) node8 (by decide +kernel)
  · exact take_child (i := 3) (t := 127) node9 (by decide +kernel)
  · exact take_child (i := 4) (t := 127) node10 (by decide +kernel)
  · exact take_child (i := 2) (t := 127) node11 (by decide +kernel)
  · exact take_child (i := 8) (t := 127) node12 (by decide +kernel)
  · exact take_child (i := 0) (t := 127) node13 (by decide +kernel)
  · exact take_child (i := 7) (t := 127) node14 (by decide +kernel)

def selector16 : Fin 15 → Fin 167 := ![47,116,49,50,51,130,65,54,73,121,57,84,12,13,77]

def test16 : PaidTree.Plan ledger 15 :=
  (.endCut face253)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 15 → Fin 167 := ![47,116,49,130,51,52,65,54,73,121,57,84,12,13,77]

def test17 : PaidTree.Plan ledger 15 :=
  (.endCut face153)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 15 → Fin 167 := ![47,116,49,50,51,52,65,130,73,121,57,84,12,13,77]

def test18 : PaidTree.Plan ledger 15 :=
  (.endCut face203)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 15 → Fin 167 := ![130,116,49,50,51,52,65,54,73,121,57,84,12,13,77]

def test19 : PaidTree.Plan ledger 15 :=
  (.endCut face199)

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 15 → Fin 167 := ![47,116,49,50,130,52,65,54,73,121,57,84,12,13,77]

def test20 : PaidTree.Plan ledger 15 :=
  (.fork r106 2 9 (.endCut face207) (.endCut face206))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 15 → Fin 167 := ![47,116,130,50,51,52,65,54,73,121,57,84,12,13,77]

def test21 : PaidTree.Plan ledger 15 :=
  (.endCut face207)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 15 → Fin 167 := ![47,116,49,50,51,52,65,54,73,121,57,84,12,13,77]

theorem node22 : Proves ledger selector22 := by
  refine divide (g := {5,3,7,0,4,2}) (t := 130) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 130) node16 (by decide +kernel)
  · exact take_child (i := 3) (t := 130) node17 (by decide +kernel)
  · exact take_child (i := 7) (t := 130) node18 (by decide +kernel)
  · exact take_child (i := 0) (t := 130) node19 (by decide +kernel)
  · exact take_child (i := 4) (t := 130) node20 (by decide +kernel)
  · exact take_child (i := 2) (t := 130) node21 (by decide +kernel)

def selector23 : Fin 15 → Fin 167 := ![47,116,49,129,51,52,73,54,55,121,57,84,12,67,77]

def test23 : PaidTree.Plan ledger 15 :=
  (.endCut face67)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 15 → Fin 167 := ![47,116,49,50,51,129,73,54,55,121,57,84,12,67,77]

def test24 : PaidTree.Plan ledger 15 :=
  (.endCut face209)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 15 → Fin 167 := ![47,116,49,50,129,52,73,54,55,121,57,84,12,67,77]

def test25 : PaidTree.Plan ledger 15 :=
  (.fork r107 6 1 (.fork r86 8 1 (.endCut face191) (.endCut face223)) (.fork r106 2 9 (.endCut face72) (.endCut face213)))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 15 → Fin 167 := ![129,116,49,50,51,52,73,54,55,121,57,84,12,67,77]

def test26 : PaidTree.Plan ledger 15 :=
  (.endCut face216)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 15 → Fin 167 := ![47,116,49,50,51,52,73,129,55,121,57,84,12,67,77]

def test27 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 15 → Fin 167 := ![47,116,49,50,51,52,73,54,55,121,57,84,12,67,77]

theorem node28 : Proves ledger selector28 := by
  refine divide (g := {3,5,4,0,7}) (t := 129) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 129) node23 (by decide +kernel)
  · exact take_child (i := 5) (t := 129) node24 (by decide +kernel)
  · exact take_child (i := 4) (t := 129) node25 (by decide +kernel)
  · exact take_child (i := 0) (t := 129) node26 (by decide +kernel)
  · exact take_child (i := 7) (t := 129) node27 (by decide +kernel)

def selector29 : Fin 15 → Fin 167 := ![47,85,49,50,51,52,59,54,55,75,57,10,12,13,14]

def test29 : PaidTree.Plan ledger 15 :=
  (.fork r83 1 6 (.fork r39 0 9 (.fork r98 11 4 (.fork r96 10 4 (.endCut face174) (.fork r95 10 0 (.endCut face174) (.fork r94 10 9 (.endCut face174) (.endCut face183)))) (.fork r97 2 11 (.endCut face178) (.fork r95 10 0 (.endCut face174) (.fork r94 10 9 (.endCut face174) (.endCut face183))))) (.fork r98 11 4 (.fork r110 4 1 (.fork r104 3 9 (.endCut face153) (.fork r103 14 0 (.fork r102 0 9 (.fork r99 2 0 (.endCut face139) (.endCut face183)) (.fork r86 8 4 (.endCut face60) (.fork r101 2 11 (.endCut face185) (.fork r99 2 9 (.endCut face185) (.fork r100 12 1 (.endCut face186) (.endCut face187)))))) (.endCut face183))) (.fork r34 8 6 (.fork r103 14 0 (.fork r104 3 9 (.endCut face153) (.proved selector15 node15)) (.endCut face196)) (.fork r109 0 14 (.fork r105 13 9 (.fork r95 10 9 (.endCut face197) (.endCut face199)) (.endCut face199)) (.fork r104 3 9 (.endCut face153) (.fork r108 8 6 (.proved selector22 node22) (.fork r26 13 0 (.proved selector28 node28) (.endCut face216))))))) (.fork r104 3 9 (.endCut face153) (.fork r103 14 0 (.fork r106 2 9 (.endCut face185) (.fork r114 11 6 (.fork r101 2 4 (.endCut face185) (.fork r111 9 0 (.fork r100 12 1 (.endCut face186) (.endCut face187)) (.endCut face183))) (.fork r113 13 11 (.fork r112 6 0 (.endCut face223) (.endCut face224)) (.fork r26 13 0 (.endCut face225) (.endCut face240))))) (.endCut face227))))) (.fork r79 13 1 (.fork r88 6 4 (.fork r86 8 6 (.endCut face266) (.endCut face229)) (.fork r116 3 6 (.fork r115 0 3 (.endCut face230) (.endCut face231)) (.fork r39 0 9 (.endCut face232) (.fork r86 8 4 (.endCut face266) (.endCut face234))))) (.fork r26 13 0 (.fork r110 4 6 (.fork r39 0 9 (.fork r117 13 9 (.endCut face235) (.endCut face236)) (.fork r109 0 14 (.endCut face236) (.fork r86 8 4 (.endCut face60) (.endCut face237)))) (.fork r117 13 9 (.fork r86 8 6 (.endCut face60) (.endCut face229)) (.fork r86 8 6 (.endCut face60) (.endCut face238)))) (.fork r98 11 4 (.fork r110 4 6 (.fork r117 0 9 (.endCut face239) (.endCut face240)) (.fork r117 0 9 (.fork r96 10 4 (.endCut face174) (.endCut face239)) (.fork r66 13 4 (.endCut face242) (.endCut face240)))) (.fork r117 0 9 (.endCut face239) (.endCut face243))))))

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 15 → Fin 167 := ![47,48,49,50,51,52,53,54,55,56,57,10,12,13,14]

def test30 : PaidTree.Plan ledger 15 :=
  (.fork r119 2 1 (.fork r36 8 6 (.fork r25 2 12 (.endCut face42) (.endCut face92)) (.fork r35 2 13 (.fork r27 13 1 (.endCut face44) (.fork r26 13 0 (.endCut face72) (.endCut face71))) (.fork r34 8 6 (.fork r25 2 12 (.endCut face44) (.fork r30 2 10 (.endCut face44) (.fork r29 3 2 (.fork r28 3 8 (.endCut face248) (.endCut face50)) (.fork r28 2 8 (.endCut face44) (.endCut face52))))) (.fork r25 2 12 (.endCut face44) (.fork r30 2 10 (.endCut face44) (.fork r33 2 0 (.fork r31 3 2 (.endCut face54) (.endCut face55)) (.fork r29 3 2 (.fork r28 3 6 (.endCut face248) (.endCut face57)) (.fork r32 6 2 (.endCut face57) (.fork r31 3 0 (.endCut face54) (.endCut face55)))))))))) (.fork r36 8 6 (.fork r41 2 9 (.fork r25 1 12 (.endCut face42) (.endCut face92)) (.fork r40 1 14 (.endCut face60) (.fork r30 1 10 (.endCut face60) (.fork r39 0 9 (.fork r25 1 12 (.endCut face60) (.fork r37 1 2 (.endCut face93) (.endCut face90))) (.fork r25 1 12 (.endCut face60) (.fork r38 11 1 (.endCut face65) (.endCut face66))))))) (.fork r118 2 1 (.proved selector7 node7) (.fork r41 2 9 (.fork r57 3 1 (.fork r83 3 6 (.endCut face153) (.fork r79 13 3 (.fork r73 5 3 (.endCut face151) (.endCut face152)) (.endCut face153))) (.fork r83 1 6 (.fork r85 1 0 (.fork r43 13 1 (.fork r48 1 4 (.endCut face72) (.endCut face155)) (.fork r26 13 0 (.endCut face72) (.endCut face71))) (.fork r47 4 0 (.endCut face156) (.fork r84 10 1 (.endCut face157) (.endCut face71)))) (.fork r79 13 1 (.fork r88 6 4 (.fork r86 8 6 (.endCut face107) (.endCut face144)) (.fork r55 1 9 (.fork r85 6 0 (.endCut face160) (.endCut face156)) (.fork r87 0 6 (.endCut face162) (.endCut face163)))) (.fork r88 6 4 (.fork r26 13 0 (.endCut face164) (.endCut face165)) (.fork r92 13 9 (.fork r90 6 12 (.endCut face160) (.fork r89 6 9 (.endCut face160) (.fork r87 0 6 (.endCut face156) (.endCut face160)))) (.fork r91 0 13 (.endCut face139) (.fork r87 0 6 (.endCut face156) (.endCut face160)))))))) (.fork r57 3 1 (.fork r83 3 6 (.endCut face153) (.fork r79 13 3 (.fork r93 6 3 (.endCut face172) (.endCut face152)) (.endCut face153))) (.proved selector29 node29))))))

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 15 → Fin 167 := ![34,134,35,37,38,39,40,41,42,43,57,10,12,13,14]

def test31 : PaidTree.Plan ledger 15 :=
  (.fork r121 8 6 (.endCut face42) (.fork r23 2 13 (.fork r120 1 13 (.endCut face71) (.endCut face72)) (.endCut face44)))

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 15 → Fin 167 := ![34,134,35,44,38,39,40,41,42,43,57,10,12,13,14]

def test32 : PaidTree.Plan ledger 15 :=
  (.fork r22 3 2 (.endCut face248) (.endCut face249))

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 15 → Fin 167 := ![137,138,139,140,141,142,143,144,145,146,57,10,12,13,14]

def test33 : PaidTree.Plan ledger 15 :=
  (.fork r125 2 13 (.fork r122 1 9 (.endCut face252) (.endCut face253)) (.fork r124 2 3 (.fork r122 1 9 (.endCut face252) (.endCut face253)) (.fork r123 2 10 (.endCut face254) (.endCut face255))))

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 15 → Fin 167 := ![151,152,153,154,155,156,157,158,159,160,57,10,12,13,14]

def test34 : PaidTree.Plan ledger 15 :=
  (.fork r130 3 2 (.fork r128 8 7 (.endCut face256) (.fork r127 13 2 (.endCut face257) (.fork r126 13 3 (.endCut face261) (.endCut face259)))) (.fork r128 8 7 (.endCut face260) (.fork r126 13 2 (.endCut face261) (.fork r129 13 1 (.endCut face261) (.endCut face263)))))

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 15 → Fin 167 := ![34,134,35,44,37,38,39,40,41,43,57,10,12,13,14]

def test35 : PaidTree.Plan ledger 15 :=
  (.fork r22 3 2 (.endCut face264) (.fork r131 3 9 (.endCut face264) (.endCut face266)))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Left
