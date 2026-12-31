import QubitMeasurements.Seven.TenJoint1947AltCut00
import QubitMeasurements.Seven.TenJoint1947AltCut01
import QubitMeasurements.Seven.TenJoint1947AltCut02
import QubitMeasurements.Seven.TenJoint1947AltRule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 13 → Fin 217 := ![0,1,2,3,4,5,6,7,8,9,10,11,12]

def test0 : PaidTree.Plan ledger 13 :=
  (.fork r0 2 5 (.endCut face0) (.endCut face1))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 13 → Fin 217 := ![14,15,16,25,45,27,20,21,22,31,24,28,29]

def test1 : PaidTree.Plan ledger 13 :=
  (.fork r11 3 7 (.endCut face115) (.endCut face28))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 13 → Fin 217 := ![25,15,16,23,45,27,20,21,22,31,24,28,29]

def test2 : PaidTree.Plan ledger 13 :=
  (.fork r11 0 7 (.endCut face29) (.fork r12 0 1 (.endCut face30) (.endCut face31)))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 13 → Fin 217 := ![14,15,25,23,45,27,20,21,22,31,24,28,29]

def test3 : PaidTree.Plan ledger 13 :=
  (.fork r12 2 1 (.endCut face32) (.endCut face33))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 13 → Fin 217 := ![14,15,16,23,45,27,25,21,22,31,24,28,29]

def test4 : PaidTree.Plan ledger 13 :=
  (.fork r11 6 7 (.endCut face67) (.endCut face35))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 13 → Fin 217 := ![14,15,16,23,45,27,20,21,22,31,24,28,29]

theorem node5 : Proves ledger selector5 := by
  refine divide (g := {3,0,2,6}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 25) node1 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node2 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node3 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node4 (by decide +kernel)

def selector6 : Fin 13 → Fin 217 := ![14,15,16,36,60,42,20,21,22,32,24,35,29]

def test6 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 13 → Fin 217 := ![14,15,16,36,60,23,42,21,22,32,24,35,29]

def test7 : PaidTree.Plan ledger 13 :=
  (.fork r34 1 4 (.endCut face82) (.fork r26 3 10 (.fork r41 7 4 (.endCut face342) (.endCut face201)) (.fork r20 3 12 (.endCut face85) (.endCut face436))))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 13 → Fin 217 := ![14,15,42,36,60,23,20,21,22,32,24,35,29]

def test8 : PaidTree.Plan ledger 13 :=
  (.endCut face87)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 13 → Fin 217 := ![14,15,16,36,60,23,20,21,22,32,24,35,29]

theorem node9 : Proves ledger selector9 := by
  refine divide (g := {5,6,2}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 42) node6 (by decide +kernel)
  · exact take_child (i := 6) (t := 42) node7 (by decide +kernel)
  · exact take_child (i := 2) (t := 42) node8 (by decide +kernel)

def selector10 : Fin 13 → Fin 217 := ![14,15,16,36,48,23,20,21,22,9,24,28,12]

def test10 : PaidTree.Plan ledger 13 :=
  (.fork r42 6 4 (.fork r14 1 12 (.fork r22 3 12 (.endCut face59) (.fork r21 3 9 (.endCut face59) (.fork r20 3 1 (.endCut face59) (.endCut face60)))) (.fork r24 8 6 (.fork r25 1 11 (.endCut face56) (.endCut face61)) (.fork r21 3 9 (.fork r37 4 9 (.fork r34 1 6 (.endCut face59) (.fork r33 6 9 (.fork r30 1 3 (.endCut face280) (.fork r32 1 4 (.endCut face280) (.endCut face300))) (.fork r32 1 4 (.endCut face331) (.fork r30 1 3 (.endCut face331) (.endCut face67))))) (.fork r25 1 11 (.endCut face331) (.fork r34 1 6 (.endCut face331) (.fork r36 0 4 (.endCut face413) (.fork r35 1 4 (.endCut face331) (.fork r32 1 9 (.endCut face331) (.fork r30 1 3 (.endCut face331) (.endCut face67)))))))) (.fork r25 1 11 (.fork r27 12 4 (.endCut face314) (.endCut face74)) (.fork r30 1 9 (.fork r20 3 12 (.endCut face331) (.endCut face314)) (.fork r34 1 6 (.fork r38 4 12 (.endCut face74) (.endCut face314)) (.fork r36 0 4 (.endCut face413) (.fork r35 1 4 (.endCut face74) (.endCut face75))))))))) (.fork r14 1 12 (.fork r20 3 1 (.fork r39 1 4 (.endCut face76) (.fork r8 5 1 (.endCut face387) (.endCut face76))) (.fork r22 3 12 (.endCut face76) (.fork r21 3 9 (.endCut face76) (.endCut face78)))) (.fork r13 1 9 (.fork r40 3 1 (.fork r10 8 1 (.endCut face95) (.fork r8 5 12 (.endCut face387) (.endCut face76))) (.fork r20 3 12 (.fork r8 5 12 (.endCut face387) (.endCut face76)) (.fork r21 3 9 (.endCut face76) (.endCut face78)))) (.fork r24 8 4 (.fork r25 1 11 (.endCut face56) (.endCut face61)) (.fork r25 1 11 (.fork r40 3 9 (.fork r10 8 9 (.endCut face95) (.fork r8 5 12 (.endCut face387) (.endCut face76))) (.fork r20 3 12 (.fork r8 5 12 (.endCut face387) (.endCut face76)) (.endCut face80))) (.fork r10 8 9 (.endCut face61) (.proved selector9 node9)))))))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 13 → Fin 217 := ![14,15,16,60,53,26,20,21,22,31,24,35,29]

def test11 : PaidTree.Plan ledger 13 :=
  (.endCut face308)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 13 → Fin 217 := ![14,15,16,60,53,23,26,21,22,31,24,35,29]

def test12 : PaidTree.Plan ledger 13 :=
  (.fork r34 1 3 (.endCut face103) (.endCut face67))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 13 → Fin 217 := ![26,15,16,60,53,23,20,21,22,31,24,35,29]

def test13 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 13 → Fin 217 := ![14,15,26,60,53,23,20,21,22,31,24,35,29]

def test14 : PaidTree.Plan ledger 13 :=
  (.endCut face90)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 13 → Fin 217 := ![14,15,16,60,53,23,20,21,26,31,24,35,29]

def test15 : PaidTree.Plan ledger 13 :=
  (.endCut face95)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 13 → Fin 217 := ![14,26,16,60,53,23,20,21,22,31,24,35,29]

def test16 : PaidTree.Plan ledger 13 :=
  (.fork r10 8 9 (.endCut face95) (.fork r9 4 12 (.fork r8 5 12 (.endCut face387) (.endCut face19)) (.fork r3 5 4 (.endCut face387) (.fork r2 2 4 (.endCut face90) (.endCut face19)))))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 13 → Fin 217 := ![14,15,16,60,53,23,20,26,22,31,24,35,29]

def test17 : PaidTree.Plan ledger 13 :=
  (.endCut face342)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 13 → Fin 217 := ![14,15,16,60,53,23,20,21,22,31,24,35,29]

theorem node18 : Proves ledger selector18 := by
  refine divide (g := {5,6,0,2,8,1,7}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 26) node11 (by decide +kernel)
  · exact take_child (i := 6) (t := 26) node12 (by decide +kernel)
  · exact take_child (i := 0) (t := 26) node13 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node14 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node15 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node16 (by decide +kernel)
  · exact take_child (i := 7) (t := 26) node17 (by decide +kernel)

def selector19 : Fin 13 → Fin 217 := ![14,15,16,17,18,23,20,21,22,9,24,11,12]

def test19 : PaidTree.Plan ledger 13 :=
  (.fork r45 5 3 (.fork r1 8 11 (.endCut face38) (.fork r14 1 12 (.fork r22 5 12 (.endCut face257) (.fork r21 5 9 (.endCut face257) (.fork r20 5 1 (.endCut face257) (.endCut face268)))) (.fork r21 5 9 (.endCut face257) (.fork r31 5 4 (.fork r23 2 5 (.endCut face90) (.endCut face45)) (.fork r23 2 4 (.endCut face90) (.fork r30 1 9 (.endCut face46) (.fork r29 4 6 (.fork r26 5 10 (.endCut face257) (.fork r25 1 11 (.endCut face46) (.fork r24 8 4 (.endCut face38) (.endCut face81)))) (.fork r25 1 11 (.endCut face46) (.fork r28 10 4 (.fork r27 12 4 (.endCut face52) (.fork r24 8 6 (.endCut face38) (.endCut face54))) (.fork r24 8 6 (.endCut face38) (.endCut face54))))))))))) (.fork r44 4 3 (.fork r1 8 11 (.fork r25 1 8 (.endCut face56) (.endCut face57)) (.fork r23 2 4 (.endCut face90) (.proved selector10 node10))) (.fork r18 5 4 (.fork r23 2 3 (.endCut face90) (.endCut face89)) (.fork r23 2 3 (.endCut face90) (.fork r17 0 4 (.endCut face3) (.fork r1 8 11 (.endCut face95) (.fork r16 1 4 (.fork r5 5 1 (.endCut face387) (.fork r3 5 1 (.endCut face387) (.fork r2 2 1 (.endCut face90) (.endCut face11)))) (.fork r42 6 3 (.fork r24 8 6 (.endCut face95) (.fork r14 1 12 (.endCut face324) (.fork r37 3 9 (.fork r34 1 6 (.endCut face103) (.fork r33 6 9 (.fork r32 1 3 (.endCut face280) (.endCut face300)) (.fork r43 3 1 (.endCut face67) (.endCut face331)))) (.fork r25 1 11 (.endCut face331) (.fork r32 1 9 (.endCut face331) (.fork r34 1 6 (.endCut face331) (.fork r36 0 3 (.endCut face413) (.fork r35 1 3 (.endCut face331) (.endCut face67))))))))) (.fork r24 8 3 (.endCut face95) (.fork r14 1 12 (.fork r5 5 4 (.endCut face387) (.fork r8 5 1 (.endCut face387) (.fork r3 5 4 (.endCut face387) (.fork r2 2 4 (.endCut face90) (.endCut face19))))) (.fork r13 1 9 (.fork r10 8 1 (.endCut face95) (.fork r5 5 4 (.endCut face387) (.fork r9 4 12 (.fork r8 5 12 (.endCut face387) (.endCut face19)) (.fork r3 5 4 (.endCut face387) (.fork r2 2 4 (.endCut face90) (.endCut face19)))))) (.fork r5 5 4 (.endCut face308) (.fork r25 1 11 (.fork r10 8 9 (.endCut face95) (.fork r9 4 12 (.fork r8 5 12 (.endCut face387) (.endCut face19)) (.fork r3 5 4 (.endCut face387) (.fork r2 2 4 (.endCut face90) (.endCut face19))))) (.proved selector18 node18))))))))))))))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 13 → Fin 217 := ![14,15,16,17,18,19,20,21,22,9,10,11,12]

def test20 : PaidTree.Plan ledger 13 :=
  (.fork r46 3 5 (.fork r18 3 4 (.endCut face308) (.fork r17 0 4 (.endCut face3) (.fork r16 1 4 (.fork r7 8 10 (.endCut face12) (.fork r6 1 11 (.fork r1 8 11 (.endCut face12) (.endCut face8)) (.fork r5 3 1 (.endCut face308) (.fork r4 1 5 (.endCut face8) (.fork r3 3 1 (.endCut face387) (.fork r2 2 1 (.endCut face90) (.endCut face11))))))) (.fork r1 8 11 (.endCut face12) (.fork r7 8 10 (.endCut face12) (.fork r15 3 5 (.endCut face115) (.fork r14 1 12 (.fork r5 3 4 (.endCut face17) (.fork r9 4 1 (.fork r8 3 1 (.endCut face115) (.endCut face19)) (.fork r3 3 4 (.endCut face17) (.fork r2 2 4 (.endCut face0) (.endCut face19))))) (.fork r13 1 9 (.fork r5 3 4 (.endCut face17) (.fork r10 8 1 (.endCut face95) (.fork r9 4 12 (.fork r8 3 12 (.endCut face115) (.endCut face19)) (.fork r3 3 4 (.endCut face17) (.fork r2 2 4 (.endCut face0) (.endCut face19)))))) (.proved selector5 node5))))))))) (.fork r7 8 10 (.fork r19 3 8 (.endCut face95) (.endCut face37)) (.proved selector19 node19)))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 13 → Fin 217 := ![86,68,69,85,82,72,73,74,75,9,77,83,12]

def test21 : PaidTree.Plan ledger 13 :=
  (.endCut face131)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 13 → Fin 217 := ![67,68,86,85,82,72,73,74,75,9,77,83,12]

def test22 : PaidTree.Plan ledger 13 :=
  (.endCut face131)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 13 → Fin 217 := ![67,68,69,85,86,72,73,74,75,9,77,83,12]

def test23 : PaidTree.Plan ledger 13 :=
  (.endCut face131)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 13 → Fin 217 := ![67,68,69,85,82,72,73,74,86,9,77,83,12]

def test24 : PaidTree.Plan ledger 13 :=
  (.endCut face131)

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 13 → Fin 217 := ![67,68,69,85,82,72,86,74,75,9,77,83,12]

def test25 : PaidTree.Plan ledger 13 :=
  (.endCut face131)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 13 → Fin 217 := ![67,68,69,85,82,72,73,74,75,9,77,83,12]

theorem node26 : Proves ledger selector26 := by
  refine divide (g := {0,2,4,8,6}) (t := 86) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 86) node21 (by decide +kernel)
  · exact take_child (i := 2) (t := 86) node22 (by decide +kernel)
  · exact take_child (i := 4) (t := 86) node23 (by decide +kernel)
  · exact take_child (i := 8) (t := 86) node24 (by decide +kernel)
  · exact take_child (i := 6) (t := 86) node25 (by decide +kernel)

def selector27 : Fin 13 → Fin 217 := ![67,68,69,76,82,81,73,87,75,9,77,83,12]

def test27 : PaidTree.Plan ledger 13 :=
  (.fork r54 1 7 (.endCut face121) (.fork r53 1 12 (.endCut face121) (.fork r52 5 3 (.fork r51 9 7 (.fork r49 6 7 (.endCut face300) (.fork r48 0 7 (.endCut face3) (.endCut face125))) (.fork r50 1 9 (.endCut face121) (.endCut face125))) (.fork r49 6 7 (.endCut face300) (.endCut face129)))))

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 13 → Fin 217 := ![96,68,69,90,85,81,73,74,75,9,77,83,12]

def test28 : PaidTree.Plan ledger 13 :=
  (.endCut face115)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 13 → Fin 217 := ![67,68,69,90,85,96,73,74,75,9,77,83,12]

def test29 : PaidTree.Plan ledger 13 :=
  (.endCut face131)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 13 → Fin 217 := ![67,68,69,90,85,81,73,74,96,9,77,83,12]

def test30 : PaidTree.Plan ledger 13 :=
  (.endCut face115)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 13 → Fin 217 := ![67,68,69,90,85,81,96,74,75,9,77,83,12]

def test31 : PaidTree.Plan ledger 13 :=
  (.endCut face115)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 13 → Fin 217 := ![67,68,96,90,85,81,73,74,75,9,77,83,12]

def test32 : PaidTree.Plan ledger 13 :=
  (.endCut face115)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 13 → Fin 217 := ![67,68,69,90,85,81,73,74,75,9,77,83,12]

theorem node33 : Proves ledger selector33 := by
  refine divide (g := {0,5,8,6,2}) (t := 96) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 96) node28 (by decide +kernel)
  · exact take_child (i := 5) (t := 96) node29 (by decide +kernel)
  · exact take_child (i := 8) (t := 96) node30 (by decide +kernel)
  · exact take_child (i := 6) (t := 96) node31 (by decide +kernel)
  · exact take_child (i := 2) (t := 96) node32 (by decide +kernel)

def selector34 : Fin 13 → Fin 217 := ![67,68,69,87,82,81,73,74,75,9,77,83,12]

def test34 : PaidTree.Plan ledger 13 :=
  (.fork r54 1 3 (.endCut face130) (.fork r55 5 4 (.endCut face131) (.proved selector33 node33)))

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 13 → Fin 217 := ![67,68,87,76,82,81,73,74,75,9,77,83,12]

def test35 : PaidTree.Plan ledger 13 :=
  (.endCut face137)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 13 → Fin 217 := ![67,68,69,76,82,81,73,74,87,9,77,83,12]

def test36 : PaidTree.Plan ledger 13 :=
  (.fork r56 8 1 (.endCut face171) (.endCut face139))

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 13 → Fin 217 := ![67,68,69,76,82,81,73,74,75,9,77,83,12]

theorem node37 : Proves ledger selector37 := by
  refine divide (g := {7,3,2,8}) (t := 87) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 87) node27 (by decide +kernel)
  · exact take_child (i := 3) (t := 87) node34 (by decide +kernel)
  · exact take_child (i := 2) (t := 87) node35 (by decide +kernel)
  · exact take_child (i := 8) (t := 87) node36 (by decide +kernel)

def selector38 : Fin 13 → Fin 217 := ![67,68,69,100,71,78,73,74,75,9,77,83,91]

def test38 : PaidTree.Plan ledger 13 :=
  (.endCut face246)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 13 → Fin 217 := ![78,68,69,100,71,76,73,74,75,9,77,83,91]

def test39 : PaidTree.Plan ledger 13 :=
  (.endCut face167)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 13 → Fin 217 := ![67,68,69,100,71,76,78,74,75,9,77,83,91]

def test40 : PaidTree.Plan ledger 13 :=
  (.fork r75 6 1 (.fork r74 1 3 (.endCut face170) (.endCut face169)) (.endCut face170))

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 13 → Fin 217 := ![67,68,69,100,71,76,73,74,78,9,77,83,91]

def test41 : PaidTree.Plan ledger 13 :=
  (.fork r75 8 1 (.endCut face171) (.endCut face172))

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 13 → Fin 217 := ![67,68,78,100,71,76,73,74,75,9,77,83,91]

def test42 : PaidTree.Plan ledger 13 :=
  (.fork r75 2 1 (.endCut face1) (.endCut face174))

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 13 → Fin 217 := ![67,68,69,100,71,76,73,74,75,9,77,83,91]

theorem node43 : Proves ledger selector43 := by
  refine divide (g := {5,0,6,8,2}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 78) node38 (by decide +kernel)
  · exact take_child (i := 0) (t := 78) node39 (by decide +kernel)
  · exact take_child (i := 6) (t := 78) node40 (by decide +kernel)
  · exact take_child (i := 8) (t := 78) node41 (by decide +kernel)
  · exact take_child (i := 2) (t := 78) node42 (by decide +kernel)

def selector44 : Fin 13 → Fin 217 := ![67,68,110,107,82,84,73,74,75,100,77,83,91]

def test44 : PaidTree.Plan ledger 13 :=
  (.endCut face90)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 13 → Fin 217 := ![110,68,69,107,82,84,73,74,75,100,77,83,91]

def test45 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 13 → Fin 217 := ![67,68,69,107,82,84,73,74,110,100,77,83,91]

def test46 : PaidTree.Plan ledger 13 :=
  (.endCut face95)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 13 → Fin 217 := ![67,68,69,107,82,110,73,74,75,100,77,83,91]

def test47 : PaidTree.Plan ledger 13 :=
  (.endCut face176)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 13 → Fin 217 := ![67,68,69,107,82,84,110,74,75,100,77,83,91]

def test48 : PaidTree.Plan ledger 13 :=
  (.endCut face181)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 13 → Fin 217 := ![67,110,69,107,82,84,73,74,75,100,77,83,91]

def test49 : PaidTree.Plan ledger 13 :=
  (.endCut face182)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 13 → Fin 217 := ![67,68,69,107,82,84,73,110,75,100,77,83,91]

def test50 : PaidTree.Plan ledger 13 :=
  (.endCut face342)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 13 → Fin 217 := ![67,68,69,107,82,84,73,74,75,100,77,83,91]

theorem node51 : Proves ledger selector51 := by
  refine divide (g := {2,0,8,5,6,1,7}) (t := 110) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 110) node44 (by decide +kernel)
  · exact take_child (i := 0) (t := 110) node45 (by decide +kernel)
  · exact take_child (i := 8) (t := 110) node46 (by decide +kernel)
  · exact take_child (i := 5) (t := 110) node47 (by decide +kernel)
  · exact take_child (i := 6) (t := 110) node48 (by decide +kernel)
  · exact take_child (i := 1) (t := 110) node49 (by decide +kernel)
  · exact take_child (i := 7) (t := 110) node50 (by decide +kernel)

def selector52 : Fin 13 → Fin 217 := ![67,68,69,104,115,119,73,74,75,109,118,95,91]

def test52 : PaidTree.Plan ledger 13 :=
  (.endCut face203)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 13 → Fin 217 := ![67,68,69,104,115,76,119,74,75,109,118,95,91]

def test53 : PaidTree.Plan ledger 13 :=
  (.endCut face201)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 13 → Fin 217 := ![67,68,119,104,115,76,73,74,75,109,118,95,91]

def test54 : PaidTree.Plan ledger 13 :=
  (.endCut face202)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 13 → Fin 217 := ![67,68,69,104,115,76,73,74,75,109,118,95,91]

theorem node55 : Proves ledger selector55 := by
  refine divide (g := {5,6,2}) (t := 119) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 119) node52 (by decide +kernel)
  · exact take_child (i := 6) (t := 119) node53 (by decide +kernel)
  · exact take_child (i := 2) (t := 119) node54 (by decide +kernel)

def selector56 : Fin 13 → Fin 217 := ![67,68,69,104,107,119,73,74,75,109,115,95,91]

def test56 : PaidTree.Plan ledger 13 :=
  (.endCut face203)

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 13 → Fin 217 := ![67,68,119,104,107,76,73,74,75,109,115,95,91]

def test57 : PaidTree.Plan ledger 13 :=
  (.endCut face202)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 13 → Fin 217 := ![67,68,69,104,107,76,119,74,75,109,115,95,91]

def test58 : PaidTree.Plan ledger 13 :=
  (.fork r79 4 12 (.endCut face201) (.endCut face204))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 13 → Fin 217 := ![67,68,69,104,107,76,73,74,75,109,115,95,91]

theorem node59 : Proves ledger selector59 := by
  refine divide (g := {5,2,6}) (t := 119) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 119) node56 (by decide +kernel)
  · exact take_child (i := 2) (t := 119) node57 (by decide +kernel)
  · exact take_child (i := 6) (t := 119) node58 (by decide +kernel)

def selector60 : Fin 13 → Fin 217 := ![67,68,69,70,107,119,73,74,75,109,104,95,114]

def test60 : PaidTree.Plan ledger 13 :=
  (.endCut face203)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 13 → Fin 217 := ![67,68,119,70,107,76,73,74,75,109,104,95,114]

def test61 : PaidTree.Plan ledger 13 :=
  (.endCut face87)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 13 → Fin 217 := ![67,68,69,70,107,76,119,74,75,109,104,95,114]

def test62 : PaidTree.Plan ledger 13 :=
  (.fork r84 6 3 (.endCut face208) (.endCut face204))

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 13 → Fin 217 := ![67,68,69,70,107,76,73,74,75,109,104,95,114]

theorem node63 : Proves ledger selector63 := by
  refine divide (g := {5,2,6}) (t := 119) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 119) node60 (by decide +kernel)
  · exact take_child (i := 2) (t := 119) node61 (by decide +kernel)
  · exact take_child (i := 6) (t := 119) node62 (by decide +kernel)

def selector64 : Fin 13 → Fin 217 := ![67,68,69,70,114,119,73,74,75,109,104,95,98]

def test64 : PaidTree.Plan ledger 13 :=
  (.endCut face203)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 13 → Fin 217 := ![67,68,69,70,114,76,119,74,75,109,104,95,98]

def test65 : PaidTree.Plan ledger 13 :=
  (.fork r84 6 3 (.endCut face208) (.endCut face209))

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 13 → Fin 217 := ![67,68,119,70,114,76,73,74,75,109,104,95,98]

def test66 : PaidTree.Plan ledger 13 :=
  (.endCut face87)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 13 → Fin 217 := ![67,68,69,70,114,76,73,74,75,109,104,95,98]

theorem node67 : Proves ledger selector67 := by
  refine divide (g := {5,6,2}) (t := 119) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 119) node64 (by decide +kernel)
  · exact take_child (i := 6) (t := 119) node65 (by decide +kernel)
  · exact take_child (i := 2) (t := 119) node66 (by decide +kernel)

def selector68 : Fin 13 → Fin 217 := ![67,68,112,107,84,111,73,74,75,100,77,83,91]

def test68 : PaidTree.Plan ledger 13 :=
  (.endCut face90)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 13 → Fin 217 := ![112,68,69,107,84,111,73,74,75,100,77,83,91]

def test69 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 13 → Fin 217 := ![67,68,69,107,84,111,112,74,75,100,77,83,91]

def test70 : PaidTree.Plan ledger 13 :=
  (.fork r74 1 9 (.endCut face304) (.endCut face225))

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 13 → Fin 217 := ![67,68,69,107,84,111,73,74,112,100,77,83,91]

def test71 : PaidTree.Plan ledger 13 :=
  (.endCut face95)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 13 → Fin 217 := ![67,68,110,107,84,112,73,74,75,100,77,83,91]

def test72 : PaidTree.Plan ledger 13 :=
  (.endCut face90)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 13 → Fin 217 := ![110,68,69,107,84,112,73,74,75,100,77,83,91]

def test73 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 13 → Fin 217 := ![67,68,69,107,84,112,73,74,110,100,77,83,91]

def test74 : PaidTree.Plan ledger 13 :=
  (.endCut face95)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 13 → Fin 217 := ![67,68,69,107,110,112,73,74,75,100,77,83,91]

def test75 : PaidTree.Plan ledger 13 :=
  (.endCut face176)

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 13 → Fin 217 := ![67,68,69,107,84,112,110,74,75,100,77,83,91]

def test76 : PaidTree.Plan ledger 13 :=
  (.endCut face181)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 13 → Fin 217 := ![67,110,69,107,84,112,73,74,75,100,77,83,91]

def test77 : PaidTree.Plan ledger 13 :=
  (.endCut face182)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 13 → Fin 217 := ![67,68,69,107,84,112,73,110,75,100,77,83,91]

def test78 : PaidTree.Plan ledger 13 :=
  (.endCut face342)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 13 → Fin 217 := ![67,68,69,107,84,112,73,74,75,100,77,83,91]

theorem node79 : Proves ledger selector79 := by
  refine divide (g := {2,0,8,4,6,1,7}) (t := 110) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 110) node72 (by decide +kernel)
  · exact take_child (i := 0) (t := 110) node73 (by decide +kernel)
  · exact take_child (i := 8) (t := 110) node74 (by decide +kernel)
  · exact take_child (i := 4) (t := 110) node75 (by decide +kernel)
  · exact take_child (i := 6) (t := 110) node76 (by decide +kernel)
  · exact take_child (i := 1) (t := 110) node77 (by decide +kernel)
  · exact take_child (i := 7) (t := 110) node78 (by decide +kernel)

def selector80 : Fin 13 → Fin 217 := ![67,112,69,107,84,111,73,74,75,100,77,83,91]

def test80 : PaidTree.Plan ledger 13 :=
  (.fork r87 5 12 (.endCut face182) (.endCut face236))

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 13 → Fin 217 := ![67,68,69,107,84,111,73,112,75,100,77,83,91]

def test81 : PaidTree.Plan ledger 13 :=
  (.endCut face342)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 13 → Fin 217 := ![67,68,69,107,84,111,73,74,75,100,77,83,91]

theorem node82 : Proves ledger selector82 := by
  refine divide (g := {2,0,6,8,5,1,7}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 112) node68 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node69 (by decide +kernel)
  · exact take_child (i := 6) (t := 112) node70 (by decide +kernel)
  · exact take_child (i := 8) (t := 112) node71 (by decide +kernel)
  · exact take_child (i := 5) (t := 112) node79 (by decide +kernel)
  · exact take_child (i := 1) (t := 112) node80 (by decide +kernel)
  · exact take_child (i := 7) (t := 112) node81 (by decide +kernel)

def selector83 : Fin 13 → Fin 217 := ![67,68,124,107,111,123,73,74,75,100,77,83,91]

def test83 : PaidTree.Plan ledger 13 :=
  (.endCut face90)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 13 → Fin 217 := ![124,68,69,107,111,123,73,74,75,100,77,83,91]

def test84 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 13 → Fin 217 := ![67,68,69,107,111,123,124,74,75,100,77,83,91]

def test85 : PaidTree.Plan ledger 13 :=
  (.fork r74 1 9 (.endCut face304) (.endCut face225))

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 13 → Fin 217 := ![67,68,69,107,111,123,73,74,124,100,77,83,91]

def test86 : PaidTree.Plan ledger 13 :=
  (.endCut face226)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 13 → Fin 217 := ![67,124,69,107,111,123,73,74,75,100,77,83,91]

def test87 : PaidTree.Plan ledger 13 :=
  (.fork r79 3 12 (.endCut face235) (.endCut face236))

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 13 → Fin 217 := ![67,68,69,107,111,123,73,124,75,100,77,83,91]

def test88 : PaidTree.Plan ledger 13 :=
  (.endCut face229)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 13 → Fin 217 := ![67,68,69,107,111,123,73,74,75,100,77,83,91]

theorem node89 : Proves ledger selector89 := by
  refine divide (g := {2,0,6,8,1,7}) (t := 124) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 124) node83 (by decide +kernel)
  · exact take_child (i := 0) (t := 124) node84 (by decide +kernel)
  · exact take_child (i := 6) (t := 124) node85 (by decide +kernel)
  · exact take_child (i := 8) (t := 124) node86 (by decide +kernel)
  · exact take_child (i := 1) (t := 124) node87 (by decide +kernel)
  · exact take_child (i := 7) (t := 124) node88 (by decide +kernel)

def selector90 : Fin 13 → Fin 217 := ![80,68,69,107,123,76,73,74,75,109,77,83,91]

def test90 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 13 → Fin 217 := ![67,68,124,107,123,80,73,74,75,109,77,83,91]

def test91 : PaidTree.Plan ledger 13 :=
  (.endCut face90)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 13 → Fin 217 := ![124,68,69,107,123,80,73,74,75,109,77,83,91]

def test92 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 13 → Fin 217 := ![67,68,69,107,123,80,124,74,75,109,77,83,91]

def test93 : PaidTree.Plan ledger 13 :=
  (.endCut face225)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 13 → Fin 217 := ![67,68,69,107,123,80,73,74,124,109,77,83,91]

def test94 : PaidTree.Plan ledger 13 :=
  (.endCut face226)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 13 → Fin 217 := ![67,124,69,107,123,80,73,74,75,109,77,83,91]

def test95 : PaidTree.Plan ledger 13 :=
  (.fork r79 3 12 (.endCut face235) (.endCut face236))

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 13 → Fin 217 := ![67,68,69,107,123,80,73,124,75,109,77,83,91]

def test96 : PaidTree.Plan ledger 13 :=
  (.endCut face229)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 13 → Fin 217 := ![67,68,69,107,123,80,73,74,75,109,77,83,91]

theorem node97 : Proves ledger selector97 := by
  refine divide (g := {2,0,6,8,1,7}) (t := 124) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 124) node91 (by decide +kernel)
  · exact take_child (i := 0) (t := 124) node92 (by decide +kernel)
  · exact take_child (i := 6) (t := 124) node93 (by decide +kernel)
  · exact take_child (i := 8) (t := 124) node94 (by decide +kernel)
  · exact take_child (i := 1) (t := 124) node95 (by decide +kernel)
  · exact take_child (i := 7) (t := 124) node96 (by decide +kernel)

def selector98 : Fin 13 → Fin 217 := ![67,68,69,107,123,76,80,74,75,109,77,83,91]

def test98 : PaidTree.Plan ledger 13 :=
  (.fork r86 1 11 (.endCut face304) (.endCut face301))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 13 → Fin 217 := ![67,68,80,107,123,76,73,74,75,109,77,83,91]

def test99 : PaidTree.Plan ledger 13 :=
  (.endCut face90)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 13 → Fin 217 := ![67,80,69,107,123,76,73,74,75,109,77,83,91]

def test100 : PaidTree.Plan ledger 13 :=
  (.fork r79 3 12 (.fork r88 4 12 (.endCut face184) (.endCut face241)) (.fork r78 3 10 (.endCut face241) (.fork r80 8 9 (.endCut face95) (.endCut face233))))

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 13 → Fin 217 := ![67,68,69,107,123,76,73,74,80,109,77,83,91]

def test101 : PaidTree.Plan ledger 13 :=
  (.endCut face95)

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 13 → Fin 217 := ![67,68,69,107,123,76,73,80,75,109,77,83,91]

def test102 : PaidTree.Plan ledger 13 :=
  (.endCut face342)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 13 → Fin 217 := ![67,68,69,107,123,76,73,74,75,109,77,83,91]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {0,5,6,2,1,8,7}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 80) node90 (by decide +kernel)
  · exact take_child (i := 5) (t := 80) node97 (by decide +kernel)
  · exact take_child (i := 6) (t := 80) node98 (by decide +kernel)
  · exact take_child (i := 2) (t := 80) node99 (by decide +kernel)
  · exact take_child (i := 1) (t := 80) node100 (by decide +kernel)
  · exact take_child (i := 8) (t := 80) node101 (by decide +kernel)
  · exact take_child (i := 7) (t := 80) node102 (by decide +kernel)

def selector104 : Fin 13 → Fin 217 := ![67,68,69,70,71,76,73,74,75,9,77,83,12]

def test104 : PaidTree.Plan ledger 13 :=
  (.fork r53 1 12 (.fork r73 3 12 (.fork r58 5 4 (.endCut face131) (.fork r63 5 1 (.endCut face131) (.fork r62 5 12 (.endCut face131) (.fork r61 5 4 (.endCut face144) (.endCut face145))))) (.fork r72 3 9 (.fork r63 5 1 (.endCut face131) (.fork r58 5 4 (.endCut face131) (.fork r64 7 1 (.endCut face341) (.fork r61 5 4 (.endCut face144) (.endCut face145))))) (.fork r71 3 1 (.fork r58 5 4 (.endCut face131) (.fork r63 5 1 (.endCut face131) (.fork r65 0 3 (.endCut face413) (.fork r61 5 4 (.endCut face236) (.endCut face145))))) (.fork r70 3 10 (.fork r58 5 4 (.endCut face131) (.fork r65 0 1 (.endCut face413) (.fork r66 5 10 (.endCut face131) (.fork r61 5 4 (.endCut face236) (.endCut face145))))) (.fork r58 5 4 (.endCut face176) (.fork r69 4 3 (.fork r65 0 1 (.endCut face413) (.endCut face162)) (.fork r65 0 1 (.endCut face413) (.fork r68 6 1 (.endCut face303) (.fork r67 7 10 (.endCut face341) (.endCut face165)))))))))) (.fork r72 3 9 (.proved selector43 node43) (.fork r58 5 4 (.endCut face176) (.fork r61 5 4 (.fork r76 5 3 (.endCut face176) (.proved selector51 node51)) (.fork r76 4 3 (.fork r74 1 9 (.fork r71 3 12 (.fork r79 4 12 (.endCut face184) (.fork r78 4 10 (.endCut face184) (.fork r77 4 5 (.endCut face186) (.endCut face236)))) (.fork r70 3 10 (.fork r78 4 10 (.endCut face76) (.fork r80 8 1 (.endCut face95) (.endCut face189))) (.fork r80 8 1 (.endCut face37) (.endCut face191)))) (.fork r86 1 11 (.fork r71 3 12 (.fork r79 4 12 (.endCut face184) (.fork r78 4 10 (.endCut face184) (.fork r80 8 9 (.endCut face95) (.endCut face189)))) (.fork r70 3 10 (.fork r78 4 10 (.endCut face76) (.fork r80 8 9 (.endCut face95) (.endCut face189))) (.fork r80 8 9 (.endCut face37) (.fork r81 3 1 (.endCut face189) (.endCut face191))))) (.fork r70 3 10 (.fork r78 4 10 (.fork r83 1 10 (.fork r82 7 1 (.endCut face121) (.endCut face108)) (.proved selector55 node55)) (.proved selector59 node59)) (.fork r85 12 4 (.proved selector63 node63) (.fork r63 5 12 (.endCut face257) (.proved selector67 node67)))))) (.fork r90 5 4 (.proved selector82 node82) (.fork r89 5 4 (.proved selector89 node89) (.fork r74 1 9 (.fork r79 3 12 (.fork r80 8 1 (.endCut face95) (.fork r88 4 12 (.endCut face184) (.endCut face241))) (.fork r78 3 10 (.fork r80 8 1 (.endCut face95) (.endCut face241)) (.fork r80 8 1 (.endCut face95) (.endCut face233)))) (.proved selector103 node103)))))))))

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 13 → Fin 217 := ![67,68,69,70,71,72,73,74,75,9,10,11,12]

def test105 : PaidTree.Plan ledger 13 :=
  (.fork r91 3 5 (.fork r60 8 11 (.endCut face12) (.fork r59 8 10 (.endCut face12) (.fork r58 3 4 (.endCut face131) (.fork r57 3 5 (.fork r47 4 3 (.endCut face115) (.proved selector26 node26)) (.proved selector37 node37))))) (.fork r59 8 10 (.endCut face37) (.fork r60 8 11 (.endCut face37) (.proved selector104 node104))))

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 13 → Fin 217 := ![0,1,126,2,3,4,6,7,8,9,10,11,12]

def test106 : PaidTree.Plan ledger 13 :=
  (.fork r92 8 10 (.endCut face37) (.endCut face246))

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 13 → Fin 217 := ![0,1,126,133,147,4,13,7,8,9,127,129,12]

def test107 : PaidTree.Plan ledger 13 :=
  (.fork r112 3 12 (.fork r103 0 4 (.endCut face3) (.fork r100 1 4 (.fork r116 2 4 (.endCut face90) (.fork r129 5 4 (.endCut face280) (.fork r118 5 1 (.endCut face280) (.endCut face324)))) (.fork r95 6 5 (.endCut face308) (.fork r93 0 5 (.endCut face3) (.fork r130 1 5 (.endCut face280) (.endCut face300)))))) (.fork r110 3 9 (.fork r103 0 4 (.endCut face3) (.fork r100 1 4 (.fork r120 5 4 (.fork r116 2 4 (.endCut face90) (.fork r115 2 5 (.endCut face90) (.endCut face280))) (.fork r132 4 1 (.fork r131 6 1 (.endCut face257) (.endCut face310)) (.fork r115 2 4 (.endCut face90) (.endCut face324)))) (.fork r95 6 5 (.endCut face308) (.fork r93 0 5 (.endCut face3) (.fork r130 1 5 (.endCut face280) (.endCut face300)))))) (.fork r143 5 3 (.fork r106 2 5 (.endCut face90) (.fork r103 0 4 (.endCut face413) (.fork r100 1 4 (.fork r116 2 4 (.endCut face90) (.fork r134 10 4 (.endCut face314) (.fork r133 3 10 (.endCut face331) (.endCut face314)))) (.fork r99 1 11 (.fork r133 3 10 (.endCut face331) (.endCut face314)) (.fork r102 1 9 (.fork r135 10 5 (.endCut face314) (.endCut face304)) (.fork r101 1 12 (.fork r136 5 10 (.endCut face304) (.endCut face314)) (.fork r136 5 10 (.fork r128 6 10 (.endCut face266) (.endCut face319)) (.fork r138 0 5 (.endCut face413) (.fork r137 1 5 (.endCut face314) (.endCut face319)))))))))) (.fork r106 2 3 (.endCut face90) (.fork r103 0 4 (.endCut face413) (.fork r100 1 4 (.fork r116 2 4 (.endCut face90) (.fork r123 6 4 (.endCut face268) (.fork r139 1 5 (.endCut face324) (.endCut face331)))) (.fork r142 3 5 (.fork r141 0 3 (.endCut face413) (.fork r140 1 3 (.fork r118 5 4 (.endCut face331) (.endCut face324)) (.fork r95 6 5 (.endCut face308) (.fork r93 0 5 (.endCut face3) (.fork r99 1 11 (.endCut face331) (.endCut face330)))))) (.fork r99 1 11 (.endCut face331) (.fork r138 0 3 (.endCut face413) (.fork r141 0 5 (.endCut face413) (.fork r140 1 5 (.endCut face331) (.fork r137 1 3 (.endCut face331) (.endCut face330)))))))))))))

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 13 → Fin 217 := ![0,1,126,133,3,4,13,7,8,9,127,129,12]

def test108 : PaidTree.Plan ledger 13 :=
  (.fork r111 3 4 (.fork r98 3 5 (.fork r103 0 3 (.endCut face3) (.fork r100 1 3 (.fork r96 6 4 (.endCut face277) (.fork r120 5 3 (.fork r116 2 3 (.endCut face90) (.fork r115 2 5 (.endCut face90) (.fork r114 4 5 (.endCut face280) (.fork r113 3 12 (.endCut face285) (.endCut face282))))) (.fork r115 2 3 (.endCut face90) (.fork r119 5 4 (.fork r117 0 5 (.endCut face3) (.fork r114 4 3 (.endCut face280) (.endCut face285))) (.fork r117 0 4 (.endCut face3) (.fork r118 5 1 (.endCut face280) (.endCut face324))))))) (.fork r96 6 4 (.endCut face250) (.fork r95 6 5 (.fork r93 0 6 (.endCut face3) (.endCut face250)) (.fork r93 0 5 (.endCut face3) (.fork r94 5 1 (.endCut face300) (.endCut face285))))))) (.fork r103 0 5 (.endCut face29) (.fork r100 1 5 (.fork r116 2 5 (.endCut face90) (.fork r126 12 5 (.fork r124 3 9 (.fork r122 7 5 (.endCut face341) (.fork r121 8 5 (.endCut face56) (.endCut face295))) (.fork r123 6 5 (.endCut face296) (.endCut face297))) (.fork r125 3 12 (.endCut face300) (.fork r124 3 9 (.endCut face300) (.endCut face297))))) (.fork r125 3 12 (.endCut face300) (.fork r124 3 9 (.endCut face300) (.fork r99 1 11 (.endCut face297) (.endCut face301))))))) (.fork r109 5 4 (.fork r112 3 12 (.fork r103 0 5 (.endCut face29) (.fork r100 1 5 (.fork r116 2 5 (.endCut face90) (.fork r125 4 12 (.endCut face280) (.fork r124 4 9 (.endCut face280) (.endCut face303)))) (.fork r125 4 12 (.endCut face300) (.fork r124 4 9 (.endCut face300) (.fork r99 1 11 (.endCut face304) (.fork r101 1 3 (.endCut face304) (.endCut face301))))))) (.fork r110 3 9 (.fork r103 0 5 (.endCut face29) (.fork r100 1 5 (.fork r116 2 5 (.endCut face90) (.fork r124 4 9 (.endCut face280) (.endCut face303))) (.fork r124 4 9 (.endCut face300) (.fork r99 1 11 (.endCut face304) (.fork r102 1 3 (.endCut face304) (.fork r101 1 12 (.endCut face304) (.endCut face301))))))) (.fork r103 0 5 (.endCut face413) (.fork r100 1 5 (.fork r116 2 5 (.endCut face90) (.fork r127 5 10 (.endCut face304) (.endCut face305))) (.fork r99 1 11 (.endCut face304) (.fork r102 1 9 (.endCut face304) (.fork r101 1 12 (.endCut face304) (.fork r128 6 10 (.endCut face266) (.endCut face307))))))))) (.proved selector107 node107)))

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 13 → Fin 217 := ![0,1,126,2,3,4,5,7,8,9,10,11,12]

def test109 : PaidTree.Plan ledger 13 :=
  (.fork r0 3 6 (.fork r97 8 11 (.endCut face12) (.fork r96 3 4 (.endCut face250) (.fork r95 3 5 (.fork r93 0 3 (.endCut face3) (.endCut face250)) (.fork r93 0 5 (.endCut face3) (.fork r92 8 10 (.endCut face12) (.fork r94 5 1 (.endCut face300) (.endCut face285))))))) (.fork r92 8 10 (.endCut face37) (.fork r97 8 11 (.endCut face37) (.fork r144 6 3 (.fork r112 6 12 (.endCut face257) (.fork r111 6 4 (.fork r98 6 5 (.endCut face257) (.endCut face258)) (.fork r110 6 9 (.fork r98 4 5 (.endCut face257) (.endCut face258)) (.fork r109 5 4 (.fork r103 0 5 (.endCut face413) (.fork r102 1 9 (.endCut face262) (.fork r101 1 12 (.endCut face262) (.fork r100 1 5 (.endCut face262) (.fork r99 1 11 (.endCut face262) (.endCut face266)))))) (.fork r102 1 9 (.fork r103 0 4 (.endCut face413) (.endCut face268)) (.fork r101 1 12 (.fork r103 0 4 (.endCut face413) (.endCut face268)) (.fork r103 0 4 (.endCut face413) (.fork r108 1 10 (.fork r104 6 1 (.endCut face257) (.endCut face268)) (.fork r107 6 5 (.endCut face272) (.fork r106 2 5 (.endCut face90) (.fork r100 1 4 (.endCut face274) (.fork r99 1 11 (.endCut face46) (.fork r105 5 10 (.endCut face266) (.endCut face276)))))))))))))) (.proved selector108 node108)))))

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
