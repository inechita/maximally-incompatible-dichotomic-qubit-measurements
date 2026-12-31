import QubitMeasurements.Seven.TenEnd837Cut0
import QubitMeasurements.Seven.TenEnd837Cut3
import QubitMeasurements.Seven.TenEnd837Rule0

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 13 → Fin 150 := ![0,1,13,3,4,5,6,7,15,9,10,11,12]

def test0 : PaidTree.Plan ledger 13 :=
  (.endCut face0)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 13 → Fin 150 := ![0,1,13,3,4,5,15,7,8,9,10,11,12]

def test1 : PaidTree.Plan ledger 13 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 13 → Fin 150 := ![0,1,15,3,4,5,6,7,8,9,10,11,12]

def test2 : PaidTree.Plan ledger 13 :=
  (.fork r2 10 7 (.fork r0 10 4 (.endCut face2) (.endCut face25)) (.fork r1 10 4 (.fork r0 7 4 (.endCut face4) (.endCut face25)) (.endCut face25)))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 13 → Fin 150 := ![0,1,13,3,4,15,6,7,8,9,10,11,12]

def test3 : PaidTree.Plan ledger 13 :=
  (.fork r13 11 10 (.fork r11 12 10 (.fork r1 10 4 (.fork r7 9 7 (.fork r4 9 2 (.fork r3 11 1 (.endCut face6) (.endCut face90)) (.endCut face8)) (.fork r6 12 4 (.fork r5 9 2 (.endCut face9) (.endCut face8)) (.endCut face11))) (.endCut face11)) (.fork r5 9 2 (.fork r10 12 2 (.fork r9 9 2 (.fork r8 2 1 (.endCut face12) (.endCut face90)) (.endCut face8)) (.endCut face8)) (.endCut face8))) (.fork r12 11 2 (.fork r5 9 2 (.fork r10 12 2 (.fork r9 9 2 (.fork r8 2 1 (.endCut face12) (.endCut face90)) (.endCut face8)) (.endCut face8)) (.endCut face8)) (.endCut face8)))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 13 → Fin 150 := ![0,1,13,17,15,5,44,7,8,9,10,34,12]

def test4 : PaidTree.Plan ledger 13 :=
  (.endCut face1)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 13 → Fin 150 := ![0,1,13,17,15,5,6,7,44,9,10,34,12]

def test5 : PaidTree.Plan ledger 13 :=
  (.endCut face0)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 13 → Fin 150 := ![0,1,13,17,15,44,6,7,8,9,10,34,12]

def test6 : PaidTree.Plan ledger 13 :=
  (.endCut face11)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 13 → Fin 150 := ![0,1,13,44,15,5,6,7,8,9,10,34,12]

def test7 : PaidTree.Plan ledger 13 :=
  (.fork r14 11 2 (.endCut face14) (.endCut face25))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 13 → Fin 150 := ![0,1,13,17,15,5,6,44,8,9,10,34,12]

def test8 : PaidTree.Plan ledger 13 :=
  (.fork r15 11 3 (.endCut face16) (.endCut face17))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 13 → Fin 150 := ![0,1,13,17,15,5,6,7,8,9,10,34,12]

theorem node9 : Proves ledger selector9 := by
  refine divide (g := {6,8,5,3,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 44) node4 (by decide +kernel)
  · exact take_child (i := 8) (t := 44) node5 (by decide +kernel)
  · exact take_child (i := 5) (t := 44) node6 (by decide +kernel)
  · exact take_child (i := 3) (t := 44) node7 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node8 (by decide +kernel)

def selector10 : Fin 13 → Fin 150 := ![0,1,17,3,15,5,44,7,8,9,10,11,12]

def test10 : PaidTree.Plan ledger 13 :=
  (.endCut face1)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 13 → Fin 150 := ![0,1,17,3,15,5,6,7,44,9,10,11,12]

def test11 : PaidTree.Plan ledger 13 :=
  (.endCut face0)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 13 → Fin 150 := ![0,1,17,3,15,44,6,7,8,9,10,11,12]

def test12 : PaidTree.Plan ledger 13 :=
  (.endCut face24)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 13 → Fin 150 := ![0,1,44,3,15,5,6,7,8,9,10,11,12]

def test13 : PaidTree.Plan ledger 13 :=
  (.endCut face25)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 13 → Fin 150 := ![0,1,17,3,15,5,6,44,8,9,10,11,12]

def test14 : PaidTree.Plan ledger 13 :=
  (.fork r25 12 11 (.endCut face26) (.endCut face15))

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 13 → Fin 150 := ![0,1,17,3,15,5,6,7,8,9,10,11,12]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {6,8,5,2,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 44) node10 (by decide +kernel)
  · exact take_child (i := 8) (t := 44) node11 (by decide +kernel)
  · exact take_child (i := 5) (t := 44) node12 (by decide +kernel)
  · exact take_child (i := 2) (t := 44) node13 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node14 (by decide +kernel)

def selector16 : Fin 13 → Fin 150 := ![0,1,13,3,15,5,6,7,8,9,10,11,12]

def test16 : PaidTree.Plan ledger 13 :=
  (.fork r26 3 2 (.fork r24 11 3 (.fork r23 11 3 (.fork r18 11 7 (.proved selector9 node9) (.fork r17 12 11 (.fork r16 12 2 (.endCut face18) (.endCut face26)) (.fork r14 7 2 (.endCut face16) (.endCut face15)))) (.fork r22 3 2 (.fork r21 11 2 (.fork r20 3 2 (.fork r19 11 2 (.endCut face23) (.endCut face25)) (.endCut face25)) (.endCut face25)) (.endCut face25))) (.fork r21 3 2 (.fork r12 11 2 (.fork r19 3 2 (.endCut face23) (.endCut face25)) (.endCut face25)) (.endCut face25))) (.proved selector15 node15))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 13 → Fin 150 := ![0,1,13,15,4,5,6,7,8,9,10,11,12]

def test17 : PaidTree.Plan ledger 13 :=
  (.fork r8 2 1 (.fork r1 10 4 (.endCut face27) (.endCut face28)) (.fork r5 9 2 (.fork r12 11 2 (.fork r9 9 2 (.fork r27 1 0 (.endCut face29) (.endCut face30)) (.fork r1 10 4 (.endCut face27) (.endCut face23))) (.fork r1 10 4 (.endCut face27) (.endCut face28))) (.fork r1 10 4 (.endCut face27) (.endCut face28))))

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 13 → Fin 150 := ![0,1,13,43,4,5,6,15,49,9,10,11,12]

def test18 : PaidTree.Plan ledger 13 :=
  (.fork r30 8 3 (.endCut face31) (.fork r29 10 8 (.fork r28 12 3 (.endCut face32) (.endCut face33)) (.endCut face31)))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 13 → Fin 150 := ![0,1,13,43,49,5,6,15,8,9,10,11,12]

def test19 : PaidTree.Plan ledger 13 :=
  (.fork r30 4 3 (.fork r12 11 2 (.fork r35 11 4 (.fork r31 12 11 (.endCut face34) (.endCut face35)) (.fork r34 11 2 (.fork r33 3 1 (.endCut face17) (.fork r32 12 11 (.endCut face36) (.endCut face37))) (.endCut face39))) (.fork r28 12 4 (.endCut face26) (.endCut face39))) (.fork r37 11 3 (.fork r28 12 3 (.fork r36 9 3 (.endCut face40) (.endCut face23)) (.endCut face23)) (.fork r12 11 2 (.endCut face23) (.endCut face41))))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 13 → Fin 150 := ![0,1,49,43,4,5,6,15,8,9,10,11,12]

def test20 : PaidTree.Plan ledger 13 :=
  (.fork r45 3 2 (.fork r42 12 2 (.fork r40 3 0 (.fork r38 12 10 (.fork r29 10 2 (.endCut face42) (.fork r1 10 4 (.endCut face48) (.endCut face26))) (.endCut face42)) (.fork r39 12 0 (.endCut face44) (.endCut face45))) (.fork r28 12 3 (.fork r41 10 3 (.endCut face46) (.fork r1 10 4 (.endCut face47) (.endCut face25))) (.fork r1 10 4 (.endCut face27) (.endCut face25)))) (.fork r11 12 10 (.fork r1 10 4 (.fork r33 3 1 (.fork r43 12 2 (.endCut face48) (.endCut face47)) (.endCut face49)) (.endCut face26)) (.fork r28 12 2 (.fork r33 3 1 (.fork r43 10 2 (.endCut face48) (.endCut face47)) (.endCut face49)) (.fork r44 8 3 (.endCut face50) (.endCut face51)))))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 13 → Fin 150 := ![0,1,13,43,4,49,6,15,8,9,10,11,12]

def test21 : PaidTree.Plan ledger 13 :=
  (.fork r33 3 1 (.fork r42 12 5 (.fork r50 11 3 (.fork r48 9 5 (.fork r29 10 5 (.fork r47 12 5 (.fork r46 5 3 (.endCut face52) (.endCut face53)) (.endCut face54)) (.fork r1 10 4 (.endCut face54) (.endCut face60))) (.fork r5 9 2 (.fork r1 10 4 (.endCut face54) (.endCut face60)) (.endCut face56))) (.fork r1 10 4 (.fork r5 9 2 (.fork r12 11 2 (.endCut face57) (.endCut face27)) (.endCut face27)) (.fork r12 11 2 (.fork r49 5 3 (.endCut face60) (.endCut face23)) (.endCut face41)))) (.fork r1 10 4 (.fork r12 11 2 (.fork r5 9 2 (.endCut face59) (.endCut face8)) (.endCut face8)) (.fork r12 11 2 (.endCut face60) (.endCut face25)))) (.fork r42 12 5 (.fork r48 9 5 (.fork r29 10 5 (.fork r30 5 3 (.endCut face61) (.fork r46 5 1 (.endCut face61) (.fork r51 11 1 (.endCut face62) (.endCut face63)))) (.endCut face64)) (.fork r5 9 2 (.endCut face64) (.endCut face67))) (.fork r5 9 2 (.fork r11 12 10 (.endCut face64) (.endCut face66)) (.endCut face67))))

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector22 : Fin 13 → Fin 150 := ![0,1,13,43,4,5,6,15,8,9,10,11,12]

theorem node22 : Proves ledger selector22 := by
  refine divide (g := {8,4,2,5}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 49) node18 (by decide +kernel)
  · exact take_child (i := 4) (t := 49) node19 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node20 (by decide +kernel)
  · exact take_child (i := 5) (t := 49) node21 (by decide +kernel)

def selector23 : Fin 13 → Fin 150 := ![0,1,43,3,4,5,6,15,8,9,10,11,12]

def test23 : PaidTree.Plan ledger 13 :=
  (.fork r11 12 10 (.fork r33 2 1 (.fork r1 10 4 (.endCut face47) (.endCut face25)) (.fork r1 10 4 (.endCut face49) (.endCut face26))) (.fork r44 8 2 (.endCut face50) (.endCut face51)))

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 13 → Fin 150 := ![0,1,13,3,4,5,43,15,8,9,10,11,12]

def test24 : PaidTree.Plan ledger 13 :=
  (.fork r10 12 2 (.fork r44 8 6 (.endCut face190) (.endCut face69)) (.fork r11 12 10 (.endCut face70) (.fork r44 8 6 (.endCut face50) (.endCut face51))))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 13 → Fin 150 := ![0,1,13,3,4,5,6,15,8,9,10,11,12]

theorem node25 : Proves ledger selector25 := by
  refine divide (g := {3,2,6}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 43) node22 (by decide +kernel)
  · exact take_child (i := 2) (t := 43) node23 (by decide +kernel)
  · exact take_child (i := 6) (t := 43) node24 (by decide +kernel)

def selector26 : Fin 13 → Fin 150 := ![0,1,13,3,4,5,6,7,8,9,10,11,12]

theorem node26 : Proves ledger selector26 := by
  refine divide (g := {8,6,2,5,4,3,7}) (t := 15) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 15) node0 (by decide +kernel)
  · exact take_child (i := 6) (t := 15) node1 (by decide +kernel)
  · exact take_child (i := 2) (t := 15) node2 (by decide +kernel)
  · exact take_child (i := 5) (t := 15) node3 (by decide +kernel)
  · exact take_child (i := 4) (t := 15) node16 (by decide +kernel)
  · exact take_child (i := 3) (t := 15) node17 (by decide +kernel)
  · exact take_child (i := 7) (t := 15) node25 (by decide +kernel)

def selector27 : Fin 13 → Fin 150 := ![15,1,2,3,4,5,6,7,8,9,10,11,12]

def test27 : PaidTree.Plan ledger 13 :=
  (.fork r55 11 2 (.fork r54 9 2 (.fork r53 11 2 (.fork r52 12 9 (.endCut face116) (.endCut face72)) (.endCut face73)) (.endCut face73)) (.endCut face73))

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,15,7,8,9,10,11,12]

def test28 : PaidTree.Plan ledger 13 :=
  (.fork r55 11 2 (.endCut face74) (.endCut face1))

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 13 → Fin 150 := ![13,1,74,3,4,5,6,7,15,9,10,71,72]

def test29 : PaidTree.Plan ledger 13 :=
  (.endCut face75)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,74,7,15,9,10,71,72]

def test30 : PaidTree.Plan ledger 13 :=
  (.endCut face76)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 13 → Fin 150 := ![13,1,2,74,4,5,6,7,15,9,10,71,72]

def test31 : PaidTree.Plan ledger 13 :=
  (.fork r53 11 2 (.fork r54 9 2 (.endCut face77) (.endCut face75)) (.endCut face75))

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,6,7,15,9,10,71,72]

theorem node32 : Proves ledger selector32 := by
  refine divide (g := {2,6,3}) (t := 74) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 74) node29 (by decide +kernel)
  · exact take_child (i := 6) (t := 74) node30 (by decide +kernel)
  · exact take_child (i := 3) (t := 74) node31 (by decide +kernel)

def selector33 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,6,7,15,9,10,11,12]

def test33 : PaidTree.Plan ledger 13 :=
  (.fork r55 11 2 (.fork r56 12 2 (.proved selector32 node32) (.endCut face0)) (.endCut face0))

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 13 → Fin 150 := ![13,1,2,3,15,5,6,7,8,9,10,11,12]

def test34 : PaidTree.Plan ledger 13 :=
  (.fork r12 11 0 (.fork r69 11 2 (.fork r63 11 2 (.fork r57 11 0 (.endCut face78) (.endCut face79)) (.fork r62 11 7 (.fork r58 11 0 (.fork r57 2 0 (.endCut face83) (.endCut face73)) (.endCut face73)) (.fork r61 12 11 (.fork r59 11 0 (.endCut face81) (.endCut face183)) (.fork r58 7 0 (.fork r60 12 2 (.endCut face81) (.endCut face83)) (.endCut face73))))) (.fork r68 11 7 (.fork r66 11 0 (.fork r65 7 2 (.fork r61 12 2 (.fork r59 2 0 (.endCut face81) (.endCut face183)) (.fork r64 11 0 (.fork r58 7 0 (.endCut face83) (.endCut face73)) (.endCut face73))) (.fork r64 11 0 (.fork r58 2 0 (.endCut face83) (.endCut face73)) (.endCut face73))) (.endCut face73)) (.fork r34 11 0 (.fork r66 7 0 (.fork r32 12 11 (.fork r67 11 0 (.fork r59 2 0 (.endCut face81) (.endCut face183)) (.endCut face183)) (.fork r61 12 2 (.fork r59 2 0 (.endCut face81) (.endCut face183)) (.fork r64 7 0 (.endCut face83) (.endCut face73)))) (.endCut face73)) (.endCut face73)))) (.fork r55 11 2 (.fork r71 2 0 (.endCut face73) (.fork r53 11 2 (.fork r70 2 0 (.endCut face73) (.endCut face79)) (.endCut face73))) (.endCut face73)))

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
