import QubitMeasurements.Seven.TenJoint1528Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector65 : Fin 12 → Fin 76 := ![33,14,12,2,4,5,6,35,8,9,10,11]

def test65 : PaidTree.Plan ledger 12 :=
  (.fork r24 7 0 (.fork r18 11 9 (.fork r12 10 2 (.endCut face122) (.endCut face26)) (.endCut face65)) (.fork r32 10 7 (.fork r35 11 7 (.fork r39 11 7 (.fork r33 10 7 (.fork r25 1 7 (.endCut face36) (.endCut face122)) (.endCut face122)) (.endCut face122)) (.fork r16 11 2 (.endCut face122) (.endCut face26))) (.fork r18 11 9 (.fork r12 10 2 (.endCut face122) (.endCut face26)) (.endCut face65))))

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 12 → Fin 76 := ![33,14,12,2,4,5,6,7,8,9,10,11]

theorem node66 : Proves ledger selector66 := by
  refine divide (g := {2,5,4,6,7}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 35) node61 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node62 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node63 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node64 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node65 (by decide +kernel)

def selector67 : Fin 12 → Fin 76 := ![33,12,53,2,4,35,6,7,8,9,10,11]

def test67 : PaidTree.Plan ledger 12 :=
  (.fork r24 5 0 (.endCut face59) (.endCut face60))

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 12 → Fin 76 := ![33,12,53,2,35,5,6,7,8,9,10,11]

def test68 : PaidTree.Plan ledger 12 :=
  (.fork r32 10 4 (.fork r24 4 0 (.endCut face8) (.endCut face61)) (.endCut face8))

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 12 → Fin 76 := ![33,12,53,2,4,5,6,35,8,9,10,11]

def test69 : PaidTree.Plan ledger 12 :=
  (.fork r24 7 0 (.fork r16 11 1 (.fork r12 10 1 (.endCut face122) (.endCut face66)) (.endCut face66)) (.fork r35 11 7 (.fork r32 10 7 (.fork r41 9 7 (.fork r22 8 7 (.fork r33 10 7 (.fork r39 11 7 (.endCut face67) (.endCut face122)) (.endCut face122)) (.endCut face122)) (.endCut face122)) (.fork r12 10 1 (.endCut face122) (.endCut face66))) (.fork r18 11 9 (.fork r12 10 1 (.endCut face122) (.endCut face66)) (.endCut face65))))

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 12 → Fin 76 := ![33,12,53,2,4,5,35,7,8,9,10,11]

def test70 : PaidTree.Plan ledger 12 :=
  (.fork r35 11 6 (.fork r39 11 6 (.fork r32 10 6 (.fork r24 6 0 (.fork r36 11 1 (.endCut face71) (.endCut face72)) (.endCut face70)) (.fork r36 11 1 (.endCut face71) (.endCut face72))) (.fork r38 11 1 (.fork r36 6 1 (.endCut face71) (.endCut face72)) (.endCut face72))) (.fork r16 11 1 (.fork r40 11 1 (.fork r38 6 1 (.endCut face71) (.endCut face72)) (.endCut face72)) (.fork r42 11 2 (.endCut face72) (.endCut face101))))

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 12 → Fin 76 := ![33,35,53,58,57,5,6,7,8,20,44,11]

def test71 : PaidTree.Plan ledger 12 :=
  (.endCut face74)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 12 → Fin 76 := ![33,35,53,58,4,57,6,7,8,20,44,11]

def test72 : PaidTree.Plan ledger 12 :=
  (.endCut face75)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 12 → Fin 76 := ![33,35,53,58,4,5,6,57,8,20,44,11]

def test73 : PaidTree.Plan ledger 12 :=
  (.fork r43 3 1 (.fork r24 1 0 (.endCut face109) (.endCut face77)) (.endCut face109))

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 12 → Fin 76 := ![33,35,53,58,4,5,57,7,8,20,44,11]

def test74 : PaidTree.Plan ledger 12 :=
  (.fork r35 11 1 (.fork r33 10 1 (.endCut face78) (.endCut face80)) (.endCut face80))

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 12 → Fin 76 := ![33,35,57,58,4,5,6,7,8,20,44,11]

def test75 : PaidTree.Plan ledger 12 :=
  (.fork r44 3 2 (.fork r33 10 1 (.endCut face81) (.endCut face91)) (.endCut face83))

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 12 → Fin 76 := ![33,35,53,58,4,5,6,7,8,20,44,11]

theorem node76 : Proves ledger selector76 := by
  refine divide (g := {4,5,7,6,2}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 57) node71 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node72 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node73 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node74 (by decide +kernel)
  · exact take_child (i := 2) (t := 57) node75 (by decide +kernel)

def selector77 : Fin 12 → Fin 76 := ![33,44,53,58,57,5,6,7,8,60,67,11]

def test77 : PaidTree.Plan ledger 12 :=
  (.endCut face89)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 12 → Fin 76 := ![33,44,53,58,4,57,6,7,8,60,67,11]

def test78 : PaidTree.Plan ledger 12 :=
  (.endCut face90)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 12 → Fin 76 := ![33,44,53,58,4,5,6,57,8,60,67,11]

def test79 : PaidTree.Plan ledger 12 :=
  (.endCut face109)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 12 → Fin 76 := ![33,44,53,58,4,5,57,7,8,60,67,11]

def test80 : PaidTree.Plan ledger 12 :=
  (.endCut face80)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 12 → Fin 76 := ![33,44,57,58,4,5,6,7,8,60,67,11]

def test81 : PaidTree.Plan ledger 12 :=
  (.endCut face91)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 12 → Fin 76 := ![33,44,53,58,4,5,6,7,8,60,67,11]

theorem node82 : Proves ledger selector82 := by
  refine divide (g := {4,5,7,6,2}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 57) node77 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node78 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node79 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node80 (by decide +kernel)
  · exact take_child (i := 2) (t := 57) node81 (by decide +kernel)

def selector83 : Fin 12 → Fin 76 := ![33,44,53,67,4,5,6,66,8,60,10,11]

def test83 : PaidTree.Plan ledger 12 :=
  (.endCut face109)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 12 → Fin 76 := ![33,44,53,67,4,5,66,7,8,60,10,11]

def test84 : PaidTree.Plan ledger 12 :=
  (.endCut face93)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 12 → Fin 76 := ![33,44,66,67,4,5,6,7,8,60,10,11]

def test85 : PaidTree.Plan ledger 12 :=
  (.endCut face94)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 12 → Fin 76 := ![33,44,53,67,4,5,6,7,8,60,10,11]

theorem node86 : Proves ledger selector86 := by
  refine divide (g := {7,6,2}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 66) node83 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node84 (by decide +kernel)
  · exact take_child (i := 2) (t := 66) node85 (by decide +kernel)

def selector87 : Fin 12 → Fin 76 := ![33,35,53,2,4,5,6,7,8,9,10,11]

def test87 : PaidTree.Plan ledger 12 :=
  (.fork r56 3 2 (.fork r0 9 6 (.fork r32 10 1 (.fork r49 3 0 (.proved selector76 node76) (.fork r48 9 1 (.fork r46 4 0 (.endCut face84) (.fork r45 5 0 (.endCut face75) (.endCut face85))) (.fork r47 9 6 (.fork r46 4 0 (.endCut face8) (.fork r42 11 2 (.fork r45 5 0 (.endCut face59) (.endCut face86)) (.endCut face87))) (.endCut face88)))) (.fork r47 9 6 (.fork r50 10 3 (.fork r49 3 0 (.proved selector82 node82) (.fork r46 4 0 (.endCut face8) (.fork r42 11 2 (.fork r45 5 0 (.endCut face59) (.endCut face86)) (.endCut face87)))) (.proved selector86 node86)) (.fork r51 11 3 (.endCut face72) (.endCut face95)))) (.fork r32 10 1 (.fork r51 11 3 (.fork r53 3 1 (.fork r52 3 0 (.fork r33 10 1 (.endCut face96) (.endCut face72)) (.endCut face97)) (.endCut face98)) (.fork r24 1 0 (.endCut face99) (.fork r41 9 1 (.fork r33 10 1 (.endCut face100) (.endCut face80)) (.endCut face99)))) (.fork r42 11 2 (.endCut face72) (.endCut face101)))) (.fork r0 9 6 (.fork r55 4 1 (.fork r51 11 2 (.fork r54 4 0 (.endCut face102) (.endCut face103)) (.endCut face104)) (.fork r54 1 0 (.fork r47 9 6 (.fork r49 2 0 (.endCut face115) (.endCut face87)) (.endCut face101)) (.fork r51 11 2 (.endCut face103) (.endCut face107)))) (.fork r41 9 1 (.fork r35 11 1 (.fork r24 1 0 (.endCut face72) (.endCut face103)) (.endCut face101)) (.endCut face101))))

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
