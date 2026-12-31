import QubitMeasurements.Seven.TenJoint1528Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector88 : Fin 12 → Fin 76 := ![33,12,53,2,4,5,6,7,8,9,10,11]

theorem node88 : Proves ledger selector88 := by
  refine divide (g := {5,4,7,6,1}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 35) node67 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node68 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node69 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node70 (by decide +kernel)
  · exact take_child (i := 1) (t := 35) node87 (by decide +kernel)

def selector89 : Fin 12 → Fin 76 := ![33,53,1,58,57,5,6,7,8,20,10,11]

def test89 : PaidTree.Plan ledger 12 :=
  (.endCut face89)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 12 → Fin 76 := ![33,53,1,58,4,57,6,7,8,20,10,11]

def test90 : PaidTree.Plan ledger 12 :=
  (.endCut face90)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 12 → Fin 76 := ![33,53,1,58,4,5,6,57,8,20,10,11]

def test91 : PaidTree.Plan ledger 12 :=
  (.endCut face109)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 12 → Fin 76 := ![33,57,1,58,4,5,6,7,8,20,10,11]

def test92 : PaidTree.Plan ledger 12 :=
  (.endCut face91)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 12 → Fin 76 := ![33,53,1,58,4,5,57,7,8,20,10,11]

def test93 : PaidTree.Plan ledger 12 :=
  (.fork r57 9 6 (.endCut face93) (.endCut face95))

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 12 → Fin 76 := ![33,53,1,58,4,5,6,7,8,20,10,11]

theorem node94 : Proves ledger selector94 := by
  refine divide (g := {4,5,7,1,6}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 57) node89 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node90 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node91 (by decide +kernel)
  · exact take_child (i := 1) (t := 57) node92 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node93 (by decide +kernel)

def selector95 : Fin 12 → Fin 76 := ![61,53,1,54,4,5,57,7,8,20,69,11]

def test95 : PaidTree.Plan ledger 12 :=
  (.endCut face88)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 12 → Fin 76 := ![61,53,1,54,57,5,6,7,8,20,69,11]

def test96 : PaidTree.Plan ledger 12 :=
  (.endCut face89)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 12 → Fin 76 := ![61,53,1,54,4,57,6,7,8,20,69,11]

def test97 : PaidTree.Plan ledger 12 :=
  (.endCut face90)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 12 → Fin 76 := ![61,57,1,54,4,5,6,7,8,20,69,11]

def test98 : PaidTree.Plan ledger 12 :=
  (.fork r45 5 0 (.endCut face111) (.fork r57 9 1 (.endCut face85) (.endCut face112)))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 12 → Fin 76 := ![61,53,1,54,4,5,6,57,8,20,69,11]

def test99 : PaidTree.Plan ledger 12 :=
  (.endCut face113)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 12 → Fin 76 := ![61,53,1,54,4,5,6,7,8,20,69,11]

theorem node100 : Proves ledger selector100 := by
  refine divide (g := {6,4,5,1,7}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 57) node95 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node96 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node97 (by decide +kernel)
  · exact take_child (i := 1) (t := 57) node98 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node99 (by decide +kernel)

def selector101 : Fin 12 → Fin 76 := ![33,0,1,2,4,5,6,7,8,9,10,11]

def test101 : PaidTree.Plan ledger 12 :=
  (.fork r20 2 1 (.fork r19 11 1 (.fork r13 10 1 (.fork r31 10 8 (.proved selector42 node42) (.fork r30 10 1 (.fork r3 3 2 (.proved selector48 node48) (.fork r4 11 1 (.endCut face44) (.fork r27 11 2 (.endCut face45) (.endCut face26)))) (.fork r9 10 2 (.proved selector54 node54) (.endCut face26)))) (.proved selector60 node60)) (.proved selector66 node66)) (.fork r59 2 1 (.proved selector88 node88) (.fork r0 9 6 (.fork r56 3 1 (.fork r49 3 0 (.proved selector94 node94) (.fork r58 10 1 (.fork r46 4 0 (.endCut face8) (.proved selector100 node100)) (.fork r47 9 6 (.endCut face87) (.endCut face88)))) (.fork r47 9 6 (.fork r49 1 0 (.endCut face115) (.endCut face87)) (.endCut face106))) (.fork r18 11 9 (.endCut face72) (.fork r42 11 1 (.endCut face72) (.endCut face106))))))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 12 → Fin 76 := ![33,0,1,2,3,5,6,7,8,9,10,11]

def test102 : PaidTree.Plan ledger 12 :=
  (.fork r19 11 1 (.fork r20 2 1 (.fork r4 11 1 (.endCut face116) (.endCut face8)) (.endCut face8)) (.endCut face8))

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 12 → Fin 76 := ![33,0,1,2,3,4,6,7,8,9,10,11]

def test103 : PaidTree.Plan ledger 12 :=
  (.fork r20 2 1 (.fork r19 11 1 (.endCut face27) (.endCut face59)) (.endCut face59))

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 12 → Fin 76 := ![33,0,1,2,3,4,5,6,8,9,10,11]

def test104 : PaidTree.Plan ledger 12 :=
  (.fork r20 2 1 (.fork r19 11 1 (.fork r13 10 1 (.fork r30 10 1 (.fork r4 11 1 (.endCut face120) (.endCut face122)) (.endCut face122)) (.fork r12 10 2 (.endCut face122) (.endCut face26))) (.fork r16 11 2 (.fork r12 10 2 (.endCut face122) (.endCut face26)) (.endCut face26))) (.fork r16 11 1 (.fork r12 10 1 (.endCut face124) (.endCut face125)) (.endCut face125)))

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 12 → Fin 76 := ![72,0,12,3,4,74,6,7,8,73,9,14]

def test105 : PaidTree.Plan ledger 12 :=
  (.endCut face153)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 12 → Fin 76 := ![72,0,74,3,4,5,6,7,8,73,9,14]

def test106 : PaidTree.Plan ledger 12 :=
  (.endCut face136)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 12 → Fin 76 := ![72,0,12,3,4,5,6,7,74,73,9,14]

def test107 : PaidTree.Plan ledger 12 :=
  (.endCut face128)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 12 → Fin 76 := ![72,0,12,3,74,5,6,7,8,73,9,14]

def test108 : PaidTree.Plan ledger 12 :=
  (.endCut face150)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 12 → Fin 76 := ![72,74,12,3,4,5,6,7,8,73,9,14]

def test109 : PaidTree.Plan ledger 12 :=
  (.endCut face134)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 12 → Fin 76 := ![72,0,12,3,4,5,74,7,8,73,9,14]

def test110 : PaidTree.Plan ledger 12 :=
  (.endCut face131)

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 12 → Fin 76 := ![72,0,12,3,4,5,6,74,8,73,9,14]

def test111 : PaidTree.Plan ledger 12 :=
  (.endCut face155)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 12 → Fin 76 := ![72,0,12,3,4,5,6,7,8,73,9,14]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {5,2,8,4,1,6,7}) (t := 74) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 74) node105 (by decide +kernel)
  · exact take_child (i := 2) (t := 74) node106 (by decide +kernel)
  · exact take_child (i := 8) (t := 74) node107 (by decide +kernel)
  · exact take_child (i := 4) (t := 74) node108 (by decide +kernel)
  · exact take_child (i := 1) (t := 74) node109 (by decide +kernel)
  · exact take_child (i := 6) (t := 74) node110 (by decide +kernel)
  · exact take_child (i := 7) (t := 74) node111 (by decide +kernel)

def selector113 : Fin 12 → Fin 76 := ![72,0,1,3,4,5,6,7,8,73,9,11]

def test113 : PaidTree.Plan ledger 12 :=
  (.fork r20 2 1 (.fork r19 11 1 (.proved selector112 node112) (.fork r17 11 8 (.endCut face134) (.endCut face133))) (.fork r16 11 1 (.endCut face134) (.endCut face135)))

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 12 → Fin 76 := ![33,72,0,3,4,5,6,7,8,73,9,11]

def test114 : PaidTree.Plan ledger 12 :=
  (.fork r19 11 2 (.endCut face136) (.endCut face137))

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 12 → Fin 76 := ![33,72,0,75,4,5,6,7,8,73,9,14]

def test115 : PaidTree.Plan ledger 12 :=
  (.endCut face138)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 12 → Fin 76 := ![33,72,0,12,4,5,6,75,8,73,9,14]

def test116 : PaidTree.Plan ledger 12 :=
  (.endCut face139)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 12 → Fin 76 := ![33,72,0,12,4,75,6,7,8,73,9,14]

def test117 : PaidTree.Plan ledger 12 :=
  (.endCut face140)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 12 → Fin 76 := ![33,72,0,12,4,5,75,7,8,73,9,14]

def test118 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 2 (.endCut face141) (.endCut face142))

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 12 → Fin 76 := ![33,72,0,12,4,5,6,7,8,73,9,14]

theorem node119 : Proves ledger selector119 := by
  refine divide (g := {3,7,5,6}) (t := 75) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 75) node115 (by decide +kernel)
  · exact take_child (i := 7) (t := 75) node116 (by decide +kernel)
  · exact take_child (i := 5) (t := 75) node117 (by decide +kernel)
  · exact take_child (i := 6) (t := 75) node118 (by decide +kernel)

def selector120 : Fin 12 → Fin 76 := ![33,72,14,75,4,5,6,7,8,73,9,52]

def test120 : PaidTree.Plan ledger 12 :=
  (.endCut face144)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 12 → Fin 76 := ![33,72,14,12,4,5,6,75,8,73,9,52]

def test121 : PaidTree.Plan ledger 12 :=
  (.endCut face139)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 12 → Fin 76 := ![33,72,14,12,4,75,6,7,8,73,9,52]

def test122 : PaidTree.Plan ledger 12 :=
  (.endCut face140)

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 12 → Fin 76 := ![33,72,14,12,4,5,75,7,8,73,9,52]

def test123 : PaidTree.Plan ledger 12 :=
  (.endCut face142)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
