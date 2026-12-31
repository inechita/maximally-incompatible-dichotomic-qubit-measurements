import QubitMeasurements.Seven.TenJoint152Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector101 : Fin 14 → Fin 166 := ![72,0,1,3,4,5,6,7,8,9,10,11,12,13]

def test101 : PaidTree.Plan ledger 14 :=
  (.fork r49 8 1 (.fork r50 12 6 (.fork r36 13 6 (.endCut face71) (.fork r18 13 1 (.fork r45 5 1 (.fork r14 13 1 (.endCut face72) (.endCut face73)) (.endCut face73)) (.fork r17 13 8 (.endCut face73) (.endCut face100)))) (.fork r26 12 1 (.fork r18 13 1 (.fork r45 5 1 (.fork r14 13 1 (.fork r9 12 1 (.endCut face72) (.endCut face73)) (.endCut face73)) (.endCut face73)) (.fork r17 13 8 (.endCut face73) (.endCut face100))) (.fork r11 9 8 (.fork r17 13 8 (.endCut face75) (.endCut face76)) (.endCut face76)))) (.fork r52 6 0 (.fork r51 12 11 (.fork r6 11 2 (.fork r17 13 1 (.endCut face77) (.fork r46 11 2 (.endCut face78) (.endCut face78))) (.endCut face79)) (.fork r21 12 1 (.fork r17 13 1 (.endCut face77) (.endCut face78)) (.endCut face78))) (.fork r6 11 2 (.fork r50 12 6 (.fork r36 13 6 (.endCut face80) (.fork r17 13 1 (.endCut face77) (.endCut face78))) (.fork r24 12 0 (.fork r17 13 1 (.endCut face77) (.endCut face78)) (.fork r21 12 1 (.fork r17 13 1 (.endCut face77) (.endCut face275)) (.endCut face275)))) (.fork r24 12 0 (.endCut face265) (.fork r21 12 1 (.endCut face82) (.endCut face61))))))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 14 → Fin 166 := ![72,0,1,2,4,5,6,7,8,9,10,11,12,13]

def test102 : PaidTree.Plan ledger 14 :=
  (.fork r50 12 6 (.fork r49 8 1 (.fork r36 13 6 (.fork r52 6 0 (.fork r45 5 1 (.endCut face88) (.endCut face85)) (.fork r45 5 1 (.endCut face5) (.endCut face145))) (.fork r45 5 1 (.endCut face88) (.endCut face85))) (.fork r53 11 6 (.endCut face89) (.endCut face85))) (.fork r26 12 1 (.fork r45 5 1 (.fork r49 8 1 (.fork r9 12 1 (.endCut face88) (.endCut face85)) (.endCut face85)) (.endCut face85)) (.endCut face85)))

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 14 → Fin 166 := ![72,0,1,2,76,14,6,7,15,9,10,11,74,13]

def test103 : PaidTree.Plan ledger 14 :=
  (.endCut face90)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 14 → Fin 166 := ![72,0,1,2,3,14,6,7,76,9,10,11,74,13]

def test104 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 14 → Fin 166 := ![76,0,1,2,3,14,6,7,15,9,10,11,74,13]

def test105 : PaidTree.Plan ledger 14 :=
  (.endCut face92)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 14 → Fin 166 := ![72,0,1,2,3,14,6,7,15,9,10,11,74,13]

theorem node106 : Proves ledger selector106 := by
  refine divide (g := {4,8,0}) (t := 76) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 76) node103 (by decide +kernel)
  · exact take_child (i := 8) (t := 76) node104 (by decide +kernel)
  · exact take_child (i := 0) (t := 76) node105 (by decide +kernel)

def selector107 : Fin 14 → Fin 166 := ![72,0,1,2,3,5,6,7,8,9,10,11,12,13]

def test107 : PaidTree.Plan ledger 14 :=
  (.fork r49 8 1 (.fork r50 12 6 (.fork r45 5 1 (.proved selector106 node106) (.fork r52 6 0 (.endCut face97) (.endCut face146))) (.fork r45 5 1 (.fork r26 12 1 (.endCut face95) (.endCut face97)) (.endCut face97))) (.fork r52 6 0 (.endCut face97) (.endCut face57)))

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 14 → Fin 166 := ![72,0,1,2,3,4,5,6,7,9,10,11,12,13]

def test108 : PaidTree.Plan ledger 14 :=
  (.fork r52 7 0 (.fork r26 12 1 (.fork r45 6 1 (.fork r18 13 1 (.fork r9 12 1 (.endCut face102) (.endCut face100)) (.endCut face100)) (.endCut face100)) (.endCut face100)) (.fork r45 6 1 (.fork r50 12 7 (.fork r36 13 7 (.endCut face4) (.fork r18 13 1 (.endCut face102) (.endCut face132))) (.fork r26 12 1 (.fork r18 13 1 (.endCut face102) (.endCut face132)) (.endCut face132))) (.endCut face132)))

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 14 → Fin 166 := ![72,0,32,2,3,4,14,14,7,15,9,11,19,21]

def test109 : PaidTree.Plan ledger 14 :=
  (.fork r9 12 1 (.fork r55 2 0 (.endCut face104) (.fork r54 12 6 (.endCut face106) (.endCut face106))) (.fork r55 2 0 (.fork r7 12 9 (.endCut face151) (.endCut face100)) (.fork r7 12 9 (.endCut face109) (.endCut face132))))

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 14 → Fin 166 := ![72,0,1,2,3,4,14,14,7,32,9,11,19,21]

def test110 : PaidTree.Plan ledger 14 :=
  (.fork r9 12 1 (.fork r56 13 9 (.endCut face111) (.endCut face102)) (.endCut face127))

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 14 → Fin 166 := ![72,0,1,2,3,32,14,14,7,15,9,11,19,21]

def test111 : PaidTree.Plan ledger 14 :=
  (.fork r57 12 5 (.endCut face114) (.endCut face95))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 14 → Fin 166 := ![72,0,1,2,32,4,14,14,7,15,9,11,19,21]

def test112 : PaidTree.Plan ledger 14 :=
  (.fork r58 4 1 (.fork r9 12 1 (.endCut face116) (.endCut face117)) (.fork r55 4 0 (.endCut face117) (.endCut face118)))

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 14 → Fin 166 := ![72,0,1,32,3,4,14,14,7,15,9,11,19,21]

def test113 : PaidTree.Plan ledger 14 :=
  (.fork r56 13 3 (.fork r9 12 1 (.fork r63 13 1 (.fork r55 3 0 (.endCut face72) (.fork r60 9 0 (.endCut face111) (.fork r59 12 3 (.endCut face120) (.endCut face72)))) (.fork r55 3 0 (.endCut face209) (.fork r62 9 3 (.fork r61 13 9 (.endCut face124) (.endCut face132)) (.fork r61 13 3 (.endCut face124) (.endCut face209))))) (.fork r55 3 0 (.endCut face209) (.fork r8 12 6 (.endCut face124) (.fork r57 12 3 (.endCut face124) (.endCut face209))))) (.fork r14 13 1 (.fork r9 12 1 (.endCut face125) (.endCut face209)) (.endCut face209)))

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 14 → Fin 166 := ![72,0,1,2,3,4,14,14,7,15,9,11,19,21]

theorem node114 : Proves ledger selector114 := by
  refine divide (g := {2,9,5,4,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 32) node109 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node110 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node111 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node112 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node113 (by decide +kernel)

def selector115 : Fin 14 → Fin 166 := ![72,21,1,2,3,4,14,14,7,32,9,11,19,22]

def test115 : PaidTree.Plan ledger 14 :=
  (.endCut face127)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 14 → Fin 166 := ![72,21,1,2,32,4,14,14,7,15,9,11,19,22]

def test116 : PaidTree.Plan ledger 14 :=
  (.fork r64 4 1 (.endCut face85) (.fork r55 4 0 (.endCut face85) (.endCut face118)))

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 14 → Fin 166 := ![72,21,1,2,3,32,14,14,7,15,9,11,19,22]

def test117 : PaidTree.Plan ledger 14 :=
  (.endCut face128)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 14 → Fin 166 := ![72,21,32,2,3,4,14,14,7,15,9,11,19,22]

def test118 : PaidTree.Plan ledger 14 :=
  (.fork r57 12 2 (.fork r55 2 0 (.endCut face151) (.endCut face109)) (.fork r7 12 9 (.endCut face151) (.endCut face100)))

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 14 → Fin 166 := ![72,21,1,32,3,4,14,14,7,15,9,11,19,22]

def test119 : PaidTree.Plan ledger 14 :=
  (.fork r40 13 3 (.fork r64 3 1 (.endCut face209) (.fork r11 10 9 (.fork r67 12 10 (.fork r55 3 0 (.endCut face209) (.fork r65 13 3 (.endCut face124) (.endCut face209))) (.fork r65 13 3 (.fork r66 3 1 (.endCut face209) (.endCut face153)) (.endCut face209))) (.fork r67 12 9 (.fork r41 11 3 (.endCut face130) (.endCut face209)) (.endCut face127)))) (.endCut face209))

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 14 → Fin 166 := ![72,21,1,2,3,4,14,14,7,15,9,11,19,22]

theorem node120 : Proves ledger selector120 := by
  refine divide (g := {9,4,5,2,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node115 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node116 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node117 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node118 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node119 (by decide +kernel)

def selector121 : Fin 14 → Fin 166 := ![72,19,1,2,3,4,14,14,7,32,9,11,12,13]

def test121 : PaidTree.Plan ledger 14 :=
  (.fork r55 9 0 (.endCut face100) (.endCut face132))

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 14 → Fin 166 := ![72,19,1,2,3,32,14,14,7,15,9,11,12,13]

def test122 : PaidTree.Plan ledger 14 :=
  (.fork r68 13 5 (.fork r55 5 0 (.endCut face97) (.endCut face257)) (.endCut face97))

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 14 → Fin 166 := ![72,19,1,2,32,4,14,14,7,15,9,11,12,13]

def test123 : PaidTree.Plan ledger 14 :=
  (.fork r68 13 4 (.fork r51 12 11 (.fork r55 4 0 (.endCut face85) (.endCut face118)) (.fork r70 12 4 (.fork r69 13 4 (.endCut face135) (.endCut face85)) (.endCut face85))) (.endCut face85))

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 14 → Fin 166 := ![72,19,32,2,3,4,14,14,7,15,9,11,12,13]

def test124 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 9 (.fork r73 12 2 (.fork r72 2 1 (.fork r25 9 1 (.endCut face100) (.fork r71 12 9 (.endCut face151) (.endCut face100))) (.fork r55 2 0 (.endCut face151) (.fork r68 13 2 (.endCut face109) (.endCut face151)))) (.fork r47 12 9 (.fork r25 9 1 (.endCut face100) (.endCut face151)) (.endCut face100))) (.fork r68 13 2 (.fork r51 12 11 (.endCut face138) (.endCut face139)) (.endCut face100)))

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 14 → Fin 166 := ![72,19,1,32,3,4,14,14,7,15,9,11,12,13]

def test125 : PaidTree.Plan ledger 14 :=
  (.fork r68 13 3 (.fork r55 3 0 (.fork r21 12 9 (.endCut face209) (.endCut face100)) (.fork r70 12 3 (.fork r74 6 3 (.fork r75 7 1 (.fork r25 9 1 (.endCut face132) (.fork r11 10 9 (.endCut face140) (.endCut face17))) (.fork r74 7 3 (.fork r60 9 0 (.endCut face127) (.endCut face142)) (.endCut face209))) (.endCut face209)) (.fork r21 12 9 (.endCut face209) (.endCut face132)))) (.fork r51 12 11 (.fork r17 13 9 (.endCut face209) (.endCut face100)) (.endCut face143)))

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 14 → Fin 166 := ![72,19,1,2,3,4,14,14,7,15,9,11,12,13]

theorem node126 : Proves ledger selector126 := by
  refine divide (g := {9,5,4,2,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node121 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node122 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node123 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node124 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node125 (by decide +kernel)

def selector127 : Fin 14 → Fin 166 := ![72,14,1,2,3,4,5,14,7,32,9,11,12,13]

def test127 : PaidTree.Plan ledger 14 :=
  (.fork r41 11 9 (.fork r55 9 0 (.endCut face100) (.endCut face132)) (.endCut face100))

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 14 → Fin 166 := ![72,14,1,2,32,4,5,14,7,15,9,11,12,13]

def test128 : PaidTree.Plan ledger 14 :=
  (.fork r68 13 4 (.fork r55 4 0 (.endCut face85) (.fork r76 11 0 (.endCut face144) (.endCut face145))) (.endCut face85))

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 14 → Fin 166 := ![72,14,1,2,3,32,5,14,7,15,9,11,12,13]

def test129 : PaidTree.Plan ledger 14 :=
  (.fork r55 5 0 (.endCut face97) (.fork r70 12 5 (.endCut face146) (.endCut face97)))

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 14 → Fin 166 := ![72,14,105,2,3,4,5,14,7,77,9,11,102,13]

def test130 : PaidTree.Plan ledger 14 :=
  (.endCut face151)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 14 → Fin 166 := ![72,14,105,2,3,77,5,14,7,15,9,11,102,13]

def test131 : PaidTree.Plan ledger 14 :=
  (.endCut face151)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 14 → Fin 166 := ![72,14,105,2,77,4,5,14,7,15,9,11,102,13]

def test132 : PaidTree.Plan ledger 14 :=
  (.endCut face151)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 14 → Fin 166 := ![72,14,105,77,3,4,5,14,7,15,9,11,102,13]

def test133 : PaidTree.Plan ledger 14 :=
  (.endCut face151)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 14 → Fin 166 := ![72,14,105,2,3,4,5,14,7,15,9,11,102,13]

theorem node134 : Proves ledger selector134 := by
  refine divide (g := {9,5,4,3}) (t := 77) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 77) node130 (by decide +kernel)
  · exact take_child (i := 5) (t := 77) node131 (by decide +kernel)
  · exact take_child (i := 4) (t := 77) node132 (by decide +kernel)
  · exact take_child (i := 3) (t := 77) node133 (by decide +kernel)

def selector135 : Fin 14 → Fin 166 := ![72,14,32,2,3,4,5,14,7,15,9,11,12,13]

def test135 : PaidTree.Plan ledger 14 :=
  (.fork r70 12 2 (.fork r81 12 2 (.fork r68 13 2 (.fork r78 6 2 (.fork r55 2 0 (.fork r77 12 9 (.endCut face151) (.endCut face100)) (.endCut face109)) (.fork r77 12 9 (.endCut face151) (.endCut face100))) (.fork r77 12 9 (.endCut face151) (.endCut face100))) (.fork r80 12 9 (.fork r79 9 2 (.endCut face100) (.proved selector134 node134)) (.endCut face100))) (.fork r21 12 9 (.fork r47 12 9 (.fork r82 9 2 (.endCut face100) (.endCut face151)) (.endCut face100)) (.endCut face100)))

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 14 → Fin 166 := ![72,14,1,32,3,4,5,14,7,15,9,11,12,13]

def test136 : PaidTree.Plan ledger 14 :=
  (.fork r68 13 3 (.fork r70 12 3 (.fork r11 10 9 (.fork r69 13 3 (.fork r84 12 10 (.fork r55 3 0 (.endCut face209) (.fork r83 6 0 (.endCut face124) (.endCut face152))) (.endCut face153)) (.endCut face209)) (.fork r55 3 0 (.endCut face209) (.fork r41 11 3 (.endCut face154) (.endCut face209)))) (.fork r21 12 9 (.endCut face209) (.endCut face100))) (.fork r51 12 11 (.fork r17 13 9 (.endCut face209) (.endCut face100)) (.endCut face143)))

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 14 → Fin 166 := ![72,14,1,2,3,4,5,14,7,15,9,11,12,13]

theorem node137 : Proves ledger selector137 := by
  refine divide (g := {9,4,5,2,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node127 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node128 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node129 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node135 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node136 (by decide +kernel)

def selector138 : Fin 14 → Fin 166 := ![14,113,1,2,3,4,14,6,7,32,9,11,24,27]

def test138 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 14 → Fin 166 := ![14,113,32,2,3,4,14,6,7,15,9,11,24,27]

def test139 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 14 → Fin 166 := ![14,113,1,2,3,32,14,6,7,15,9,11,24,27]

def test140 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 14 → Fin 166 := ![14,113,1,2,32,4,14,6,7,15,9,11,24,27]

def test141 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 14 → Fin 166 := ![14,113,1,32,3,4,14,6,7,15,9,11,24,27]

def test142 : PaidTree.Plan ledger 14 :=
  (.endCut face124)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 14 → Fin 166 := ![14,113,1,2,3,4,14,6,7,15,9,11,24,27]

theorem node143 : Proves ledger selector143 := by
  refine divide (g := {9,2,5,4,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node138 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node139 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node140 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node141 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node142 (by decide +kernel)

def selector144 : Fin 14 → Fin 166 := ![14,24,1,69,3,4,14,6,7,15,9,11,37,23]

def test144 : PaidTree.Plan ledger 14 :=
  (.endCut face124)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 14 → Fin 166 := ![14,24,69,2,3,4,14,6,7,15,9,11,37,23]

def test145 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 14 → Fin 166 := ![14,24,1,2,3,4,14,6,7,69,9,11,37,23]

def test146 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 14 → Fin 166 := ![14,24,1,2,3,4,14,6,7,15,9,11,37,23]

theorem node147 : Proves ledger selector147 := by
  refine divide (g := {3,2,9}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 69) node144 (by decide +kernel)
  · exact take_child (i := 2) (t := 69) node145 (by decide +kernel)
  · exact take_child (i := 9) (t := 69) node146 (by decide +kernel)

def selector148 : Fin 14 → Fin 166 := ![37,24,1,2,3,32,14,6,7,15,96,11,19,23]

def test148 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 14 → Fin 166 := ![37,24,1,2,3,4,14,6,7,32,96,11,19,23]

def test149 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 14 → Fin 166 := ![37,24,32,2,3,4,14,6,7,15,96,11,19,23]

def test150 : PaidTree.Plan ledger 14 :=
  (.endCut face195)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 14 → Fin 166 := ![37,24,1,2,32,4,14,6,7,15,96,11,19,23]

def test151 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 14 → Fin 166 := ![37,24,1,32,3,4,14,6,7,15,96,11,19,23]

def test152 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 14 → Fin 166 := ![37,24,1,2,3,4,14,6,7,15,96,11,19,23]

theorem node153 : Proves ledger selector153 := by
  refine divide (g := {5,9,2,4,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node148 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node149 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node150 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node151 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node152 (by decide +kernel)

def selector154 : Fin 14 → Fin 166 := ![37,37,81,2,3,4,14,6,7,15,18,11,43,33]

def test154 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 14 → Fin 166 := ![37,37,1,2,3,81,14,6,7,15,18,11,43,33]

def test155 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 14 → Fin 166 := ![37,37,1,2,81,4,14,6,7,15,18,11,43,33]

def test156 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 14 → Fin 166 := ![37,37,1,2,3,4,14,6,7,15,81,11,43,33]

def test157 : PaidTree.Plan ledger 14 :=
  (.endCut face187)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 14 → Fin 166 := ![37,37,1,81,3,4,14,6,7,15,18,11,43,33]

def test158 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 14 → Fin 166 := ![37,37,1,2,3,4,81,6,7,15,18,11,43,33]

def test159 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 14 → Fin 166 := ![37,37,1,2,3,4,14,6,7,15,18,11,43,33]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {2,5,4,10,3,6}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 81) node154 (by decide +kernel)
  · exact take_child (i := 5) (t := 81) node155 (by decide +kernel)
  · exact take_child (i := 4) (t := 81) node156 (by decide +kernel)
  · exact take_child (i := 10) (t := 81) node157 (by decide +kernel)
  · exact take_child (i := 3) (t := 81) node158 (by decide +kernel)
  · exact take_child (i := 6) (t := 81) node159 (by decide +kernel)

def selector161 : Fin 14 → Fin 166 := ![43,37,1,2,81,4,14,6,7,15,9,109,43,33]

def test161 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 14 → Fin 166 := ![43,37,1,2,3,81,14,6,7,15,9,109,43,33]

def test162 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 14 → Fin 166 := ![43,37,1,2,3,4,14,6,7,81,9,109,43,33]

def test163 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 14 → Fin 166 := ![43,37,81,2,3,4,14,6,7,15,9,109,43,33]

def test164 : PaidTree.Plan ledger 14 :=
  (.endCut face265)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 14 → Fin 166 := ![43,37,1,2,3,4,14,6,7,15,81,109,43,33]

def test165 : PaidTree.Plan ledger 14 :=
  (.endCut face187)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 14 → Fin 166 := ![43,37,1,81,3,4,14,6,7,15,9,109,43,33]

def test166 : PaidTree.Plan ledger 14 :=
  (.endCut face124)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 14 → Fin 166 := ![43,37,1,2,3,4,81,6,7,15,9,109,43,33]

def test167 : PaidTree.Plan ledger 14 :=
  (.endCut face173)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 14 → Fin 166 := ![43,37,1,2,3,4,14,6,7,15,9,109,43,33]

theorem node168 : Proves ledger selector168 := by
  refine divide (g := {4,5,9,2,10,3,6}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 81) node161 (by decide +kernel)
  · exact take_child (i := 5) (t := 81) node162 (by decide +kernel)
  · exact take_child (i := 9) (t := 81) node163 (by decide +kernel)
  · exact take_child (i := 2) (t := 81) node164 (by decide +kernel)
  · exact take_child (i := 10) (t := 81) node165 (by decide +kernel)
  · exact take_child (i := 3) (t := 81) node166 (by decide +kernel)
  · exact take_child (i := 6) (t := 81) node167 (by decide +kernel)

def selector169 : Fin 14 → Fin 166 := ![43,19,1,2,3,32,43,6,7,15,9,11,12,23]

def test169 : PaidTree.Plan ledger 14 :=
  (.endCut face134)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 14 → Fin 166 := ![43,19,1,2,3,4,43,6,7,32,9,11,12,23]

def test170 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 14 → Fin 166 := ![43,19,1,2,32,4,43,6,7,15,9,11,12,23]

def test171 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 14 → Fin 166 := ![43,19,1,32,3,4,43,6,7,15,9,11,12,23]

def test172 : PaidTree.Plan ledger 14 :=
  (.fork r51 12 11 (.fork r25 9 1 (.endCut face132) (.endCut face124)) (.fork r21 12 9 (.endCut face167) (.endCut face132)))

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 14 → Fin 166 := ![43,19,32,2,3,4,43,6,7,15,9,11,12,23]

def test173 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 9 (.endCut face19) (.endCut face132))

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 14 → Fin 166 := ![43,19,1,2,3,4,43,6,7,15,9,11,12,23]

theorem node174 : Proves ledger selector174 := by
  refine divide (g := {5,9,4,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node169 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node170 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node171 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node172 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node173 (by decide +kernel)

def selector175 : Fin 14 → Fin 166 := ![23,0,1,2,3,118,14,6,7,15,9,11,12,13]

def test175 : PaidTree.Plan ledger 14 :=
  (.fork r50 12 7 (.endCut face169) (.fork r26 12 1 (.endCut face170) (.endCut face57)))

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 14 → Fin 166 := ![27,26,1,2,3,32,118,6,7,15,18,11,24,41]

def test176 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 14 → Fin 166 := ![27,26,1,2,3,4,118,6,7,32,18,11,24,41]

def test177 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 14 → Fin 166 := ![27,26,32,2,3,4,118,6,7,15,18,11,24,41]

def test178 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 14 → Fin 166 := ![27,26,1,2,32,4,118,6,7,15,18,11,24,41]

def test179 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 14 → Fin 166 := ![27,26,1,32,3,4,118,6,7,15,18,11,24,41]

def test180 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 14 → Fin 166 := ![27,26,1,2,3,4,118,6,7,15,18,11,24,41]

theorem node181 : Proves ledger selector181 := by
  refine divide (g := {5,9,2,4,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node176 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node177 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node178 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node179 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node180 (by decide +kernel)

def selector182 : Fin 14 → Fin 166 := ![26,40,1,2,3,32,118,6,7,15,9,11,24,38]

def test182 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 14 → Fin 166 := ![26,40,1,2,32,4,118,6,7,15,9,11,24,38]

def test183 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 14 → Fin 166 := ![26,40,1,32,3,4,118,6,7,15,9,11,24,38]

def test184 : PaidTree.Plan ledger 14 :=
  (.endCut face142)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 14 → Fin 166 := ![26,40,1,2,3,4,118,6,7,32,9,11,24,38]

def test185 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 14 → Fin 166 := ![26,40,32,2,3,4,118,6,7,15,9,11,24,38]

def test186 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 14 → Fin 166 := ![26,40,1,2,3,4,118,6,7,15,9,11,24,38]

theorem node187 : Proves ledger selector187 := by
  refine divide (g := {5,4,3,9,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node182 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node183 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node184 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node185 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node186 (by decide +kernel)

def selector188 : Fin 14 → Fin 166 := ![23,24,1,2,3,4,118,6,7,61,9,11,119,38]

def test188 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 14 → Fin 166 := ![23,24,61,2,3,4,118,6,7,15,9,11,119,38]

def test189 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 14 → Fin 166 := ![23,24,1,2,61,4,118,6,7,15,9,11,119,38]

def test190 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 14 → Fin 166 := ![23,24,1,61,3,4,118,6,7,15,9,11,119,38]

def test191 : PaidTree.Plan ledger 14 :=
  (.endCut face142)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 14 → Fin 166 := ![23,24,1,2,3,4,118,6,7,15,9,11,119,38]

theorem node192 : Proves ledger selector192 := by
  refine divide (g := {9,2,4,3}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 61) node188 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node189 (by decide +kernel)
  · exact take_child (i := 4) (t := 61) node190 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node191 (by decide +kernel)

def selector193 : Fin 14 → Fin 166 := ![23,19,1,2,32,4,118,6,7,15,51,11,20,22]

def test193 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 14 → Fin 166 := ![23,19,1,2,3,32,118,6,7,15,51,11,20,22]

def test194 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 14 → Fin 166 := ![23,19,1,2,3,4,118,6,7,32,51,11,20,22]

def test195 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 14 → Fin 166 := ![23,19,32,2,3,4,118,6,7,15,51,11,20,22]

def test196 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 14 → Fin 166 := ![23,19,1,32,3,4,118,6,7,15,51,11,20,22]

def test197 : PaidTree.Plan ledger 14 :=
  (.fork r40 13 3 (.endCut face174) (.endCut face191))

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 14 → Fin 166 := ![23,19,1,2,3,4,118,6,7,15,51,11,20,22]

theorem node198 : Proves ledger selector198 := by
  refine divide (g := {4,5,9,2,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 32) node193 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node194 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node195 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node196 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node197 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
