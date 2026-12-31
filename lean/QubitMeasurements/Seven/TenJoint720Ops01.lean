import QubitMeasurements.Seven.TenJoint720Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector110 : Fin 15 → Fin 191 := ![0,56,2,73,79,16,61,7,8,9,10,11,12,13,14]

def test110 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.endCut face136))))

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 15 → Fin 191 := ![0,56,2,73,79,15,61,16,8,9,10,11,12,13,14]

def test111 : PaidTree.Plan ledger 15 :=
  (.fork r15 7 13 (.endCut face29) (.fork r11 7 11 (.endCut face29) (.endCut face137)))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 15 → Fin 191 := ![0,56,2,73,79,15,61,7,8,9,10,11,12,13,14]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node107 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node108 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node109 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node110 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node111 (by decide +kernel)

def selector113 : Fin 15 → Fin 191 := ![49,56,2,48,79,15,61,7,8,9,10,73,12,13,14]

def test113 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 15 → Fin 191 := ![0,56,49,48,79,15,61,7,8,9,10,73,12,13,14]

def test114 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 15 → Fin 191 := ![0,56,2,48,79,15,61,7,8,49,10,73,12,13,14]

def test115 : PaidTree.Plan ledger 15 :=
  (.endCut face404)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 15 → Fin 191 := ![0,56,2,48,79,15,61,49,8,9,10,73,12,13,14]

def test116 : PaidTree.Plan ledger 15 :=
  (.fork r51 7 13 (.endCut face29) (.fork r50 7 11 (.endCut face29) (.fork r49 7 6 (.endCut face29) (.endCut face679))))

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 15 → Fin 191 := ![16,56,2,94,79,15,61,7,8,9,10,93,12,18,14]

def test117 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 15 → Fin 191 := ![0,56,16,94,79,15,61,7,8,9,10,93,12,18,14]

def test118 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 15 → Fin 191 := ![0,56,2,94,79,16,61,7,8,9,10,93,12,18,14]

def test119 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r52 0 3 (.endCut face465) (.endCut face663))))

theorem node119 : Proves ledger selector119 :=
  PaidTree.accepted (P := test119) (by decide +kernel)

def selector120 : Fin 15 → Fin 191 := ![0,56,2,94,79,15,61,7,8,16,10,93,12,18,14]

def test120 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 15 → Fin 191 := ![0,56,2,94,79,15,61,16,8,9,10,93,12,18,14]

def test121 : PaidTree.Plan ledger 15 :=
  (.endCut face137)

theorem node121 : Proves ledger selector121 :=
  PaidTree.accepted (P := test121) (by decide +kernel)

def selector122 : Fin 15 → Fin 191 := ![0,56,2,94,79,15,61,7,8,9,10,93,12,18,14]

theorem node122 : Proves ledger selector122 := by
  refine divide (g := {0,2,5,9,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node117 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node118 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node119 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node120 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node121 (by decide +kernel)

def selector123 : Fin 15 → Fin 191 := ![16,56,2,95,79,15,61,7,8,9,10,93,12,94,14]

def test123 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node123 : Proves ledger selector123 :=
  PaidTree.accepted (P := test123) (by decide +kernel)

def selector124 : Fin 15 → Fin 191 := ![0,56,16,95,79,15,61,7,8,9,10,93,12,94,14]

def test124 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 15 → Fin 191 := ![0,56,2,95,79,15,61,7,8,16,10,93,12,94,14]

def test125 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 15 → Fin 191 := ![0,56,2,95,79,16,61,7,8,9,10,93,12,94,14]

def test126 : PaidTree.Plan ledger 15 :=
  (.fork r52 0 13 (.endCut face465) (.endCut face627))

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 15 → Fin 191 := ![0,56,2,95,79,15,61,16,8,9,10,93,12,94,14]

def test127 : PaidTree.Plan ledger 15 :=
  (.endCut face137)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 15 → Fin 191 := ![0,56,2,95,79,15,61,7,8,9,10,93,12,94,14]

theorem node128 : Proves ledger selector128 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node123 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node124 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node125 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node126 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node127 (by decide +kernel)

def selector129 : Fin 15 → Fin 191 := ![16,56,2,96,79,15,61,7,8,9,10,95,12,94,14]

def test129 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 15 → Fin 191 := ![0,56,16,96,79,15,61,7,8,9,10,95,12,94,14]

def test130 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node130 : Proves ledger selector130 :=
  PaidTree.accepted (P := test130) (by decide +kernel)

def selector131 : Fin 15 → Fin 191 := ![0,56,2,96,79,15,61,7,8,16,10,95,12,94,14]

def test131 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 15 → Fin 191 := ![0,56,2,96,79,16,61,7,8,9,10,95,12,94,14]

def test132 : PaidTree.Plan ledger 15 :=
  (.fork r52 0 13 (.endCut face465) (.endCut face627))

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 15 → Fin 191 := ![0,56,2,96,79,15,61,16,8,9,10,95,12,94,14]

def test133 : PaidTree.Plan ledger 15 :=
  (.endCut face137)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 15 → Fin 191 := ![0,56,2,96,79,15,61,7,8,9,10,95,12,94,14]

theorem node134 : Proves ledger selector134 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node129 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node130 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node131 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node132 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node133 (by decide +kernel)

def selector135 : Fin 15 → Fin 191 := ![16,56,2,49,79,15,96,7,8,9,10,95,12,94,66]

def test135 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 15 → Fin 191 := ![0,56,16,49,79,15,96,7,8,9,10,95,12,94,66]

def test136 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 15 → Fin 191 := ![0,56,2,49,79,15,96,7,8,16,10,95,12,94,66]

def test137 : PaidTree.Plan ledger 15 :=
  (.endCut face371)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 15 → Fin 191 := ![0,56,2,49,79,16,96,7,8,9,10,95,12,94,66]

def test138 : PaidTree.Plan ledger 15 :=
  (.fork r54 3 13 (.fork r52 0 13 (.endCut face465) (.endCut face627)) (.endCut face154))

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 15 → Fin 191 := ![0,56,2,49,79,15,96,16,8,9,10,95,12,94,66]

def test139 : PaidTree.Plan ledger 15 :=
  (.endCut face228)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 15 → Fin 191 := ![0,56,2,49,79,15,96,7,8,9,10,95,12,94,66]

theorem node140 : Proves ledger selector140 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node135 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node136 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node137 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node138 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node139 (by decide +kernel)

def selector141 : Fin 15 → Fin 191 := ![0,56,2,49,79,15,61,7,8,9,10,73,12,13,14]

def test141 : PaidTree.Plan ledger 15 :=
  (.fork r51 3 13 (.fork r4 0 13 (.endCut face465) (.fork r53 0 11 (.endCut face465) (.proved selector122 node122))) (.fork r50 3 11 (.fork r53 0 11 (.endCut face465) (.proved selector128 node128)) (.fork r49 3 6 (.proved selector134 node134) (.fork r55 0 14 (.endCut face465) (.proved selector140 node140)))))

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 15 → Fin 191 := ![0,56,2,48,79,15,61,7,8,9,10,73,12,13,14]

theorem node142 : Proves ledger selector142 := by
  refine divide (g := {0,2,9,7,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node113 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node114 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node115 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node116 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node141 (by decide +kernel)

def selector143 : Fin 15 → Fin 191 := ![16,56,2,48,79,15,19,7,8,9,10,61,12,18,14]

def test143 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 15 → Fin 191 := ![0,56,16,48,79,15,19,7,8,9,10,61,12,18,14]

def test144 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 15 → Fin 191 := ![0,56,2,48,79,15,19,7,8,16,10,61,12,18,14]

def test145 : PaidTree.Plan ledger 15 :=
  (.endCut face535)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 15 → Fin 191 := ![0,56,2,48,79,15,19,16,8,9,10,61,12,18,14]

def test146 : PaidTree.Plan ledger 15 :=
  (.fork r57 7 11 (.endCut face29) (.endCut face171))

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 15 → Fin 191 := ![49,56,2,48,79,16,19,7,8,9,10,61,12,18,14]

def test147 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 15 → Fin 191 := ![0,56,49,48,79,16,19,7,8,9,10,61,12,18,14]

def test148 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 15 → Fin 191 := ![0,56,2,48,79,16,19,7,8,49,10,61,12,18,14]

def test149 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 15 → Fin 191 := ![0,56,2,48,79,16,19,49,8,9,10,61,12,18,14]

def test150 : PaidTree.Plan ledger 15 :=
  (.fork r49 7 11 (.fork r57 5 11 (.endCut face29) (.endCut face174)) (.endCut face174))

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 15 → Fin 191 := ![20,56,2,49,79,16,19,7,8,9,10,61,12,18,14]

def test151 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 15 → Fin 191 := ![0,56,2,49,79,16,19,7,8,20,10,61,12,18,14]

def test152 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 15 → Fin 191 := ![0,56,20,49,79,16,19,7,8,9,10,61,12,18,14]

def test153 : PaidTree.Plan ledger 15 :=
  (.endCut face477)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 15 → Fin 191 := ![0,56,2,49,79,16,19,20,8,9,10,61,12,18,14]

def test154 : PaidTree.Plan ledger 15 :=
  (.fork r58 7 11 (.fork r49 3 11 (.fork r57 5 11 (.endCut face29) (.endCut face174)) (.fork r34 3 14 (.endCut face174) (.endCut face174))) (.fork r7 7 13 (.endCut face174) (.endCut face187)))

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 15 → Fin 191 := ![0,56,2,49,79,16,20,7,8,9,10,61,12,18,14]

def test155 : PaidTree.Plan ledger 15 :=
  (.fork r60 3 13 (.fork r7 6 13 (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.endCut face663))) (.endCut face167)) (.fork r59 3 13 (.endCut face167) (.fork r49 3 11 (.endCut face167) (.fork r34 3 14 (.endCut face167) (.fork r30 3 12 (.endCut face167) (.endCut face154))))))

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 15 → Fin 191 := ![0,56,2,49,79,16,19,7,8,9,10,61,12,18,14]

theorem node156 : Proves ledger selector156 := by
  refine divide (g := {0,9,2,7,6}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node151 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node152 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node153 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node154 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node155 (by decide +kernel)

def selector157 : Fin 15 → Fin 191 := ![0,56,2,48,79,16,19,7,8,9,10,61,12,18,14]

theorem node157 : Proves ledger selector157 := by
  refine divide (g := {0,2,9,7,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node147 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node148 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node149 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node150 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node156 (by decide +kernel)

def selector158 : Fin 15 → Fin 191 := ![0,56,2,48,79,15,19,7,8,9,10,61,12,18,14]

theorem node158 : Proves ledger selector158 := by
  refine divide (g := {0,2,9,7,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node143 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node144 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node145 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node146 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node157 (by decide +kernel)

def selector159 : Fin 15 → Fin 191 := ![0,56,2,48,79,15,19,7,8,9,10,11,12,13,14]

def test159 : PaidTree.Plan ledger 15 :=
  (.fork r61 6 11 (.fork r56 3 11 (.proved selector112 node112) (.proved selector142 node142)) (.fork r4 0 13 (.endCut face465) (.proved selector158 node158)))

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 15 → Fin 191 := ![16,1,2,48,79,15,19,7,56,9,10,11,12,13,14]

def test160 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 15 → Fin 191 := ![0,1,16,48,79,15,19,7,56,9,10,11,12,13,14]

def test161 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,7,56,16,10,11,12,13,14]

def test162 : PaidTree.Plan ledger 15 :=
  (.fork r15 9 13 (.endCut face694) (.fork r62 9 13 (.endCut face694) (.endCut face461)))

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,16,56,9,10,11,12,13,14]

def test163 : PaidTree.Plan ledger 15 :=
  (.fork r15 7 13 (.endCut face29) (.fork r11 7 11 (.endCut face29) (.fork r5 7 1 (.endCut face29) (.endCut face171))))

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 15 → Fin 191 := ![49,1,2,48,79,16,19,7,56,9,10,11,12,18,14]

def test164 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,7,56,49,10,11,12,18,14]

def test165 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 15 → Fin 191 := ![0,1,49,48,79,16,19,7,56,9,10,11,12,18,14]

def test166 : PaidTree.Plan ledger 15 :=
  (.fork r5 5 1 (.fork r29 2 1 (.endCut face101) (.endCut face294)) (.endCut face257))

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,49,56,9,10,11,12,18,14]

def test167 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.fork r11 5 11 (.endCut face29) (.fork r9 5 14 (.endCut face29) (.fork r8 5 12 (.endCut face29) (.fork r5 5 1 (.endCut face29) (.endCut face174))))) (.fork r5 5 1 (.fork r30 7 12 (.endCut face29) (.endCut face296)) (.endCut face174)))

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 15 → Fin 191 := ![20,1,2,49,79,16,19,7,56,9,10,97,59,81,14]

def test168 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,7,56,20,10,97,59,81,14]

def test169 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 15 → Fin 191 := ![0,1,20,49,79,16,19,7,56,9,10,97,59,81,14]

def test170 : PaidTree.Plan ledger 15 :=
  (.endCut face185)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,20,56,9,10,97,59,81,14]

def test171 : PaidTree.Plan ledger 15 :=
  (.fork r5 5 1 (.endCut face186) (.endCut face187))

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,20,7,56,9,10,97,59,81,14]

def test172 : PaidTree.Plan ledger 15 :=
  (.fork r29 3 1 (.fork r67 6 1 (.fork r64 5 13 (.fork r38 2 13 (.endCut face101) (.endCut face505)) (.endCut face627)) (.endCut face188)) (.fork r34 3 14 (.endCut face188) (.endCut face189)))

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,7,56,9,10,97,59,81,14]

theorem node173 : Proves ledger selector173 := by
  refine divide (g := {0,9,2,7,6}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node168 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node169 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node170 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node171 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node172 (by decide +kernel)

def selector174 : Fin 15 → Fin 191 := ![0,1,2,49,79,16,19,7,56,9,10,11,12,18,14]

def test174 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face465) (.fork r61 6 11 (.fork r48 3 13 (.fork r40 5 13 (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r28 3 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.fork r30 3 12 (.endCut face627) (.fork r5 5 1 (.fork r49 3 6 (.endCut face505) (.fork r34 3 14 (.endCut face505) (.endCut face176))) (.fork r49 3 6 (.endCut face627) (.fork r34 3 14 (.endCut face627) (.endCut face154))))))) (.fork r39 0 13 (.endCut face465) (.fork r69 6 12 (.fork r66 3 13 (.fork r64 5 13 (.fork r38 2 13 (.endCut face101) (.endCut face505)) (.fork r63 2 5 (.endCut face627) (.endCut face627))) (.fork r30 3 12 (.fork r5 5 1 (.endCut face505) (.endCut face627)) (.fork r65 3 13 (.endCut face627) (.fork r34 3 14 (.endCut face627) (.fork r49 3 11 (.endCut face627) (.endCut face183)))))) (.fork r68 0 11 (.endCut face465) (.proved selector173 node173))))))

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,7,56,9,10,11,12,18,14]

theorem node175 : Proves ledger selector175 := by
  refine divide (g := {0,9,2,7,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node164 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node165 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node166 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node167 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node174 (by decide +kernel)

def selector176 : Fin 15 → Fin 191 := ![0,1,2,48,79,16,19,7,56,9,10,11,12,13,14]

def test176 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector175 node175))

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,7,56,9,10,11,12,13,14]

theorem node177 : Proves ledger selector177 := by
  refine divide (g := {0,2,9,7,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node160 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node161 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node162 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node163 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node176 (by decide +kernel)

def selector178 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,7,8,9,10,11,12,13,14]

theorem node178 : Proves ledger selector178 := by
  refine divide (g := {0,5,9,2,7,1,8}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 56) node90 (by decide +kernel)
  · exact take_child (i := 5) (t := 56) node103 (by decide +kernel)
  · exact take_child (i := 9) (t := 56) node104 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node105 (by decide +kernel)
  · exact take_child (i := 7) (t := 56) node106 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node159 (by decide +kernel)
  · exact take_child (i := 8) (t := 56) node177 (by decide +kernel)

def selector179 : Fin 15 → Fin 191 := ![49,1,2,48,3,19,5,7,8,9,10,11,12,13,14]

def test179 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 15 → Fin 191 := ![0,1,2,48,3,19,5,7,8,49,10,11,12,13,14]

def test180 : PaidTree.Plan ledger 15 :=
  (.fork r51 9 13 (.endCut face694) (.endCut face194))

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 15 → Fin 191 := ![0,1,49,48,3,19,5,7,8,9,10,11,12,13,14]

def test181 : PaidTree.Plan ledger 15 :=
  (.fork r51 2 13 (.endCut face192) (.fork r30 2 12 (.endCut face192) (.fork r28 2 11 (.endCut face192) (.endCut face193))))

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 15 → Fin 191 := ![20,1,2,49,3,19,5,7,8,9,10,11,12,18,14]

def test182 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 15 → Fin 191 := ![0,1,2,49,3,19,5,7,8,20,10,11,12,18,14]

def test183 : PaidTree.Plan ledger 15 :=
  (.endCut face194)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 15 → Fin 191 := ![0,1,2,49,3,19,5,20,8,9,10,11,12,18,14]

def test184 : PaidTree.Plan ledger 15 :=
  (.fork r60 3 13 (.fork r7 7 13 (.endCut face205) (.endCut face6)) (.fork r28 3 11 (.endCut face6) (.fork r30 3 12 (.endCut face6) (.fork r34 3 14 (.endCut face6) (.fork r71 1 3 (.endCut face197) (.endCut face6))))))

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 15 → Fin 191 := ![0,1,20,49,3,19,5,7,8,9,10,11,12,18,14]

def test185 : PaidTree.Plan ledger 15 :=
  (.fork r60 3 13 (.fork r7 2 13 (.endCut face192) (.fork r0 2 12 (.endCut face192) (.endCut face103))) (.fork r72 3 4 (.fork r0 2 12 (.endCut face103) (.endCut face103)) (.fork r28 3 11 (.endCut face103) (.fork r29 3 1 (.endCut face103) (.endCut face201)))))

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 15 → Fin 191 := ![0,1,2,49,3,20,5,7,8,9,10,11,12,18,14]

def test186 : PaidTree.Plan ledger 15 :=
  (.fork r60 3 13 (.fork r7 5 13 (.fork r3 0 13 (.endCut face465) (.endCut face9)) (.endCut face203)) (.fork r28 3 11 (.endCut face203) (.fork r30 3 12 (.endCut face203) (.fork r72 3 4 (.endCut face203) (.endCut face204)))))

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 15 → Fin 191 := ![0,1,2,49,3,19,5,7,8,9,10,11,12,18,14]

theorem node187 : Proves ledger selector187 := by
  refine divide (g := {0,9,7,2,5}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node182 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node183 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node184 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node185 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node186 (by decide +kernel)

def selector188 : Fin 15 → Fin 191 := ![0,1,2,49,3,19,5,7,8,9,10,11,12,13,14]

def test188 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector187 node187))

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 15 → Fin 191 := ![0,1,2,48,3,19,5,49,8,9,10,11,12,13,14]

def test189 : PaidTree.Plan ledger 15 :=
  (.fork r51 7 13 (.endCut face205) (.fork r28 7 11 (.endCut face205) (.fork r74 4 7 (.fork r30 7 12 (.endCut face206) (.fork r54 7 13 (.endCut face206) (.fork r73 7 10 (.endCut face206) (.fork r34 7 14 (.endCut face206) (.endCut face208))))) (.endCut face206))))

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 15 → Fin 191 := ![0,1,2,48,3,19,5,7,8,9,10,11,12,13,14]

theorem node190 : Proves ledger selector190 := by
  refine divide (g := {0,9,2,3,7}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node179 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node180 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node181 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node188 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node189 (by decide +kernel)

def selector191 : Fin 15 → Fin 191 := ![75,1,2,43,3,15,48,7,8,9,10,11,12,13,14]

def test191 : PaidTree.Plan ledger 15 :=
  (.endCut face122)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,48,7,8,75,10,11,12,13,14]

def test192 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 15 → Fin 191 := ![0,1,75,43,3,15,48,7,8,9,10,11,12,13,14]

def test193 : PaidTree.Plan ledger 15 :=
  (.endCut face209)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 15 → Fin 191 := ![0,1,17,75,3,15,79,7,8,9,10,11,12,13,14]

def test194 : PaidTree.Plan ledger 15 :=
  (.endCut face209)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 15 → Fin 191 := ![0,1,2,75,3,17,79,7,8,9,10,11,12,13,14]

def test195 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face103) (.endCut face505)))))

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 15 → Fin 191 := ![17,1,2,75,3,15,79,7,8,9,10,11,12,13,14]

def test196 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 15 → Fin 191 := ![0,1,2,75,3,15,79,7,8,17,10,11,12,13,14]

def test197 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 15 → Fin 191 := ![0,1,2,75,3,15,79,17,8,9,10,11,12,13,14]

def test198 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 15 → Fin 191 := ![110,17,2,75,3,15,79,7,8,9,10,11,12,13,14]

def test199 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 15 → Fin 191 := ![0,17,110,75,3,15,79,7,8,9,10,11,12,13,14]

def test200 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 15 → Fin 191 := ![0,17,30,75,3,15,110,7,8,9,10,11,12,13,14]

def test201 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 15 → Fin 191 := ![30,17,2,75,3,15,110,7,8,9,10,11,12,13,14]

def test202 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 15 → Fin 191 := ![0,17,2,75,3,30,110,7,8,9,10,11,12,13,14]

def test203 : PaidTree.Plan ledger 15 :=
  (.endCut face571)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,110,7,8,30,10,11,12,13,14]

def test204 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,110,30,8,9,10,11,12,13,14]

def test205 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,110,7,30,9,10,11,12,13,14]

def test206 : PaidTree.Plan ledger 15 :=
  (.fork r55 0 14 (.endCut face465) (.fork r75 6 11 (.endCut face215) (.endCut face267)))

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,110,7,8,9,10,11,12,13,14]

theorem node207 : Proves ledger selector207 := by
  refine divide (g := {2,0,5,9,7,8}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 30) node201 (by decide +kernel)
  · exact take_child (i := 0) (t := 30) node202 (by decide +kernel)
  · exact take_child (i := 5) (t := 30) node203 (by decide +kernel)
  · exact take_child (i := 9) (t := 30) node204 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node205 (by decide +kernel)
  · exact take_child (i := 8) (t := 30) node206 (by decide +kernel)

def selector208 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,79,7,8,110,10,11,12,13,14]

def test208 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,79,110,8,9,10,11,12,13,14]

def test209 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 15 → Fin 191 := ![16,17,2,75,3,15,79,7,110,9,10,11,12,18,14]

def test210 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 15 → Fin 191 := ![0,17,16,75,3,15,79,7,110,9,10,11,12,18,14]

def test211 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,79,7,110,16,10,11,12,18,14]

def test212 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 15 → Fin 191 := ![0,17,2,75,3,16,79,7,110,9,10,11,12,18,14]

def test213 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r11 5 11 (.endCut face136) (.endCut face663))))

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,79,16,110,9,10,11,12,18,14]

def test214 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,79,7,110,9,10,11,12,18,14]

theorem node215 : Proves ledger selector215 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node210 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node211 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node212 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node213 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node214 (by decide +kernel)

def selector216 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,79,7,110,9,10,11,12,13,14]

def test216 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector215 node215))

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 15 → Fin 191 := ![0,17,2,75,3,15,79,7,8,9,10,11,12,13,14]

theorem node217 : Proves ledger selector217 := by
  refine divide (g := {0,2,6,9,7,8}) (t := 110) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 110) node199 (by decide +kernel)
  · exact take_child (i := 2) (t := 110) node200 (by decide +kernel)
  · exact take_child (i := 6) (t := 110) node207 (by decide +kernel)
  · exact take_child (i := 9) (t := 110) node208 (by decide +kernel)
  · exact take_child (i := 7) (t := 110) node209 (by decide +kernel)
  · exact take_child (i := 8) (t := 110) node216 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
