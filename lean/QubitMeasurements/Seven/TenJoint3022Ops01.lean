import QubitMeasurements.Seven.TenJoint3022Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector134 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17]

theorem node134 : Proves ledger selector134 := by
  refine divide (g := {1,2,9}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 38) node128 (by decide +kernel)
  · exact take_child (i := 2) (t := 38) node129 (by decide +kernel)
  · exact take_child (i := 9) (t := 38) node133 (by decide +kernel)

def selector135 : Fin 18 → Fin 73 := ![31,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17]

def test135 : PaidTree.Plan ledger 18 :=
  (.fork r15 3 0 (.proved selector127 node127) (.proved selector134 node134))

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 18 → Fin 73 := ![31,0,38,18,3,4,5,6,64,8,9,11,12,13,14,15,16,17]

def test136 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,64,8,9,11,12,13,14,15,16,17]

def test137 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 18 → Fin 73 := ![31,0,60,18,3,4,5,6,64,8,38,11,12,13,14,15,16,17]

def test138 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 18 → Fin 73 := ![31,60,1,18,3,4,5,6,64,8,38,11,12,13,14,15,16,17]

def test139 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,64,8,60,11,12,13,14,15,16,17]

def test140 : PaidTree.Plan ledger 18 :=
  (.endCut face61)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,64,8,38,11,12,13,14,15,16,17]

theorem node141 : Proves ledger selector141 := by
  refine divide (g := {2,1,10}) (t := 60) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 60) node138 (by decide +kernel)
  · exact take_child (i := 1) (t := 60) node139 (by decide +kernel)
  · exact take_child (i := 10) (t := 60) node140 (by decide +kernel)

def selector142 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,64,8,9,11,12,13,14,15,16,17]

theorem node142 : Proves ledger selector142 := by
  refine divide (g := {2,1,10}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 38) node136 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node137 (by decide +kernel)
  · exact take_child (i := 10) (t := 38) node141 (by decide +kernel)

def selector143 : Fin 18 → Fin 73 := ![18,0,38,2,3,4,5,6,64,8,9,11,12,13,14,15,16,17]

def test143 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 18 → Fin 73 := ![18,38,1,2,3,4,5,6,64,8,9,11,12,13,14,15,16,17]

def test144 : PaidTree.Plan ledger 18 :=
  (.fork r21 10 8 (.endCut face63) (.endCut face17))

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 18 → Fin 73 := ![18,0,60,2,3,4,5,6,64,8,38,11,12,13,14,15,16,17]

def test145 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 18 → Fin 73 := ![18,60,1,2,3,4,5,6,64,8,38,11,12,13,14,15,16,17]

def test146 : PaidTree.Plan ledger 18 :=
  (.endCut face63)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,64,8,60,11,12,13,14,15,16,17]

def test147 : PaidTree.Plan ledger 18 :=
  (.endCut face61)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,64,8,38,11,12,13,14,15,16,17]

theorem node148 : Proves ledger selector148 := by
  refine divide (g := {2,1,10}) (t := 60) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 60) node145 (by decide +kernel)
  · exact take_child (i := 1) (t := 60) node146 (by decide +kernel)
  · exact take_child (i := 10) (t := 60) node147 (by decide +kernel)

def selector149 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,64,8,9,11,12,13,14,15,16,17]

theorem node149 : Proves ledger selector149 := by
  refine divide (g := {2,1,10}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 38) node143 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node144 (by decide +kernel)
  · exact take_child (i := 10) (t := 38) node148 (by decide +kernel)

def selector150 : Fin 18 → Fin 73 := ![31,0,1,2,3,4,5,6,64,8,9,11,12,13,14,15,16,17]

def test150 : PaidTree.Plan ledger 18 :=
  (.fork r15 3 0 (.proved selector142 node142) (.proved selector149 node149))

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 18 → Fin 73 := ![31,0,18,38,3,4,64,6,7,8,9,11,12,13,14,15,16,17]

def test151 : PaidTree.Plan ledger 18 :=
  (.fork r22 6 3 (.endCut face54) (.fork r21 10 6 (.endCut face64) (.endCut face54)))

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 18 → Fin 73 := ![38,0,18,2,3,4,64,6,7,8,9,11,12,13,14,15,16,17]

def test152 : PaidTree.Plan ledger 18 :=
  (.endCut face0)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 18 → Fin 73 := ![31,0,18,2,3,4,64,6,7,8,38,11,12,13,14,15,16,17]

def test153 : PaidTree.Plan ledger 18 :=
  (.endCut face65)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 18 → Fin 73 := ![31,0,18,2,3,4,64,6,7,8,9,11,12,13,14,15,16,17]

theorem node154 : Proves ledger selector154 := by
  refine divide (g := {3,0,10}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node151 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node152 (by decide +kernel)
  · exact take_child (i := 10) (t := 38) node153 (by decide +kernel)

def selector155 : Fin 18 → Fin 73 := ![31,18,1,49,3,4,64,6,7,8,9,11,12,13,14,15,16,17]

def test155 : PaidTree.Plan ledger 18 :=
  (.fork r21 10 6 (.endCut face25) (.endCut face26))

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 18 → Fin 73 := ![31,18,1,2,3,4,64,6,7,8,49,11,12,13,14,15,16,17]

def test156 : PaidTree.Plan ledger 18 :=
  (.fork r23 2 6 (.endCut face65) (.endCut face66))

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 18 → Fin 73 := ![31,18,1,38,3,4,49,6,7,8,9,11,12,13,14,15,16,17]

def test157 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 18 → Fin 73 := ![38,18,1,2,3,4,49,6,7,8,9,11,12,13,14,15,16,17]

def test158 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 18 → Fin 73 := ![31,18,1,2,3,4,49,6,7,8,38,11,12,13,14,15,16,17]

def test159 : PaidTree.Plan ledger 18 :=
  (.endCut face66)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 18 → Fin 73 := ![31,18,1,2,3,4,49,6,7,8,9,11,12,13,14,15,16,17]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {3,0,10}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node157 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node158 (by decide +kernel)
  · exact take_child (i := 10) (t := 38) node159 (by decide +kernel)

def selector161 : Fin 18 → Fin 73 := ![31,18,1,2,3,4,64,6,7,8,9,11,12,13,14,15,16,17]

theorem node161 : Proves ledger selector161 := by
  refine divide (g := {3,10,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 49) node155 (by decide +kernel)
  · exact take_child (i := 10) (t := 49) node156 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node160 (by decide +kernel)

def selector162 : Fin 18 → Fin 73 := ![31,0,1,2,3,4,64,6,7,8,9,11,12,13,14,15,16,17]

def test162 : PaidTree.Plan ledger 18 :=
  (.fork r0 2 1 (.proved selector154 node154) (.proved selector161 node161))

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 18 → Fin 73 := ![31,0,51,18,3,4,5,6,7,8,29,64,12,13,14,15,16,17]

def test163 : PaidTree.Plan ledger 18 :=
  (.endCut face68)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 18 → Fin 73 := ![31,0,51,29,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

def test164 : PaidTree.Plan ledger 18 :=
  (.endCut face69)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 18 → Fin 73 := ![31,0,51,18,3,4,5,6,7,8,9,64,29,13,14,15,16,17]

def test165 : PaidTree.Plan ledger 18 :=
  (.endCut face70)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 18 → Fin 73 := ![31,0,51,18,3,4,29,6,7,8,9,64,12,13,14,15,16,17]

def test166 : PaidTree.Plan ledger 18 :=
  (.endCut face71)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 18 → Fin 73 := ![31,0,51,18,29,4,5,6,7,8,9,64,12,13,14,15,16,17]

def test167 : PaidTree.Plan ledger 18 :=
  (.endCut face72)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 18 → Fin 73 := ![31,0,51,18,3,4,5,6,29,8,9,64,12,13,14,15,16,17]

def test168 : PaidTree.Plan ledger 18 :=
  (.endCut face67)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 18 → Fin 73 := ![31,0,51,18,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

theorem node169 : Proves ledger selector169 := by
  refine divide (g := {10,3,12,6,4,8}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 29) node163 (by decide +kernel)
  · exact take_child (i := 3) (t := 29) node164 (by decide +kernel)
  · exact take_child (i := 12) (t := 29) node165 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node166 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node167 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node168 (by decide +kernel)

def selector170 : Fin 18 → Fin 73 := ![31,0,38,18,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

def test170 : PaidTree.Plan ledger 18 :=
  (.fork r24 8 2 (.endCut face67) (.proved selector169 node169))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,29,6,51,8,9,66,12,13,14,15,16,17]

def test171 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,51,8,9,66,29,13,14,15,16,17]

def test172 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,29,8,9,66,12,13,14,15,16,17]

def test173 : PaidTree.Plan ledger 18 :=
  (.endCut face74)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 18 → Fin 73 := ![31,38,1,18,29,4,5,6,51,8,9,66,12,13,14,15,16,17]

def test174 : PaidTree.Plan ledger 18 :=
  (.endCut face75)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,51,8,9,66,12,13,14,15,16,17]

theorem node175 : Proves ledger selector175 := by
  refine divide (g := {6,12,8,4}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 29) node171 (by decide +kernel)
  · exact take_child (i := 12) (t := 29) node172 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node173 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node174 (by decide +kernel)

def selector176 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,29,6,51,8,66,67,12,13,14,15,16,17]

def test176 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,51,8,66,67,29,13,14,15,16,17]

def test177 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,29,8,66,67,12,13,14,15,16,17]

def test178 : PaidTree.Plan ledger 18 :=
  (.endCut face74)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 18 → Fin 73 := ![31,38,1,18,29,4,5,6,51,8,66,67,12,13,14,15,16,17]

def test179 : PaidTree.Plan ledger 18 :=
  (.endCut face75)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,51,8,66,67,12,13,14,15,16,17]

theorem node180 : Proves ledger selector180 := by
  refine divide (g := {6,12,8,4}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 29) node176 (by decide +kernel)
  · exact take_child (i := 12) (t := 29) node177 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node178 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node179 (by decide +kernel)

def selector181 : Fin 18 → Fin 73 := ![31,51,1,29,3,4,5,6,7,8,9,66,12,13,14,15,16,17]

def test181 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,7,8,9,66,29,13,14,15,16,17]

def test182 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,29,6,7,8,9,66,12,13,14,15,16,17]

def test183 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,7,8,29,66,72,13,14,15,16,17]

def test184 : PaidTree.Plan ledger 18 :=
  (.endCut face77)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,72,6,7,8,29,66,12,13,14,15,16,17]

def test185 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 18 → Fin 73 := ![31,51,1,18,72,4,5,6,7,8,29,66,12,13,14,15,16,17]

def test186 : PaidTree.Plan ledger 18 :=
  (.endCut face78)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 18 → Fin 73 := ![31,51,1,72,3,4,5,6,7,8,29,66,12,13,14,15,16,17]

def test187 : PaidTree.Plan ledger 18 :=
  (.endCut face79)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 18 → Fin 73 := ![31,51,72,18,3,4,5,6,7,8,29,66,12,13,14,15,16,17]

def test188 : PaidTree.Plan ledger 18 :=
  (.endCut face68)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,7,8,29,66,12,13,14,15,16,17]

theorem node189 : Proves ledger selector189 := by
  refine divide (g := {12,6,4,3,2}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 72) node184 (by decide +kernel)
  · exact take_child (i := 6) (t := 72) node185 (by decide +kernel)
  · exact take_child (i := 4) (t := 72) node186 (by decide +kernel)
  · exact take_child (i := 3) (t := 72) node187 (by decide +kernel)
  · exact take_child (i := 2) (t := 72) node188 (by decide +kernel)

def selector190 : Fin 18 → Fin 73 := ![31,51,1,24,29,4,5,6,7,8,9,66,63,13,14,15,16,17]

def test190 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 18 → Fin 73 := ![31,51,1,24,29,4,63,6,7,8,9,66,12,13,14,15,16,17]

def test191 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 18 → Fin 73 := ![31,51,1,24,29,4,5,6,7,8,63,66,12,13,14,15,16,17]

def test192 : PaidTree.Plan ledger 18 :=
  (.endCut face78)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 18 → Fin 73 := ![31,51,1,24,29,4,5,6,63,8,9,66,12,13,14,15,16,17]

def test193 : PaidTree.Plan ledger 18 :=
  (.endCut face75)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 18 → Fin 73 := ![31,51,1,63,29,4,5,6,7,8,9,66,12,13,14,15,16,17]

def test194 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 18 → Fin 73 := ![63,51,1,24,29,4,5,6,7,8,9,66,12,13,14,15,16,17]

def test195 : PaidTree.Plan ledger 18 :=
  (.endCut face80)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 18 → Fin 73 := ![31,51,1,24,29,63,5,6,7,8,9,66,12,13,14,15,16,17]

def test196 : PaidTree.Plan ledger 18 :=
  (.endCut face81)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 18 → Fin 73 := ![31,51,1,24,29,4,5,6,7,8,9,66,12,13,14,15,16,17]

theorem node197 : Proves ledger selector197 := by
  refine divide (g := {12,6,10,8,3,0,5}) (t := 63) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 63) node190 (by decide +kernel)
  · exact take_child (i := 6) (t := 63) node191 (by decide +kernel)
  · exact take_child (i := 10) (t := 63) node192 (by decide +kernel)
  · exact take_child (i := 8) (t := 63) node193 (by decide +kernel)
  · exact take_child (i := 3) (t := 63) node194 (by decide +kernel)
  · exact take_child (i := 0) (t := 63) node195 (by decide +kernel)
  · exact take_child (i := 5) (t := 63) node196 (by decide +kernel)

def selector198 : Fin 18 → Fin 73 := ![31,51,1,18,29,4,5,6,7,8,9,66,12,13,14,15,16,17]

def test198 : PaidTree.Plan ledger 18 :=
  (.fork r12 3 2 (.proved selector197 node197) (.endCut face82))

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,29,8,9,66,59,13,14,15,16,17]

def test199 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,59,6,29,8,9,66,12,13,14,15,16,17]

def test200 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 18 → Fin 73 := ![31,51,1,59,3,4,5,6,29,8,9,66,12,13,14,15,16,17]

def test201 : PaidTree.Plan ledger 18 :=
  (.endCut face79)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 18 → Fin 73 := ![31,59,1,18,3,4,5,6,29,8,9,66,12,13,14,15,16,17]

def test202 : PaidTree.Plan ledger 18 :=
  (.endCut face74)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 18 → Fin 73 := ![31,51,1,18,59,4,5,6,29,8,9,66,12,13,14,15,16,17]

def test203 : PaidTree.Plan ledger 18 :=
  (.endCut face75)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,29,8,9,66,12,13,14,15,16,17]

theorem node204 : Proves ledger selector204 := by
  refine divide (g := {12,6,3,1,4}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 59) node199 (by decide +kernel)
  · exact take_child (i := 6) (t := 59) node200 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node201 (by decide +kernel)
  · exact take_child (i := 1) (t := 59) node202 (by decide +kernel)
  · exact take_child (i := 4) (t := 59) node203 (by decide +kernel)

def selector205 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,7,8,9,66,12,13,14,15,16,17]

theorem node205 : Proves ledger selector205 := by
  refine divide (g := {3,12,6,10,4,8}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 29) node181 (by decide +kernel)
  · exact take_child (i := 12) (t := 29) node182 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node183 (by decide +kernel)
  · exact take_child (i := 10) (t := 29) node189 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node198 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node204 (by decide +kernel)

def selector206 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,29,6,7,8,66,64,12,13,14,15,16,17]

def test206 : PaidTree.Plan ledger 18 :=
  (.endCut face83)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,7,8,66,64,29,13,14,15,16,17]

def test207 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 18 → Fin 73 := ![31,29,1,18,3,4,5,6,7,8,66,64,12,13,14,15,16,17]

def test208 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 18 → Fin 73 := ![31,51,1,18,29,4,5,6,7,8,66,64,12,13,14,15,16,17]

def test209 : PaidTree.Plan ledger 18 :=
  (.endCut face78)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 18 → Fin 73 := ![31,51,1,18,3,4,5,6,7,8,66,64,12,13,14,15,16,17]

theorem node210 : Proves ledger selector210 := by
  refine divide (g := {6,12,1,4}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 29) node206 (by decide +kernel)
  · exact take_child (i := 12) (t := 29) node207 (by decide +kernel)
  · exact take_child (i := 1) (t := 29) node208 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node209 (by decide +kernel)

def selector211 : Fin 18 → Fin 73 := ![31,38,1,18,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

def test211 : PaidTree.Plan ledger 18 :=
  (.fork r24 8 1 (.fork r26 11 10 (.proved selector175 node175) (.fork r22 11 1 (.proved selector180 node180) (.fork r25 11 8 (.endCut face76) (.endCut face25)))) (.fork r26 11 10 (.proved selector205 node205) (.proved selector210 node210)))

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 18 → Fin 73 := ![31,0,60,18,3,4,5,6,7,8,38,64,12,13,14,15,16,17]

def test212 : PaidTree.Plan ledger 18 :=
  (.fork r27 10 8 (.endCut face84) (.endCut face67))

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 18 → Fin 73 := ![31,61,1,18,3,4,5,6,7,8,51,64,29,13,14,15,16,17]

def test213 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 18 → Fin 73 := ![31,61,1,18,3,4,29,6,7,8,51,64,12,13,14,15,16,17]

def test214 : PaidTree.Plan ledger 18 :=
  (.endCut face83)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 18 → Fin 73 := ![31,61,1,18,3,4,5,6,7,8,29,64,12,13,14,15,16,17]

def test215 : PaidTree.Plan ledger 18 :=
  (.endCut face86)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 18 → Fin 73 := ![31,61,1,18,29,4,5,6,7,8,51,64,12,13,14,15,16,17]

def test216 : PaidTree.Plan ledger 18 :=
  (.endCut face78)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 18 → Fin 73 := ![31,61,1,18,3,4,5,6,7,8,51,64,12,13,14,15,16,17]

theorem node217 : Proves ledger selector217 := by
  refine divide (g := {12,6,10,4}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 29) node213 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node214 (by decide +kernel)
  · exact take_child (i := 10) (t := 29) node215 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node216 (by decide +kernel)

def selector218 : Fin 18 → Fin 73 := ![31,60,1,18,3,4,5,6,7,8,38,64,12,13,14,15,16,17]

def test218 : PaidTree.Plan ledger 18 :=
  (.fork r27 10 8 (.fork r30 8 1 (.fork r29 11 1 (.fork r28 10 1 (.endCut face85) (.endCut face76)) (.fork r25 11 10 (.endCut face76) (.endCut face86))) (.proved selector217 node217)) (.fork r22 11 10 (.fork r31 11 4 (.endCut face87) (.endCut face75)) (.fork r29 11 1 (.fork r28 8 1 (.endCut face88) (.endCut face76)) (.fork r25 11 8 (.endCut face76) (.endCut face25)))))

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 18 → Fin 73 := ![31,0,39,18,3,4,5,6,61,8,60,64,12,13,14,15,16,17]

def test219 : PaidTree.Plan ledger 18 :=
  (.endCut face67)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,39,6,61,8,60,64,12,13,14,15,16,17]

def test220 : PaidTree.Plan ledger 18 :=
  (.endCut face90)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 18 → Fin 73 := ![31,39,1,18,3,4,5,6,61,8,60,64,12,13,14,15,16,17]

def test221 : PaidTree.Plan ledger 18 :=
  (.fork r29 11 10 (.endCut face85) (.endCut face86))

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,61,8,60,64,12,13,14,15,16,17]

theorem node222 : Proves ledger selector222 := by
  refine divide (g := {2,6,1}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node219 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node220 (by decide +kernel)
  · exact take_child (i := 1) (t := 39) node221 (by decide +kernel)

def selector223 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,7,8,60,64,12,13,14,15,16,17]

def test223 : PaidTree.Plan ledger 18 :=
  (.fork r32 10 8 (.endCut face89) (.proved selector222 node222))

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,7,8,38,64,12,13,14,15,16,17]

theorem node224 : Proves ledger selector224 := by
  refine divide (g := {2,1,10}) (t := 60) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 60) node212 (by decide +kernel)
  · exact take_child (i := 1) (t := 60) node218 (by decide +kernel)
  · exact take_child (i := 10) (t := 60) node223 (by decide +kernel)

def selector225 : Fin 18 → Fin 73 := ![31,0,1,18,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

theorem node225 : Proves ledger selector225 := by
  refine divide (g := {2,1,10}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 38) node170 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node211 (by decide +kernel)
  · exact take_child (i := 10) (t := 38) node224 (by decide +kernel)

def selector226 : Fin 18 → Fin 73 := ![18,41,1,2,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

def test226 : PaidTree.Plan ledger 18 :=
  (.fork r26 11 10 (.fork r36 11 2 (.fork r34 11 4 (.fork r3 2 0 (.endCut face91) (.fork r33 1 2 (.endCut face92) (.endCut face91))) (.endCut face93)) (.fork r35 4 2 (.endCut face94) (.endCut face95))) (.fork r37 10 3 (.endCut face96) (.endCut face25)))

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 18 → Fin 73 := ![18,0,41,2,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

def test227 : PaidTree.Plan ledger 18 :=
  (.fork r26 11 10 (.endCut face95) (.endCut face117))

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 18 → Fin 73 := ![18,0,38,2,3,4,5,6,7,8,9,64,41,13,14,15,16,17]

def test228 : PaidTree.Plan ledger 18 :=
  (.fork r38 2 11 (.fork r26 11 10 (.endCut face95) (.endCut face117)) (.endCut face95))

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 18 → Fin 73 := ![18,38,55,49,3,4,29,6,7,8,9,66,41,13,14,15,16,17]

def test229 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 18 → Fin 73 := ![18,38,55,49,3,4,5,6,29,8,9,66,41,13,14,15,16,17]

def test230 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 18 → Fin 73 := ![18,51,55,49,3,4,56,6,7,8,29,66,41,13,14,15,16,17]

def test231 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 18 → Fin 73 := ![18,51,56,49,3,4,5,6,7,8,29,66,41,13,14,15,16,17]

def test232 : PaidTree.Plan ledger 18 :=
  (.endCut face95)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 18 → Fin 73 := ![18,56,55,49,3,4,5,6,7,8,29,66,41,13,14,15,16,17]

def test233 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 18 → Fin 73 := ![18,51,55,49,56,4,5,6,7,8,29,66,41,13,14,15,16,17]

def test234 : PaidTree.Plan ledger 18 :=
  (.endCut face82)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 18 → Fin 73 := ![18,51,55,49,3,4,5,6,7,8,29,66,41,13,14,15,16,17]

theorem node235 : Proves ledger selector235 := by
  refine divide (g := {6,2,1,4}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 56) node231 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node232 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node233 (by decide +kernel)
  · exact take_child (i := 4) (t := 56) node234 (by decide +kernel)

def selector236 : Fin 18 → Fin 73 := ![18,38,55,49,3,4,5,6,7,8,29,66,41,13,14,15,16,17]

def test236 : PaidTree.Plan ledger 18 :=
  (.fork r24 8 1 (.endCut face104) (.proved selector235 node235))

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 18 → Fin 73 := ![18,38,55,49,3,4,5,6,7,8,9,66,29,13,14,15,16,17]

def test237 : PaidTree.Plan ledger 18 :=
  (.endCut face99)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 18 → Fin 73 := ![18,38,55,49,29,4,5,6,7,8,9,66,41,13,14,15,16,17]

def test238 : PaidTree.Plan ledger 18 :=
  (.endCut face82)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 18 → Fin 73 := ![18,38,55,49,3,4,5,6,7,8,9,66,41,13,14,15,16,17]

theorem node239 : Proves ledger selector239 := by
  refine divide (g := {6,8,10,12,4}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 29) node229 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node230 (by decide +kernel)
  · exact take_child (i := 10) (t := 29) node236 (by decide +kernel)
  · exact take_child (i := 12) (t := 29) node237 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node238 (by decide +kernel)

def selector240 : Fin 18 → Fin 73 := ![18,51,1,50,3,4,5,6,7,8,66,64,56,13,14,15,16,17]

def test240 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 18 → Fin 73 := ![18,56,1,50,3,4,5,6,7,8,66,64,41,13,14,15,16,17]

def test241 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 18 → Fin 73 := ![18,51,1,50,3,4,56,6,7,8,66,64,41,13,14,15,16,17]

def test242 : PaidTree.Plan ledger 18 :=
  (.endCut face83)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 18 → Fin 73 := ![18,51,56,50,3,4,5,6,7,8,66,64,41,13,14,15,16,17]

def test243 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 18 → Fin 73 := ![18,51,1,50,56,4,5,6,7,8,66,64,41,13,14,15,16,17]

def test244 : PaidTree.Plan ledger 18 :=
  (.endCut face106)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 18 → Fin 73 := ![18,51,1,50,3,4,5,6,7,8,66,64,41,13,14,15,16,17]

theorem node245 : Proves ledger selector245 := by
  refine divide (g := {12,1,6,2,4}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 56) node240 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node241 (by decide +kernel)
  · exact take_child (i := 6) (t := 56) node242 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node243 (by decide +kernel)
  · exact take_child (i := 4) (t := 56) node244 (by decide +kernel)

def selector246 : Fin 18 → Fin 73 := ![18,51,1,2,50,4,5,6,7,8,66,64,41,13,14,15,16,17]

def test246 : PaidTree.Plan ledger 18 :=
  (.fork r40 11 2 (.endCut face107) (.endCut face94))

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 18 → Fin 73 := ![18,62,1,2,3,4,5,6,7,8,50,64,41,13,14,15,16,17]

def test247 : PaidTree.Plan ledger 18 :=
  (.endCut face108)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 18 → Fin 73 := ![18,51,1,2,3,4,5,6,7,8,50,64,62,13,14,15,16,17]

def test248 : PaidTree.Plan ledger 18 :=
  (.endCut face109)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 18 → Fin 73 := ![18,51,1,2,62,4,5,6,7,8,50,64,41,13,14,15,16,17]

def test249 : PaidTree.Plan ledger 18 :=
  (.endCut face110)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 18 → Fin 73 := ![18,51,1,2,3,4,5,6,7,8,50,64,41,13,14,15,16,17]

theorem node250 : Proves ledger selector250 := by
  refine divide (g := {1,12,4}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 62) node247 (by decide +kernel)
  · exact take_child (i := 12) (t := 62) node248 (by decide +kernel)
  · exact take_child (i := 4) (t := 62) node249 (by decide +kernel)

def selector251 : Fin 18 → Fin 73 := ![18,51,1,2,3,4,5,6,7,8,66,64,41,13,14,15,16,17]

theorem node251 : Proves ledger selector251 := by
  refine divide (g := {3,4,10}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 50) node245 (by decide +kernel)
  · exact take_child (i := 4) (t := 50) node246 (by decide +kernel)
  · exact take_child (i := 10) (t := 50) node250 (by decide +kernel)

def selector252 : Fin 18 → Fin 73 := ![18,38,1,2,3,4,5,6,7,8,9,64,41,13,14,15,16,17]

def test252 : PaidTree.Plan ledger 18 :=
  (.fork r26 11 10 (.fork r37 11 3 (.fork r39 11 4 (.endCut face98) (.endCut face93)) (.fork r33 12 2 (.endCut face99) (.proved selector239 node239))) (.fork r24 8 1 (.fork r25 11 8 (.endCut face104) (.endCut face105)) (.proved selector251 node251)))

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 18 → Fin 73 := ![18,0,21,2,3,4,5,6,7,8,61,64,41,13,14,15,16,17]

def test253 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 18 → Fin 73 := ![18,21,1,2,3,4,5,6,7,8,61,64,41,13,14,15,16,17]

def test254 : PaidTree.Plan ledger 18 :=
  (.endCut face108)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 18 → Fin 73 := ![18,0,1,21,3,4,5,6,7,8,61,64,41,13,14,15,16,17]

def test255 : PaidTree.Plan ledger 18 :=
  (.endCut face89)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,7,8,61,64,41,13,14,15,16,17]

theorem node256 : Proves ledger selector256 := by
  refine divide (g := {2,1,3}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 21) node253 (by decide +kernel)
  · exact take_child (i := 1) (t := 21) node254 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node255 (by decide +kernel)

def selector257 : Fin 18 → Fin 73 := ![18,0,61,2,3,4,5,6,7,8,51,64,41,13,14,15,16,17]

def test257 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 18 → Fin 73 := ![18,61,1,2,3,4,5,6,7,8,62,64,41,13,14,15,16,17]

def test258 : PaidTree.Plan ledger 18 :=
  (.endCut face108)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 18 → Fin 73 := ![18,61,1,2,3,4,5,6,7,8,51,64,62,13,14,15,16,17]

def test259 : PaidTree.Plan ledger 18 :=
  (.endCut face109)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 18 → Fin 73 := ![18,61,1,2,62,4,5,6,7,8,51,64,41,13,14,15,16,17]

def test260 : PaidTree.Plan ledger 18 :=
  (.endCut face110)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 18 → Fin 73 := ![18,61,1,2,3,4,5,6,7,8,51,64,41,13,14,15,16,17]

theorem node261 : Proves ledger selector261 := by
  refine divide (g := {10,12,4}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 62) node258 (by decide +kernel)
  · exact take_child (i := 12) (t := 62) node259 (by decide +kernel)
  · exact take_child (i := 4) (t := 62) node260 (by decide +kernel)

def selector262 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,7,8,51,64,41,13,14,15,16,17]

theorem node262 : Proves ledger selector262 := by
  refine divide (g := {10,2,1}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 61) node256 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node257 (by decide +kernel)
  · exact take_child (i := 1) (t := 61) node261 (by decide +kernel)

def selector263 : Fin 18 → Fin 73 := ![18,0,61,2,3,4,5,6,51,8,67,64,41,13,14,15,16,17]

def test263 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 18 → Fin 73 := ![18,61,1,2,3,4,5,6,51,8,67,64,41,13,14,15,16,17]

def test264 : PaidTree.Plan ledger 18 :=
  (.fork r25 11 8 (.endCut face104) (.endCut face105))

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 18 → Fin 73 := ![18,0,21,2,3,4,5,6,61,8,67,64,41,13,14,15,16,17]

def test265 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 18 → Fin 73 := ![18,21,1,2,3,4,5,6,61,8,67,64,41,13,14,15,16,17]

def test266 : PaidTree.Plan ledger 18 :=
  (.endCut face105)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 18 → Fin 73 := ![18,0,1,21,3,4,5,6,61,8,67,64,41,13,14,15,16,17]

def test267 : PaidTree.Plan ledger 18 :=
  (.endCut face113)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,61,8,67,64,41,13,14,15,16,17]

theorem node268 : Proves ledger selector268 := by
  refine divide (g := {2,1,3}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 21) node265 (by decide +kernel)
  · exact take_child (i := 1) (t := 21) node266 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node267 (by decide +kernel)

def selector269 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,51,8,67,64,41,13,14,15,16,17]

theorem node269 : Proves ledger selector269 := by
  refine divide (g := {2,1,8}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 61) node263 (by decide +kernel)
  · exact take_child (i := 1) (t := 61) node264 (by decide +kernel)
  · exact take_child (i := 8) (t := 61) node268 (by decide +kernel)

def selector270 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,7,8,38,64,41,13,14,15,16,17]

def test270 : PaidTree.Plan ledger 18 :=
  (.fork r27 10 8 (.proved selector262 node262) (.fork r22 11 10 (.endCut face112) (.proved selector269 node269)))

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,7,8,9,64,41,13,14,15,16,17]

theorem node271 : Proves ledger selector271 := by
  refine divide (g := {2,1,10}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 38) node228 (by decide +kernel)
  · exact take_child (i := 1) (t := 38) node252 (by decide +kernel)
  · exact take_child (i := 10) (t := 38) node270 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
