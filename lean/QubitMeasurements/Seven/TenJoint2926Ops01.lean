import QubitMeasurements.Seven.TenJoint2926Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector131 : Fin 16 → Fin 121 := ![0,1,36,16,21,5,6,7,8,9,42,11,12,13,14,15]

theorem node131 : Proves ledger selector131 := by
  refine divide (g := {6,0,9,1,3}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 46) node126 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node127 (by decide +kernel)
  · exact take_child (i := 9) (t := 46) node128 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node129 (by decide +kernel)
  · exact take_child (i := 3) (t := 46) node130 (by decide +kernel)

def selector132 : Fin 16 → Fin 121 := ![0,1,42,16,4,5,46,47,8,9,10,11,12,13,14,15]

def test132 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 16 → Fin 121 := ![0,1,42,16,4,5,6,47,8,46,10,11,12,13,14,15]

def test133 : PaidTree.Plan ledger 16 :=
  (.endCut face64)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 16 → Fin 121 := ![0,1,42,46,4,5,6,47,8,9,10,11,12,13,14,15]

def test134 : PaidTree.Plan ledger 16 :=
  (.fork r22 10 3 (.endCut face62) (.endCut face23))

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 16 → Fin 121 := ![0,46,42,16,4,5,6,47,8,9,10,11,12,13,14,15]

def test135 : PaidTree.Plan ledger 16 :=
  (.endCut face65)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 16 → Fin 121 := ![46,1,42,16,4,5,6,47,8,9,10,11,12,13,14,15]

def test136 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 16 → Fin 121 := ![0,1,42,16,4,5,6,47,8,9,10,11,12,13,14,15]

theorem node137 : Proves ledger selector137 := by
  refine divide (g := {6,9,3,1,0}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 46) node132 (by decide +kernel)
  · exact take_child (i := 9) (t := 46) node133 (by decide +kernel)
  · exact take_child (i := 3) (t := 46) node134 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node135 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node136 (by decide +kernel)

def selector138 : Fin 16 → Fin 121 := ![0,1,47,48,4,5,6,7,8,9,10,11,12,13,14,15]

def test138 : PaidTree.Plan ledger 16 :=
  (.endCut face23)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 16 → Fin 121 := ![0,1,47,16,4,5,48,7,8,9,10,11,12,13,14,15]

def test139 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 16 → Fin 121 := ![0,48,47,16,4,5,6,7,8,9,10,11,12,13,14,15]

def test140 : PaidTree.Plan ledger 16 :=
  (.endCut face67)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 16 → Fin 121 := ![0,1,47,16,4,5,6,7,8,48,10,11,12,13,14,15]

def test141 : PaidTree.Plan ledger 16 :=
  (.endCut face46)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 16 → Fin 121 := ![0,1,47,16,4,5,6,7,8,9,48,11,12,13,14,15]

def test142 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 16 → Fin 121 := ![0,1,47,18,48,5,6,7,8,9,10,11,12,13,14,15]

def test143 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 16 → Fin 121 := ![0,1,47,16,48,5,18,7,8,9,10,11,12,13,14,15]

def test144 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 16 → Fin 121 := ![0,1,47,16,48,5,6,7,8,18,10,11,12,13,14,15]

def test145 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 16 → Fin 121 := ![18,1,47,16,48,5,43,7,8,9,10,11,12,13,14,15]

def test146 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 16 → Fin 121 := ![18,1,47,16,48,5,6,7,8,43,10,11,12,13,14,15]

def test147 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 16 → Fin 121 := ![18,1,47,16,48,5,6,7,8,9,43,11,12,13,14,15]

def test148 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 16 → Fin 121 := ![18,1,47,43,48,5,6,7,8,9,10,11,12,13,14,15]

def test149 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 16 → Fin 121 := ![18,1,47,16,48,5,6,7,8,9,10,11,12,13,14,15]

theorem node150 : Proves ledger selector150 := by
  refine divide (g := {6,9,10,3}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 43) node146 (by decide +kernel)
  · exact take_child (i := 9) (t := 43) node147 (by decide +kernel)
  · exact take_child (i := 10) (t := 43) node148 (by decide +kernel)
  · exact take_child (i := 3) (t := 43) node149 (by decide +kernel)

def selector151 : Fin 16 → Fin 121 := ![0,18,47,16,48,5,6,7,8,9,10,11,12,13,14,15]

def test151 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 16 → Fin 121 := ![0,1,47,16,48,5,6,7,8,9,18,11,12,13,14,15]

def test152 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 16 → Fin 121 := ![0,1,47,16,48,5,6,7,8,9,10,11,12,13,14,15]

theorem node153 : Proves ledger selector153 := by
  refine divide (g := {3,6,9,0,1,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 18) node143 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node144 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node145 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node150 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node151 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node152 (by decide +kernel)

def selector154 : Fin 16 → Fin 121 := ![51,1,47,16,21,5,43,7,8,9,10,11,12,13,14,15]

def test154 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 16 → Fin 121 := ![51,1,47,16,21,5,6,7,8,43,10,11,12,13,14,15]

def test155 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 16 → Fin 121 := ![51,1,47,16,21,5,6,7,8,9,43,11,12,13,14,15]

def test156 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 16 → Fin 121 := ![51,1,47,43,21,5,6,7,8,9,10,11,12,13,14,15]

def test157 : PaidTree.Plan ledger 16 :=
  (.endCut face26)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 16 → Fin 121 := ![51,1,47,16,21,5,6,7,8,9,10,11,12,13,14,15]

theorem node158 : Proves ledger selector158 := by
  refine divide (g := {6,9,10,3}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 43) node154 (by decide +kernel)
  · exact take_child (i := 9) (t := 43) node155 (by decide +kernel)
  · exact take_child (i := 10) (t := 43) node156 (by decide +kernel)
  · exact take_child (i := 3) (t := 43) node157 (by decide +kernel)

def selector159 : Fin 16 → Fin 121 := ![48,1,47,16,4,5,6,7,8,9,10,11,12,13,14,15]

def test159 : PaidTree.Plan ledger 16 :=
  (.fork r25 10 0 (.endCut face26) (.fork r7 4 3 (.fork r24 3 0 (.endCut face26) (.fork r23 7 0 (.endCut face26) (.proved selector158 node158))) (.endCut face26)))

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 16 → Fin 121 := ![0,1,47,16,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {3,6,1,9,10,4,0}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 48) node138 (by decide +kernel)
  · exact take_child (i := 6) (t := 48) node139 (by decide +kernel)
  · exact take_child (i := 1) (t := 48) node140 (by decide +kernel)
  · exact take_child (i := 9) (t := 48) node141 (by decide +kernel)
  · exact take_child (i := 10) (t := 48) node142 (by decide +kernel)
  · exact take_child (i := 4) (t := 48) node153 (by decide +kernel)
  · exact take_child (i := 0) (t := 48) node159 (by decide +kernel)

def selector161 : Fin 16 → Fin 121 := ![0,1,36,16,4,5,6,7,8,9,10,11,12,13,14,15]

def test161 : PaidTree.Plan ledger 16 :=
  (.fork r27 10 2 (.fork r7 4 3 (.proved selector131 node131) (.endCut face62)) (.fork r26 7 2 (.proved selector137 node137) (.proved selector160 node160)))

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 16 → Fin 121 := ![0,1,30,16,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node162 : Proves ledger selector162 := by
  refine divide (g := {3,9,1,2}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 36) node123 (by decide +kernel)
  · exact take_child (i := 9) (t := 36) node124 (by decide +kernel)
  · exact take_child (i := 1) (t := 36) node125 (by decide +kernel)
  · exact take_child (i := 2) (t := 36) node161 (by decide +kernel)

def selector163 : Fin 16 → Fin 121 := ![0,1,30,2,4,5,6,7,8,9,10,11,12,13,14,15]

def test163 : PaidTree.Plan ledger 16 :=
  (.fork r8 5 3 (.proved selector122 node122) (.proved selector162 node162))

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 16 → Fin 121 := ![0,1,30,2,3,34,6,7,8,9,10,11,12,13,14,15]

def test164 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,6,7,8,34,10,11,12,13,14,15]

def test165 : PaidTree.Plan ledger 16 :=
  (.endCut face73)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 16 → Fin 121 := ![34,1,30,2,3,16,6,7,8,9,10,11,12,13,14,15]

def test166 : PaidTree.Plan ledger 16 :=
  (.endCut face74)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 16 → Fin 121 := ![0,1,34,2,3,16,6,7,8,9,10,11,12,13,14,15]

def test167 : PaidTree.Plan ledger 16 :=
  (.endCut face10)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 16 → Fin 121 := ![0,1,30,2,3,18,6,34,8,9,10,11,12,13,14,15]

def test168 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,18,34,8,9,10,11,12,13,14,15]

def test169 : PaidTree.Plan ledger 16 :=
  (.endCut face75)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 16 → Fin 121 := ![0,18,30,2,3,16,6,34,8,9,10,11,12,13,14,15]

def test170 : PaidTree.Plan ledger 16 :=
  (.fork r29 10 7 (.fork r28 5 4 (.endCut face220) (.endCut face220)) (.endCut face147))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 16 → Fin 121 := ![18,1,30,2,3,16,6,34,8,9,10,11,12,13,14,15]

def test171 : PaidTree.Plan ledger 16 :=
  (.endCut face141)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,6,34,8,18,10,11,12,13,14,15]

def test172 : PaidTree.Plan ledger 16 :=
  (.endCut face138)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,6,34,8,31,18,11,12,13,14,15]

def test173 : PaidTree.Plan ledger 16 :=
  (.endCut face138)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 16 → Fin 121 := ![0,1,30,2,3,31,6,34,8,9,18,11,12,13,14,15]

def test174 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 16 → Fin 121 := ![31,1,30,2,3,16,6,34,8,9,18,11,12,13,14,15]

def test175 : PaidTree.Plan ledger 16 :=
  (.endCut face141)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 16 → Fin 121 := ![0,1,31,2,3,16,6,34,8,9,18,11,12,13,14,15]

def test176 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,31,34,8,9,18,11,12,13,14,15]

def test177 : PaidTree.Plan ledger 16 :=
  (.endCut face75)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 16 → Fin 121 := ![0,31,30,2,3,16,6,34,8,9,18,11,12,13,14,15]

def test178 : PaidTree.Plan ledger 16 :=
  (.fork r30 8 7 (.endCut face220) (.endCut face220))

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,6,34,8,9,18,11,12,13,14,15]

theorem node179 : Proves ledger selector179 := by
  refine divide (g := {9,5,0,2,6,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 31) node173 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node174 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node175 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node176 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node177 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node178 (by decide +kernel)

def selector180 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,6,34,8,9,10,11,12,13,14,15]

theorem node180 : Proves ledger selector180 := by
  refine divide (g := {5,6,1,0,9,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node168 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node169 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node170 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node171 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node172 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node179 (by decide +kernel)

def selector181 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,34,7,8,9,10,11,12,13,14,15]

def test181 : PaidTree.Plan ledger 16 :=
  (.fork r28 5 4 (.endCut face96) (.endCut face96))

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 16 → Fin 121 := ![0,34,57,2,3,16,6,7,8,9,10,11,12,13,14,15]

def test182 : PaidTree.Plan ledger 16 :=
  (.fork r31 10 2 (.endCut face81) (.endCut face10))

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 16 → Fin 121 := ![57,34,30,2,3,16,6,7,8,9,10,11,12,13,14,15]

def test183 : PaidTree.Plan ledger 16 :=
  (.endCut face74)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,6,7,8,57,10,11,12,13,14,15]

def test184 : PaidTree.Plan ledger 16 :=
  (.fork r31 10 9 (.endCut face216) (.endCut face73))

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 16 → Fin 121 := ![0,34,30,2,3,57,6,7,8,9,10,11,12,13,14,15]

def test185 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,6,57,8,9,10,11,12,13,14,15]

def test186 : PaidTree.Plan ledger 16 :=
  (.fork r29 10 1 (.fork r28 5 4 (.endCut face220) (.endCut face220)) (.endCut face147))

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 16 → Fin 121 := ![0,34,30,2,57,16,6,7,8,9,10,11,12,13,14,15]

def test187 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,57,7,8,9,10,11,12,13,14,15]

def test188 : PaidTree.Plan ledger 16 :=
  (.endCut face86)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,6,7,8,9,10,11,12,13,14,15]

theorem node189 : Proves ledger selector189 := by
  refine divide (g := {2,0,9,5,7,4,6}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 57) node182 (by decide +kernel)
  · exact take_child (i := 0) (t := 57) node183 (by decide +kernel)
  · exact take_child (i := 9) (t := 57) node184 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node185 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node186 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node187 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node188 (by decide +kernel)

def selector190 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,6,7,8,9,10,11,12,13,14,15]

theorem node190 : Proves ledger selector190 := by
  refine divide (g := {5,9,0,2,7,6,1}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 34) node164 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node165 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node166 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node167 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node180 (by decide +kernel)
  · exact take_child (i := 6) (t := 34) node181 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node189 (by decide +kernel)

def selector191 : Fin 16 → Fin 121 := ![0,1,30,2,34,4,6,7,8,9,10,11,12,13,14,15]

def test191 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,6,7,8,34,10,11,12,13,14,15]

def test192 : PaidTree.Plan ledger 16 :=
  (.endCut face87)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 16 → Fin 121 := ![34,1,30,2,16,4,6,7,8,9,10,11,12,13,14,15]

def test193 : PaidTree.Plan ledger 16 :=
  (.endCut face31)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 16 → Fin 121 := ![0,1,34,2,18,4,6,7,8,9,10,11,12,13,14,15]

def test194 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,18,7,8,9,10,11,12,13,14,15]

def test195 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 16 → Fin 121 := ![0,18,34,2,16,4,6,7,8,9,10,11,12,13,14,15]

def test196 : PaidTree.Plan ledger 16 :=
  (.endCut face1)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 16 → Fin 121 := ![18,1,34,2,16,4,6,7,8,9,10,11,12,13,14,15]

def test197 : PaidTree.Plan ledger 16 :=
  (.endCut face9)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,6,7,8,18,10,11,12,13,14,15]

def test198 : PaidTree.Plan ledger 16 :=
  (.endCut face11)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,6,7,8,9,18,11,12,13,14,15]

def test199 : PaidTree.Plan ledger 16 :=
  (.fork r7 5 4 (.endCut face41) (.endCut face268))

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 16 → Fin 121 := ![0,1,34,2,16,4,6,7,8,9,10,11,12,13,14,15]

theorem node200 : Proves ledger selector200 := by
  refine divide (g := {4,6,1,0,9,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 18) node194 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node195 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node196 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node197 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node198 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node199 (by decide +kernel)

def selector201 : Fin 16 → Fin 121 := ![0,1,30,2,59,4,6,34,8,9,10,11,12,13,14,15]

def test201 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,59,34,8,9,10,11,12,13,14,15]

def test202 : PaidTree.Plan ledger 16 :=
  (.endCut face88)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,6,34,8,59,10,11,12,13,14,15]

def test203 : PaidTree.Plan ledger 16 :=
  (.fork r32 10 9 (.endCut face183) (.endCut face183))

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 16 → Fin 121 := ![0,59,30,2,16,4,6,34,8,9,10,11,12,13,14,15]

def test204 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 16 → Fin 121 := ![59,1,30,2,16,4,6,34,8,9,10,11,12,13,14,15]

def test205 : PaidTree.Plan ledger 16 :=
  (.endCut face91)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 16 → Fin 121 := ![0,1,30,59,18,4,6,34,8,9,10,11,12,13,14,15]

def test206 : PaidTree.Plan ledger 16 :=
  (.endCut face29)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 16 → Fin 121 := ![0,1,30,59,16,4,18,34,8,9,10,11,12,13,14,15]

def test207 : PaidTree.Plan ledger 16 :=
  (.endCut face88)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 16 → Fin 121 := ![0,1,30,55,16,4,6,34,8,18,10,11,12,13,14,15]

def test208 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 16 → Fin 121 := ![0,1,30,59,16,4,6,34,8,18,55,11,12,13,14,15]

def test209 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 16 → Fin 121 := ![0,1,55,59,16,4,6,34,8,18,10,11,12,13,14,15]

def test210 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 16 → Fin 121 := ![0,1,30,59,16,4,6,34,8,18,10,11,12,13,14,15]

theorem node211 : Proves ledger selector211 := by
  refine divide (g := {3,10,2}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 55) node208 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node209 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node210 (by decide +kernel)

def selector212 : Fin 16 → Fin 121 := ![0,18,30,59,16,4,6,34,8,9,10,11,12,13,14,15]

def test212 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 16 → Fin 121 := ![18,1,30,59,16,4,6,34,8,9,10,11,12,13,14,15]

def test213 : PaidTree.Plan ledger 16 :=
  (.endCut face91)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 16 → Fin 121 := ![0,60,30,59,16,4,6,34,8,9,18,11,12,13,14,15]

def test214 : PaidTree.Plan ledger 16 :=
  (.endCut face94)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 16 → Fin 121 := ![0,1,60,59,16,4,6,34,8,9,18,11,12,13,14,15]

def test215 : PaidTree.Plan ledger 16 :=
  (.endCut face95)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 16 → Fin 121 := ![0,1,30,59,16,4,6,34,8,60,18,11,12,13,14,15]

def test216 : PaidTree.Plan ledger 16 :=
  (.endCut face304)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 16 → Fin 121 := ![0,1,30,59,16,4,6,34,8,9,18,11,12,13,14,15]

theorem node217 : Proves ledger selector217 := by
  refine divide (g := {1,2,9}) (t := 60) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 60) node214 (by decide +kernel)
  · exact take_child (i := 2) (t := 60) node215 (by decide +kernel)
  · exact take_child (i := 9) (t := 60) node216 (by decide +kernel)

def selector218 : Fin 16 → Fin 121 := ![0,1,30,59,16,4,6,34,8,9,10,11,12,13,14,15]

theorem node218 : Proves ledger selector218 := by
  refine divide (g := {4,6,9,1,0,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 18) node206 (by decide +kernel)
  · exact take_child (i := 6) (t := 18) node207 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node211 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node212 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node213 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node217 (by decide +kernel)

def selector219 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,6,34,8,9,10,11,12,13,14,15]

theorem node219 : Proves ledger selector219 := by
  refine divide (g := {4,6,9,1,0,3}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 59) node201 (by decide +kernel)
  · exact take_child (i := 6) (t := 59) node202 (by decide +kernel)
  · exact take_child (i := 9) (t := 59) node203 (by decide +kernel)
  · exact take_child (i := 1) (t := 59) node204 (by decide +kernel)
  · exact take_child (i := 0) (t := 59) node205 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node218 (by decide +kernel)

def selector220 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,34,7,8,9,10,11,12,13,14,15]

def test220 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 16 → Fin 121 := ![0,34,30,2,16,4,6,7,8,9,10,11,12,13,14,15]

def test221 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,6,7,8,9,10,11,12,13,14,15]

theorem node222 : Proves ledger selector222 := by
  refine divide (g := {4,9,0,2,7,6,1}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 34) node191 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node192 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node193 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node200 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node219 (by decide +kernel)
  · exact take_child (i := 6) (t := 34) node220 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node221 (by decide +kernel)

def selector223 : Fin 16 → Fin 121 := ![0,1,30,2,3,4,6,7,8,9,10,11,12,13,14,15]

def test223 : PaidTree.Plan ledger 16 :=
  (.fork r33 5 4 (.proved selector190 node190) (.proved selector222 node222))

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 16 → Fin 121 := ![0,1,30,2,61,4,16,7,8,9,10,11,12,13,14,15]

def test224 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 16 → Fin 121 := ![0,1,30,2,3,61,16,7,8,9,10,11,12,13,14,15]

def test225 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 16 → Fin 121 := ![0,1,61,2,3,17,16,7,8,9,10,11,12,13,14,15]

def test226 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 16 → Fin 121 := ![0,1,61,2,17,4,16,7,8,9,10,11,12,13,14,15]

def test227 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 16 → Fin 121 := ![0,1,61,2,3,20,16,7,8,17,10,11,12,13,14,15]

def test228 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 16 → Fin 121 := ![0,1,61,2,20,4,16,7,8,17,10,11,12,13,14,15]

def test229 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 16 → Fin 121 := ![0,1,61,20,3,4,16,7,8,17,10,11,12,13,14,15]

def test230 : PaidTree.Plan ledger 16 :=
  (.endCut face106)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 16 → Fin 121 := ![0,1,61,2,3,4,16,7,8,17,10,11,12,13,14,15]

theorem node231 : Proves ledger selector231 := by
  refine divide (g := {5,4,3}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node228 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node229 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node230 (by decide +kernel)

def selector232 : Fin 16 → Fin 121 := ![0,1,61,2,3,4,16,7,8,9,10,11,12,13,14,15]

theorem node232 : Proves ledger selector232 := by
  refine divide (g := {5,4,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 17) node226 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node227 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node231 (by decide +kernel)

def selector233 : Fin 16 → Fin 121 := ![0,1,30,2,3,4,16,7,8,9,10,11,12,13,14,15]

theorem node233 : Proves ledger selector233 := by
  refine divide (g := {4,5,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node224 (by decide +kernel)
  · exact take_child (i := 5) (t := 61) node225 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node232 (by decide +kernel)

def selector234 : Fin 16 → Fin 121 := ![0,1,30,16,62,4,5,7,8,37,10,11,12,13,14,15]

def test234 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 16 → Fin 121 := ![0,1,30,37,62,4,5,7,8,9,10,11,12,13,14,15]

def test235 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 16 → Fin 121 := ![37,1,30,63,62,4,5,7,8,9,10,11,12,13,14,15]

def test236 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 16 → Fin 121 := ![37,1,30,16,62,4,5,7,8,63,10,11,12,13,14,15]

def test237 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 16 → Fin 121 := ![37,1,30,16,62,4,5,63,8,9,10,11,12,13,14,15]

def test238 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 16 → Fin 121 := ![37,1,30,16,62,63,5,7,8,9,10,11,12,13,14,15]

def test239 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 16 → Fin 121 := ![37,1,30,16,62,4,5,7,8,9,63,11,12,13,14,15]

def test240 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 16 → Fin 121 := ![37,1,30,16,62,4,5,7,8,9,10,11,12,13,14,15]

theorem node241 : Proves ledger selector241 := by
  refine divide (g := {3,9,7,5,10}) (t := 63) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 63) node236 (by decide +kernel)
  · exact take_child (i := 9) (t := 63) node237 (by decide +kernel)
  · exact take_child (i := 7) (t := 63) node238 (by decide +kernel)
  · exact take_child (i := 5) (t := 63) node239 (by decide +kernel)
  · exact take_child (i := 10) (t := 63) node240 (by decide +kernel)

def selector242 : Fin 16 → Fin 121 := ![0,1,37,16,62,4,5,7,8,9,10,11,12,13,14,15]

def test242 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 16 → Fin 121 := ![0,37,30,16,62,4,5,7,8,9,10,11,12,13,14,15]

def test243 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 16 → Fin 121 := ![0,1,30,16,62,4,5,7,8,9,10,11,12,13,14,15]

theorem node244 : Proves ledger selector244 := by
  refine divide (g := {9,3,0,2,1}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 37) node234 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node235 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node241 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node242 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node243 (by decide +kernel)

def selector245 : Fin 16 → Fin 121 := ![0,1,30,16,17,4,5,7,8,9,10,11,12,13,14,15]

def test245 : PaidTree.Plan ledger 16 :=
  (.fork r34 7 4 (.endCut face248) (.proved selector244 node244))

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 16 → Fin 121 := ![0,1,30,16,54,62,5,7,8,65,10,11,12,13,14,15]

def test246 : PaidTree.Plan ledger 16 :=
  (.endCut face106)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 16 → Fin 121 := ![65,1,30,16,54,62,5,7,8,9,10,11,12,13,14,15]

def test247 : PaidTree.Plan ledger 16 :=
  (.endCut face102)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 16 → Fin 121 := ![0,1,65,16,54,62,5,7,8,9,10,11,12,13,14,15]

def test248 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 16 → Fin 121 := ![0,1,30,16,65,62,5,7,8,37,10,11,12,13,14,15]

def test249 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 16 → Fin 121 := ![0,1,30,37,65,62,5,7,8,9,10,11,12,13,14,15]

def test250 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 16 → Fin 121 := ![37,1,30,16,65,62,5,7,8,9,10,11,12,13,14,15]

def test251 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 16 → Fin 121 := ![0,1,37,16,65,62,5,7,8,9,10,11,12,13,14,15]

def test252 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 16 → Fin 121 := ![0,37,30,16,65,62,5,7,8,9,10,11,12,13,14,15]

def test253 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 16 → Fin 121 := ![0,1,30,16,65,62,5,7,8,9,10,11,12,13,14,15]

theorem node254 : Proves ledger selector254 := by
  refine divide (g := {9,3,0,2,1}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 37) node249 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node250 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node251 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node252 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node253 (by decide +kernel)

def selector255 : Fin 16 → Fin 121 := ![0,1,30,65,54,62,5,7,8,9,10,11,12,13,14,15]

def test255 : PaidTree.Plan ledger 16 :=
  (.endCut face107)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 16 → Fin 121 := ![0,1,30,16,54,62,5,65,8,9,10,11,12,13,14,15]

def test256 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 16 → Fin 121 := ![0,65,30,16,54,62,5,7,8,64,10,11,12,13,14,15]

def test257 : PaidTree.Plan ledger 16 :=
  (.endCut face106)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 16 → Fin 121 := ![64,65,30,16,54,62,5,7,8,9,10,11,12,13,14,15]

def test258 : PaidTree.Plan ledger 16 :=
  (.endCut face102)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 16 → Fin 121 := ![0,65,64,16,54,62,5,7,8,9,10,11,12,13,14,15]

def test259 : PaidTree.Plan ledger 16 :=
  (.endCut face110)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 16 → Fin 121 := ![0,65,30,16,54,62,5,64,8,9,10,11,12,13,14,15]

def test260 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 16 → Fin 121 := ![0,65,30,16,64,62,5,7,8,9,10,11,12,13,14,15]

def test261 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 16 → Fin 121 := ![0,65,30,64,54,62,5,7,8,9,10,11,12,13,14,15]

def test262 : PaidTree.Plan ledger 16 :=
  (.endCut face107)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 16 → Fin 121 := ![0,65,30,16,54,62,5,7,8,9,10,11,12,13,14,15]

theorem node263 : Proves ledger selector263 := by
  refine divide (g := {9,0,2,7,4,3}) (t := 64) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 64) node257 (by decide +kernel)
  · exact take_child (i := 0) (t := 64) node258 (by decide +kernel)
  · exact take_child (i := 2) (t := 64) node259 (by decide +kernel)
  · exact take_child (i := 7) (t := 64) node260 (by decide +kernel)
  · exact take_child (i := 4) (t := 64) node261 (by decide +kernel)
  · exact take_child (i := 3) (t := 64) node262 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
