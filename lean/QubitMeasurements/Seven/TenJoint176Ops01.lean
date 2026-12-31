import QubitMeasurements.Seven.TenJoint176Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint176
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector133 : Fin 20 → Fin 61 := ![0,1,20,3,30,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19]

theorem node133 : Proves ledger selector133 := by
  refine divide (g := {1,2,0,6,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 31) node128 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node129 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node130 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node131 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node132 (by decide +kernel)

def selector134 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19]

def test134 : PaidTree.Plan ledger 20 :=
  (.fork r6 11 2 (.endCut face32) (.proved selector133 node133))

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,5,6,7,8,9,20,25,13,14,15,16,17,18,19]

def test135 : PaidTree.Plan ledger 20 :=
  (.endCut face32)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 20 → Fin 61 := ![0,1,24,3,30,4,5,6,7,8,9,31,11,13,14,15,16,17,18,19]

def test136 : PaidTree.Plan ledger 20 :=
  (.endCut face38)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 20 → Fin 61 := ![0,31,24,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test137 : PaidTree.Plan ledger 20 :=
  (.endCut face35)

theorem node137 : Proves ledger selector137 :=
  PaidTree.accepted (P := test137) (by decide +kernel)

def selector138 : Fin 20 → Fin 61 := ![31,1,24,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test138 : PaidTree.Plan ledger 20 :=
  (.endCut face36)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 20 → Fin 61 := ![0,1,24,3,30,4,31,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test139 : PaidTree.Plan ledger 20 :=
  (.endCut face91)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 20 → Fin 61 := ![0,1,24,31,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test140 : PaidTree.Plan ledger 20 :=
  (.endCut face37)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 20 → Fin 61 := ![0,1,24,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

theorem node141 : Proves ledger selector141 := by
  refine divide (g := {11,1,0,6,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 31) node136 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node137 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node138 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node139 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node140 (by decide +kernel)

def selector142 : Fin 20 → Fin 61 := ![0,1,25,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test142 : PaidTree.Plan ledger 20 :=
  (.fork r30 3 2 (.endCut face37) (.proved selector141 node141))

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 20 → Fin 61 := ![0,25,2,3,30,4,5,6,7,8,9,20,35,13,14,15,16,17,18,19]

def test143 : PaidTree.Plan ledger 20 :=
  (.endCut face32)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 20 → Fin 61 := ![0,25,35,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test144 : PaidTree.Plan ledger 20 :=
  (.fork r31 1 3 (.endCut face35) (.endCut face37))

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 20 → Fin 61 := ![0,35,2,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test145 : PaidTree.Plan ledger 20 :=
  (.endCut face93)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 20 → Fin 61 := ![0,25,2,35,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

def test146 : PaidTree.Plan ledger 20 :=
  (.endCut face94)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 20 → Fin 61 := ![0,25,2,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

theorem node147 : Proves ledger selector147 := by
  refine divide (g := {12,2,1,3}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 35) node143 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node144 (by decide +kernel)
  · exact take_child (i := 1) (t := 35) node145 (by decide +kernel)
  · exact take_child (i := 3) (t := 35) node146 (by decide +kernel)

def selector148 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,5,6,7,8,9,20,11,13,14,15,16,17,18,19]

theorem node148 : Proves ledger selector148 := by
  refine divide (g := {12,2,1}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 12) (t := 25) node135 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node142 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node147 (by decide +kernel)

def selector149 : Fin 20 → Fin 61 := ![0,1,2,37,30,20,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

def test149 : PaidTree.Plan ledger 20 :=
  (.endCut face15)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 20 → Fin 61 := ![37,1,2,3,30,20,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

def test150 : PaidTree.Plan ledger 20 :=
  (.endCut face18)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 20 → Fin 61 := ![0,37,2,3,30,20,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

def test151 : PaidTree.Plan ledger 20 :=
  (.endCut face19)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 20 → Fin 61 := ![0,1,2,31,30,37,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

def test152 : PaidTree.Plan ledger 20 :=
  (.endCut face15)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 20 → Fin 61 := ![0,1,2,3,30,37,5,6,7,8,9,10,31,13,14,15,16,17,18,19]

def test153 : PaidTree.Plan ledger 20 :=
  (.endCut face16)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 20 → Fin 61 := ![31,1,2,3,30,37,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

def test154 : PaidTree.Plan ledger 20 :=
  (.endCut face18)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 20 → Fin 61 := ![0,31,2,3,30,37,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

def test155 : PaidTree.Plan ledger 20 :=
  (.endCut face19)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 20 → Fin 61 := ![0,1,2,3,30,37,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

theorem node156 : Proves ledger selector156 := by
  refine divide (g := {3,12,0,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node152 (by decide +kernel)
  · exact take_child (i := 12) (t := 31) node153 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node154 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node155 (by decide +kernel)

def selector157 : Fin 20 → Fin 61 := ![0,1,2,3,30,20,5,6,7,8,9,10,27,13,14,15,16,17,18,19]

theorem node157 : Proves ledger selector157 := by
  refine divide (g := {3,0,1,5}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 37) node149 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node150 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node151 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node156 (by decide +kernel)

def selector158 : Fin 20 → Fin 61 := ![0,1,41,3,30,20,31,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test158 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 20 → Fin 61 := ![31,1,41,3,30,20,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test159 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 20 → Fin 61 := ![0,1,41,3,30,31,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test160 : PaidTree.Plan ledger 20 :=
  (.fork r9 5 2 (.endCut face43) (.fork r5 5 4 (.endCut face43) (.endCut face69)))

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 20 → Fin 61 := ![0,1,41,31,30,20,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test161 : PaidTree.Plan ledger 20 :=
  (.fork r5 3 4 (.endCut face26) (.endCut face47))

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 20 → Fin 61 := ![0,31,41,3,30,20,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test162 : PaidTree.Plan ledger 20 :=
  (.fork r5 1 4 (.endCut face24) (.endCut face42))

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 20 → Fin 61 := ![0,1,41,3,30,20,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

theorem node163 : Proves ledger selector163 := by
  refine divide (g := {6,0,5,3,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 31) node158 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node159 (by decide +kernel)
  · exact take_child (i := 5) (t := 31) node160 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node161 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node162 (by decide +kernel)

def selector164 : Fin 20 → Fin 61 := ![0,45,27,3,41,20,5,6,7,8,9,43,29,13,14,15,16,17,18,19]

def test164 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 20 → Fin 61 := ![45,1,27,3,41,20,5,6,7,8,9,43,29,13,14,15,16,17,18,19]

def test165 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 20 → Fin 61 := ![0,1,27,45,41,20,5,6,7,8,9,43,29,13,14,15,16,17,18,19]

def test166 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 20 → Fin 61 := ![0,1,27,31,41,20,45,6,7,8,9,43,29,13,14,15,16,17,18,19]

def test167 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 20 → Fin 61 := ![0,31,27,3,41,20,45,6,7,8,9,43,29,13,14,15,16,17,18,19]

def test168 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 20 → Fin 61 := ![31,1,27,3,41,20,45,6,7,8,9,43,29,13,14,15,16,17,18,19]

def test169 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 20 → Fin 61 := ![0,1,31,3,41,20,45,6,7,8,9,43,29,13,14,15,16,17,18,19]

def test170 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 20 → Fin 61 := ![0,1,27,3,41,20,45,6,7,8,9,43,29,13,14,15,16,17,18,19]

theorem node171 : Proves ledger selector171 := by
  refine divide (g := {3,1,0,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node167 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node168 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node169 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node170 (by decide +kernel)

def selector172 : Fin 20 → Fin 61 := ![0,1,27,3,41,20,5,6,7,8,9,43,45,13,14,15,16,17,18,19]

def test172 : PaidTree.Plan ledger 20 :=
  (.endCut face97)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 20 → Fin 61 := ![0,1,27,3,41,20,5,6,7,8,9,45,29,13,14,15,16,17,18,19]

def test173 : PaidTree.Plan ledger 20 :=
  (.endCut face98)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 20 → Fin 61 := ![0,1,27,3,41,20,5,6,7,8,9,43,29,13,14,15,16,17,18,19]

theorem node174 : Proves ledger selector174 := by
  refine divide (g := {1,0,3,6,12,11}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 45) node164 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node165 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node166 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node171 (by decide +kernel)
  · exact take_child (i := 12) (t := 45) node172 (by decide +kernel)
  · exact take_child (i := 11) (t := 45) node173 (by decide +kernel)

def selector175 : Fin 20 → Fin 61 := ![45,1,31,3,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test175 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 20 → Fin 61 := ![0,45,31,3,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test176 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 20 → Fin 61 := ![0,1,31,3,41,29,45,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test177 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 20 → Fin 61 := ![0,1,31,45,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test178 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 20 → Fin 61 := ![0,1,31,3,41,45,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test179 : PaidTree.Plan ledger 20 :=
  (.endCut face102)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 20 → Fin 61 := ![0,1,31,3,41,29,5,6,7,8,9,45,11,13,14,15,16,17,18,19]

def test180 : PaidTree.Plan ledger 20 :=
  (.endCut face63)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 20 → Fin 61 := ![0,1,31,3,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

theorem node181 : Proves ledger selector181 := by
  refine divide (g := {0,1,6,3,5,11}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node175 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node176 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node177 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node178 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node179 (by decide +kernel)
  · exact take_child (i := 11) (t := 45) node180 (by decide +kernel)

def selector182 : Fin 20 → Fin 61 := ![0,31,27,3,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test182 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 20 → Fin 61 := ![31,1,27,3,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test183 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 20 → Fin 61 := ![0,1,27,31,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

def test184 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 20 → Fin 61 := ![0,1,27,3,41,29,5,6,7,8,9,43,11,13,14,15,16,17,18,19]

theorem node185 : Proves ledger selector185 := by
  refine divide (g := {2,1,0,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 31) node181 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node182 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node183 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node184 (by decide +kernel)

def selector186 : Fin 20 → Fin 61 := ![45,1,27,3,43,20,5,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test186 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 20 → Fin 61 := ![0,1,27,45,43,20,5,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test187 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 20 → Fin 61 := ![0,45,27,3,43,20,5,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test188 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 20 → Fin 61 := ![31,1,27,3,43,20,45,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test189 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 20 → Fin 61 := ![0,1,27,31,43,20,45,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test190 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 20 → Fin 61 := ![0,31,27,3,43,20,45,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test191 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 20 → Fin 61 := ![0,1,31,3,43,20,45,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test192 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 20 → Fin 61 := ![0,1,27,3,43,20,45,6,7,8,9,10,29,13,14,15,16,17,18,19]

theorem node193 : Proves ledger selector193 := by
  refine divide (g := {0,3,1,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 31) node189 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node190 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node191 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node192 (by decide +kernel)

def selector194 : Fin 20 → Fin 61 := ![0,1,27,3,43,20,5,6,7,8,9,10,45,13,14,15,16,17,18,19]

def test194 : PaidTree.Plan ledger 20 :=
  (.endCut face105)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 20 → Fin 61 := ![0,1,27,3,45,20,5,6,7,8,9,10,29,13,14,15,16,17,18,19]

def test195 : PaidTree.Plan ledger 20 :=
  (.fork r23 2 13 (.fork r21 11 13 (.endCut face1) (.endCut face83)) (.endCut face83))

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 20 → Fin 61 := ![0,1,27,3,43,20,5,6,7,8,9,10,29,13,14,15,16,17,18,19]

theorem node196 : Proves ledger selector196 := by
  refine divide (g := {0,3,1,6,12,4}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node186 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node187 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node188 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node193 (by decide +kernel)
  · exact take_child (i := 12) (t := 45) node194 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node195 (by decide +kernel)

def selector197 : Fin 20 → Fin 61 := ![31,1,27,3,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test197 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 20 → Fin 61 := ![0,31,27,3,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test198 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 20 → Fin 61 := ![0,1,27,31,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test199 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 20 → Fin 61 := ![45,1,31,3,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test200 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 20 → Fin 61 := ![0,45,31,3,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test201 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 20 → Fin 61 := ![0,1,31,45,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test202 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 20 → Fin 61 := ![0,1,31,3,43,29,45,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test203 : PaidTree.Plan ledger 20 :=
  (.endCut face107)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 20 → Fin 61 := ![0,1,31,3,43,45,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test204 : PaidTree.Plan ledger 20 :=
  (.fork r32 12 11 (.endCut face108) (.endCut face109))

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 20 → Fin 61 := ![0,1,31,3,45,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

def test205 : PaidTree.Plan ledger 20 :=
  (.endCut face69)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 20 → Fin 61 := ![0,1,31,3,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

theorem node206 : Proves ledger selector206 := by
  refine divide (g := {0,1,3,6,5,4}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node200 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node201 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node202 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node203 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node204 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node205 (by decide +kernel)

def selector207 : Fin 20 → Fin 61 := ![0,1,27,3,43,29,5,6,7,8,9,60,11,13,14,15,16,17,18,19]

theorem node207 : Proves ledger selector207 := by
  refine divide (g := {0,1,3,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 31) node197 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node198 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node199 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node206 (by decide +kernel)

def selector208 : Fin 20 → Fin 61 := ![45,1,60,3,43,29,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test208 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 20 → Fin 61 := ![0,1,60,45,43,29,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test209 : PaidTree.Plan ledger 20 :=
  (.endCut face47)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 20 → Fin 61 := ![0,45,60,3,43,29,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test210 : PaidTree.Plan ledger 20 :=
  (.endCut face42)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 20 → Fin 61 := ![0,1,60,3,43,29,45,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test211 : PaidTree.Plan ledger 20 :=
  (.endCut face107)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 20 → Fin 61 := ![0,1,60,3,43,45,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test212 : PaidTree.Plan ledger 20 :=
  (.fork r32 12 2 (.endCut face108) (.endCut face110))

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 20 → Fin 61 := ![0,1,60,3,45,29,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test213 : PaidTree.Plan ledger 20 :=
  (.endCut face69)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 20 → Fin 61 := ![0,1,60,3,43,29,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

theorem node214 : Proves ledger selector214 := by
  refine divide (g := {0,3,1,6,5,4}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node208 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node209 (by decide +kernel)
  · exact take_child (i := 1) (t := 45) node210 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node211 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node212 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node213 (by decide +kernel)

def selector215 : Fin 20 → Fin 61 := ![0,1,27,3,30,20,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test215 : PaidTree.Plan ledger 20 :=
  (.fork r26 2 4 (.proved selector163 node163) (.fork r25 11 4 (.fork r0 12 5 (.proved selector174 node174) (.proved selector185 node185)) (.fork r0 12 5 (.proved selector196 node196) (.fork r33 11 2 (.proved selector207 node207) (.proved selector214 node214)))))

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 20 → Fin 61 := ![0,1,2,31,30,20,27,6,7,8,9,10,24,13,14,15,16,17,18,19]

def test216 : PaidTree.Plan ledger 20 :=
  (.endCut face15)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 20 → Fin 61 := ![0,1,2,3,30,20,31,6,7,8,9,10,24,13,14,15,16,17,18,19]

def test217 : PaidTree.Plan ledger 20 :=
  (.endCut face17)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 20 → Fin 61 := ![31,1,2,3,30,20,27,6,7,8,9,10,24,13,14,15,16,17,18,19]

def test218 : PaidTree.Plan ledger 20 :=
  (.endCut face18)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 20 → Fin 61 := ![0,31,2,3,30,20,27,6,7,8,9,10,24,13,14,15,16,17,18,19]

def test219 : PaidTree.Plan ledger 20 :=
  (.endCut face19)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 20 → Fin 61 := ![0,1,2,3,30,20,27,6,7,8,9,10,24,13,14,15,16,17,18,19]

theorem node220 : Proves ledger selector220 := by
  refine divide (g := {3,6,0,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node216 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node217 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node218 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node219 (by decide +kernel)

def selector221 : Fin 20 → Fin 61 := ![31,1,24,3,30,20,27,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test221 : PaidTree.Plan ledger 20 :=
  (.endCut face21)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 20 → Fin 61 := ![0,1,24,3,30,20,31,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test222 : PaidTree.Plan ledger 20 :=
  (.endCut face40)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 20 → Fin 61 := ![0,31,24,3,30,20,27,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test223 : PaidTree.Plan ledger 20 :=
  (.fork r5 1 4 (.endCut face111) (.endCut face42))

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 20 → Fin 61 := ![0,1,24,31,30,20,27,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test224 : PaidTree.Plan ledger 20 :=
  (.fork r5 3 4 (.endCut face112) (.endCut face47))

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 20 → Fin 61 := ![0,1,24,3,30,20,27,6,7,8,9,10,11,13,14,15,16,17,18,19]

theorem node225 : Proves ledger selector225 := by
  refine divide (g := {0,6,1,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 31) node221 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node222 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node223 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node224 (by decide +kernel)

def selector226 : Fin 20 → Fin 61 := ![0,24,2,3,30,20,27,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test226 : PaidTree.Plan ledger 20 :=
  (.endCut face111)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 20 → Fin 61 := ![0,1,2,24,30,20,27,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test227 : PaidTree.Plan ledger 20 :=
  (.endCut face112)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 20 → Fin 61 := ![0,1,2,3,30,20,27,6,7,8,9,10,11,13,14,15,16,17,18,19]

theorem node228 : Proves ledger selector228 := by
  refine divide (g := {12,2,1,3}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 24) node220 (by decide +kernel)
  · exact take_child (i := 2) (t := 24) node225 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node226 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node227 (by decide +kernel)

def selector229 : Fin 20 → Fin 61 := ![0,1,2,3,30,20,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

theorem node229 : Proves ledger selector229 := by
  refine divide (g := {12,2,6}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 12) (t := 27) node157 (by decide +kernel)
  · exact take_child (i := 2) (t := 27) node215 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node228 (by decide +kernel)

def selector230 : Fin 20 → Fin 61 := ![0,1,2,3,30,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19]

def test230 : PaidTree.Plan ledger 20 :=
  (.fork r4 11 5 (.proved selector148 node148) (.proved selector229 node229))

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint176
