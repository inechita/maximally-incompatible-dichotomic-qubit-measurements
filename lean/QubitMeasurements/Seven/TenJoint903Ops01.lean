import QubitMeasurements.Seven.TenJoint903Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector137 : Fin 16 → Fin 99 := ![0,1,17,40,31,32,16,7,8,9,10,11,12,13,14,42]

theorem node137 : Proves ledger selector137 := by
  refine divide (g := {5,0,10,1,8}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 33) node132 (by decide +kernel)
  · exact take_child (i := 0) (t := 33) node133 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node134 (by decide +kernel)
  · exact take_child (i := 1) (t := 33) node135 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node136 (by decide +kernel)

def selector138 : Fin 16 → Fin 99 := ![33,1,32,3,34,5,46,7,8,9,10,11,12,13,14,42]

def test138 : PaidTree.Plan ledger 16 :=
  (.endCut face111)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 16 → Fin 99 := ![0,1,32,3,34,5,46,7,8,9,33,11,12,13,14,42]

def test139 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 16 → Fin 99 := ![0,1,32,3,34,5,46,7,33,9,10,11,12,13,14,42]

def test140 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 16 → Fin 99 := ![0,33,32,3,34,5,46,7,8,9,10,11,12,13,14,42]

def test141 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 16 → Fin 99 := ![0,1,33,3,34,5,46,7,8,9,10,11,12,13,14,42]

def test142 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 16 → Fin 99 := ![0,1,32,3,34,5,46,7,8,9,10,11,12,13,14,42]

theorem node143 : Proves ledger selector143 := by
  refine divide (g := {0,10,8,1,2}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node138 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node139 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node140 (by decide +kernel)
  · exact take_child (i := 1) (t := 33) node141 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node142 (by decide +kernel)

def selector144 : Fin 16 → Fin 99 := ![0,1,32,3,22,5,31,7,8,9,10,11,12,13,14,15]

def test144 : PaidTree.Plan ledger 16 :=
  (.fork r5 4 15 (.fork r15 6 15 (.fork r12 2 15 (.endCut face56) (.proved selector143 node143)) (.fork r11 2 3 (.endCut face56) (.endCut face52))) (.fork r11 2 3 (.endCut face51) (.endCut face52)))

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 16 → Fin 99 := ![0,1,32,3,24,5,31,7,8,9,22,11,12,13,14,15]

def test145 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 16 → Fin 99 := ![0,22,32,3,24,5,31,7,8,9,10,11,12,13,14,15]

def test146 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 16 → Fin 99 := ![0,1,32,3,24,5,31,7,22,9,10,11,12,13,14,15]

def test147 : PaidTree.Plan ledger 16 :=
  (.fork r16 8 9 (.endCut face83) (.fork r5 8 15 (.endCut face83) (.endCut face84)))

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 16 → Fin 99 := ![0,1,32,3,24,5,31,7,8,9,10,11,12,13,14,15]

theorem node148 : Proves ledger selector148 := by
  refine divide (g := {4,10,1,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 22) node144 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node145 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node146 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node147 (by decide +kernel)

def selector149 : Fin 16 → Fin 99 := ![0,30,17,3,24,40,31,7,8,9,10,11,12,13,14,15]

def test149 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,7,8,9,30,11,12,13,14,15]

def test150 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 16 → Fin 99 := ![30,1,17,3,23,40,31,7,8,9,10,11,12,13,14,15]

def test151 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 16 → Fin 99 := ![30,23,17,3,24,40,31,7,8,9,10,11,12,13,14,15]

def test152 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 16 → Fin 99 := ![30,1,17,3,24,40,31,7,8,9,23,11,12,13,14,15]

def test153 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 16 → Fin 99 := ![30,1,17,3,24,40,31,7,23,9,10,11,12,13,14,15]

def test154 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 16 → Fin 99 := ![30,1,17,3,22,40,31,7,8,23,10,11,12,13,14,15]

def test155 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 16 → Fin 99 := ![30,22,17,3,24,40,31,7,8,23,10,11,12,13,14,15]

def test156 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 16 → Fin 99 := ![30,1,17,3,24,40,31,7,8,23,22,11,12,13,14,15]

def test157 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 16 → Fin 99 := ![30,1,17,3,24,40,31,7,22,23,10,11,12,13,14,15]

def test158 : PaidTree.Plan ledger 16 :=
  (.endCut face85)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 16 → Fin 99 := ![30,1,17,3,24,40,31,7,8,23,10,11,12,13,14,15]

theorem node159 : Proves ledger selector159 := by
  refine divide (g := {4,1,10,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 22) node155 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node156 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node157 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node158 (by decide +kernel)

def selector160 : Fin 16 → Fin 99 := ![30,1,17,3,24,40,31,7,8,9,10,11,12,13,14,15]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {4,1,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 23) node151 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node152 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node153 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node154 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node159 (by decide +kernel)

def selector161 : Fin 16 → Fin 99 := ![0,23,30,3,24,40,31,7,8,9,10,11,12,13,14,15]

def test161 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 16 → Fin 99 := ![0,1,30,3,24,40,31,7,8,9,23,11,12,13,14,15]

def test162 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 16 → Fin 99 := ![0,1,30,3,23,40,31,7,8,9,10,11,12,13,14,15]

def test163 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 16 → Fin 99 := ![0,1,30,3,24,40,31,7,23,9,10,11,12,13,14,15]

def test164 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 16 → Fin 99 := ![0,1,30,3,24,40,31,7,8,23,22,11,12,13,14,29]

def test165 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 16 → Fin 99 := ![0,22,30,3,24,40,31,7,8,23,10,11,12,13,14,29]

def test166 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 16 → Fin 99 := ![0,1,30,3,24,40,31,7,22,23,10,11,12,13,14,29]

def test167 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 16 → Fin 99 := ![0,1,30,3,22,40,31,7,8,23,10,11,12,13,14,29]

def test168 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 16 → Fin 99 := ![0,1,30,3,24,40,31,7,8,23,10,11,12,13,14,29]

theorem node169 : Proves ledger selector169 := by
  refine divide (g := {10,1,8,4}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node165 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node166 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node167 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node168 (by decide +kernel)

def selector170 : Fin 16 → Fin 99 := ![0,1,30,3,24,40,31,7,8,23,10,11,12,13,14,15]

def test170 : PaidTree.Plan ledger 16 :=
  (.fork r10 4 15 (.endCut face56) (.proved selector169 node169))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 16 → Fin 99 := ![0,1,30,3,24,40,31,7,8,9,10,11,12,13,14,15]

theorem node171 : Proves ledger selector171 := by
  refine divide (g := {1,10,4,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 23) node161 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node162 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node163 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node164 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node170 (by decide +kernel)

def selector172 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,7,30,9,10,11,12,13,14,15]

def test172 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 16 → Fin 99 := ![23,1,17,3,30,40,31,7,8,9,10,11,12,13,14,15]

def test173 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 16 → Fin 99 := ![0,23,17,3,30,40,31,7,8,9,10,11,12,13,14,15]

def test174 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 16 → Fin 99 := ![0,1,17,3,30,40,31,7,8,9,23,11,12,13,14,15]

def test175 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 16 → Fin 99 := ![0,1,23,3,30,40,31,7,8,9,10,11,12,13,14,15]

def test176 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 16 → Fin 99 := ![0,1,17,3,30,40,31,7,23,9,10,11,12,13,14,15]

def test177 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 16 → Fin 99 := ![22,1,17,3,30,40,31,7,8,23,10,11,12,13,14,44]

def test178 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 16 → Fin 99 := ![0,1,17,3,30,40,31,7,8,23,22,11,12,13,14,44]

def test179 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 16 → Fin 99 := ![0,22,17,3,30,40,31,7,8,23,10,11,12,13,14,44]

def test180 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 16 → Fin 99 := ![0,1,22,3,30,40,31,7,8,23,10,11,12,13,14,44]

def test181 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 16 → Fin 99 := ![0,1,17,3,30,40,31,7,22,23,10,11,12,13,14,44]

def test182 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 16 → Fin 99 := ![0,1,17,3,30,40,31,7,8,23,10,11,12,13,14,44]

theorem node183 : Proves ledger selector183 := by
  refine divide (g := {0,10,1,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node178 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node179 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node180 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node181 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node182 (by decide +kernel)

def selector184 : Fin 16 → Fin 99 := ![0,1,17,3,30,40,31,7,8,23,10,11,12,13,14,15]

def test184 : PaidTree.Plan ledger 16 :=
  (.fork r13 5 15 (.endCut face63) (.proved selector183 node183))

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 16 → Fin 99 := ![0,1,17,3,30,40,31,7,8,9,10,11,12,13,14,15]

theorem node185 : Proves ledger selector185 := by
  refine divide (g := {0,1,10,2,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node173 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node174 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node175 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node176 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node177 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node184 (by decide +kernel)

def selector186 : Fin 16 → Fin 99 := ![22,1,17,3,29,40,31,7,8,30,10,11,12,13,14,44]

def test186 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 16 → Fin 99 := ![0,1,17,3,29,40,31,7,8,30,22,11,12,13,14,44]

def test187 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 16 → Fin 99 := ![0,22,17,3,29,40,31,7,8,30,10,11,12,13,14,44]

def test188 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 16 → Fin 99 := ![0,1,22,3,29,40,31,7,8,30,10,11,12,13,14,44]

def test189 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 16 → Fin 99 := ![0,1,17,3,29,40,31,7,22,30,10,11,12,13,14,44]

def test190 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 16 → Fin 99 := ![0,1,17,3,29,40,31,7,8,30,10,11,12,13,14,44]

theorem node191 : Proves ledger selector191 := by
  refine divide (g := {0,10,1,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node186 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node187 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node188 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node189 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node190 (by decide +kernel)

def selector192 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,7,8,30,49,11,12,13,14,29]

def test192 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 16 → Fin 99 := ![0,49,17,3,24,40,31,7,8,30,10,11,12,13,14,29]

def test193 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,7,49,30,10,11,12,13,14,29]

def test194 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 16 → Fin 99 := ![49,22,17,3,24,40,31,7,8,30,10,11,12,13,14,29]

def test195 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 16 → Fin 99 := ![49,1,17,3,22,40,31,7,8,30,10,11,12,13,14,29]

def test196 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 16 → Fin 99 := ![49,1,17,3,24,40,31,7,8,30,22,11,12,13,14,29]

def test197 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 16 → Fin 99 := ![49,1,17,3,24,40,31,7,22,30,10,11,12,13,14,29]

def test198 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 16 → Fin 99 := ![49,1,17,3,24,40,31,7,8,30,10,11,12,13,14,29]

theorem node199 : Proves ledger selector199 := by
  refine divide (g := {1,4,10,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 22) node195 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node196 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node197 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node198 (by decide +kernel)

def selector200 : Fin 16 → Fin 99 := ![0,1,49,3,24,40,31,7,8,30,22,11,12,13,14,29]

def test200 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 16 → Fin 99 := ![0,22,49,3,24,40,31,7,8,30,10,11,12,13,14,29]

def test201 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 16 → Fin 99 := ![0,1,49,3,22,40,31,7,8,30,10,11,12,13,14,29]

def test202 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 16 → Fin 99 := ![0,1,49,3,24,40,31,7,22,30,10,11,12,13,14,29]

def test203 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 16 → Fin 99 := ![0,1,49,3,24,40,31,7,8,30,10,11,12,13,14,29]

theorem node204 : Proves ledger selector204 := by
  refine divide (g := {10,1,4,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node200 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node201 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node202 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node203 (by decide +kernel)

def selector205 : Fin 16 → Fin 99 := ![22,1,17,3,49,40,31,7,8,30,10,11,12,13,14,29]

def test205 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 16 → Fin 99 := ![0,1,17,3,49,40,31,7,8,30,22,11,12,13,14,29]

def test206 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 16 → Fin 99 := ![0,22,17,3,49,40,31,7,8,30,10,11,12,13,14,29]

def test207 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 16 → Fin 99 := ![0,1,22,3,49,40,31,7,8,30,10,11,12,13,14,29]

def test208 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 16 → Fin 99 := ![0,1,17,3,49,40,31,7,22,30,10,11,12,13,14,29]

def test209 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 16 → Fin 99 := ![0,1,17,3,49,40,31,7,8,30,10,11,12,13,14,29]

theorem node210 : Proves ledger selector210 := by
  refine divide (g := {0,10,1,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node205 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node206 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node207 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node208 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node209 (by decide +kernel)

def selector211 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,49,8,30,10,11,12,13,14,29]

def test211 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,7,8,30,10,11,12,13,14,29]

theorem node212 : Proves ledger selector212 := by
  refine divide (g := {10,1,8,0,2,4,7}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 49) node192 (by decide +kernel)
  · exact take_child (i := 1) (t := 49) node193 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node194 (by decide +kernel)
  · exact take_child (i := 0) (t := 49) node199 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node204 (by decide +kernel)
  · exact take_child (i := 4) (t := 49) node210 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node211 (by decide +kernel)

def selector213 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,7,8,30,10,11,12,13,14,15]

def test213 : PaidTree.Plan ledger 16 :=
  (.fork r10 4 15 (.fork r13 5 15 (.endCut face63) (.proved selector191 node191)) (.proved selector212 node212))

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 16 → Fin 99 := ![0,1,17,3,24,40,31,7,8,9,10,11,12,13,14,15]

theorem node214 : Proves ledger selector214 := by
  refine divide (g := {1,10,0,2,8,4,9}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 30) node149 (by decide +kernel)
  · exact take_child (i := 10) (t := 30) node150 (by decide +kernel)
  · exact take_child (i := 0) (t := 30) node160 (by decide +kernel)
  · exact take_child (i := 2) (t := 30) node171 (by decide +kernel)
  · exact take_child (i := 8) (t := 30) node172 (by decide +kernel)
  · exact take_child (i := 4) (t := 30) node185 (by decide +kernel)
  · exact take_child (i := 9) (t := 30) node213 (by decide +kernel)

def selector215 : Fin 16 → Fin 99 := ![22,1,17,40,29,42,31,7,8,9,10,11,12,13,14,15]

def test215 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 16 → Fin 99 := ![0,22,17,40,29,42,31,7,8,9,10,11,12,13,14,15]

def test216 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 16 → Fin 99 := ![0,1,17,40,29,42,31,7,8,9,22,11,12,13,14,15]

def test217 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 16 → Fin 99 := ![0,1,22,40,29,42,31,7,8,9,10,11,12,13,14,15]

def test218 : PaidTree.Plan ledger 16 :=
  (.endCut face71)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 16 → Fin 99 := ![0,1,17,40,29,42,31,7,22,9,10,11,12,13,14,15]

def test219 : PaidTree.Plan ledger 16 :=
  (.endCut face97)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 16 → Fin 99 := ![0,1,17,40,29,42,31,7,8,9,10,11,12,13,14,15]

theorem node220 : Proves ledger selector220 := by
  refine divide (g := {0,1,10,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node215 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node216 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node217 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node218 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node219 (by decide +kernel)

def selector221 : Fin 16 → Fin 99 := ![22,1,17,40,29,32,31,7,8,9,10,11,12,13,14,42]

def test221 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 16 → Fin 99 := ![0,1,17,40,29,32,31,7,8,9,22,11,12,13,14,42]

def test222 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 16 → Fin 99 := ![0,22,17,40,29,32,31,7,8,9,10,11,12,13,14,42]

def test223 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 16 → Fin 99 := ![0,1,22,40,29,32,31,7,8,9,10,11,12,13,14,42]

def test224 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 16 → Fin 99 := ![0,1,17,40,29,32,31,7,22,9,10,11,12,13,14,42]

def test225 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 16 → Fin 99 := ![0,1,17,40,29,32,31,7,8,9,10,11,12,13,14,42]

theorem node226 : Proves ledger selector226 := by
  refine divide (g := {0,10,1,2,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node221 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node222 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node223 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node224 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node225 (by decide +kernel)

def selector227 : Fin 16 → Fin 99 := ![0,1,17,40,24,32,31,7,8,9,22,11,12,13,14,29]

def test227 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 16 → Fin 99 := ![22,1,17,40,23,32,31,7,8,9,10,11,12,13,14,29]

def test228 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 16 → Fin 99 := ![22,23,17,40,24,32,31,7,8,9,10,11,12,13,14,29]

def test229 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 16 → Fin 99 := ![22,1,17,40,24,32,31,7,8,9,23,11,12,13,14,29]

def test230 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 16 → Fin 99 := ![22,1,17,40,24,32,31,7,23,9,10,11,12,13,14,29]

def test231 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 16 → Fin 99 := ![22,1,17,40,24,32,31,7,8,23,10,11,12,13,14,29]

def test232 : PaidTree.Plan ledger 16 :=
  (.endCut face98)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 16 → Fin 99 := ![22,1,17,40,24,32,31,7,8,9,10,11,12,13,14,29]

theorem node233 : Proves ledger selector233 := by
  refine divide (g := {4,1,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 23) node228 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node229 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node230 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node231 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node232 (by decide +kernel)

def selector234 : Fin 16 → Fin 99 := ![0,22,17,40,24,32,31,7,8,9,10,11,12,13,14,29]

def test234 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 16 → Fin 99 := ![0,1,17,40,24,32,31,7,22,9,10,11,12,13,14,29]

def test235 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 16 → Fin 99 := ![0,47,22,40,24,32,31,7,8,9,10,11,12,13,14,29]

def test236 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,7,8,9,47,11,12,13,14,29]

def test237 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 16 → Fin 99 := ![0,1,22,40,47,32,31,7,8,9,10,11,12,13,14,29]

def test238 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,7,47,9,10,11,12,13,14,29]

def test239 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 16 → Fin 99 := ![47,1,22,40,23,32,31,7,8,9,10,11,12,13,14,29]

def test240 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 16 → Fin 99 := ![47,23,22,40,24,32,31,7,8,9,10,11,12,13,14,29]

def test241 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 16 → Fin 99 := ![47,1,22,40,24,32,31,7,8,9,23,11,12,13,14,29]

def test242 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 16 → Fin 99 := ![47,1,22,40,24,32,31,7,23,9,10,11,12,13,14,29]

def test243 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 16 → Fin 99 := ![47,1,22,40,24,32,31,7,8,23,10,11,12,13,14,29]

def test244 : PaidTree.Plan ledger 16 :=
  (.endCut face98)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 16 → Fin 99 := ![47,1,22,40,24,32,31,7,8,9,10,11,12,13,14,29]

theorem node245 : Proves ledger selector245 := by
  refine divide (g := {4,1,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 23) node240 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node241 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node242 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node243 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node244 (by decide +kernel)

def selector246 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,7,8,47,48,11,12,13,14,35]

def test246 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,7,48,47,10,11,12,13,14,35]

def test247 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 16 → Fin 99 := ![0,48,22,40,24,32,31,7,8,47,10,11,12,13,14,35]

def test248 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 16 → Fin 99 := ![0,1,22,40,48,32,31,7,8,47,10,11,12,13,14,35]

def test249 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 16 → Fin 99 := ![48,1,22,40,24,32,31,7,8,47,10,11,12,13,14,35]

def test250 : PaidTree.Plan ledger 16 :=
  (.endCut face98)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 16 → Fin 99 := ![0,1,22,48,24,32,31,7,8,47,10,11,12,13,14,35]

def test251 : PaidTree.Plan ledger 16 :=
  (.endCut face346)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,48,8,47,10,11,12,13,14,35]

def test252 : PaidTree.Plan ledger 16 :=
  (.fork r17 1 13 (.endCut face82) (.endCut face104))

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,7,8,47,10,11,12,13,14,35]

theorem node253 : Proves ledger selector253 := by
  refine divide (g := {10,8,1,4,0,3,7}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 48) node246 (by decide +kernel)
  · exact take_child (i := 8) (t := 48) node247 (by decide +kernel)
  · exact take_child (i := 1) (t := 48) node248 (by decide +kernel)
  · exact take_child (i := 4) (t := 48) node249 (by decide +kernel)
  · exact take_child (i := 0) (t := 48) node250 (by decide +kernel)
  · exact take_child (i := 3) (t := 48) node251 (by decide +kernel)
  · exact take_child (i := 7) (t := 48) node252 (by decide +kernel)

def selector254 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,7,8,47,10,11,12,13,14,29]

def test254 : PaidTree.Plan ledger 16 :=
  (.fork r8 4 15 (.endCut face52) (.proved selector253 node253))

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 16 → Fin 99 := ![0,1,22,40,24,32,31,7,8,9,10,11,12,13,14,29]

theorem node255 : Proves ledger selector255 := by
  refine divide (g := {1,10,4,8,0,9}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 47) node236 (by decide +kernel)
  · exact take_child (i := 10) (t := 47) node237 (by decide +kernel)
  · exact take_child (i := 4) (t := 47) node238 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node239 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node245 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node254 (by decide +kernel)

def selector256 : Fin 16 → Fin 99 := ![0,1,17,40,24,32,31,7,8,9,10,11,12,13,14,29]

theorem node256 : Proves ledger selector256 := by
  refine divide (g := {10,0,1,8,2}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node227 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node233 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node234 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node235 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node255 (by decide +kernel)

def selector257 : Fin 16 → Fin 99 := ![0,1,17,3,24,5,16,7,8,9,10,11,12,13,14,15]

def test257 : PaidTree.Plan ledger 16 :=
  (.fork r18 4 6 (.fork r14 2 5 (.proved selector86 node86) (.fork r11 5 3 (.proved selector106 node106) (.fork r12 5 15 (.proved selector126 node126) (.proved selector137 node137)))) (.fork r14 2 5 (.proved selector148 node148) (.fork r11 5 3 (.proved selector214 node214) (.fork r10 4 15 (.fork r12 5 15 (.proved selector220 node220) (.proved selector226 node226)) (.proved selector256 node256)))))

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 16 → Fin 99 := ![22,1,17,19,4,5,16,7,8,9,10,11,12,13,14,29]

def test258 : PaidTree.Plan ledger 16 :=
  (.endCut face322)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 16 → Fin 99 := ![24,1,17,19,4,5,16,7,8,9,22,11,12,13,14,29]

def test259 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 16 → Fin 99 := ![24,22,17,19,4,5,16,7,8,9,10,11,12,13,14,29]

def test260 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 16 → Fin 99 := ![24,1,17,19,4,5,16,7,22,9,10,11,12,13,14,29]

def test261 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 16 → Fin 99 := ![24,1,17,19,4,5,16,7,8,9,10,11,12,13,14,29]

theorem node262 : Proves ledger selector262 := by
  refine divide (g := {0,10,1,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node258 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node259 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node260 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node261 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
