import QubitMeasurements.Seven.TenJoint3602Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector139 : Fin 15 → Fin 81 := ![0,15,2,16,4,22,6,7,33,42,10,11,12,13,14]

theorem node139 : Proves ledger selector139 := by
  refine divide (g := {2,0,4,3,7,6}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 24) node133 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node134 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node135 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node136 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node137 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node138 (by decide +kernel)

def selector140 : Fin 15 → Fin 81 := ![26,15,2,16,4,5,6,7,8,33,10,11,12,13,14]

def test140 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 15 → Fin 81 := ![0,15,2,26,4,5,6,7,8,33,10,11,12,13,14]

def test141 : PaidTree.Plan ledger 15 :=
  (.endCut face68)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 15 → Fin 81 := ![0,15,26,16,4,5,6,7,8,33,10,11,12,13,14]

def test142 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 15 → Fin 81 := ![0,15,24,16,4,22,6,7,26,33,10,11,12,13,14]

def test143 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 15 → Fin 81 := ![24,15,2,16,4,22,6,7,26,33,10,11,12,13,14]

def test144 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 15 → Fin 81 := ![0,15,2,16,24,22,6,7,26,33,10,11,12,13,14]

def test145 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 15 → Fin 81 := ![0,15,2,24,4,22,6,7,26,33,10,11,12,13,14]

def test146 : PaidTree.Plan ledger 15 :=
  (.endCut face62)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 15 → Fin 81 := ![0,15,2,16,4,22,6,24,26,33,10,11,12,13,14]

def test147 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 15 → Fin 81 := ![0,15,2,16,4,22,24,7,26,33,10,11,12,13,14]

def test148 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 15 → Fin 81 := ![0,15,2,16,4,22,6,7,26,33,10,11,12,13,14]

theorem node149 : Proves ledger selector149 := by
  refine divide (g := {2,0,4,3,7,6}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 24) node143 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node144 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node145 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node146 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node147 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node148 (by decide +kernel)

def selector150 : Fin 15 → Fin 81 := ![0,15,2,16,4,5,6,7,26,33,10,11,12,13,14]

def test150 : PaidTree.Plan ledger 15 :=
  (.fork r2 3 5 (.endCut face62) (.proved selector149 node149))

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 15 → Fin 81 := ![0,15,2,16,4,5,6,7,8,33,10,11,12,13,14]

theorem node151 : Proves ledger selector151 := by
  refine divide (g := {0,3,2,8}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 26) node140 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node141 (by decide +kernel)
  · exact take_child (i := 2) (t := 26) node142 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node150 (by decide +kernel)

def selector152 : Fin 15 → Fin 81 := ![0,30,2,16,4,5,6,7,8,25,10,11,12,13,14]

def test152 : PaidTree.Plan ledger 15 :=
  (.fork r12 7 1 (.proved selector132 node132) (.fork r11 8 9 (.fork r10 7 9 (.endCut face61) (.fork r2 3 5 (.endCut face62) (.proved selector139 node139))) (.proved selector151 node151)))

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 15 → Fin 81 := ![25,30,2,16,4,21,6,15,8,9,10,11,12,13,14]

def test153 : PaidTree.Plan ledger 15 :=
  (.endCut face51)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 15 → Fin 81 := ![25,30,2,16,4,5,6,15,8,21,10,11,12,13,14]

def test154 : PaidTree.Plan ledger 15 :=
  (.fork r9 0 8 (.endCut face222) (.endCut face225))

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 15 → Fin 81 := ![25,30,21,16,4,5,6,15,8,9,10,11,12,13,14]

def test155 : PaidTree.Plan ledger 15 :=
  (.endCut face116)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 15 → Fin 81 := ![25,30,2,16,4,5,6,15,8,9,10,11,12,13,14]

theorem node156 : Proves ledger selector156 := by
  refine divide (g := {5,9,2}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 21) node153 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node154 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node155 (by decide +kernel)

def selector157 : Fin 15 → Fin 81 := ![25,15,2,16,4,21,6,7,8,9,10,11,12,13,14]

def test157 : PaidTree.Plan ledger 15 :=
  (.fork r9 0 8 (.endCut face0) (.endCut face13))

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 15 → Fin 81 := ![25,15,2,16,4,5,6,7,8,21,10,11,12,13,14]

def test158 : PaidTree.Plan ledger 15 :=
  (.fork r9 0 8 (.endCut face212) (.fork r13 0 7 (.endCut face115) (.endCut face61)))

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 15 → Fin 81 := ![25,15,21,16,4,36,6,7,8,9,10,11,12,13,14]

def test159 : PaidTree.Plan ledger 15 :=
  (.endCut face72)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 15 → Fin 81 := ![25,15,21,16,4,5,6,7,8,36,10,11,12,13,14]

def test160 : PaidTree.Plan ledger 15 :=
  (.endCut face73)

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 15 → Fin 81 := ![25,15,36,16,4,5,6,7,8,9,10,11,12,13,14]

def test161 : PaidTree.Plan ledger 15 :=
  (.endCut face74)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 15 → Fin 81 := ![25,15,21,16,4,5,6,7,8,9,10,11,12,13,14]

theorem node162 : Proves ledger selector162 := by
  refine divide (g := {5,9,2}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 36) node159 (by decide +kernel)
  · exact take_child (i := 9) (t := 36) node160 (by decide +kernel)
  · exact take_child (i := 2) (t := 36) node161 (by decide +kernel)

def selector163 : Fin 15 → Fin 81 := ![25,15,2,16,4,5,6,7,8,9,10,11,12,13,14]

theorem node163 : Proves ledger selector163 := by
  refine divide (g := {5,9,2}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 21) node157 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node158 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node162 (by decide +kernel)

def selector164 : Fin 15 → Fin 81 := ![25,30,2,16,4,5,6,7,8,9,10,11,12,13,14]

def test164 : PaidTree.Plan ledger 15 :=
  (.fork r12 7 1 (.proved selector156 node156) (.proved selector163 node163))

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 15 → Fin 81 := ![0,30,2,16,4,5,6,7,8,9,10,11,12,13,14]

theorem node165 : Proves ledger selector165 := by
  refine divide (g := {5,9,0}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node128 (by decide +kernel)
  · exact take_child (i := 9) (t := 25) node152 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node164 (by decide +kernel)

def selector166 : Fin 15 → Fin 81 := ![15,30,2,3,4,42,6,19,8,9,16,11,12,13,14]

def test166 : PaidTree.Plan ledger 15 :=
  (.endCut face75)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 15 → Fin 81 := ![15,19,2,3,4,42,6,7,8,9,16,11,12,13,14]

def test167 : PaidTree.Plan ledger 15 :=
  (.endCut face76)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 15 → Fin 81 := ![15,30,2,3,4,42,6,7,8,9,19,11,12,13,14]

def test168 : PaidTree.Plan ledger 15 :=
  (.endCut face77)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 15 → Fin 81 := ![15,30,2,3,19,42,6,7,8,9,16,11,12,13,14]

def test169 : PaidTree.Plan ledger 15 :=
  (.endCut face78)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 15 → Fin 81 := ![15,30,2,3,4,42,6,7,8,9,16,11,12,13,14]

theorem node170 : Proves ledger selector170 := by
  refine divide (g := {7,1,10,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 19) node166 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node167 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node168 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node169 (by decide +kernel)

def selector171 : Fin 15 → Fin 81 := ![0,30,2,3,4,42,6,33,15,9,16,11,12,13,14]

def test171 : PaidTree.Plan ledger 15 :=
  (.endCut face79)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 15 → Fin 81 := ![0,30,2,3,4,42,6,7,15,9,33,11,12,13,14]

def test172 : PaidTree.Plan ledger 15 :=
  (.endCut face77)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 15 → Fin 81 := ![0,33,2,3,4,42,6,7,15,9,16,11,12,13,14]

def test173 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 15 → Fin 81 := ![0,30,2,3,4,42,6,7,15,9,16,11,12,13,14]

theorem node174 : Proves ledger selector174 := by
  refine divide (g := {7,10,1}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 33) node171 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node172 (by decide +kernel)
  · exact take_child (i := 1) (t := 33) node173 (by decide +kernel)

def selector175 : Fin 15 → Fin 81 := ![0,30,2,3,4,42,6,7,8,9,16,11,12,13,14]

def test175 : PaidTree.Plan ledger 15 :=
  (.fork r8 0 8 (.proved selector170 node170) (.proved selector174 node174))

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 15 → Fin 81 := ![15,38,46,3,4,5,6,7,35,42,16,11,12,13,14]

def test176 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 15 → Fin 81 := ![15,38,2,3,46,5,6,7,35,42,16,11,12,13,14]

def test177 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 15 → Fin 81 := ![15,38,2,46,4,5,6,7,35,42,16,11,12,13,14]

def test178 : PaidTree.Plan ledger 15 :=
  (.endCut face115)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 15 → Fin 81 := ![46,38,2,3,4,5,6,7,35,42,16,11,12,13,14]

def test179 : PaidTree.Plan ledger 15 :=
  (.endCut face86)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 15 → Fin 81 := ![15,38,2,3,4,5,6,7,35,46,16,11,12,13,14]

def test180 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 15 → Fin 81 := ![15,38,2,3,4,5,6,7,35,42,16,11,12,13,14]

theorem node181 : Proves ledger selector181 := by
  refine divide (g := {2,4,3,0,9}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 46) node176 (by decide +kernel)
  · exact take_child (i := 4) (t := 46) node177 (by decide +kernel)
  · exact take_child (i := 3) (t := 46) node178 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node179 (by decide +kernel)
  · exact take_child (i := 9) (t := 46) node180 (by decide +kernel)

def selector182 : Fin 15 → Fin 81 := ![15,30,2,3,4,5,6,31,8,41,16,11,12,13,14]

def test182 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 15 → Fin 81 := ![15,31,2,3,4,5,6,7,8,41,16,11,12,13,14]

def test183 : PaidTree.Plan ledger 15 :=
  (.fork r15 2 9 (.endCut face96) (.endCut face82))

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 15 → Fin 81 := ![15,30,2,31,4,5,6,47,8,41,16,11,12,13,14]

def test184 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 15 → Fin 81 := ![15,47,2,31,4,5,6,7,8,41,16,11,12,13,14]

def test185 : PaidTree.Plan ledger 15 :=
  (.endCut face90)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 15 → Fin 81 := ![15,30,2,47,4,5,6,7,8,41,16,11,12,13,14]

def test186 : PaidTree.Plan ledger 15 :=
  (.endCut face91)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 15 → Fin 81 := ![15,30,2,31,4,5,6,7,8,41,16,11,12,13,14]

theorem node187 : Proves ledger selector187 := by
  refine divide (g := {7,1,3}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 47) node184 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node185 (by decide +kernel)
  · exact take_child (i := 3) (t := 47) node186 (by decide +kernel)

def selector188 : Fin 15 → Fin 81 := ![15,30,2,3,4,5,6,7,8,41,16,11,12,13,14]

theorem node188 : Proves ledger selector188 := by
  refine divide (g := {7,1,3}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 31) node182 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node183 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node187 (by decide +kernel)

def selector189 : Fin 15 → Fin 81 := ![0,41,40,3,4,5,6,20,15,42,16,11,12,13,14]

def test189 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 15 → Fin 81 := ![0,41,2,3,40,5,6,20,15,42,16,11,12,13,14]

def test190 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 15 → Fin 81 := ![0,41,2,3,4,40,6,20,15,42,16,11,12,13,14]

def test191 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 15 → Fin 81 := ![0,41,2,3,4,5,6,20,15,40,16,11,12,13,14]

def test192 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 15 → Fin 81 := ![0,41,2,3,4,5,6,20,40,42,16,11,12,13,14]

def test193 : PaidTree.Plan ledger 15 :=
  (.fork r15 2 1 (.endCut face42) (.endCut face122))

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 15 → Fin 81 := ![0,41,2,3,4,5,6,20,15,42,16,11,12,13,14]

theorem node194 : Proves ledger selector194 := by
  refine divide (g := {2,4,5,9,8}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 40) node189 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node190 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node191 (by decide +kernel)
  · exact take_child (i := 9) (t := 40) node192 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node193 (by decide +kernel)

def selector195 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,20,15,42,16,11,12,13,14]

def test195 : PaidTree.Plan ledger 15 :=
  (.fork r17 9 1 (.endCut face158) (.proved selector194 node194))

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 15 → Fin 81 := ![0,30,20,3,4,5,6,7,15,42,16,11,12,13,14]

def test196 : PaidTree.Plan ledger 15 :=
  (.endCut face96)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 15 → Fin 81 := ![0,30,2,3,20,5,6,7,15,42,16,11,12,13,14]

def test197 : PaidTree.Plan ledger 15 :=
  (.endCut face97)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 15 → Fin 81 := ![0,20,40,3,4,5,6,7,15,42,16,11,12,13,14]

def test198 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 15 → Fin 81 := ![0,20,2,3,40,5,6,7,15,42,16,11,12,13,14]

def test199 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 15 → Fin 81 := ![0,20,45,3,4,5,6,7,15,42,40,11,12,13,14]

def test200 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 15 → Fin 81 := ![0,20,2,3,45,5,6,7,15,42,40,11,12,13,14]

def test201 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,7,15,45,40,11,12,13,14]

def test202 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,7,45,42,40,11,12,13,14]

def test203 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,7,15,42,40,11,12,13,14]

theorem node204 : Proves ledger selector204 := by
  refine divide (g := {2,4,9,8}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node200 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node201 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node202 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node203 (by decide +kernel)

def selector205 : Fin 15 → Fin 81 := ![40,20,45,3,4,5,6,7,15,42,34,11,12,13,14]

def test205 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 15 → Fin 81 := ![40,20,2,3,45,5,6,7,15,42,34,11,12,13,14]

def test206 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 15 → Fin 81 := ![40,20,2,3,4,5,6,7,15,45,34,11,12,13,14]

def test207 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 15 → Fin 81 := ![40,20,2,3,4,5,6,7,45,42,34,11,12,13,14]

def test208 : PaidTree.Plan ledger 15 :=
  (.endCut face86)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 15 → Fin 81 := ![40,20,2,3,4,5,6,7,15,42,34,11,12,13,14]

theorem node209 : Proves ledger selector209 := by
  refine divide (g := {2,4,9,8}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node205 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node206 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node207 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node208 (by decide +kernel)

def selector210 : Fin 15 → Fin 81 := ![40,20,2,3,4,5,6,7,15,42,16,11,12,13,14]

def test210 : PaidTree.Plan ledger 15 :=
  (.fork r18 3 10 (.endCut face100) (.proved selector209 node209))

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 15 → Fin 81 := ![0,20,37,3,4,5,6,40,15,42,16,11,12,13,14]

def test211 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 15 → Fin 81 := ![0,20,2,3,37,5,6,40,15,42,16,11,12,13,14]

def test212 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 15 → Fin 81 := ![0,20,2,3,4,37,6,40,15,42,16,11,12,13,14]

def test213 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,40,15,37,16,11,12,13,14]

def test214 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,40,37,42,16,11,12,13,14]

def test215 : PaidTree.Plan ledger 15 :=
  (.endCut face122)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 15 → Fin 81 := ![0,20,2,37,4,5,6,40,15,42,16,11,12,13,14]

def test216 : PaidTree.Plan ledger 15 :=
  (.endCut face61)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,40,15,42,16,11,12,13,14]

theorem node217 : Proves ledger selector217 := by
  refine divide (g := {2,4,5,9,8,3}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 37) node211 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node212 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node213 (by decide +kernel)
  · exact take_child (i := 9) (t := 37) node214 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node215 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node216 (by decide +kernel)

def selector218 : Fin 15 → Fin 81 := ![0,20,2,3,4,40,6,7,15,42,16,11,12,13,14]

def test218 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 15 → Fin 81 := ![0,20,27,3,4,5,6,7,40,42,16,11,12,13,14]

def test219 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 15 → Fin 81 := ![0,20,2,3,27,5,6,7,40,42,16,11,12,13,14]

def test220 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,7,40,42,27,11,12,13,14]

def test221 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 15 → Fin 81 := ![27,20,2,3,4,5,6,7,40,42,16,11,12,13,14]

def test222 : PaidTree.Plan ledger 15 :=
  (.endCut face86)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,27,40,42,16,11,12,13,14]

def test223 : PaidTree.Plan ledger 15 :=
  (.endCut face122)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 15 → Fin 81 := ![0,20,2,3,4,27,6,7,40,42,16,11,12,13,14]

def test224 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,27,7,40,42,16,11,12,13,14]

def test225 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,7,40,42,16,11,12,13,14]

theorem node226 : Proves ledger selector226 := by
  refine divide (g := {2,4,10,0,7,5,6}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 27) node219 (by decide +kernel)
  · exact take_child (i := 4) (t := 27) node220 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node221 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node222 (by decide +kernel)
  · exact take_child (i := 7) (t := 27) node223 (by decide +kernel)
  · exact take_child (i := 5) (t := 27) node224 (by decide +kernel)
  · exact take_child (i := 6) (t := 27) node225 (by decide +kernel)

def selector227 : Fin 15 → Fin 81 := ![0,20,2,3,4,5,6,7,15,42,16,11,12,13,14]

theorem node227 : Proves ledger selector227 := by
  refine divide (g := {2,4,10,0,7,5,8}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 40) node198 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node199 (by decide +kernel)
  · exact take_child (i := 10) (t := 40) node204 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node210 (by decide +kernel)
  · exact take_child (i := 7) (t := 40) node217 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node218 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node226 (by decide +kernel)

def selector228 : Fin 15 → Fin 81 := ![0,38,46,3,4,5,6,48,15,42,20,11,12,13,14]

def test228 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 15 → Fin 81 := ![0,38,2,3,46,5,6,48,15,42,20,11,12,13,14]

def test229 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 15 → Fin 81 := ![0,38,2,3,4,5,6,48,15,46,20,11,12,13,14]

def test230 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 15 → Fin 81 := ![0,38,2,46,4,5,6,48,15,42,20,11,12,13,14]

def test231 : PaidTree.Plan ledger 15 :=
  (.endCut face61)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 15 → Fin 81 := ![0,38,2,3,4,5,6,48,46,42,20,11,12,13,14]

def test232 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 15 → Fin 81 := ![0,38,2,3,4,5,6,48,15,42,20,11,12,13,14]

theorem node233 : Proves ledger selector233 := by
  refine divide (g := {2,4,9,3,8}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 46) node228 (by decide +kernel)
  · exact take_child (i := 4) (t := 46) node229 (by decide +kernel)
  · exact take_child (i := 9) (t := 46) node230 (by decide +kernel)
  · exact take_child (i := 3) (t := 46) node231 (by decide +kernel)
  · exact take_child (i := 8) (t := 46) node232 (by decide +kernel)

def selector234 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,32,15,42,20,11,12,13,14]

def test234 : PaidTree.Plan ledger 15 :=
  (.fork r17 9 1 (.endCut face158) (.fork r19 9 7 (.endCut face249) (.fork r15 2 1 (.endCut face42) (.proved selector233 node233))))

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 15 → Fin 81 := ![0,48,46,3,4,5,6,7,15,42,20,11,12,13,14]

def test235 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 15 → Fin 81 := ![0,48,2,3,46,5,6,7,15,42,20,11,12,13,14]

def test236 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 15 → Fin 81 := ![0,48,2,3,4,5,6,7,15,46,20,11,12,13,14]

def test237 : PaidTree.Plan ledger 15 :=
  (.endCut face98)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 15 → Fin 81 := ![0,48,2,46,4,5,6,7,15,42,20,11,12,13,14]

def test238 : PaidTree.Plan ledger 15 :=
  (.endCut face275)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 15 → Fin 81 := ![0,48,2,3,4,5,6,7,46,42,20,11,12,13,14]

def test239 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 15 → Fin 81 := ![0,48,2,3,4,5,6,7,15,42,20,11,12,13,14]

theorem node240 : Proves ledger selector240 := by
  refine divide (g := {2,4,9,3,8}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 46) node235 (by decide +kernel)
  · exact take_child (i := 4) (t := 46) node236 (by decide +kernel)
  · exact take_child (i := 9) (t := 46) node237 (by decide +kernel)
  · exact take_child (i := 3) (t := 46) node238 (by decide +kernel)
  · exact take_child (i := 8) (t := 46) node239 (by decide +kernel)

def selector241 : Fin 15 → Fin 81 := ![0,32,2,3,4,5,6,7,15,42,20,11,12,13,14]

def test241 : PaidTree.Plan ledger 15 :=
  (.fork r19 9 1 (.endCut face98) (.proved selector240 node240))

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 15 → Fin 81 := ![0,30,32,3,4,5,6,7,15,42,20,11,12,13,14]

def test242 : PaidTree.Plan ledger 15 :=
  (.endCut face111)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,7,15,42,20,11,12,13,14]

theorem node243 : Proves ledger selector243 := by
  refine divide (g := {7,1,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node234 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node241 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node242 (by decide +kernel)

def selector244 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,7,15,42,16,11,12,13,14]

theorem node244 : Proves ledger selector244 := by
  refine divide (g := {7,2,4,1,10}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 20) node195 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node196 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node197 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node227 (by decide +kernel)
  · exact take_child (i := 10) (t := 20) node243 (by decide +kernel)

def selector245 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,7,8,42,16,11,12,13,14]

def test245 : PaidTree.Plan ledger 15 :=
  (.fork r8 0 8 (.fork r16 1 9 (.fork r15 2 1 (.endCut face96) (.fork r14 9 8 (.endCut face82) (.proved selector181 node181))) (.proved selector188 node188)) (.proved selector244 node244))

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 15 → Fin 81 := ![42,41,37,3,4,5,6,15,35,44,16,11,12,13,14]

def test246 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 15 → Fin 81 := ![42,41,2,3,37,5,6,15,35,44,16,11,12,13,14]

def test247 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 15 → Fin 81 := ![37,41,2,3,4,5,6,15,35,44,16,11,12,13,14]

def test248 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 15 → Fin 81 := ![42,41,2,37,4,5,6,15,35,44,16,11,12,13,14]

def test249 : PaidTree.Plan ledger 15 :=
  (.endCut face115)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 15 → Fin 81 := ![42,41,2,3,4,37,6,15,35,44,16,11,12,13,14]

def test250 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 15 → Fin 81 := ![42,41,2,3,4,5,6,37,35,44,16,11,12,13,14]

def test251 : PaidTree.Plan ledger 15 :=
  (.fork r15 2 1 (.endCut face42) (.endCut face86))

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 15 → Fin 81 := ![42,41,2,3,4,5,6,15,35,44,16,11,12,13,14]

theorem node252 : Proves ledger selector252 := by
  refine divide (g := {2,4,0,3,5,7}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 37) node246 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node247 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node248 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node249 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node250 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node251 (by decide +kernel)

def selector253 : Fin 15 → Fin 81 := ![49,30,2,3,4,21,6,15,8,9,16,11,12,13,14]

def test253 : PaidTree.Plan ledger 15 :=
  (.endCut face75)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 15 → Fin 81 := ![49,30,21,3,4,5,6,15,8,9,16,11,12,13,14]

def test254 : PaidTree.Plan ledger 15 :=
  (.endCut face116)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 15 → Fin 81 := ![49,30,2,3,4,5,6,15,8,21,16,11,12,13,14]

def test255 : PaidTree.Plan ledger 15 :=
  (.fork r20 5 0 (.endCut face75) (.endCut face113))

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 15 → Fin 81 := ![49,30,2,3,4,5,6,15,8,9,16,11,12,13,14]

theorem node256 : Proves ledger selector256 := by
  refine divide (g := {5,2,9}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 21) node253 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node254 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node255 (by decide +kernel)

def selector257 : Fin 15 → Fin 81 := ![42,15,2,3,4,18,6,7,8,9,16,11,12,13,14]

def test257 : PaidTree.Plan ledger 15 :=
  (.endCut face76)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 15 → Fin 81 := ![42,15,46,3,4,5,6,7,35,18,16,11,12,13,14]

def test258 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 15 → Fin 81 := ![42,15,2,3,46,5,6,7,35,18,16,11,12,13,14]

def test259 : PaidTree.Plan ledger 15 :=
  (.endCut face118)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 15 → Fin 81 := ![42,15,2,46,4,5,6,7,35,18,16,11,12,13,14]

def test260 : PaidTree.Plan ledger 15 :=
  (.endCut face115)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 15 → Fin 81 := ![42,46,2,3,4,5,6,7,35,18,16,11,12,13,14]

def test261 : PaidTree.Plan ledger 15 :=
  (.endCut face86)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 15 → Fin 81 := ![46,15,2,3,4,5,6,7,35,18,16,11,12,13,14]

def test262 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 15 → Fin 81 := ![42,15,2,3,4,5,6,7,35,18,16,11,12,13,14]

theorem node263 : Proves ledger selector263 := by
  refine divide (g := {2,4,3,1,0}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 46) node258 (by decide +kernel)
  · exact take_child (i := 4) (t := 46) node259 (by decide +kernel)
  · exact take_child (i := 3) (t := 46) node260 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node261 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node262 (by decide +kernel)

def selector264 : Fin 15 → Fin 81 := ![42,15,2,3,4,5,6,7,8,18,16,11,12,13,14]

def test264 : PaidTree.Plan ledger 15 :=
  (.fork r14 0 8 (.endCut face82) (.proved selector263 node263))

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 15 → Fin 81 := ![42,15,2,3,18,5,6,7,8,9,16,11,12,13,14]

def test265 : PaidTree.Plan ledger 15 :=
  (.endCut face118)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 15 → Fin 81 := ![42,15,2,3,4,5,6,7,8,9,16,11,12,13,14]

theorem node266 : Proves ledger selector266 := by
  refine divide (g := {5,9,4}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node257 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node264 (by decide +kernel)
  · exact take_child (i := 4) (t := 18) node265 (by decide +kernel)

def selector267 : Fin 15 → Fin 81 := ![42,30,2,3,4,5,6,7,8,9,16,11,12,13,14]

def test267 : PaidTree.Plan ledger 15 :=
  (.fork r12 7 1 (.fork r21 9 0 (.fork r17 0 1 (.fork r20 5 9 (.endCut face75) (.endCut face113)) (.fork r14 0 8 (.fork r20 5 9 (.endCut face75) (.endCut face113)) (.fork r20 5 9 (.endCut face263) (.proved selector252 node252)))) (.proved selector256 node256)) (.proved selector266 node266))

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 15 → Fin 81 := ![15,30,2,3,4,43,6,35,8,49,16,11,12,13,14]

def test268 : PaidTree.Plan ledger 15 :=
  (.endCut face75)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 15 → Fin 81 := ![15,30,43,3,4,5,6,35,8,49,16,11,12,13,14]

def test269 : PaidTree.Plan ledger 15 :=
  (.endCut face96)

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 15 → Fin 81 := ![15,30,2,3,43,5,6,35,8,49,16,11,12,13,14]

def test270 : PaidTree.Plan ledger 15 :=
  (.endCut face223)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 15 → Fin 81 := ![15,30,2,3,4,5,6,35,8,43,16,11,12,13,14]

def test271 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
