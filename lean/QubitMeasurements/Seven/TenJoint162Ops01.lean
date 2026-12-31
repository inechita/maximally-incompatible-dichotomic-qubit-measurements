import QubitMeasurements.Seven.TenJoint162Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector138 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,50,19,39,20,11,12,13,14,15,16,17,18]

def test138 : PaidTree.Plan ledger 19 :=
  (.endCut face48)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,39,50,19,9,20,11,12,13,14,15,16,17,18]

def test139 : PaidTree.Plan ledger 19 :=
  (.endCut face50)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,50,19,9,20,11,12,13,14,15,16,17,18]

theorem node140 : Proves ledger selector140 := by
  refine divide (g := {2,9,6}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node137 (by decide +kernel)
  · exact take_child (i := 9) (t := 39) node138 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node139 (by decide +kernel)

def selector141 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,7,19,9,20,11,12,13,14,15,16,17,18]

theorem node141 : Proves ledger selector141 := by
  refine divide (g := {2,9,7}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node132 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node136 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node140 (by decide +kernel)

def selector142 : Fin 19 → Fin 89 := ![47,19,50,2,3,4,5,7,8,9,20,11,12,13,14,15,16,17,18]

def test142 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 19 → Fin 89 := ![47,19,33,2,3,4,5,7,8,50,20,11,12,13,14,15,16,17,18]

def test143 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,5,33,8,50,20,11,12,13,14,15,16,17,18]

def test144 : PaidTree.Plan ledger 19 :=
  (.fork r13 12 2 (.endCut face51) (.endCut face35))

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,33,7,8,50,20,11,12,13,14,15,16,17,18]

def test145 : PaidTree.Plan ledger 19 :=
  (.endCut face49)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,5,7,8,50,20,11,12,13,14,15,16,17,18]

theorem node146 : Proves ledger selector146 := by
  refine divide (g := {2,7,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 33) node143 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node144 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node145 (by decide +kernel)

def selector147 : Fin 19 → Fin 89 := ![47,19,39,2,3,4,5,50,8,9,20,11,44,13,14,15,16,17,18]

def test147 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,5,50,8,39,20,11,44,13,14,15,16,17,18]

def test148 : PaidTree.Plan ledger 19 :=
  (.endCut face51)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 19 → Fin 89 := ![47,19,41,2,3,4,39,50,8,9,20,11,44,13,14,15,16,17,18]

def test149 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,39,50,8,41,20,11,44,13,14,15,16,17,18]

def test150 : PaidTree.Plan ledger 19 :=
  (.endCut face51)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 19 → Fin 89 := ![47,19,51,2,41,4,39,50,8,9,20,11,44,13,14,15,16,17,18]

def test151 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 19 → Fin 89 := ![47,19,1,2,41,4,39,50,8,51,20,11,44,13,14,15,16,17,18]

def test152 : PaidTree.Plan ledger 19 :=
  (.endCut face51)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 19 → Fin 89 := ![47,19,1,2,41,4,51,50,8,9,20,11,44,13,14,15,16,17,18]

def test153 : PaidTree.Plan ledger 19 :=
  (.endCut face52)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 19 → Fin 89 := ![47,19,1,2,41,4,39,50,8,9,20,11,44,13,14,15,16,17,18]

theorem node154 : Proves ledger selector154 := by
  refine divide (g := {2,9,6}) (t := 51) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 51) node151 (by decide +kernel)
  · exact take_child (i := 9) (t := 51) node152 (by decide +kernel)
  · exact take_child (i := 6) (t := 51) node153 (by decide +kernel)

def selector155 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,39,50,8,9,20,11,44,13,14,15,16,17,18]

theorem node155 : Proves ledger selector155 := by
  refine divide (g := {2,9,4}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 41) node149 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node150 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node154 (by decide +kernel)

def selector156 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,5,50,8,9,20,11,44,13,14,15,16,17,18]

theorem node156 : Proves ledger selector156 := by
  refine divide (g := {2,9,6}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node147 (by decide +kernel)
  · exact take_child (i := 9) (t := 39) node148 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node155 (by decide +kernel)

def selector157 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,5,50,8,9,20,11,12,13,14,15,16,17,18]

def test157 : PaidTree.Plan ledger 19 :=
  (.fork r13 12 2 (.proved selector156 node156) (.endCut face35))

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 19 → Fin 89 := ![47,19,1,2,3,4,5,7,8,9,20,11,12,13,14,15,16,17,18]

theorem node158 : Proves ledger selector158 := by
  refine divide (g := {2,9,7}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node142 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node146 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node157 (by decide +kernel)

def selector159 : Fin 19 → Fin 89 := ![20,0,50,2,3,4,5,7,19,9,10,11,12,13,14,15,16,17,18]

def test159 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 19 → Fin 89 := ![20,0,33,2,3,4,5,7,19,50,10,11,12,13,14,15,16,17,18]

def test160 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,33,7,19,50,10,11,12,13,14,15,16,17,18]

def test161 : PaidTree.Plan ledger 19 :=
  (.endCut face10)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,5,33,19,50,10,11,12,13,14,15,16,17,18]

def test162 : PaidTree.Plan ledger 19 :=
  (.endCut face11)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,5,7,19,50,10,11,12,13,14,15,16,17,18]

theorem node163 : Proves ledger selector163 := by
  refine divide (g := {2,6,7}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 33) node160 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node161 (by decide +kernel)
  · exact take_child (i := 7) (t := 33) node162 (by decide +kernel)

def selector164 : Fin 19 → Fin 89 := ![20,0,39,2,3,4,5,50,19,9,10,11,12,13,14,15,16,17,18]

def test164 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,5,50,19,39,10,11,12,13,14,15,16,17,18]

def test165 : PaidTree.Plan ledger 19 :=
  (.endCut face11)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 19 → Fin 89 := ![20,0,41,2,3,4,39,50,19,9,10,11,12,13,14,15,16,17,18]

def test166 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,39,50,19,41,10,11,12,13,14,15,16,17,18]

def test167 : PaidTree.Plan ledger 19 :=
  (.endCut face11)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 19 → Fin 89 := ![20,0,51,2,41,4,39,50,19,9,10,11,12,13,14,15,16,17,18]

def test168 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 19 → Fin 89 := ![20,0,1,2,41,4,39,50,19,51,10,11,12,13,14,15,16,17,18]

def test169 : PaidTree.Plan ledger 19 :=
  (.endCut face11)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 19 → Fin 89 := ![20,0,1,2,41,4,51,50,19,9,10,11,12,13,14,15,16,17,18]

def test170 : PaidTree.Plan ledger 19 :=
  (.endCut face53)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 19 → Fin 89 := ![20,0,1,2,41,4,39,50,19,9,10,11,12,13,14,15,16,17,18]

theorem node171 : Proves ledger selector171 := by
  refine divide (g := {2,9,6}) (t := 51) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 51) node168 (by decide +kernel)
  · exact take_child (i := 9) (t := 51) node169 (by decide +kernel)
  · exact take_child (i := 6) (t := 51) node170 (by decide +kernel)

def selector172 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,39,50,19,9,10,11,12,13,14,15,16,17,18]

theorem node172 : Proves ledger selector172 := by
  refine divide (g := {2,9,4}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 41) node166 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node167 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node171 (by decide +kernel)

def selector173 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,5,50,19,9,10,11,12,13,14,15,16,17,18]

theorem node173 : Proves ledger selector173 := by
  refine divide (g := {2,9,6}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node164 (by decide +kernel)
  · exact take_child (i := 9) (t := 39) node165 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node172 (by decide +kernel)

def selector174 : Fin 19 → Fin 89 := ![20,0,1,2,3,4,5,7,19,9,10,11,12,13,14,15,16,17,18]

theorem node174 : Proves ledger selector174 := by
  refine divide (g := {2,9,7}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node159 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node163 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node173 (by decide +kernel)

def selector175 : Fin 19 → Fin 89 := ![20,19,50,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18]

def test175 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 19 → Fin 89 := ![20,19,1,2,3,4,5,7,8,50,10,11,12,13,14,15,16,17,18]

def test176 : PaidTree.Plan ledger 19 :=
  (.endCut face54)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 19 → Fin 89 := ![20,19,1,2,3,4,5,50,8,41,10,11,12,13,14,15,16,17,18]

def test177 : PaidTree.Plan ledger 19 :=
  (.endCut face54)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 19 → Fin 89 := ![20,19,41,2,3,4,5,50,8,9,10,11,12,13,14,15,16,17,18]

def test178 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 19 → Fin 89 := ![20,19,1,2,41,4,5,50,8,39,10,11,12,13,14,15,16,17,18]

def test179 : PaidTree.Plan ledger 19 :=
  (.endCut face54)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 19 → Fin 89 := ![20,19,39,2,41,4,5,50,8,9,10,11,12,13,14,15,16,17,18]

def test180 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 19 → Fin 89 := ![20,19,51,2,41,4,39,50,8,9,10,11,12,13,14,15,16,17,18]

def test181 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 19 → Fin 89 := ![20,19,1,2,41,4,39,50,8,51,10,11,12,13,14,15,16,17,18]

def test182 : PaidTree.Plan ledger 19 :=
  (.endCut face54)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 19 → Fin 89 := ![20,19,1,2,41,4,51,50,8,9,10,11,12,13,14,15,16,17,18]

def test183 : PaidTree.Plan ledger 19 :=
  (.endCut face52)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 19 → Fin 89 := ![20,19,1,2,41,4,39,50,8,9,10,11,12,13,14,15,16,17,18]

theorem node184 : Proves ledger selector184 := by
  refine divide (g := {2,9,6}) (t := 51) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 51) node181 (by decide +kernel)
  · exact take_child (i := 9) (t := 51) node182 (by decide +kernel)
  · exact take_child (i := 6) (t := 51) node183 (by decide +kernel)

def selector185 : Fin 19 → Fin 89 := ![20,19,1,2,41,4,5,50,8,9,10,11,12,13,14,15,16,17,18]

theorem node185 : Proves ledger selector185 := by
  refine divide (g := {9,2,6}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 39) node179 (by decide +kernel)
  · exact take_child (i := 2) (t := 39) node180 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node184 (by decide +kernel)

def selector186 : Fin 19 → Fin 89 := ![20,19,1,2,3,4,5,50,8,9,10,11,12,13,14,15,16,17,18]

theorem node186 : Proves ledger selector186 := by
  refine divide (g := {9,2,4}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 41) node177 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node178 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node185 (by decide +kernel)

def selector187 : Fin 19 → Fin 89 := ![20,19,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18]

theorem node187 : Proves ledger selector187 := by
  refine divide (g := {2,9,7}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 50) node175 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node176 (by decide +kernel)
  · exact take_child (i := 7) (t := 50) node186 (by decide +kernel)

def selector188 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18]

def test188 : PaidTree.Plan ledger 19 :=
  (.fork r18 10 0 (.fork r3 8 1 (.proved selector141 node141) (.proved selector158 node158)) (.fork r3 8 1 (.proved selector174 node174) (.proved selector187 node187)))

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,7,67,65,11,12,13,14,15,16,17,18]

def test189 : PaidTree.Plan ledger 19 :=
  (.endCut face71)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,67,6,7,20,65,11,12,13,14,15,16,17,18]

def test190 : PaidTree.Plan ledger 19 :=
  (.endCut face57)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,67,20,65,11,12,13,14,15,16,17,18]

def test191 : PaidTree.Plan ledger 19 :=
  (.endCut face55)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 19 → Fin 89 := ![47,0,19,2,67,4,5,6,7,20,65,11,12,13,14,15,16,17,18]

def test192 : PaidTree.Plan ledger 19 :=
  (.endCut face43)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,7,20,65,11,12,13,14,15,16,17,18]

theorem node193 : Proves ledger selector193 := by
  refine divide (g := {9,6,8,4}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 67) node189 (by decide +kernel)
  · exact take_child (i := 6) (t := 67) node190 (by decide +kernel)
  · exact take_child (i := 8) (t := 67) node191 (by decide +kernel)
  · exact take_child (i := 4) (t := 67) node192 (by decide +kernel)

def selector194 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,6,7,20,39,11,12,13,14,15,16,17,18]

def test194 : PaidTree.Plan ledger 19 :=
  (.fork r19 8 2 (.endCut face55) (.fork r20 10 8 (.proved selector193 node193) (.endCut face55)))

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 19 → Fin 89 := ![66,0,1,2,52,4,5,6,19,20,10,11,12,13,14,15,16,17,18]

def test195 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 19 → Fin 89 := ![66,0,1,2,3,4,52,6,19,20,10,11,12,13,14,15,16,17,18]

def test196 : PaidTree.Plan ledger 19 :=
  (.endCut face62)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 19 → Fin 89 := ![66,0,1,52,3,4,5,6,19,20,10,11,12,13,14,15,16,17,18]

def test197 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 19 → Fin 89 := ![66,0,1,2,3,4,5,6,19,52,10,11,12,13,14,15,16,17,18]

def test198 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 3 (.endCut face8) (.endCut face63))

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 19 → Fin 89 := ![66,0,1,2,3,4,5,6,19,20,10,11,12,13,14,15,16,17,18]

theorem node199 : Proves ledger selector199 := by
  refine divide (g := {4,6,3,9}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 52) node195 (by decide +kernel)
  · exact take_child (i := 6) (t := 52) node196 (by decide +kernel)
  · exact take_child (i := 3) (t := 52) node197 (by decide +kernel)
  · exact take_child (i := 9) (t := 52) node198 (by decide +kernel)

def selector200 : Fin 19 → Fin 89 := ![39,0,19,2,61,4,5,6,65,20,10,11,12,13,14,15,16,17,18]

def test200 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 19 → Fin 89 := ![39,0,19,2,3,4,5,61,65,20,10,11,12,13,14,15,16,17,18]

def test201 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 19 → Fin 89 := ![39,0,19,61,3,4,5,6,65,20,10,11,12,13,14,15,16,17,18]

def test202 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 19 → Fin 89 := ![39,0,19,52,3,4,5,6,65,61,10,11,12,13,14,15,16,17,18]

def test203 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 19 → Fin 89 := ![52,0,19,2,3,4,5,6,65,61,10,11,12,13,14,15,16,17,18]

def test204 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 3 (.endCut face8) (.endCut face63))

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 19 → Fin 89 := ![39,0,19,2,52,4,5,6,65,61,10,11,12,13,14,15,16,17,18]

def test205 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 19 → Fin 89 := ![39,0,19,2,3,4,5,6,65,61,10,11,12,13,14,15,16,17,18]

theorem node206 : Proves ledger selector206 := by
  refine divide (g := {3,0,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 52) node203 (by decide +kernel)
  · exact take_child (i := 0) (t := 52) node204 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node205 (by decide +kernel)

def selector207 : Fin 19 → Fin 89 := ![39,0,19,2,3,4,5,6,65,20,10,11,12,13,14,15,16,17,18]

theorem node207 : Proves ledger selector207 := by
  refine divide (g := {4,7,3,9}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node200 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node201 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node202 (by decide +kernel)
  · exact take_child (i := 9) (t := 61) node206 (by decide +kernel)

def selector208 : Fin 19 → Fin 89 := ![65,0,19,2,3,4,5,6,7,67,10,11,12,13,14,15,16,17,18]

def test208 : PaidTree.Plan ledger 19 :=
  (.endCut face105)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 19 → Fin 89 := ![65,0,19,2,3,4,67,6,7,20,10,11,12,13,14,15,16,17,18]

def test209 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 19 → Fin 89 := ![65,0,19,2,61,4,5,6,67,20,10,11,12,13,14,15,16,17,18]

def test210 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 19 → Fin 89 := ![65,0,19,2,3,4,5,61,67,20,10,11,12,13,14,15,16,17,18]

def test211 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 19 → Fin 89 := ![65,0,19,61,3,4,5,6,67,20,10,11,12,13,14,15,16,17,18]

def test212 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 19 → Fin 89 := ![65,0,19,2,3,4,5,6,67,61,10,11,12,13,14,15,16,17,18]

def test213 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 3 (.endCut face8) (.endCut face63))

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 19 → Fin 89 := ![65,0,19,2,3,4,5,6,67,20,10,11,12,13,14,15,16,17,18]

theorem node214 : Proves ledger selector214 := by
  refine divide (g := {4,7,3,9}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node210 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node211 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node212 (by decide +kernel)
  · exact take_child (i := 9) (t := 61) node213 (by decide +kernel)

def selector215 : Fin 19 → Fin 89 := ![65,0,19,2,67,4,5,6,7,20,10,11,12,13,14,15,16,17,18]

def test215 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 19 → Fin 89 := ![65,0,19,2,3,4,5,6,7,20,10,11,12,13,14,15,16,17,18]

theorem node216 : Proves ledger selector216 := by
  refine divide (g := {9,6,8,4}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 67) node208 (by decide +kernel)
  · exact take_child (i := 6) (t := 67) node209 (by decide +kernel)
  · exact take_child (i := 8) (t := 67) node214 (by decide +kernel)
  · exact take_child (i := 4) (t := 67) node215 (by decide +kernel)

def selector217 : Fin 19 → Fin 89 := ![39,0,1,2,3,4,5,6,7,20,10,11,12,13,14,15,16,17,18]

def test217 : PaidTree.Plan ledger 19 :=
  (.fork r19 8 2 (.fork r24 1 0 (.fork r23 7 1 (.fork r21 7 2 (.endCut face11) (.endCut face64)) (.fork r1 10 9 (.endCut face59) (.fork r22 10 0 (.endCut face59) (.endCut face60)))) (.proved selector199 node199)) (.fork r25 8 0 (.proved selector207 node207) (.proved selector216 node216)))

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,39,6,7,20,45,11,12,13,14,15,16,17,18]

def test218 : PaidTree.Plan ledger 19 :=
  (.fork r25 8 6 (.endCut face55) (.fork r19 8 2 (.endCut face55) (.endCut face57)))

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 19 → Fin 89 := ![47,0,1,45,3,4,39,6,65,20,62,11,12,13,14,15,16,17,18]

def test219 : PaidTree.Plan ledger 19 :=
  (.endCut face55)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 19 → Fin 89 := ![62,0,1,45,3,4,39,6,65,20,10,11,12,13,14,15,16,17,18]

def test220 : PaidTree.Plan ledger 19 :=
  (.endCut face65)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 19 → Fin 89 := ![53,0,1,62,3,4,39,6,65,20,10,11,69,13,14,15,16,17,18]

def test221 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 19 → Fin 89 := ![47,0,1,62,3,4,39,6,65,20,53,11,69,13,14,15,16,17,18]

def test222 : PaidTree.Plan ledger 19 :=
  (.endCut face55)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 19 → Fin 89 := ![47,0,1,62,3,4,39,53,65,20,10,11,69,13,14,15,16,17,18]

def test223 : PaidTree.Plan ledger 19 :=
  (.endCut face66)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 19 → Fin 89 := ![47,0,1,62,3,4,39,6,65,20,10,11,69,13,14,15,16,17,18]

theorem node224 : Proves ledger selector224 := by
  refine divide (g := {0,10,7}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 53) node221 (by decide +kernel)
  · exact take_child (i := 10) (t := 53) node222 (by decide +kernel)
  · exact take_child (i := 7) (t := 53) node223 (by decide +kernel)

def selector225 : Fin 19 → Fin 89 := ![47,0,1,62,3,4,39,6,65,20,10,11,12,13,14,15,16,17,18]

def test225 : PaidTree.Plan ledger 19 :=
  (.fork r26 12 6 (.proved selector224 node224) (.endCut face67))

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 19 → Fin 89 := ![47,0,1,45,3,4,39,6,65,20,10,11,12,13,14,15,16,17,18]

theorem node226 : Proves ledger selector226 := by
  refine divide (g := {10,0,3}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 62) node219 (by decide +kernel)
  · exact take_child (i := 0) (t := 62) node220 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node225 (by decide +kernel)

def selector227 : Fin 19 → Fin 89 := ![47,0,31,45,3,4,65,6,7,20,62,11,12,13,14,15,16,17,18]

def test227 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 19 → Fin 89 := ![62,0,31,45,3,4,65,6,7,20,10,11,12,13,14,15,16,17,18]

def test228 : PaidTree.Plan ledger 19 :=
  (.endCut face6)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 19 → Fin 89 := ![47,0,31,62,3,4,65,6,7,20,10,11,12,13,14,15,16,17,18]

def test229 : PaidTree.Plan ledger 19 :=
  (.endCut face67)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 19 → Fin 89 := ![47,0,31,45,3,4,65,6,7,20,10,11,12,13,14,15,16,17,18]

theorem node230 : Proves ledger selector230 := by
  refine divide (g := {10,0,3}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 62) node227 (by decide +kernel)
  · exact take_child (i := 0) (t := 62) node228 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node229 (by decide +kernel)

def selector231 : Fin 19 → Fin 89 := ![47,0,1,45,3,4,39,6,7,20,10,11,12,13,14,15,16,17,18]

def test231 : PaidTree.Plan ledger 19 :=
  (.fork r25 8 6 (.proved selector226 node226) (.fork r28 6 2 (.fork r27 12 3 (.endCut face68) (.endCut face67)) (.proved selector230 node230)))

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 19 → Fin 89 := ![45,0,1,52,3,4,39,6,65,20,10,11,12,13,14,15,16,17,18]

def test232 : PaidTree.Plan ledger 19 :=
  (.fork r30 3 1 (.endCut face65) (.fork r29 3 1 (.endCut face65) (.endCut face12)))

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 19 → Fin 89 := ![45,0,1,2,3,4,52,6,65,20,10,11,12,13,14,15,16,17,18]

def test233 : PaidTree.Plan ledger 19 :=
  (.endCut face62)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 19 → Fin 89 := ![45,0,1,2,52,4,39,6,65,20,10,11,12,13,14,15,16,17,18]

def test234 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 19 → Fin 89 := ![45,0,1,2,3,4,39,6,65,20,10,11,12,13,14,15,16,17,18]

theorem node235 : Proves ledger selector235 := by
  refine divide (g := {3,6,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 52) node232 (by decide +kernel)
  · exact take_child (i := 6) (t := 52) node233 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node234 (by decide +kernel)

def selector236 : Fin 19 → Fin 89 := ![45,0,1,2,3,4,39,6,7,20,10,11,12,13,14,15,16,17,18]

def test236 : PaidTree.Plan ledger 19 :=
  (.fork r25 8 6 (.proved selector235 node235) (.fork r19 8 2 (.endCut face62) (.endCut face98)))

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 19 → Fin 89 := ![47,0,1,2,45,4,39,6,19,20,62,11,12,13,14,15,16,17,18]

def test237 : PaidTree.Plan ledger 19 :=
  (.endCut face55)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 19 → Fin 89 := ![62,0,1,2,45,4,39,6,19,20,10,11,12,13,14,15,16,17,18]

def test238 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 19 → Fin 89 := ![47,0,1,2,62,4,39,6,19,20,10,11,12,13,14,15,16,17,18]

def test239 : PaidTree.Plan ledger 19 :=
  (.endCut face44)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 19 → Fin 89 := ![47,0,1,2,45,4,39,6,19,20,10,11,12,13,14,15,16,17,18]

theorem node240 : Proves ledger selector240 := by
  refine divide (g := {10,0,4}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 62) node237 (by decide +kernel)
  · exact take_child (i := 0) (t := 62) node238 (by decide +kernel)
  · exact take_child (i := 4) (t := 62) node239 (by decide +kernel)

def selector241 : Fin 19 → Fin 89 := ![47,0,1,2,45,4,39,6,7,20,10,11,12,13,14,15,16,17,18]

def test241 : PaidTree.Plan ledger 19 :=
  (.fork r19 8 2 (.proved selector240 node240) (.endCut face70))

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,39,6,7,20,10,11,12,13,14,15,16,17,18]

theorem node242 : Proves ledger selector242 := by
  refine divide (g := {10,3,0,4}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 45) node218 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node231 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node236 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node241 (by decide +kernel)

def selector243 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,6,7,20,10,11,12,13,14,15,16,17,18]

theorem node243 : Proves ledger selector243 := by
  refine divide (g := {10,0,6}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 39) node194 (by decide +kernel)
  · exact take_child (i := 0) (t := 39) node217 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node242 (by decide +kernel)

def selector244 : Fin 19 → Fin 89 := ![47,0,67,2,3,4,5,6,7,9,65,11,12,13,14,15,16,17,18]

def test244 : PaidTree.Plan ledger 19 :=
  (.endCut face71)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,67,6,7,9,65,11,12,13,14,15,16,17,18]

def test245 : PaidTree.Plan ledger 19 :=
  (.endCut face57)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 19 → Fin 89 := ![47,0,20,2,61,4,5,6,67,9,65,11,12,13,14,15,16,17,18]

def test246 : PaidTree.Plan ledger 19 :=
  (.endCut face22)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,61,67,9,65,11,12,13,14,15,16,17,18]

def test247 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 19 → Fin 89 := ![47,0,20,61,3,4,5,6,67,9,65,11,12,13,14,15,16,17,18]

def test248 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 19 → Fin 89 := ![47,0,61,2,3,4,5,6,67,9,65,11,12,13,14,15,16,17,18]

def test249 : PaidTree.Plan ledger 19 :=
  (.endCut face71)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,6,67,9,65,11,12,13,14,15,16,17,18]

theorem node250 : Proves ledger selector250 := by
  refine divide (g := {4,7,3,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node246 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node247 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node248 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node249 (by decide +kernel)

def selector251 : Fin 19 → Fin 89 := ![47,0,20,2,67,4,5,6,7,9,65,11,12,13,14,15,16,17,18]

def test251 : PaidTree.Plan ledger 19 :=
  (.endCut face23)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,6,7,9,65,11,12,13,14,15,16,17,18]

theorem node252 : Proves ledger selector252 := by
  refine divide (g := {2,6,8,4}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 67) node244 (by decide +kernel)
  · exact take_child (i := 6) (t := 67) node245 (by decide +kernel)
  · exact take_child (i := 8) (t := 67) node250 (by decide +kernel)
  · exact take_child (i := 4) (t := 67) node251 (by decide +kernel)

def selector253 : Fin 19 → Fin 89 := ![47,0,20,2,61,4,5,6,65,9,39,11,12,13,14,15,16,17,18]

def test253 : PaidTree.Plan ledger 19 :=
  (.endCut face22)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,61,65,9,39,11,12,13,14,15,16,17,18]

def test254 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 19 → Fin 89 := ![47,0,20,61,3,4,5,6,65,9,39,11,12,13,14,15,16,17,18]

def test255 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 19 → Fin 89 := ![47,0,61,52,3,4,5,6,65,9,39,11,12,13,14,15,16,17,18]

def test256 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 19 → Fin 89 := ![47,0,61,2,3,4,5,6,65,9,52,11,12,13,14,15,16,17,18]

def test257 : PaidTree.Plan ledger 19 :=
  (.endCut face71)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 19 → Fin 89 := ![47,0,61,2,52,4,5,6,65,9,39,11,12,13,14,15,16,17,18]

def test258 : PaidTree.Plan ledger 19 :=
  (.endCut face22)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 19 → Fin 89 := ![47,0,61,2,3,4,5,6,65,9,39,11,12,13,14,15,16,17,18]

theorem node259 : Proves ledger selector259 := by
  refine divide (g := {3,10,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 52) node256 (by decide +kernel)
  · exact take_child (i := 10) (t := 52) node257 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node258 (by decide +kernel)

def selector260 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,6,65,9,39,11,12,13,14,15,16,17,18]

theorem node260 : Proves ledger selector260 := by
  refine divide (g := {4,7,3,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node253 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node254 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node255 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node259 (by decide +kernel)

def selector261 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,6,7,9,39,11,12,13,14,15,16,17,18]

def test261 : PaidTree.Plan ledger 19 :=
  (.fork r20 10 8 (.proved selector252 node252) (.proved selector260 node260))

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 19 → Fin 89 := ![39,66,20,2,3,4,5,59,65,74,24,11,12,13,14,15,16,17,18]

def test262 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 19 → Fin 89 := ![39,66,20,59,3,4,5,6,65,74,24,11,12,13,14,15,16,17,18]

def test263 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 19 → Fin 89 := ![39,66,20,2,59,4,5,6,65,74,24,11,12,13,14,15,16,17,18]

def test264 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 19 → Fin 89 := ![39,66,20,2,21,4,59,6,65,74,24,11,12,13,14,15,16,17,18]

def test265 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 19 → Fin 89 := ![39,66,20,2,3,4,59,21,65,74,24,11,12,13,14,15,16,17,18]

def test266 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 19 → Fin 89 := ![39,66,20,21,3,4,59,6,65,74,24,11,12,13,14,15,16,17,18]

def test267 : PaidTree.Plan ledger 19 :=
  (.endCut face65)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 19 → Fin 89 := ![21,66,20,2,3,4,59,6,65,74,24,11,12,13,14,15,16,17,18]

def test268 : PaidTree.Plan ledger 19 :=
  (.fork r31 9 0 (.endCut face62) (.endCut face98))

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 19 → Fin 89 := ![39,66,20,2,3,4,59,6,65,74,24,11,12,13,14,15,16,17,18]

theorem node269 : Proves ledger selector269 := by
  refine divide (g := {4,7,3,0}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 21) node265 (by decide +kernel)
  · exact take_child (i := 7) (t := 21) node266 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node267 (by decide +kernel)
  · exact take_child (i := 0) (t := 21) node268 (by decide +kernel)

def selector270 : Fin 19 → Fin 89 := ![39,66,20,2,3,4,5,6,65,74,59,11,12,13,14,15,16,17,18]

def test270 : PaidTree.Plan ledger 19 :=
  (.endCut face77)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 19 → Fin 89 := ![39,66,20,2,3,4,5,6,65,59,24,11,12,13,14,15,16,17,18]

def test271 : PaidTree.Plan ledger 19 :=
  (.fork r23 7 1 (.endCut face64) (.endCut face59))

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 19 → Fin 89 := ![39,66,20,2,3,4,5,6,65,74,24,11,12,13,14,15,16,17,18]

theorem node272 : Proves ledger selector272 := by
  refine divide (g := {7,3,4,6,10,9}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 59) node262 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node263 (by decide +kernel)
  · exact take_child (i := 4) (t := 59) node264 (by decide +kernel)
  · exact take_child (i := 6) (t := 59) node269 (by decide +kernel)
  · exact take_child (i := 10) (t := 59) node270 (by decide +kernel)
  · exact take_child (i := 9) (t := 59) node271 (by decide +kernel)

def selector273 : Fin 19 → Fin 89 := ![39,66,24,21,3,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

def test273 : PaidTree.Plan ledger 19 :=
  (.fork r32 12 3 (.endCut face78) (.endCut face28))

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 19 → Fin 89 := ![39,66,24,2,3,4,5,21,65,74,54,11,12,13,14,15,16,17,18]

def test274 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 19 → Fin 89 := ![39,66,24,2,21,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

def test275 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 19 → Fin 89 := ![21,66,24,2,58,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

def test276 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 19 → Fin 89 := ![21,66,24,2,3,4,5,58,65,74,54,11,12,13,14,15,16,17,18]

def test277 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 19 → Fin 89 := ![21,66,24,58,3,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

def test278 : PaidTree.Plan ledger 19 :=
  (.fork r32 12 0 (.endCut face78) (.endCut face28))

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 19 → Fin 89 := ![21,66,58,2,3,4,5,34,65,74,54,11,12,13,14,15,16,17,18]

def test279 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 19 → Fin 89 := ![21,66,58,34,3,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

def test280 : PaidTree.Plan ledger 19 :=
  (.fork r31 9 0 (.endCut face63) (.endCut face5))

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 19 → Fin 89 := ![21,66,58,2,34,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

def test281 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 19 → Fin 89 := ![21,66,58,2,3,4,5,6,65,74,34,11,12,13,14,15,16,17,18]

def test282 : PaidTree.Plan ledger 19 :=
  (.endCut face79)

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
