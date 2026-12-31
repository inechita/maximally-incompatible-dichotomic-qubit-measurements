import QubitMeasurements.Seven.TenJoint864Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint864
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector138 : Fin 17 → Fin 52 := ![28,17,41,2,3,4,5,6,7,8,44,11,12,13,14,15,16]

theorem node138 : Proves ledger selector138 := by
  refine divide (g := {7,6,1,9}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 43) node134 (by decide +kernel)
  · exact take_child (i := 6) (t := 43) node135 (by decide +kernel)
  · exact take_child (i := 1) (t := 43) node136 (by decide +kernel)
  · exact take_child (i := 9) (t := 43) node137 (by decide +kernel)

def selector139 : Fin 17 → Fin 52 := ![23,17,41,2,3,4,5,43,7,8,28,11,12,13,14,15,16]

def test139 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 17 → Fin 52 := ![23,17,41,2,3,4,43,6,7,8,28,11,12,13,14,15,16]

def test140 : PaidTree.Plan ledger 17 :=
  (.endCut face6)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 17 → Fin 52 := ![23,17,41,2,3,4,5,6,7,43,28,11,12,13,14,15,16]

def test141 : PaidTree.Plan ledger 17 :=
  (.endCut face47)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 17 → Fin 52 := ![23,43,41,2,3,4,19,6,7,8,28,11,12,13,14,15,16]

def test142 : PaidTree.Plan ledger 17 :=
  (.endCut face6)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 17 → Fin 52 := ![23,43,41,2,3,4,5,19,7,8,28,11,12,13,14,15,16]

def test143 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 17 → Fin 52 := ![19,43,41,2,3,4,5,6,7,8,28,11,12,13,14,15,16]

def test144 : PaidTree.Plan ledger 17 :=
  (.endCut face4)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 17 → Fin 52 := ![23,43,41,2,3,4,5,6,7,19,28,11,12,13,14,15,16]

def test145 : PaidTree.Plan ledger 17 :=
  (.endCut face47)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 17 → Fin 52 := ![23,43,41,2,3,4,5,6,7,8,28,11,12,13,14,15,16]

theorem node146 : Proves ledger selector146 := by
  refine divide (g := {6,7,0,9}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node142 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node143 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node144 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node145 (by decide +kernel)

def selector147 : Fin 17 → Fin 52 := ![23,17,41,2,3,4,5,6,7,8,28,11,12,13,14,15,16]

theorem node147 : Proves ledger selector147 := by
  refine divide (g := {7,6,9,1}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 43) node139 (by decide +kernel)
  · exact take_child (i := 6) (t := 43) node140 (by decide +kernel)
  · exact take_child (i := 9) (t := 43) node141 (by decide +kernel)
  · exact take_child (i := 1) (t := 43) node146 (by decide +kernel)

def selector148 : Fin 17 → Fin 52 := ![41,19,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16]

def test148 : PaidTree.Plan ledger 17 :=
  (.endCut face4)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 17 → Fin 52 := ![41,17,1,2,3,4,5,19,7,8,10,11,12,13,14,15,16]

def test149 : PaidTree.Plan ledger 17 :=
  (.endCut face5)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 17 → Fin 52 := ![41,17,1,2,3,4,19,6,7,8,10,11,12,13,14,15,16]

def test150 : PaidTree.Plan ledger 17 :=
  (.endCut face6)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 17 → Fin 52 := ![41,17,1,2,3,4,5,6,7,8,10,19,12,13,14,15,16]

def test151 : PaidTree.Plan ledger 17 :=
  (.endCut face7)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 17 → Fin 52 := ![41,17,1,2,3,4,5,6,7,19,10,11,12,13,14,15,16]

def test152 : PaidTree.Plan ledger 17 :=
  (.endCut face47)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 17 → Fin 52 := ![41,17,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node153 : Proves ledger selector153 := by
  refine divide (g := {1,7,6,11,9}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 19) node148 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node149 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node150 (by decide +kernel)
  · exact take_child (i := 11) (t := 19) node151 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node152 (by decide +kernel)

def selector154 : Fin 17 → Fin 52 := ![23,17,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16]

def test154 : PaidTree.Plan ledger 17 :=
  (.fork r14 2 0 (.fork r6 0 10 (.fork r13 2 10 (.fork r1 1 10 (.endCut face4) (.endCut face62)) (.proved selector138 node138)) (.proved selector147 node147)) (.proved selector153 node153))

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 17 → Fin 52 := ![20,17,1,2,41,4,5,6,7,8,10,19,12,13,14,15,16]

def test155 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 17 → Fin 52 := ![20,17,1,2,41,4,19,6,7,8,10,11,12,13,14,15,16]

def test156 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 17 → Fin 52 := ![20,19,1,2,41,4,5,6,7,8,10,11,12,13,14,15,16]

def test157 : PaidTree.Plan ledger 17 :=
  (.fork r15 1 4 (.endCut face73) (.fork r9 1 2 (.endCut face73) (.endCut face110)))

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 17 → Fin 52 := ![20,17,1,2,41,4,5,6,7,19,10,11,12,13,14,15,16]

def test158 : PaidTree.Plan ledger 17 :=
  (.fork r9 9 2 (.endCut face75) (.endCut face76))

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 17 → Fin 52 := ![20,17,1,2,41,4,5,19,7,8,10,11,12,13,14,15,16]

def test159 : PaidTree.Plan ledger 17 :=
  (.fork r9 7 2 (.endCut face50) (.fork r15 7 4 (.endCut face50) (.endCut face112)))

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 17 → Fin 52 := ![20,17,1,2,41,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node160 : Proves ledger selector160 := by
  refine divide (g := {11,6,1,9,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 19) node155 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node156 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node157 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node158 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node159 (by decide +kernel)

def selector161 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,47,6,7,8,10,11,12,13,14,15,16]

def test161 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,5,47,7,8,10,11,12,13,14,15,16]

def test162 : PaidTree.Plan ledger 17 :=
  (.endCut face50)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,5,6,7,47,10,11,12,13,14,15,16]

def test163 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,5,19,7,8,10,47,12,13,14,15,16]

def test164 : PaidTree.Plan ledger 17 :=
  (.endCut face82)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,5,6,7,19,10,47,12,13,14,15,16]

def test165 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,19,6,7,8,10,47,12,13,14,15,16]

def test166 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 17 → Fin 52 := ![45,17,41,38,19,4,5,6,7,8,10,47,12,13,14,15,16]

def test167 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,5,6,7,8,10,47,12,13,14,15,16]

theorem node168 : Proves ledger selector168 := by
  refine divide (g := {7,9,6,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 19) node164 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node165 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node166 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node167 (by decide +kernel)

def selector169 : Fin 17 → Fin 52 := ![45,17,41,47,23,4,5,6,7,43,10,11,12,13,14,15,16]

def test169 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 17 → Fin 52 := ![45,17,41,47,23,4,43,6,7,8,10,11,12,13,14,15,16]

def test170 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 17 → Fin 52 := ![45,17,41,47,23,4,5,43,7,8,10,11,12,13,14,15,16]

def test171 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 17 → Fin 52 := ![45,43,41,47,23,4,5,6,7,19,10,11,12,13,14,15,16]

def test172 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 17 → Fin 52 := ![45,43,41,47,19,4,5,6,7,8,10,11,12,13,14,15,16]

def test173 : PaidTree.Plan ledger 17 :=
  (.endCut face87)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 17 → Fin 52 := ![45,43,41,47,23,4,19,6,7,8,10,11,12,13,14,15,16]

def test174 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 17 → Fin 52 := ![45,43,41,47,23,4,5,19,7,8,10,11,12,13,14,15,16]

def test175 : PaidTree.Plan ledger 17 :=
  (.endCut face41)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 17 → Fin 52 := ![45,43,41,47,23,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node176 : Proves ledger selector176 := by
  refine divide (g := {9,4,6,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 19) node172 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node173 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node174 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node175 (by decide +kernel)

def selector177 : Fin 17 → Fin 52 := ![45,17,41,47,23,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node177 : Proves ledger selector177 := by
  refine divide (g := {9,6,7,1}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 43) node169 (by decide +kernel)
  · exact take_child (i := 6) (t := 43) node170 (by decide +kernel)
  · exact take_child (i := 7) (t := 43) node171 (by decide +kernel)
  · exact take_child (i := 1) (t := 43) node176 (by decide +kernel)

def selector178 : Fin 17 → Fin 52 := ![47,17,41,38,23,4,5,6,7,8,10,11,12,13,14,15,16]

def test178 : PaidTree.Plan ledger 17 :=
  (.endCut face88)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 17 → Fin 52 := ![45,17,41,38,23,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node179 : Proves ledger selector179 := by
  refine divide (g := {6,7,9,11,3,0}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node161 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node162 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node163 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node168 (by decide +kernel)
  · exact take_child (i := 3) (t := 47) node177 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node178 (by decide +kernel)

def selector180 : Fin 17 → Fin 52 := ![45,38,41,2,40,4,47,6,7,8,10,11,12,13,14,15,16]

def test180 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 17 → Fin 52 := ![45,38,41,2,40,4,5,47,7,8,10,11,12,13,14,15,16]

def test181 : PaidTree.Plan ledger 17 :=
  (.endCut face50)

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 17 → Fin 52 := ![45,38,41,2,40,4,5,6,7,47,10,11,12,13,14,15,16]

def test182 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 17 → Fin 52 := ![45,38,41,2,40,4,5,6,7,8,10,47,12,13,14,15,16]

def test183 : PaidTree.Plan ledger 17 :=
  (.endCut face102)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 17 → Fin 52 := ![45,47,41,2,40,4,39,6,7,8,10,11,12,13,14,15,16]

def test184 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 17 → Fin 52 := ![45,47,41,2,40,4,5,39,7,8,10,11,12,13,14,15,16]

def test185 : PaidTree.Plan ledger 17 :=
  (.endCut face92)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 17 → Fin 52 := ![45,47,41,2,40,4,5,6,7,39,10,11,12,13,14,15,16]

def test186 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 17 → Fin 52 := ![45,47,41,2,39,4,5,6,7,8,10,11,12,13,14,15,16]

def test187 : PaidTree.Plan ledger 17 :=
  (.endCut face94)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 17 → Fin 52 := ![45,47,41,2,40,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node188 : Proves ledger selector188 := by
  refine divide (g := {6,7,9,4}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 39) node184 (by decide +kernel)
  · exact take_child (i := 7) (t := 39) node185 (by decide +kernel)
  · exact take_child (i := 9) (t := 39) node186 (by decide +kernel)
  · exact take_child (i := 4) (t := 39) node187 (by decide +kernel)

def selector189 : Fin 17 → Fin 52 := ![47,38,41,2,40,4,5,6,7,8,10,11,12,13,14,15,16]

def test189 : PaidTree.Plan ledger 17 :=
  (.endCut face95)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 17 → Fin 52 := ![45,38,41,2,40,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node190 : Proves ledger selector190 := by
  refine divide (g := {6,7,9,11,1,0}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node180 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node181 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node182 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node183 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node188 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node189 (by decide +kernel)

def selector191 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,5,50,7,8,10,11,12,13,14,15,16]

def test191 : PaidTree.Plan ledger 17 :=
  (.endCut face50)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,50,6,7,8,10,11,12,13,14,15,16]

def test192 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,5,6,7,50,10,11,12,13,14,15,16]

def test193 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,19,6,7,8,10,50,12,13,14,15,16]

def test194 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,5,19,7,8,10,50,12,13,14,15,16]

def test195 : PaidTree.Plan ledger 17 :=
  (.endCut face82)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,5,6,7,19,10,50,12,13,14,15,16]

def test196 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 17 → Fin 52 := ![45,38,41,40,19,4,5,6,7,8,10,50,12,13,14,15,16]

def test197 : PaidTree.Plan ledger 17 :=
  (.endCut face102)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,5,6,7,8,10,50,12,13,14,15,16]

theorem node198 : Proves ledger selector198 := by
  refine divide (g := {6,7,9,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node194 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node195 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node196 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node197 (by decide +kernel)

def selector199 : Fin 17 → Fin 52 := ![50,38,41,40,23,4,5,6,7,8,10,11,12,13,14,15,16]

def test199 : PaidTree.Plan ledger 17 :=
  (.endCut face88)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 17 → Fin 52 := ![45,38,41,40,50,4,47,6,7,8,10,11,12,13,14,15,16]

def test200 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 17 → Fin 52 := ![45,38,41,40,50,4,5,47,7,8,10,11,12,13,14,15,16]

def test201 : PaidTree.Plan ledger 17 :=
  (.endCut face50)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 17 → Fin 52 := ![45,38,41,40,50,4,5,6,7,47,10,11,12,13,14,15,16]

def test202 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 17 → Fin 52 := ![45,38,41,40,50,4,5,6,7,8,10,47,12,13,14,15,16]

def test203 : PaidTree.Plan ledger 17 :=
  (.endCut face102)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 17 → Fin 52 := ![45,47,41,40,50,4,39,6,7,8,10,11,12,13,14,15,16]

def test204 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 17 → Fin 52 := ![45,47,41,40,50,4,5,39,7,8,10,11,12,13,14,15,16]

def test205 : PaidTree.Plan ledger 17 :=
  (.endCut face82)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 17 → Fin 52 := ![45,47,41,40,50,4,5,6,7,39,10,11,12,13,14,15,16]

def test206 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 17 → Fin 52 := ![45,47,41,39,50,4,5,6,7,8,10,11,12,13,14,15,16]

def test207 : PaidTree.Plan ledger 17 :=
  (.endCut face94)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 17 → Fin 52 := ![45,47,41,40,50,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node208 : Proves ledger selector208 := by
  refine divide (g := {6,7,9,3}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 39) node204 (by decide +kernel)
  · exact take_child (i := 7) (t := 39) node205 (by decide +kernel)
  · exact take_child (i := 9) (t := 39) node206 (by decide +kernel)
  · exact take_child (i := 3) (t := 39) node207 (by decide +kernel)

def selector209 : Fin 17 → Fin 52 := ![47,38,41,40,50,4,5,6,7,8,10,11,12,13,14,15,16]

def test209 : PaidTree.Plan ledger 17 :=
  (.endCut face88)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 17 → Fin 52 := ![45,38,41,40,50,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node210 : Proves ledger selector210 := by
  refine divide (g := {6,7,9,11,1,0}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node200 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node201 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node202 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node203 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node208 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node209 (by decide +kernel)

def selector211 : Fin 17 → Fin 52 := ![45,38,41,40,23,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node211 : Proves ledger selector211 := by
  refine divide (g := {7,6,9,11,0,4}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node191 (by decide +kernel)
  · exact take_child (i := 6) (t := 50) node192 (by decide +kernel)
  · exact take_child (i := 9) (t := 50) node193 (by decide +kernel)
  · exact take_child (i := 11) (t := 50) node198 (by decide +kernel)
  · exact take_child (i := 0) (t := 50) node199 (by decide +kernel)
  · exact take_child (i := 4) (t := 50) node210 (by decide +kernel)

def selector212 : Fin 17 → Fin 52 := ![20,38,45,2,23,4,19,6,7,8,10,11,12,13,14,15,16]

def test212 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 17 → Fin 52 := ![20,38,45,2,23,4,5,6,7,19,10,11,12,13,14,15,16]

def test213 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 17 → Fin 52 := ![20,38,45,2,19,4,47,6,7,8,10,11,12,13,14,15,16]

def test214 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 17 → Fin 52 := ![20,38,45,2,19,4,5,6,7,8,10,47,12,13,14,15,16]

def test215 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 17 → Fin 52 := ![20,38,45,2,19,4,5,47,7,8,10,11,12,13,14,15,16]

def test216 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 17 → Fin 52 := ![20,38,45,2,19,4,5,6,7,47,10,11,12,13,14,15,16]

def test217 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 17 → Fin 52 := ![20,47,45,2,19,4,5,6,7,8,10,11,12,13,14,15,16]

def test218 : PaidTree.Plan ledger 17 :=
  (.endCut face110)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 17 → Fin 52 := ![20,38,47,2,19,4,5,6,7,8,10,11,12,13,14,15,16]

def test219 : PaidTree.Plan ledger 17 :=
  (.endCut face111)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 17 → Fin 52 := ![20,38,45,2,19,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node220 : Proves ledger selector220 := by
  refine divide (g := {6,11,7,9,1,2}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node214 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node215 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node216 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node217 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node218 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node219 (by decide +kernel)

def selector221 : Fin 17 → Fin 52 := ![20,38,45,2,23,4,5,19,7,8,10,11,12,13,14,15,16]

def test221 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 17 → Fin 52 := ![20,38,45,2,23,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node222 : Proves ledger selector222 := by
  refine divide (g := {6,9,4,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node212 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node213 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node220 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node221 (by decide +kernel)

def selector223 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,48,6,7,8,10,11,12,13,14,15,16]

def test223 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,5,6,7,48,10,11,12,13,14,15,16]

def test224 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,5,6,7,19,10,48,12,13,14,15,16]

def test225 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,19,6,7,8,10,48,12,13,14,15,16]

def test226 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 17 → Fin 52 := ![20,17,45,38,19,4,5,6,7,8,10,48,12,13,14,15,16]

def test227 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,5,19,7,8,10,48,12,13,14,15,16]

def test228 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,5,6,7,8,10,48,12,13,14,15,16]

theorem node229 : Proves ledger selector229 := by
  refine divide (g := {9,6,4,7}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 19) node225 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node226 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node227 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node228 (by decide +kernel)

def selector230 : Fin 17 → Fin 52 := ![20,17,45,38,23,4,5,48,7,8,10,11,12,13,14,15,16]

def test230 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 17 → Fin 52 := ![20,48,45,38,23,4,19,6,7,8,10,11,12,13,14,15,16]

def test231 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 17 → Fin 52 := ![20,48,45,38,23,4,5,6,7,19,10,11,12,13,14,15,16]

def test232 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 17 → Fin 52 := ![20,48,45,38,23,4,5,19,7,8,10,11,12,13,14,15,16]

def test233 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 17 → Fin 52 := ![20,48,45,38,19,4,47,6,7,8,10,11,12,13,14,15,16]

def test234 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 17 → Fin 52 := ![20,48,45,38,19,4,5,6,7,8,10,47,12,13,14,15,16]

def test235 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 17 → Fin 52 := ![20,48,45,38,19,4,5,47,7,8,10,11,12,13,14,15,16]

def test236 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 17 → Fin 52 := ![20,48,45,38,19,4,5,6,7,47,10,11,12,13,14,15,16]

def test237 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 17 → Fin 52 := ![20,48,45,47,19,4,5,6,7,8,10,11,12,13,14,15,16]

def test238 : PaidTree.Plan ledger 17 :=
  (.endCut face110)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 17 → Fin 52 := ![20,48,47,38,19,4,5,6,7,8,10,11,12,13,14,15,16]

def test239 : PaidTree.Plan ledger 17 :=
  (.endCut face111)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 17 → Fin 52 := ![20,48,45,38,19,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node240 : Proves ledger selector240 := by
  refine divide (g := {6,11,7,9,3,2}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node234 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node235 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node236 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node237 (by decide +kernel)
  · exact take_child (i := 3) (t := 47) node238 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node239 (by decide +kernel)

def selector241 : Fin 17 → Fin 52 := ![20,48,45,38,23,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node241 : Proves ledger selector241 := by
  refine divide (g := {6,9,7,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node231 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node232 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node233 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node240 (by decide +kernel)

def selector242 : Fin 17 → Fin 52 := ![20,17,45,38,48,4,19,6,7,8,10,11,12,13,14,15,16]

def test242 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 17 → Fin 52 := ![20,17,45,38,48,4,5,6,7,8,10,19,12,13,14,15,16]

def test243 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 17 → Fin 52 := ![20,17,45,38,48,4,5,6,7,19,10,11,12,13,14,15,16]

def test244 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 17 → Fin 52 := ![20,17,45,38,48,4,5,19,7,8,10,11,12,13,14,15,16]

def test245 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 17 → Fin 52 := ![20,19,45,38,48,4,47,6,7,8,10,11,12,13,14,15,16]

def test246 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 17 → Fin 52 := ![20,19,45,38,48,4,5,6,7,8,10,47,12,13,14,15,16]

def test247 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 17 → Fin 52 := ![20,19,45,38,48,4,5,47,7,8,10,11,12,13,14,15,16]

def test248 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 17 → Fin 52 := ![20,19,45,38,48,4,5,6,7,47,10,11,12,13,14,15,16]

def test249 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 17 → Fin 52 := ![20,19,45,47,48,4,5,6,7,8,10,11,12,13,14,15,16]

def test250 : PaidTree.Plan ledger 17 :=
  (.endCut face110)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 17 → Fin 52 := ![20,19,47,38,48,4,5,6,7,8,10,11,12,13,14,15,16]

def test251 : PaidTree.Plan ledger 17 :=
  (.endCut face111)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 17 → Fin 52 := ![20,19,45,38,48,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node252 : Proves ledger selector252 := by
  refine divide (g := {6,11,7,9,3,2}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node246 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node247 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node248 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node249 (by decide +kernel)
  · exact take_child (i := 3) (t := 47) node250 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node251 (by decide +kernel)

def selector253 : Fin 17 → Fin 52 := ![20,17,45,38,48,4,5,6,7,8,10,11,12,13,14,15,16]

theorem node253 : Proves ledger selector253 := by
  refine divide (g := {6,11,9,7,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node242 (by decide +kernel)
  · exact take_child (i := 11) (t := 19) node243 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node244 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node245 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node252 (by decide +kernel)

def selector254 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,47,6,7,8,10,11,12,13,14,15,16]

def test254 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,5,47,7,8,10,11,12,13,14,15,16]

def test255 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,5,6,7,47,10,11,12,13,14,15,16]

def test256 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,5,6,7,19,10,47,12,13,14,15,16]

def test257 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,19,6,7,8,10,47,12,13,14,15,16]

def test258 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,5,19,7,8,10,47,12,13,14,15,16]

def test259 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 17 → Fin 52 := ![51,17,45,38,19,48,5,6,7,8,10,47,12,13,14,15,16]

def test260 : PaidTree.Plan ledger 17 :=
  (.endCut face71)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 17 → Fin 52 := ![51,17,45,38,23,48,5,6,7,8,10,47,12,13,14,15,16]

theorem node261 : Proves ledger selector261 := by
  refine divide (g := {9,6,7,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 19) node257 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node258 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node259 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node260 (by decide +kernel)

def selector262 : Fin 17 → Fin 52 := ![51,17,45,47,23,48,49,6,7,8,10,11,12,13,14,15,16]

def test262 : PaidTree.Plan ledger 17 :=
  (.endCut face72)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 17 → Fin 52 := ![51,17,45,47,23,48,5,6,7,49,10,11,12,13,14,15,16]

def test263 : PaidTree.Plan ledger 17 :=
  (.endCut face76)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 17 → Fin 52 := ![51,17,45,47,23,48,5,49,7,8,10,11,12,13,14,15,16]

def test264 : PaidTree.Plan ledger 17 :=
  (.endCut face112)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 17 → Fin 52 := ![51,17,45,47,23,48,5,6,7,8,10,49,12,13,14,15,16]

def test265 : PaidTree.Plan ledger 17 :=
  (.endCut face115)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 17 → Fin 52 := ![51,17,49,47,23,48,5,6,7,8,10,11,12,13,14,15,16]

def test266 : PaidTree.Plan ledger 17 :=
  (.endCut face116)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 17 → Fin 52 := ![51,17,45,47,23,48,5,6,7,8,10,11,12,13,14,15,16]

theorem node267 : Proves ledger selector267 := by
  refine divide (g := {6,9,7,11,2}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 49) node262 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node263 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node264 (by decide +kernel)
  · exact take_child (i := 11) (t := 49) node265 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node266 (by decide +kernel)

def selector268 : Fin 17 → Fin 52 := ![51,17,47,38,23,48,5,6,7,8,10,11,12,13,14,15,16]

def test268 : PaidTree.Plan ledger 17 :=
  (.endCut face117)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint864
