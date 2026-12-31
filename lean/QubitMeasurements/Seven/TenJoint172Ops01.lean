import QubitMeasurements.Seven.TenJoint172Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint172
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector142 : Fin 22 → Fin 72 := ![0,34,1,2,3,25,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

theorem node142 : Proves ledger selector142 := by
  refine divide (g := {11,0,3,4}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 32) node133 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node139 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node140 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node141 (by decide +kernel)

def selector143 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,7,8,23,11,12,13,14,15,16,17,18,19,20,21]

theorem node143 : Proves ledger selector143 := by
  refine divide (g := {11,0,5}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 25) node111 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node132 (by decide +kernel)
  · exact take_child (i := 5) (t := 25) node142 (by decide +kernel)

def selector144 : Fin 22 → Fin 72 := ![0,34,40,2,3,4,5,6,7,8,10,37,12,13,14,15,16,17,18,19,20,21]

def test144 : PaidTree.Plan ledger 22 :=
  (.endCut face94)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 22 → Fin 72 := ![0,34,23,2,40,4,5,6,7,8,10,37,12,13,14,15,16,17,18,19,20,21]

def test145 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 22 → Fin 72 := ![0,34,23,2,3,40,5,6,7,8,10,37,12,13,14,15,16,17,18,19,20,21]

def test146 : PaidTree.Plan ledger 22 :=
  (.endCut face96)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 22 → Fin 72 := ![0,34,23,2,3,4,5,6,40,8,10,37,12,13,14,15,16,17,18,19,20,21]

def test147 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 22 → Fin 72 := ![0,34,23,40,3,4,5,6,7,8,10,37,12,13,14,15,16,17,18,19,20,21]

def test148 : PaidTree.Plan ledger 22 :=
  (.endCut face98)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 22 → Fin 72 := ![0,34,23,2,3,4,5,6,7,8,10,37,12,13,14,15,16,17,18,19,20,21]

theorem node149 : Proves ledger selector149 := by
  refine divide (g := {2,4,5,8,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 40) node144 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node145 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node146 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node147 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node148 (by decide +kernel)

def selector150 : Fin 22 → Fin 72 := ![0,34,23,2,45,4,5,6,7,37,10,25,12,13,14,15,16,17,18,19,20,21]

def test150 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 22 → Fin 72 := ![0,34,23,2,3,4,5,6,45,37,10,25,12,13,14,15,16,17,18,19,20,21]

def test151 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 22 → Fin 72 := ![0,34,23,45,3,4,5,6,7,37,10,25,12,13,14,15,16,17,18,19,20,21]

def test152 : PaidTree.Plan ledger 22 :=
  (.endCut face98)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 22 → Fin 72 := ![0,34,45,2,40,4,5,6,7,37,10,25,12,13,14,15,16,17,18,19,20,21]

def test153 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 22 → Fin 72 := ![0,34,45,2,3,4,5,6,7,37,10,40,12,13,14,15,16,17,18,19,20,21]

def test154 : PaidTree.Plan ledger 22 :=
  (.endCut face94)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 22 → Fin 72 := ![0,34,45,2,3,4,5,6,40,37,10,25,12,13,14,15,16,17,18,19,20,21]

def test155 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 22 → Fin 72 := ![0,34,45,40,3,4,5,6,7,37,10,25,12,13,14,15,16,17,18,19,20,21]

def test156 : PaidTree.Plan ledger 22 :=
  (.endCut face98)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 22 → Fin 72 := ![0,34,45,2,3,4,5,6,7,37,10,25,12,13,14,15,16,17,18,19,20,21]

theorem node157 : Proves ledger selector157 := by
  refine divide (g := {4,11,8,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 40) node153 (by decide +kernel)
  · exact take_child (i := 11) (t := 40) node154 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node155 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node156 (by decide +kernel)

def selector158 : Fin 22 → Fin 72 := ![0,34,23,2,3,4,5,6,7,37,10,25,12,13,14,15,16,17,18,19,20,21]

theorem node158 : Proves ledger selector158 := by
  refine divide (g := {4,8,3,2}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 45) node150 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node151 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node152 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node157 (by decide +kernel)

def selector159 : Fin 22 → Fin 72 := ![0,34,23,2,3,4,5,6,7,8,10,25,12,13,14,15,16,17,18,19,20,21]

def test159 : PaidTree.Plan ledger 22 :=
  (.fork r16 11 9 (.proved selector149 node149) (.proved selector158 node158))

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 22 → Fin 72 := ![37,34,23,2,3,40,5,6,7,8,10,11,12,13,35,15,16,17,18,19,20,21]

def test160 : PaidTree.Plan ledger 22 :=
  (.fork r22 10 5 (.endCut face147) (.endCut face147))

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 22 → Fin 72 := ![37,34,23,2,3,4,5,6,40,8,10,11,12,13,35,15,16,17,18,19,20,21]

def test161 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 22 → Fin 72 := ![37,34,40,2,3,4,5,6,7,8,10,11,12,13,35,15,16,17,18,19,20,21]

def test162 : PaidTree.Plan ledger 22 :=
  (.fork r23 2 1 (.endCut face108) (.endCut face103))

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 22 → Fin 72 := ![37,34,23,2,40,4,5,6,7,8,10,11,12,13,35,15,16,17,18,19,20,21]

def test163 : PaidTree.Plan ledger 22 :=
  (.fork r23 4 1 (.endCut face44) (.endCut face105))

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 22 → Fin 72 := ![37,34,23,40,3,4,5,6,7,8,10,11,12,13,35,15,16,17,18,19,20,21]

def test164 : PaidTree.Plan ledger 22 :=
  (.fork r18 3 9 (.endCut face99) (.fork r23 3 1 (.endCut face99) (.endCut face110)))

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 22 → Fin 72 := ![37,34,23,2,3,4,5,6,7,8,10,11,12,13,35,15,16,17,18,19,20,21]

theorem node165 : Proves ledger selector165 := by
  refine divide (g := {5,8,2,4,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 40) node160 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node161 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node162 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node163 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node164 (by decide +kernel)

def selector166 : Fin 22 → Fin 72 := ![47,34,23,2,3,4,5,6,40,37,10,11,12,13,35,15,16,17,18,19,20,21]

def test166 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 22 → Fin 72 := ![47,34,23,2,3,40,5,6,7,37,10,11,12,13,35,15,16,17,18,19,20,21]

def test167 : PaidTree.Plan ledger 22 :=
  (.endCut face107)

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 22 → Fin 72 := ![47,34,40,2,3,4,5,6,7,37,10,11,12,13,35,15,16,17,18,19,20,21]

def test168 : PaidTree.Plan ledger 22 :=
  (.fork r24 2 0 (.endCut face108) (.fork r23 2 1 (.endCut face108) (.endCut face109)))

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 22 → Fin 72 := ![47,34,23,2,40,4,5,6,7,37,10,11,12,13,35,15,16,17,18,19,20,21]

def test169 : PaidTree.Plan ledger 22 :=
  (.fork r23 4 1 (.endCut face44) (.fork r24 4 0 (.endCut face44) (.endCut face105)))

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 22 → Fin 72 := ![47,34,23,40,3,4,5,6,7,37,10,11,12,13,35,15,16,17,18,19,20,21]

def test170 : PaidTree.Plan ledger 22 :=
  (.fork r23 3 1 (.endCut face99) (.endCut face110))

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 22 → Fin 72 := ![47,34,23,2,3,4,5,6,7,37,10,11,12,13,35,15,16,17,18,19,20,21]

theorem node171 : Proves ledger selector171 := by
  refine divide (g := {8,5,2,4,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 40) node166 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node167 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node168 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node169 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node170 (by decide +kernel)

def selector172 : Fin 22 → Fin 72 := ![25,47,23,2,3,4,5,6,56,37,55,42,12,13,35,15,16,17,18,19,20,21]

def test172 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 22 → Fin 72 := ![25,47,23,56,3,4,5,6,7,37,55,42,12,13,35,15,16,17,18,19,20,21]

def test173 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 22 → Fin 72 := ![25,47,23,2,56,4,5,6,7,37,55,42,12,13,35,15,16,17,18,19,20,21]

def test174 : PaidTree.Plan ledger 22 :=
  (.endCut face44)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 22 → Fin 72 := ![25,47,23,2,40,56,5,6,7,37,55,42,12,13,35,15,16,17,18,19,20,21]

def test175 : PaidTree.Plan ledger 22 :=
  (.endCut face120)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 22 → Fin 72 := ![25,47,23,2,3,56,5,6,40,37,55,42,12,13,35,15,16,17,18,19,20,21]

def test176 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 22 → Fin 72 := ![25,47,23,40,3,56,5,6,7,37,55,42,12,13,35,15,16,17,18,19,20,21]

def test177 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 22 → Fin 72 := ![40,47,23,2,3,56,5,6,7,37,55,42,12,13,35,15,16,17,18,19,20,21]

def test178 : PaidTree.Plan ledger 22 :=
  (.endCut face107)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 22 → Fin 72 := ![25,47,23,2,3,56,5,6,7,37,55,42,12,13,35,15,16,17,18,19,20,21]

theorem node179 : Proves ledger selector179 := by
  refine divide (g := {4,8,3,0}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 40) node175 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node176 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node177 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node178 (by decide +kernel)

def selector180 : Fin 22 → Fin 72 := ![25,47,23,2,3,4,5,6,7,37,55,56,12,13,35,15,16,17,18,19,20,21]

def test180 : PaidTree.Plan ledger 22 :=
  (.endCut face116)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 22 → Fin 72 := ![25,47,23,2,3,4,5,6,7,37,56,42,12,13,35,15,16,17,18,19,20,21]

def test181 : PaidTree.Plan ledger 22 :=
  (.fork r25 8 1 (.endCut face76) (.endCut face118))

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 22 → Fin 72 := ![25,47,23,2,3,4,5,6,7,37,55,42,12,13,35,15,16,17,18,19,20,21]

theorem node182 : Proves ledger selector182 := by
  refine divide (g := {8,3,4,5,11,10}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 56) node172 (by decide +kernel)
  · exact take_child (i := 3) (t := 56) node173 (by decide +kernel)
  · exact take_child (i := 4) (t := 56) node174 (by decide +kernel)
  · exact take_child (i := 5) (t := 56) node179 (by decide +kernel)
  · exact take_child (i := 11) (t := 56) node180 (by decide +kernel)
  · exact take_child (i := 10) (t := 56) node181 (by decide +kernel)

def selector183 : Fin 22 → Fin 72 := ![25,47,42,2,3,4,5,6,40,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test183 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 22 → Fin 72 := ![25,47,42,40,3,4,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test184 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 22 → Fin 72 := ![25,47,42,2,40,4,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test185 : PaidTree.Plan ledger 22 :=
  (.endCut face120)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 22 → Fin 72 := ![40,47,42,2,3,4,5,6,44,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test186 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 22 → Fin 72 := ![40,47,42,44,3,4,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test187 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 22 → Fin 72 := ![40,47,42,2,3,44,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test188 : PaidTree.Plan ledger 22 :=
  (.endCut face107)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 22 → Fin 72 := ![40,47,42,2,44,4,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test189 : PaidTree.Plan ledger 22 :=
  (.endCut face120)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 22 → Fin 72 := ![40,47,44,2,3,4,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

def test190 : PaidTree.Plan ledger 22 :=
  (.fork r26 0 10 (.endCut face122) (.endCut face84))

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 22 → Fin 72 := ![40,47,42,2,3,4,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

theorem node191 : Proves ledger selector191 := by
  refine divide (g := {8,3,5,4,2}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 44) node186 (by decide +kernel)
  · exact take_child (i := 3) (t := 44) node187 (by decide +kernel)
  · exact take_child (i := 5) (t := 44) node188 (by decide +kernel)
  · exact take_child (i := 4) (t := 44) node189 (by decide +kernel)
  · exact take_child (i := 2) (t := 44) node190 (by decide +kernel)

def selector192 : Fin 22 → Fin 72 := ![25,47,42,2,3,4,5,6,7,37,55,11,12,13,35,15,16,17,18,19,20,21]

theorem node192 : Proves ledger selector192 := by
  refine divide (g := {8,3,4,0}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 40) node183 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node184 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node185 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node191 (by decide +kernel)

def selector193 : Fin 22 → Fin 72 := ![25,55,23,2,40,4,5,6,7,37,59,58,12,13,35,15,16,17,18,19,20,21]

def test193 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 22 → Fin 72 := ![25,55,23,40,3,4,5,6,7,37,59,58,12,13,35,15,16,17,18,19,20,21]

def test194 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 22 → Fin 72 := ![25,55,23,2,3,4,5,6,40,37,59,58,12,13,35,15,16,17,18,19,20,21]

def test195 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 22 → Fin 72 := ![25,55,23,2,3,40,5,6,7,37,59,58,12,13,35,15,16,17,18,19,20,21]

def test196 : PaidTree.Plan ledger 22 :=
  (.fork r28 0 11 (.endCut face147) (.endCut face125))

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 22 → Fin 72 := ![25,55,40,2,3,4,5,6,7,37,59,58,12,13,35,15,16,17,18,19,20,21]

def test197 : PaidTree.Plan ledger 22 :=
  (.fork r28 0 11 (.endCut face130) (.endCut face125))

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 22 → Fin 72 := ![25,55,23,2,3,4,5,6,7,37,59,58,12,13,35,15,16,17,18,19,20,21]

theorem node198 : Proves ledger selector198 := by
  refine divide (g := {4,3,8,5,2}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 40) node193 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node194 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node195 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node196 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node197 (by decide +kernel)

def selector199 : Fin 22 → Fin 72 := ![25,58,42,40,3,4,5,6,7,37,10,11,62,13,35,15,16,17,18,19,20,21]

def test199 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 22 → Fin 72 := ![25,58,42,2,3,4,5,6,40,37,10,11,62,13,35,15,16,17,18,19,20,21]

def test200 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 22 → Fin 72 := ![25,58,42,2,40,4,5,6,7,37,10,11,62,13,35,15,16,17,18,19,20,21]

def test201 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 22 → Fin 72 := ![40,58,42,2,3,4,5,6,7,37,10,11,62,13,35,15,16,17,18,19,20,21]

def test202 : PaidTree.Plan ledger 22 :=
  (.endCut face140)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 22 → Fin 72 := ![25,58,42,2,3,4,5,6,7,37,10,11,62,13,35,15,16,17,18,19,20,21]

theorem node203 : Proves ledger selector203 := by
  refine divide (g := {3,8,4,0}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 40) node199 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node200 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node201 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node202 (by decide +kernel)

def selector204 : Fin 22 → Fin 72 := ![25,58,28,2,40,4,5,6,7,37,10,42,62,13,35,15,16,17,18,19,20,21]

def test204 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 22 → Fin 72 := ![25,58,28,2,3,4,5,6,40,37,10,42,62,13,35,15,16,17,18,19,20,21]

def test205 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 22 → Fin 72 := ![25,58,28,40,3,4,5,6,7,37,10,42,62,13,35,15,16,17,18,19,20,21]

def test206 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 22 → Fin 72 := ![40,58,28,2,3,4,5,6,7,37,10,42,62,13,35,15,16,17,18,19,20,21]

def test207 : PaidTree.Plan ledger 22 :=
  (.endCut face140)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 22 → Fin 72 := ![25,58,28,2,3,4,5,6,7,37,10,42,62,13,35,15,16,17,18,19,20,21]

theorem node208 : Proves ledger selector208 := by
  refine divide (g := {4,8,3,0}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 40) node204 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node205 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node206 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node207 (by decide +kernel)

def selector209 : Fin 22 → Fin 72 := ![25,58,23,2,49,4,5,6,7,37,28,42,62,13,35,15,16,17,18,19,20,21]

def test209 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 22 → Fin 72 := ![25,58,23,2,3,4,5,6,49,37,28,42,62,13,35,15,16,17,18,19,20,21]

def test210 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 22 → Fin 72 := ![40,58,60,2,3,4,5,6,7,37,28,49,62,13,35,15,16,17,18,19,20,21]

def test211 : PaidTree.Plan ledger 22 :=
  (.endCut face141)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 22 → Fin 72 := ![25,58,60,40,3,4,5,6,7,37,28,49,62,13,35,15,16,17,18,19,20,21]

def test212 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 22 → Fin 72 := ![25,58,60,2,3,4,5,6,40,37,28,49,62,13,35,15,16,17,18,19,20,21]

def test213 : PaidTree.Plan ledger 22 :=
  (.endCut face101)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 22 → Fin 72 := ![25,58,60,2,40,4,5,6,7,37,28,49,62,13,35,15,16,17,18,19,20,21]

def test214 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 22 → Fin 72 := ![25,58,60,2,3,4,5,6,7,37,28,49,62,13,35,15,16,17,18,19,20,21]

theorem node215 : Proves ledger selector215 := by
  refine divide (g := {0,3,8,4}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 40) node211 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node212 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node213 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node214 (by decide +kernel)

def selector216 : Fin 22 → Fin 72 := ![25,58,23,2,3,4,5,6,7,37,28,49,62,13,35,15,16,17,18,19,20,21]

def test216 : PaidTree.Plan ledger 22 :=
  (.fork r32 2 1 (.proved selector215 node215) (.endCut face142))

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 22 → Fin 72 := ![25,58,23,49,3,4,5,6,7,37,28,42,62,13,35,15,16,17,18,19,20,21]

def test217 : PaidTree.Plan ledger 22 :=
  (.endCut face110)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 22 → Fin 72 := ![25,58,23,2,3,4,5,6,7,37,28,42,62,13,35,15,16,17,18,19,20,21]

theorem node218 : Proves ledger selector218 := by
  refine divide (g := {4,8,11,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 49) node209 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node210 (by decide +kernel)
  · exact take_child (i := 11) (t := 49) node216 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node217 (by decide +kernel)

def selector219 : Fin 22 → Fin 72 := ![25,34,23,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test219 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face99) (.fork r16 0 9 (.proved selector165 node165) (.fork r20 0 1 (.proved selector171 node171) (.fork r36 10 1 (.fork r27 11 2 (.proved selector182 node182) (.proved selector192 node192)) (.fork r35 11 1 (.fork r30 8 11 (.endCut face101) (.fork r29 11 10 (.endCut face125) (.proved selector198 node198))) (.fork r30 8 1 (.endCut face101) (.fork r34 1 12 (.fork r27 11 2 (.fork r31 0 12 (.fork r5 10 12 (.endCut face21) (.endCut face135)) (.endCut face135)) (.fork r31 0 12 (.endCut face2) (.endCut face135))) (.fork r33 2 11 (.proved selector203 node203) (.fork r2 2 10 (.proved selector208 node208) (.proved selector218 node218))))))))))

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 22 → Fin 72 := ![0,34,23,2,40,25,5,6,7,37,10,32,12,13,14,15,16,17,18,19,20,21]

def test220 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 22 → Fin 72 := ![0,34,23,2,3,40,5,6,7,37,10,32,12,13,14,15,16,17,18,19,20,21]

def test221 : PaidTree.Plan ledger 22 :=
  (.endCut face96)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 22 → Fin 72 := ![0,34,23,2,3,25,5,6,40,37,10,32,12,13,14,15,16,17,18,19,20,21]

def test222 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 22 → Fin 72 := ![0,34,23,40,3,25,5,6,7,37,10,32,12,13,14,15,16,17,18,19,20,21]

def test223 : PaidTree.Plan ledger 22 :=
  (.endCut face98)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 22 → Fin 72 := ![0,34,23,2,3,25,5,6,7,37,10,32,12,13,14,15,16,17,18,19,20,21]

theorem node224 : Proves ledger selector224 := by
  refine divide (g := {4,5,8,3}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 40) node220 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node221 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node222 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node223 (by decide +kernel)

def selector225 : Fin 22 → Fin 72 := ![0,34,23,2,3,25,5,6,7,8,10,32,12,13,14,15,16,17,18,19,20,21]

def test225 : PaidTree.Plan ledger 22 :=
  (.fork r16 5 9 (.endCut face96) (.proved selector224 node224))

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 22 → Fin 72 := ![32,34,23,2,3,25,5,6,40,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test226 : PaidTree.Plan ledger 22 :=
  (.fork r23 8 1 (.endCut face65) (.endCut face144))

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 22 → Fin 72 := ![32,34,23,2,3,40,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test227 : PaidTree.Plan ledger 22 :=
  (.fork r37 5 14 (.fork r10 3 14 (.endCut face49) (.endCut face147)) (.endCut face147))

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 22 → Fin 72 := ![32,34,23,40,3,25,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test228 : PaidTree.Plan ledger 22 :=
  (.fork r23 3 1 (.endCut face155) (.endCut face149))

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 22 → Fin 72 := ![32,34,23,2,43,25,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test229 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face150) (.endCut face151))

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 22 → Fin 72 := ![32,34,23,2,40,25,5,6,7,8,10,43,12,13,14,15,16,17,18,19,20,21]

def test230 : PaidTree.Plan ledger 22 :=
  (.endCut face152)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 22 → Fin 72 := ![32,34,23,2,40,25,5,6,7,8,43,11,12,13,14,15,16,17,18,19,20,21]

def test231 : PaidTree.Plan ledger 22 :=
  (.fork r38 1 10 (.endCut face105) (.fork r18 4 9 (.endCut face153) (.endCut face79)))

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 22 → Fin 72 := ![32,34,23,2,40,25,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node232 : Proves ledger selector232 := by
  refine divide (g := {4,11,10}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 43) node229 (by decide +kernel)
  · exact take_child (i := 11) (t := 43) node230 (by decide +kernel)
  · exact take_child (i := 10) (t := 43) node231 (by decide +kernel)

def selector233 : Fin 22 → Fin 72 := ![32,34,23,2,3,25,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node233 : Proves ledger selector233 := by
  refine divide (g := {8,5,3,4}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 40) node226 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node227 (by decide +kernel)
  · exact take_child (i := 3) (t := 40) node228 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node232 (by decide +kernel)

def selector234 : Fin 22 → Fin 72 := ![0,34,23,2,32,25,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test234 : PaidTree.Plan ledger 22 :=
  (.fork r10 3 14 (.endCut face155) (.endCut face93))

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 22 → Fin 72 := ![0,34,23,32,3,25,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test235 : PaidTree.Plan ledger 22 :=
  (.endCut face155)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 22 → Fin 72 := ![0,34,23,2,3,25,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node236 : Proves ledger selector236 := by
  refine divide (g := {11,0,4,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 32) node225 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node233 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node234 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node235 (by decide +kernel)

def selector237 : Fin 22 → Fin 72 := ![0,34,23,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

theorem node237 : Proves ledger selector237 := by
  refine divide (g := {11,0,5}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 11) (t := 25) node159 (by decide +kernel)
  · exact take_child (i := 0) (t := 25) node219 (by decide +kernel)
  · exact take_child (i := 5) (t := 25) node236 (by decide +kernel)

def selector238 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21]

def test238 : PaidTree.Plan ledger 22 :=
  (.fork r14 10 2 (.proved selector143 node143) (.proved selector237 node237))

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 22 → Fin 72 := ![0,65,1,2,3,4,5,6,7,22,9,23,12,13,14,15,16,17,18,19,20,21]

def test239 : PaidTree.Plan ledger 22 :=
  (.endCut face17)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,7,22,65,23,12,13,14,15,16,17,18,19,20,21]

def test240 : PaidTree.Plan ledger 22 :=
  (.endCut face73)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,7,22,9,65,12,13,14,15,16,17,18,19,20,21]

def test241 : PaidTree.Plan ledger 22 :=
  (.endCut face156)

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 22 → Fin 72 := ![0,34,1,2,3,4,5,6,7,22,9,23,12,13,14,15,16,17,18,19,20,21]

theorem node242 : Proves ledger selector242 := by
  refine divide (g := {1,10,11}) (t := 65) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 65) node239 (by decide +kernel)
  · exact take_child (i := 10) (t := 65) node240 (by decide +kernel)
  · exact take_child (i := 11) (t := 65) node241 (by decide +kernel)

def selector243 : Fin 22 → Fin 72 := ![0,70,22,2,3,4,5,6,7,8,9,23,12,13,14,15,16,17,18,19,20,21]

def test243 : PaidTree.Plan ledger 22 :=
  (.endCut face157)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,8,9,70,12,13,14,15,16,17,18,19,20,21]

def test244 : PaidTree.Plan ledger 22 :=
  (.endCut face156)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,8,70,26,12,13,14,15,16,17,18,19,20,21]

def test245 : PaidTree.Plan ledger 22 :=
  (.endCut face156)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 22 → Fin 72 := ![0,34,22,2,26,4,5,6,7,8,70,23,12,13,14,15,16,17,18,19,20,21]

def test246 : PaidTree.Plan ledger 22 :=
  (.endCut face95)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 22 → Fin 72 := ![0,34,22,2,3,26,5,6,7,8,70,23,12,13,14,15,16,17,18,19,20,21]

def test247 : PaidTree.Plan ledger 22 :=
  (.endCut face96)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,26,8,70,23,12,13,14,15,16,17,18,19,20,21]

def test248 : PaidTree.Plan ledger 22 :=
  (.endCut face97)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 22 → Fin 72 := ![0,34,22,26,3,4,5,6,7,8,70,23,12,13,14,15,16,17,18,19,20,21]

def test249 : PaidTree.Plan ledger 22 :=
  (.endCut face98)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,26,70,23,12,13,14,15,16,17,18,19,20,21]

def test250 : PaidTree.Plan ledger 22 :=
  (.endCut face73)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,8,70,23,12,13,14,15,16,17,18,19,20,21]

theorem node251 : Proves ledger selector251 := by
  refine divide (g := {11,4,5,8,3,9}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 11) (t := 26) node245 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node246 (by decide +kernel)
  · exact take_child (i := 5) (t := 26) node247 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node248 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node249 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node250 (by decide +kernel)

def selector252 : Fin 22 → Fin 72 := ![0,34,22,2,70,4,5,6,7,8,9,23,12,13,14,15,16,17,18,19,20,21]

def test252 : PaidTree.Plan ledger 22 :=
  (.endCut face47)

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 22 → Fin 72 := ![0,34,22,2,3,70,5,6,7,8,9,23,12,13,14,15,16,17,18,19,20,21]

def test253 : PaidTree.Plan ledger 22 :=
  (.endCut face57)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 22 → Fin 72 := ![0,34,22,70,3,4,5,6,7,8,9,23,12,13,14,15,16,17,18,19,20,21]

def test254 : PaidTree.Plan ledger 22 :=
  (.endCut face161)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 22 → Fin 72 := ![0,34,22,2,3,4,5,6,7,8,9,23,12,13,14,15,16,17,18,19,20,21]

theorem node255 : Proves ledger selector255 := by
  refine divide (g := {1,11,10,4,5,3}) (t := 70) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 70) node243 (by decide +kernel)
  · exact take_child (i := 11) (t := 70) node244 (by decide +kernel)
  · exact take_child (i := 10) (t := 70) node251 (by decide +kernel)
  · exact take_child (i := 4) (t := 70) node252 (by decide +kernel)
  · exact take_child (i := 5) (t := 70) node253 (by decide +kernel)
  · exact take_child (i := 3) (t := 70) node254 (by decide +kernel)

def selector256 : Fin 22 → Fin 72 := ![23,22,1,2,3,4,5,6,7,64,9,11,12,13,14,15,16,17,18,19,20,21]

def test256 : PaidTree.Plan ledger 22 :=
  (.endCut face21)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 22 → Fin 72 := ![23,22,1,2,3,64,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test257 : PaidTree.Plan ledger 22 :=
  (.endCut face87)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 22 → Fin 72 := ![23,22,1,64,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test258 : PaidTree.Plan ledger 22 :=
  (.endCut face162)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 22 → Fin 72 := ![23,22,1,2,3,4,5,6,64,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test259 : PaidTree.Plan ledger 22 :=
  (.endCut face66)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 22 → Fin 72 := ![64,22,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test260 : PaidTree.Plan ledger 22 :=
  (.endCut face163)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 22 → Fin 72 := ![23,22,64,2,3,67,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test261 : PaidTree.Plan ledger 22 :=
  (.endCut face87)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 22 → Fin 72 := ![67,22,64,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test262 : PaidTree.Plan ledger 22 :=
  (.endCut face163)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 22 → Fin 72 := ![23,22,64,2,3,4,5,6,67,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test263 : PaidTree.Plan ledger 22 :=
  (.endCut face144)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 22 → Fin 72 := ![23,22,64,67,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test264 : PaidTree.Plan ledger 22 :=
  (.endCut face7)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 22 → Fin 72 := ![23,22,64,2,67,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

def test265 : PaidTree.Plan ledger 22 :=
  (.endCut face105)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 22 → Fin 72 := ![23,22,64,2,3,4,5,6,7,8,9,67,12,13,14,15,16,17,18,19,20,21]

def test266 : PaidTree.Plan ledger 22 :=
  (.endCut face157)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 22 → Fin 72 := ![23,22,64,2,3,4,5,6,7,67,9,11,12,13,14,15,16,17,18,19,20,21]

def test267 : PaidTree.Plan ledger 22 :=
  (.endCut face21)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 22 → Fin 72 := ![23,22,64,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21]

theorem node268 : Proves ledger selector268 := by
  refine divide (g := {5,0,8,3,4,11,9}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 67) node261 (by decide +kernel)
  · exact take_child (i := 0) (t := 67) node262 (by decide +kernel)
  · exact take_child (i := 8) (t := 67) node263 (by decide +kernel)
  · exact take_child (i := 3) (t := 67) node264 (by decide +kernel)
  · exact take_child (i := 4) (t := 67) node265 (by decide +kernel)
  · exact take_child (i := 11) (t := 67) node266 (by decide +kernel)
  · exact take_child (i := 9) (t := 67) node267 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint172
