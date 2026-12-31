import QubitMeasurements.Seven.TenJoint731Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint731
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector139 : Fin 18 → Fin 52 := ![40,24,1,2,3,5,6,7,8,9,19,34,12,13,14,15,16,17]

theorem node139 : Proves ledger selector139 := by
  refine divide (g := {5,3,1,4,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node128 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node129 (by decide +kernel)
  · exact take_child (i := 1) (t := 25) node130 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node131 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node138 (by decide +kernel)

def selector140 : Fin 18 → Fin 52 := ![40,24,1,2,3,5,6,7,8,9,18,34,12,13,14,15,16,17]

theorem node140 : Proves ledger selector140 := by
  refine divide (g := {5,3,7,4,10}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node119 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node120 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node126 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node127 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node139 (by decide +kernel)

def selector141 : Fin 18 → Fin 52 := ![30,24,1,36,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test141 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 18 → Fin 52 := ![30,24,1,2,3,36,6,7,8,40,18,34,12,13,14,15,16,17]

def test142 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 18 → Fin 52 := ![30,24,1,2,36,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test143 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 18 → Fin 52 := ![30,24,1,2,3,19,6,36,8,40,18,34,12,13,14,15,16,17]

def test144 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node144 : Proves ledger selector144 :=
  PaidTree.accepted (P := test144) (by decide +kernel)

def selector145 : Fin 18 → Fin 52 := ![30,24,1,19,3,5,6,36,8,40,18,34,12,13,14,15,16,17]

def test145 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 18 → Fin 52 := ![30,24,1,2,19,5,6,36,8,40,18,34,12,13,14,15,16,17]

def test146 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 18 → Fin 52 := ![30,19,1,2,3,5,6,36,8,40,18,34,12,13,14,15,16,17]

def test147 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 18 → Fin 52 := ![30,24,1,2,3,5,6,36,8,40,18,34,12,13,14,15,16,17]

theorem node148 : Proves ledger selector148 := by
  refine divide (g := {5,3,4,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node144 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node145 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node146 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node147 (by decide +kernel)

def selector149 : Fin 18 → Fin 52 := ![36,24,1,42,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test149 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 18 → Fin 52 := ![36,24,1,2,3,42,6,7,8,40,18,34,12,13,14,15,16,17]

def test150 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node150 : Proves ledger selector150 :=
  PaidTree.accepted (P := test150) (by decide +kernel)

def selector151 : Fin 18 → Fin 52 := ![36,24,1,2,42,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test151 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 18 → Fin 52 := ![36,24,1,2,3,19,6,42,8,40,18,34,12,13,14,15,16,17]

def test152 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 18 → Fin 52 := ![36,24,1,19,3,5,6,42,8,40,18,34,12,13,14,15,16,17]

def test153 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 18 → Fin 52 := ![36,19,1,2,3,5,6,42,8,40,18,34,12,13,14,15,16,17]

def test154 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 18 → Fin 52 := ![36,24,1,2,19,5,6,42,8,40,18,34,12,13,14,15,16,17]

def test155 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 18 → Fin 52 := ![36,24,1,2,3,5,6,42,8,40,18,34,12,13,14,15,16,17]

theorem node156 : Proves ledger selector156 := by
  refine divide (g := {5,3,1,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node152 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node153 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node154 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node155 (by decide +kernel)

def selector157 : Fin 18 → Fin 52 := ![36,24,1,19,3,5,6,7,8,40,42,34,12,13,14,15,16,17]

def test157 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 18 → Fin 52 := ![36,24,1,2,3,19,6,7,8,40,42,34,12,13,14,15,16,17]

def test158 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 18 → Fin 52 := ![36,24,1,2,19,5,6,7,8,40,42,34,12,13,14,15,16,17]

def test159 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node159 : Proves ledger selector159 :=
  PaidTree.accepted (P := test159) (by decide +kernel)

def selector160 : Fin 18 → Fin 52 := ![36,19,1,2,3,5,6,7,8,40,42,34,12,13,14,15,16,17]

def test160 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 18 → Fin 52 := ![36,24,1,2,3,5,6,7,8,40,42,34,12,13,14,15,16,17]

theorem node161 : Proves ledger selector161 := by
  refine divide (g := {3,5,4,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node157 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node158 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node159 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node160 (by decide +kernel)

def selector162 : Fin 18 → Fin 52 := ![36,42,1,19,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test162 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 18 → Fin 52 := ![36,42,1,2,3,19,6,7,8,40,18,34,12,13,14,15,16,17]

def test163 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 18 → Fin 52 := ![36,42,1,2,3,5,6,19,8,40,18,34,12,13,14,15,16,17]

def test164 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 18 → Fin 52 := ![36,42,1,2,19,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test165 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 18 → Fin 52 := ![36,42,1,2,3,5,6,7,8,40,19,34,12,13,14,15,16,17]

def test166 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node166 : Proves ledger selector166 :=
  PaidTree.accepted (P := test166) (by decide +kernel)

def selector167 : Fin 18 → Fin 52 := ![36,42,1,2,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

theorem node167 : Proves ledger selector167 := by
  refine divide (g := {3,5,7,4,10}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node162 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node163 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node164 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node165 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node166 (by decide +kernel)

def selector168 : Fin 18 → Fin 52 := ![36,24,43,44,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test168 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 18 → Fin 52 := ![36,24,43,2,3,44,6,7,8,40,18,34,12,13,14,15,16,17]

def test169 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 18 → Fin 52 := ![36,24,43,2,44,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test170 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 18 → Fin 52 := ![36,24,43,2,3,5,6,44,8,40,18,34,12,13,14,15,16,17]

def test171 : PaidTree.Plan ledger 18 :=
  (.endCut face69)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 18 → Fin 52 := ![36,24,43,2,3,5,6,7,8,40,18,44,12,13,14,15,16,17]

def test172 : PaidTree.Plan ledger 18 :=
  (.endCut face71)

theorem node172 : Proves ledger selector172 :=
  PaidTree.accepted (P := test172) (by decide +kernel)

def selector173 : Fin 18 → Fin 52 := ![36,24,43,2,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

theorem node173 : Proves ledger selector173 := by
  refine divide (g := {3,5,4,7,11}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 44) node168 (by decide +kernel)
  · exact take_child (i := 5) (t := 44) node169 (by decide +kernel)
  · exact take_child (i := 4) (t := 44) node170 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node171 (by decide +kernel)
  · exact take_child (i := 11) (t := 44) node172 (by decide +kernel)

def selector174 : Fin 18 → Fin 52 := ![36,24,42,2,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test174 : PaidTree.Plan ledger 18 :=
  (.fork r9 11 2 (.endCut face71) (.proved selector173 node173))

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 18 → Fin 52 := ![36,24,1,2,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

theorem node175 : Proves ledger selector175 := by
  refine divide (g := {3,5,4,7,10,1,2}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 42) node149 (by decide +kernel)
  · exact take_child (i := 5) (t := 42) node150 (by decide +kernel)
  · exact take_child (i := 4) (t := 42) node151 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node156 (by decide +kernel)
  · exact take_child (i := 10) (t := 42) node161 (by decide +kernel)
  · exact take_child (i := 1) (t := 42) node167 (by decide +kernel)
  · exact take_child (i := 2) (t := 42) node174 (by decide +kernel)

def selector176 : Fin 18 → Fin 52 := ![30,24,36,35,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test176 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 18 → Fin 52 := ![30,24,36,2,35,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test177 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 18 → Fin 52 := ![30,24,36,2,3,35,6,7,8,40,18,34,12,13,14,15,16,17]

def test178 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 18 → Fin 52 := ![30,24,36,2,3,19,6,35,8,40,18,34,12,13,14,15,16,17]

def test179 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node179 : Proves ledger selector179 :=
  PaidTree.accepted (P := test179) (by decide +kernel)

def selector180 : Fin 18 → Fin 52 := ![30,24,36,19,3,5,6,35,8,40,18,34,12,13,14,15,16,17]

def test180 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 18 → Fin 52 := ![30,24,36,2,19,5,6,35,8,40,18,34,12,13,14,15,16,17]

def test181 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 18 → Fin 52 := ![30,19,36,2,3,5,6,35,8,40,18,34,12,13,14,15,16,17]

def test182 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 18 → Fin 52 := ![30,24,36,2,3,5,6,35,8,40,18,34,12,13,14,15,16,17]

theorem node183 : Proves ledger selector183 := by
  refine divide (g := {5,3,4,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 19) node179 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node180 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node181 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node182 (by decide +kernel)

def selector184 : Fin 18 → Fin 52 := ![35,24,36,44,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test184 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 18 → Fin 52 := ![35,24,36,2,3,44,6,7,8,40,18,34,12,13,14,15,16,17]

def test185 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 18 → Fin 52 := ![35,24,36,2,44,5,6,7,8,40,18,34,12,13,14,15,16,17]

def test186 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 18 → Fin 52 := ![35,24,36,2,3,5,6,44,8,40,18,34,12,13,14,15,16,17]

def test187 : PaidTree.Plan ledger 18 :=
  (.endCut face69)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 18 → Fin 52 := ![35,24,36,2,3,5,6,7,8,40,18,44,12,13,14,15,16,17]

def test188 : PaidTree.Plan ledger 18 :=
  (.endCut face71)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 18 → Fin 52 := ![35,24,36,2,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

theorem node189 : Proves ledger selector189 := by
  refine divide (g := {3,5,4,7,11}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 44) node184 (by decide +kernel)
  · exact take_child (i := 5) (t := 44) node185 (by decide +kernel)
  · exact take_child (i := 4) (t := 44) node186 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node187 (by decide +kernel)
  · exact take_child (i := 11) (t := 44) node188 (by decide +kernel)

def selector190 : Fin 18 → Fin 52 := ![30,24,36,2,3,5,6,7,8,40,18,35,12,13,14,15,16,17]

def test190 : PaidTree.Plan ledger 18 :=
  (.endCut face92)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 18 → Fin 52 := ![30,24,36,2,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

theorem node191 : Proves ledger selector191 := by
  refine divide (g := {3,4,5,7,0,11}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 35) node176 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node177 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node178 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node183 (by decide +kernel)
  · exact take_child (i := 0) (t := 35) node189 (by decide +kernel)
  · exact take_child (i := 11) (t := 35) node190 (by decide +kernel)

def selector192 : Fin 18 → Fin 52 := ![30,24,1,2,3,5,6,7,8,40,18,36,12,13,14,15,16,17]

def test192 : PaidTree.Plan ledger 18 :=
  (.endCut face93)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 18 → Fin 52 := ![30,24,1,2,3,5,6,7,8,40,18,34,12,13,14,15,16,17]

theorem node193 : Proves ledger selector193 := by
  refine divide (g := {3,5,4,7,0,2,11}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 36) node141 (by decide +kernel)
  · exact take_child (i := 5) (t := 36) node142 (by decide +kernel)
  · exact take_child (i := 4) (t := 36) node143 (by decide +kernel)
  · exact take_child (i := 7) (t := 36) node148 (by decide +kernel)
  · exact take_child (i := 0) (t := 36) node175 (by decide +kernel)
  · exact take_child (i := 2) (t := 36) node191 (by decide +kernel)
  · exact take_child (i := 11) (t := 36) node192 (by decide +kernel)

def selector194 : Fin 18 → Fin 52 := ![21,24,1,2,3,5,6,7,8,9,18,11,12,13,14,15,16,17]

def test194 : PaidTree.Plan ledger 18 :=
  (.fork r12 1 11 (.proved selector57 node57) (.fork r11 9 11 (.fork r7 10 0 (.proved selector67 node67) (.proved selector107 node107)) (.fork r7 10 0 (.proved selector118 node118) (.fork r10 0 9 (.proved selector140 node140) (.proved selector193 node193)))))

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 18 → Fin 52 := ![21,0,1,2,19,5,6,24,8,22,18,11,12,13,14,15,16,17]

def test195 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 18 → Fin 52 := ![21,0,1,19,3,5,6,24,8,22,18,11,12,13,14,15,16,17]

def test196 : PaidTree.Plan ledger 18 :=
  (.endCut face27)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)

def selector197 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,19,8,22,18,11,12,13,14,15,16,17]

def test197 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node197 : Proves ledger selector197 :=
  PaidTree.accepted (P := test197) (by decide +kernel)

def selector198 : Fin 18 → Fin 52 := ![21,0,1,2,3,19,6,24,8,22,18,11,12,13,14,15,16,17]

def test198 : PaidTree.Plan ledger 18 :=
  (.fork r2 4 9 (.endCut face38) (.endCut face29))

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,24,8,22,18,11,12,13,14,15,16,17]

theorem node199 : Proves ledger selector199 := by
  refine divide (g := {4,3,7,5}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node195 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node196 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node197 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node198 (by decide +kernel)

def selector200 : Fin 18 → Fin 52 := ![21,22,1,19,3,5,6,24,8,9,18,11,12,13,14,15,16,17]

def test200 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 18 → Fin 52 := ![21,22,1,2,3,5,6,19,8,9,18,11,12,13,14,15,16,17]

def test201 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 18 → Fin 52 := ![21,22,1,2,3,19,6,24,8,9,18,11,12,13,14,15,16,17]

def test202 : PaidTree.Plan ledger 18 :=
  (.fork r4 5 11 (.fork r2 4 1 (.endCut face98) (.endCut face99)) (.endCut face97))

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 18 → Fin 52 := ![21,22,1,2,19,5,6,24,8,9,18,11,12,13,14,15,16,17]

def test203 : PaidTree.Plan ledger 18 :=
  (.fork r4 4 11 (.endCut face36) (.endCut face57))

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 18 → Fin 52 := ![21,22,1,2,3,5,6,24,8,9,18,11,12,13,14,15,16,17]

theorem node204 : Proves ledger selector204 := by
  refine divide (g := {3,7,5,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node200 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node201 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node202 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node203 (by decide +kernel)

def selector205 : Fin 18 → Fin 52 := ![21,0,1,2,3,22,6,24,8,9,18,11,12,13,14,15,16,17]

def test205 : PaidTree.Plan ledger 18 :=
  (.fork r2 4 5 (.endCut face98) (.endCut face99))

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,24,8,9,18,11,12,13,14,15,16,17]

theorem node206 : Proves ledger selector206 := by
  refine divide (g := {9,1,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 22) node199 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node204 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node205 (by decide +kernel)

def selector207 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,7,8,9,18,11,12,13,14,15,16,17]

theorem node207 : Proves ledger selector207 := by
  refine divide (g := {9,1,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 24) node51 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node194 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node206 (by decide +kernel)

def selector208 : Fin 18 → Fin 52 := ![21,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17]

def test208 : PaidTree.Plan ledger 18 :=
  (.fork r13 0 10 (.proved selector42 node42) (.proved selector207 node207))

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17]

def test209 : PaidTree.Plan ledger 18 :=
  (.fork r1 1 9 (.fork r14 10 12 (.endCut face34) (.endCut face103)) (.fork r14 10 12 (.endCut face29) (.endCut face103)))

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,7,8,19,11,12,13,14,15,16,17]

def test210 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 18 → Fin 52 := ![21,0,1,2,19,4,5,6,7,8,18,11,12,13,14,15,16,17]

def test211 : PaidTree.Plan ledger 18 :=
  (.endCut face38)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 18 → Fin 52 := ![21,0,1,19,3,4,5,6,7,8,18,11,12,13,14,15,16,17]

def test212 : PaidTree.Plan ledger 18 :=
  (.endCut face27)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,19,8,18,11,12,13,14,15,16,17]

def test213 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,19,6,7,8,18,11,12,13,14,15,16,17]

def test214 : PaidTree.Plan ledger 18 :=
  (.endCut face29)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,7,8,18,11,12,13,14,15,16,17]

theorem node215 : Proves ledger selector215 := by
  refine divide (g := {10,4,3,8,6}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 19) node210 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node211 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node212 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node213 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node214 (by decide +kernel)

def selector216 : Fin 18 → Fin 52 := ![21,18,1,2,3,4,5,6,19,8,9,11,12,13,14,15,16,17]

def test216 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 18 → Fin 52 := ![21,18,1,19,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test217 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 18 → Fin 52 := ![21,19,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test218 : PaidTree.Plan ledger 18 :=
  (.fork r4 1 11 (.endCut face32) (.endCut face60))

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 18 → Fin 52 := ![21,18,1,2,19,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test219 : PaidTree.Plan ledger 18 :=
  (.fork r4 4 11 (.endCut face36) (.endCut face57))

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 18 → Fin 52 := ![21,18,1,2,3,4,19,6,7,8,9,11,12,13,14,15,16,17]

def test220 : PaidTree.Plan ledger 18 :=
  (.fork r4 6 11 (.endCut face34) (.endCut face35))

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 18 → Fin 52 := ![21,18,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node221 : Proves ledger selector221 := by
  refine divide (g := {8,3,1,4,6}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 19) node216 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node217 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node218 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node219 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node220 (by decide +kernel)

def selector222 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test222 : PaidTree.Plan ledger 18 :=
  (.fork r0 10 1 (.proved selector215 node215) (.proved selector221 node221))

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,7,8,24,18,12,13,14,15,16,17]

def test223 : PaidTree.Plan ledger 18 :=
  (.endCut face104)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 18 → Fin 52 := ![21,24,1,47,3,4,5,6,7,8,9,18,50,13,14,15,16,17]

def test224 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,47,6,7,8,9,18,50,13,14,15,16,17]

def test225 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 18 → Fin 52 := ![21,25,1,2,3,4,5,6,47,8,9,18,50,13,14,15,16,17]

def test226 : PaidTree.Plan ledger 18 :=
  (.endCut face30)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 18 → Fin 52 := ![21,24,1,25,3,4,5,6,47,8,9,18,50,13,14,15,16,17]

def test227 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,25,6,47,8,9,18,50,13,14,15,16,17]

def test228 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 18 → Fin 52 := ![21,24,1,2,25,4,5,6,47,8,9,18,50,13,14,15,16,17]

def test229 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 18 → Fin 52 := ![21,24,25,2,3,4,5,6,47,8,9,18,50,13,14,15,16,17]

def test230 : PaidTree.Plan ledger 18 :=
  (.endCut face106)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,5,6,47,8,9,18,50,13,14,15,16,17]

theorem node231 : Proves ledger selector231 := by
  refine divide (g := {1,3,6,4,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 25) node226 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node227 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node228 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node229 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node230 (by decide +kernel)

def selector232 : Fin 18 → Fin 52 := ![21,25,1,2,3,4,5,6,7,8,9,47,50,13,14,15,16,17]

def test232 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 18 → Fin 52 := ![21,24,1,25,3,4,5,6,7,8,9,47,50,13,14,15,16,17]

def test233 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,25,6,7,8,9,47,50,13,14,15,16,17]

def test234 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 18 → Fin 52 := ![21,24,25,2,3,4,5,6,7,8,9,47,50,13,14,15,16,17]

def test235 : PaidTree.Plan ledger 18 :=
  (.endCut face106)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 18 → Fin 52 := ![21,24,1,2,25,4,5,6,7,8,9,47,50,13,14,15,16,17]

def test236 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,5,6,7,8,9,47,50,13,14,15,16,17]

theorem node237 : Proves ledger selector237 := by
  refine divide (g := {1,3,6,2,4}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 25) node232 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node233 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node234 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node235 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node236 (by decide +kernel)

def selector238 : Fin 18 → Fin 52 := ![21,24,1,2,47,4,5,6,7,8,9,18,50,13,14,15,16,17]

def test238 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,5,6,7,8,47,18,50,13,14,15,16,17]

def test239 : PaidTree.Plan ledger 18 :=
  (.endCut face104)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 18 → Fin 52 := ![21,24,47,2,3,4,5,6,7,8,9,18,50,13,14,15,16,17]

def test240 : PaidTree.Plan ledger 18 :=
  (.endCut face106)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,5,6,7,8,9,18,50,13,14,15,16,17]

theorem node241 : Proves ledger selector241 := by
  refine divide (g := {3,6,8,11,4,10,2}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 47) node224 (by decide +kernel)
  · exact take_child (i := 6) (t := 47) node225 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node231 (by decide +kernel)
  · exact take_child (i := 11) (t := 47) node237 (by decide +kernel)
  · exact take_child (i := 4) (t := 47) node238 (by decide +kernel)
  · exact take_child (i := 10) (t := 47) node239 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node240 (by decide +kernel)

def selector242 : Fin 18 → Fin 52 := ![21,24,1,2,3,4,5,6,7,8,9,18,12,13,14,15,16,17]

def test242 : PaidTree.Plan ledger 18 :=
  (.fork r16 2 12 (.fork r8 1 12 (.fork r15 11 12 (.endCut face60) (.endCut face106)) (.endCut face106)) (.proved selector241 node241))

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,24,8,48,18,12,13,14,15,16,17]

def test243 : PaidTree.Plan ledger 18 :=
  (.endCut face104)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 18 → Fin 52 := ![21,48,1,2,3,4,5,6,25,8,9,18,50,13,14,15,16,17]

def test244 : PaidTree.Plan ledger 18 :=
  (.endCut face109)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 18 → Fin 52 := ![21,48,1,25,3,4,5,6,24,8,9,18,50,13,14,15,16,17]

def test245 : PaidTree.Plan ledger 18 :=
  (.endCut face31)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 18 → Fin 52 := ![21,48,1,2,3,4,25,6,24,8,9,18,50,13,14,15,16,17]

def test246 : PaidTree.Plan ledger 18 :=
  (.endCut face35)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 18 → Fin 52 := ![21,48,1,2,25,4,5,6,24,8,9,18,50,13,14,15,16,17]

def test247 : PaidTree.Plan ledger 18 :=
  (.endCut face57)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 18 → Fin 52 := ![21,48,25,2,3,4,5,6,24,8,9,18,50,13,14,15,16,17]

def test248 : PaidTree.Plan ledger 18 :=
  (.endCut face106)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 18 → Fin 52 := ![21,48,1,2,3,4,5,6,24,8,9,18,50,13,14,15,16,17]

theorem node249 : Proves ledger selector249 := by
  refine divide (g := {8,3,6,4,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 25) node244 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node245 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node246 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node247 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node248 (by decide +kernel)

def selector250 : Fin 18 → Fin 52 := ![21,48,1,2,3,4,5,6,24,8,9,18,12,13,14,15,16,17]

def test250 : PaidTree.Plan ledger 18 :=
  (.fork r16 2 12 (.fork r8 8 12 (.endCut face109) (.endCut face106)) (.proved selector249 node249))

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,48,8,46,18,12,13,14,15,16,17]

def test251 : PaidTree.Plan ledger 18 :=
  (.endCut face104)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 18 → Fin 52 := ![21,46,1,2,3,4,5,6,48,8,9,18,12,13,14,15,16,17]

def test252 : PaidTree.Plan ledger 18 :=
  (.endCut face109)

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 18 → Fin 52 := ![21,0,1,2,46,4,5,6,48,8,9,18,12,13,14,15,16,17]

def test253 : PaidTree.Plan ledger 18 :=
  (.endCut face110)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,48,8,9,18,12,13,14,15,16,17]

theorem node254 : Proves ledger selector254 := by
  refine divide (g := {10,1,4}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 46) node251 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node252 (by decide +kernel)
  · exact take_child (i := 4) (t := 46) node253 (by decide +kernel)

def selector255 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,24,8,9,18,12,13,14,15,16,17]

theorem node255 : Proves ledger selector255 := by
  refine divide (g := {10,1,8}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 48) node243 (by decide +kernel)
  · exact take_child (i := 1) (t := 48) node250 (by decide +kernel)
  · exact take_child (i := 8) (t := 48) node254 (by decide +kernel)

def selector256 : Fin 18 → Fin 52 := ![21,0,1,2,3,4,5,6,7,8,9,18,12,13,14,15,16,17]

theorem node256 : Proves ledger selector256 := by
  refine divide (g := {10,1,8}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 24) node223 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node242 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node255 (by decide +kernel)

def selector257 : Fin 18 → Fin 52 := ![18,0,1,2,3,4,5,6,7,8,24,10,12,13,14,15,16,17]

def test257 : PaidTree.Plan ledger 18 :=
  (.endCut face111)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 18 → Fin 52 := ![18,24,1,2,3,4,47,6,7,8,9,10,12,13,14,15,16,17]

def test258 : PaidTree.Plan ledger 18 :=
  (.endCut face5)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 18 → Fin 52 := ![18,24,1,47,3,4,5,6,7,8,9,10,12,13,14,15,16,17]

def test259 : PaidTree.Plan ledger 18 :=
  (.endCut face7)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 18 → Fin 52 := ![18,24,1,2,3,4,25,6,47,8,49,10,50,13,14,15,16,17]

def test260 : PaidTree.Plan ledger 18 :=
  (.endCut face5)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 18 → Fin 52 := ![18,24,1,25,3,4,5,6,47,8,49,10,50,13,14,15,16,17]

def test261 : PaidTree.Plan ledger 18 :=
  (.endCut face7)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 18 → Fin 52 := ![18,25,1,2,3,4,5,6,47,8,49,10,50,13,14,15,16,17]

def test262 : PaidTree.Plan ledger 18 :=
  (.endCut face112)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 18 → Fin 52 := ![18,24,25,2,3,4,5,6,47,8,49,10,50,13,14,15,16,17]

def test263 : PaidTree.Plan ledger 18 :=
  (.endCut face69)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 18 → Fin 52 := ![18,24,1,2,25,4,5,6,47,8,49,10,50,13,14,15,16,17]

def test264 : PaidTree.Plan ledger 18 :=
  (.endCut face8)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint731
