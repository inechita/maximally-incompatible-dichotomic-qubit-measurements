import QubitMeasurements.Seven.TenJoint152Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector199 : Fin 14 → Fin 166 := ![23,0,1,2,3,4,118,6,7,15,9,11,12,13]

def test199 : PaidTree.Plan ledger 14 :=
  (.fork r26 12 1 (.fork r18 13 1 (.fork r14 13 1 (.fork r9 12 1 (.fork r93 1 0 (.fork r12 13 2 (.fork r11 10 9 (.fork r90 9 0 (.endCut face174) (.proved selector181 node181)) (.endCut face17)) (.endCut face19)) (.fork r10 13 1 (.fork r0 12 1 (.fork r92 1 0 (.endCut face6) (.fork r91 13 2 (.fork r6 11 2 (.endCut face2) (.endCut face106)) (.endCut face106))) (.endCut face6)) (.proved selector187 node187))) (.fork r94 12 11 (.proved selector192 node192) (.fork r7 12 9 (.endCut face173) (.endCut face132)))) (.fork r6 11 2 (.fork r13 13 9 (.fork r7 12 9 (.endCut face173) (.endCut face132)) (.endCut face132)) (.endCut face19))) (.fork r17 13 9 (.fork r16 9 1 (.endCut face132) (.fork r15 13 9 (.fork r7 12 9 (.fork r6 11 2 (.endCut face173) (.endCut face19)) (.endCut face132)) (.endCut face132))) (.endCut face132))) (.fork r11 10 9 (.fork r17 13 9 (.fork r34 12 10 (.fork r15 13 9 (.fork r48 13 2 (.endCut face174) (.endCut face19)) (.fork r6 11 2 (.endCut face17) (.endCut face19))) (.fork r21 12 9 (.proved selector198 node198) (.endCut face132))) (.fork r34 12 10 (.fork r6 11 2 (.endCut face177) (.endCut face19)) (.endCut face132))) (.fork r34 12 9 (.fork r88 9 1 (.endCut face132) (.fork r95 13 9 (.endCut face17) (.endCut face132))) (.endCut face132))))

theorem node199 : Proves ledger selector199 :=
  PaidTree.accepted (P := test199) (by decide +kernel)

def selector200 : Fin 14 → Fin 166 := ![23,0,1,2,3,4,14,6,7,118,9,11,12,13]

def test200 : PaidTree.Plan ledger 14 :=
  (.fork r26 12 1 (.fork r36 13 7 (.fork r9 12 1 (.endCut face4) (.endCut face132)) (.fork r18 13 1 (.fork r9 12 1 (.endCut face102) (.endCut face132)) (.endCut face132))) (.endCut face132))

theorem node200 : Proves ledger selector200 :=
  PaidTree.accepted (P := test200) (by decide +kernel)

def selector201 : Fin 14 → Fin 166 := ![23,0,118,2,3,4,14,6,7,15,9,11,12,13]

def test201 : PaidTree.Plan ledger 14 :=
  (.fork r26 12 1 (.fork r8 12 6 (.endCut face180) (.fork r9 12 1 (.endCut face180) (.fork r7 12 9 (.endCut face19) (.endCut face132)))) (.fork r21 12 9 (.fork r75 6 1 (.endCut face19) (.fork r96 12 6 (.endCut face265) (.endCut face19))) (.endCut face132)))

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 14 → Fin 166 := ![23,0,1,2,118,4,14,6,7,15,9,11,12,13]

def test202 : PaidTree.Plan ledger 14 :=
  (.fork r26 12 1 (.fork r97 12 7 (.fork r36 13 7 (.endCut face5) (.endCut face88)) (.fork r9 12 1 (.endCut face88) (.endCut face85))) (.endCut face24))

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 14 → Fin 166 := ![23,0,1,2,3,4,14,6,7,15,9,11,12,13]

theorem node203 : Proves ledger selector203 := by
  refine divide (g := {5,6,9,2,4}) (t := 118) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 118) node175 (by decide +kernel)
  · exact take_child (i := 6) (t := 118) node199 (by decide +kernel)
  · exact take_child (i := 9) (t := 118) node200 (by decide +kernel)
  · exact take_child (i := 2) (t := 118) node201 (by decide +kernel)
  · exact take_child (i := 4) (t := 118) node202 (by decide +kernel)

def selector204 : Fin 14 → Fin 166 := ![14,14,1,2,125,4,5,6,7,15,18,11,12,23]

def test204 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 14 → Fin 166 := ![14,14,1,2,3,4,5,6,7,32,125,11,43,47]

def test205 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 14 → Fin 166 := ![14,14,1,2,3,32,5,6,7,15,125,11,43,47]

def test206 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 14 → Fin 166 := ![14,14,32,2,3,4,5,6,7,15,125,11,43,47]

def test207 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node207 : Proves ledger selector207 :=
  PaidTree.accepted (P := test207) (by decide +kernel)

def selector208 : Fin 14 → Fin 166 := ![14,14,1,2,32,4,5,6,7,15,125,11,43,47]

def test208 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 14 → Fin 166 := ![14,14,1,32,3,4,5,6,7,15,125,11,43,47]

def test209 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 14 → Fin 166 := ![14,14,1,2,3,4,5,6,7,15,125,11,43,47]

theorem node210 : Proves ledger selector210 := by
  refine divide (g := {9,5,2,4,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node205 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node206 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node207 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node208 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node209 (by decide +kernel)

def selector211 : Fin 14 → Fin 166 := ![33,14,1,2,3,4,5,6,7,61,125,11,47,128]

def test211 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 14 → Fin 166 := ![33,14,1,2,61,4,5,6,7,15,125,11,47,128]

def test212 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 14 → Fin 166 := ![33,14,1,61,3,4,5,6,7,15,125,11,47,128]

def test213 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 14 → Fin 166 := ![33,14,61,2,3,4,5,6,7,15,125,11,47,128]

def test214 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node214 : Proves ledger selector214 :=
  PaidTree.accepted (P := test214) (by decide +kernel)

def selector215 : Fin 14 → Fin 166 := ![33,14,1,2,3,4,5,6,7,15,125,11,47,128]

theorem node215 : Proves ledger selector215 := by
  refine divide (g := {9,4,3,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 61) node211 (by decide +kernel)
  · exact take_child (i := 4) (t := 61) node212 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node213 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node214 (by decide +kernel)

def selector216 : Fin 14 → Fin 166 := ![33,14,1,2,80,4,128,6,7,15,125,11,47,23]

def test216 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 14 → Fin 166 := ![33,14,1,80,3,4,128,6,7,15,125,11,47,23]

def test217 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 14 → Fin 166 := ![33,14,80,2,3,4,128,6,7,15,125,11,47,23]

def test218 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 14 → Fin 166 := ![33,14,1,2,3,4,128,6,7,80,125,11,47,23]

def test219 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 14 → Fin 166 := ![33,14,1,2,3,80,128,6,7,15,125,11,47,23]

def test220 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 14 → Fin 166 := ![33,80,1,2,3,4,128,6,7,15,125,11,47,23]

def test221 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 14 → Fin 166 := ![33,14,1,2,3,4,128,6,7,15,125,11,47,23]

theorem node222 : Proves ledger selector222 := by
  refine divide (g := {4,3,2,9,5,1}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 80) node216 (by decide +kernel)
  · exact take_child (i := 3) (t := 80) node217 (by decide +kernel)
  · exact take_child (i := 2) (t := 80) node218 (by decide +kernel)
  · exact take_child (i := 9) (t := 80) node219 (by decide +kernel)
  · exact take_child (i := 5) (t := 80) node220 (by decide +kernel)
  · exact take_child (i := 1) (t := 80) node221 (by decide +kernel)

def selector223 : Fin 14 → Fin 166 := ![14,14,1,2,3,4,5,6,7,15,125,11,12,23]

def test223 : PaidTree.Plan ledger 14 :=
  (.fork r23 13 12 (.fork r24 12 0 (.proved selector210 node210) (.fork r98 13 6 (.fork r21 12 9 (.endCut face187) (.endCut face132)) (.fork r24 12 1 (.endCut face188) (.endCut face189)))) (.fork r3 13 0 (.fork r99 12 9 (.endCut face187) (.endCut face132)) (.fork r100 13 6 (.proved selector215 node215) (.proved selector222 node222))))

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 14 → Fin 166 := ![14,14,1,2,3,125,5,6,7,15,18,11,12,23]

def test224 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 14 → Fin 166 := ![14,14,1,125,3,4,5,6,7,15,18,11,12,23]

def test225 : PaidTree.Plan ledger 14 :=
  (.endCut face191)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 14 → Fin 166 := ![125,14,1,2,129,4,5,6,7,15,18,11,51,23]

def test226 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 14 → Fin 166 := ![125,14,1,2,3,129,5,6,7,15,18,11,51,23]

def test227 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 14 → Fin 166 := ![125,14,129,2,3,4,5,6,7,15,18,11,51,23]

def test228 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 14 → Fin 166 := ![125,14,1,129,3,4,5,6,7,15,18,11,51,23]

def test229 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,5,6,7,129,18,11,51,23]

def test230 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.fork r29 12 10 (.endCut face193) (.endCut face132)) (.endCut face200))

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,5,6,7,15,129,11,51,23]

def test231 : PaidTree.Plan ledger 14 :=
  (.fork r3 13 1 (.endCut face187) (.fork r100 13 6 (.endCut face56) (.endCut face174)))

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 14 → Fin 166 := ![125,14,1,2,3,35,129,6,7,15,18,11,51,33]

def test232 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 14 → Fin 166 := ![125,14,1,2,35,4,129,6,7,15,18,11,51,33]

def test233 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 14 → Fin 166 := ![125,14,35,2,3,4,129,6,7,15,18,11,51,33]

def test234 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,129,6,7,15,35,11,51,33]

def test235 : PaidTree.Plan ledger 14 :=
  (.endCut face187)

theorem node235 : Proves ledger selector235 :=
  PaidTree.accepted (P := test235) (by decide +kernel)

def selector236 : Fin 14 → Fin 166 := ![125,35,1,2,3,4,129,6,7,15,18,11,51,33]

def test236 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,129,6,7,15,18,11,51,33]

theorem node237 : Proves ledger selector237 := by
  refine divide (g := {5,4,2,10,1}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 35) node232 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node233 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node234 (by decide +kernel)
  · exact take_child (i := 10) (t := 35) node235 (by decide +kernel)
  · exact take_child (i := 1) (t := 35) node236 (by decide +kernel)

def selector238 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,129,6,7,15,18,11,51,23]

def test238 : PaidTree.Plan ledger 14 :=
  (.fork r3 13 1 (.proved selector237 node237) (.endCut face174))

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,5,6,7,15,18,11,51,23]

theorem node239 : Proves ledger selector239 := by
  refine divide (g := {4,5,2,3,9,10,6}) (t := 129) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 129) node226 (by decide +kernel)
  · exact take_child (i := 5) (t := 129) node227 (by decide +kernel)
  · exact take_child (i := 2) (t := 129) node228 (by decide +kernel)
  · exact take_child (i := 3) (t := 129) node229 (by decide +kernel)
  · exact take_child (i := 9) (t := 129) node230 (by decide +kernel)
  · exact take_child (i := 10) (t := 129) node231 (by decide +kernel)
  · exact take_child (i := 6) (t := 129) node238 (by decide +kernel)

def selector240 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,5,6,7,17,51,11,12,23]

def test240 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 14 → Fin 166 := ![125,14,1,2,17,4,5,6,7,15,51,11,12,23]

def test241 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 14 → Fin 166 := ![125,14,1,2,3,17,5,6,7,15,51,11,12,23]

def test242 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 14 → Fin 166 := ![125,14,1,17,3,4,5,6,7,15,51,11,12,23]

def test243 : PaidTree.Plan ledger 14 :=
  (.endCut face191)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 14 → Fin 166 := ![125,14,17,2,3,4,5,6,7,15,51,11,12,23]

def test244 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 9 (.endCut face195) (.endCut face132))

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 14 → Fin 166 := ![125,14,28,2,3,4,17,6,7,15,51,11,20,23]

def test245 : PaidTree.Plan ledger 14 :=
  (.endCut face195)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 14 → Fin 166 := ![125,14,1,2,28,4,17,6,7,15,51,11,20,23]

def test246 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 14 → Fin 166 := ![125,28,1,2,3,4,17,6,7,15,51,11,20,23]

def test247 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,17,6,7,28,51,11,20,23]

def test248 : PaidTree.Plan ledger 14 :=
  (.endCut face216)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,17,6,7,15,51,11,20,23]

theorem node249 : Proves ledger selector249 := by
  refine divide (g := {2,4,1,9}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 28) node245 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node246 (by decide +kernel)
  · exact take_child (i := 1) (t := 28) node247 (by decide +kernel)
  · exact take_child (i := 9) (t := 28) node248 (by decide +kernel)

def selector250 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,17,6,7,15,51,11,12,23]

def test250 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 9 (.proved selector249 node249) (.endCut face132))

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,5,6,7,15,51,11,12,23]

theorem node251 : Proves ledger selector251 := by
  refine divide (g := {9,4,5,3,2,6}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 17) node240 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node241 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node242 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node243 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node244 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node250 (by decide +kernel)

def selector252 : Fin 14 → Fin 166 := ![125,14,1,2,3,4,5,6,7,15,18,11,12,23]

def test252 : PaidTree.Plan ledger 14 :=
  (.fork r34 12 10 (.proved selector239 node239) (.proved selector251 node251))

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 14 → Fin 166 := ![14,14,1,2,3,4,5,6,7,15,18,11,12,23]

theorem node253 : Proves ledger selector253 := by
  refine divide (g := {4,10,5,3,0}) (t := 125) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 125) node204 (by decide +kernel)
  · exact take_child (i := 10) (t := 125) node223 (by decide +kernel)
  · exact take_child (i := 5) (t := 125) node224 (by decide +kernel)
  · exact take_child (i := 3) (t := 125) node225 (by decide +kernel)
  · exact take_child (i := 0) (t := 125) node252 (by decide +kernel)

def selector254 : Fin 14 → Fin 166 := ![23,14,32,2,3,4,5,6,7,15,18,11,43,23]

def test254 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 14 → Fin 166 := ![23,14,1,2,32,4,5,6,7,15,18,11,43,23]

def test255 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 14 → Fin 166 := ![23,14,1,2,3,32,5,6,7,15,18,11,43,23]

def test256 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 14 → Fin 166 := ![23,14,1,2,3,4,5,6,7,32,18,11,43,23]

def test257 : PaidTree.Plan ledger 14 :=
  (.fork r42 11 6 (.endCut face193) (.endCut face17))

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 14 → Fin 166 := ![23,14,1,32,3,4,5,6,7,15,18,11,43,23]

def test258 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 14 → Fin 166 := ![23,14,1,2,3,4,5,6,7,15,18,11,43,23]

theorem node259 : Proves ledger selector259 := by
  refine divide (g := {2,4,5,9,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 32) node254 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node255 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node256 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node257 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node258 (by decide +kernel)

def selector260 : Fin 14 → Fin 166 := ![23,43,1,2,17,4,5,6,7,15,18,11,51,23]

def test260 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 14 → Fin 166 := ![23,43,1,2,3,17,5,6,7,15,18,11,51,23]

def test261 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 14 → Fin 166 := ![23,43,17,2,3,4,5,6,7,15,18,11,51,23]

def test262 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 14 → Fin 166 := ![23,43,1,17,3,4,5,6,7,15,18,11,51,23]

def test263 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 14 → Fin 166 := ![23,43,1,2,3,83,5,75,7,17,18,11,51,23]

def test264 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 14 → Fin 166 := ![23,43,83,2,3,4,5,75,7,17,18,11,51,23]

def test265 : PaidTree.Plan ledger 14 :=
  (.endCut face207)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 14 → Fin 166 := ![23,43,1,2,83,4,5,75,7,17,18,11,51,23]

def test266 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,5,75,7,17,83,11,51,23]

def test267 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 14 → Fin 166 := ![23,43,1,83,3,4,5,75,7,17,18,11,51,23]

def test268 : PaidTree.Plan ledger 14 :=
  (.fork r102 12 3 (.fork r101 6 3 (.endCut face174) (.endCut face209)) (.endCut face209))

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,5,75,7,17,18,11,51,23]

theorem node269 : Proves ledger selector269 := by
  refine divide (g := {5,2,4,10,3}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 83) node264 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node265 (by decide +kernel)
  · exact take_child (i := 4) (t := 83) node266 (by decide +kernel)
  · exact take_child (i := 10) (t := 83) node267 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node268 (by decide +kernel)

def selector270 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,5,6,7,17,18,11,51,23]

def test270 : PaidTree.Plan ledger 14 :=
  (.fork r53 11 7 (.endCut face193) (.proved selector269 node269))

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,17,6,7,15,18,11,51,23]

def test271 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,5,6,7,15,18,11,51,23]

theorem node272 : Proves ledger selector272 := by
  refine divide (g := {4,5,2,3,9,6}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 17) node260 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node261 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node262 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node263 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node270 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node271 (by decide +kernel)

def selector273 : Fin 14 → Fin 166 := ![23,43,1,2,3,131,5,6,7,15,51,11,20,23]

def test273 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 14 → Fin 166 := ![23,43,1,2,131,4,5,6,7,15,51,11,20,23]

def test274 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,131,6,7,15,51,11,20,23]

def test275 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,5,6,7,131,51,11,20,23]

def test276 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 14 → Fin 166 := ![23,43,1,2,3,4,5,6,7,15,51,11,20,23]

theorem node277 : Proves ledger selector277 := by
  refine divide (g := {5,4,6,9}) (t := 131) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 131) node273 (by decide +kernel)
  · exact take_child (i := 4) (t := 131) node274 (by decide +kernel)
  · exact take_child (i := 6) (t := 131) node275 (by decide +kernel)
  · exact take_child (i := 9) (t := 131) node276 (by decide +kernel)

def selector278 : Fin 14 → Fin 166 := ![23,23,61,2,3,4,5,6,7,15,18,11,51,42]

def test278 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 14 → Fin 166 := ![23,23,1,2,61,4,5,6,7,15,18,11,51,42]

def test279 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 14 → Fin 166 := ![23,23,1,61,3,4,5,6,7,15,18,11,51,42]

def test280 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,61,18,11,51,42]

def test281 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.endCut face193) (.endCut face200))

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,15,18,11,51,42]

theorem node282 : Proves ledger selector282 := by
  refine divide (g := {2,4,3,9}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 61) node278 (by decide +kernel)
  · exact take_child (i := 4) (t := 61) node279 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node280 (by decide +kernel)
  · exact take_child (i := 9) (t := 61) node281 (by decide +kernel)

def selector283 : Fin 14 → Fin 166 := ![23,23,1,2,110,4,5,6,7,42,18,11,51,22]

def test283 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 14 → Fin 166 := ![23,23,1,2,3,110,5,6,7,42,18,11,51,22]

def test284 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,110,6,7,42,18,11,51,22]

def test285 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.endCut face17) (.endCut face19))

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 14 → Fin 166 := ![23,23,110,2,3,4,5,6,7,42,18,11,51,22]

def test286 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 14 → Fin 166 := ![23,23,1,110,3,4,5,6,7,42,18,11,51,22]

def test287 : PaidTree.Plan ledger 14 :=
  (.endCut face191)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,42,110,11,51,22]

def test288 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,42,18,11,51,22]

theorem node289 : Proves ledger selector289 := by
  refine divide (g := {4,5,6,2,3,10}) (t := 110) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 110) node283 (by decide +kernel)
  · exact take_child (i := 5) (t := 110) node284 (by decide +kernel)
  · exact take_child (i := 6) (t := 110) node285 (by decide +kernel)
  · exact take_child (i := 2) (t := 110) node286 (by decide +kernel)
  · exact take_child (i := 3) (t := 110) node287 (by decide +kernel)
  · exact take_child (i := 10) (t := 110) node288 (by decide +kernel)

def selector290 : Fin 14 → Fin 166 := ![23,23,1,2,3,17,5,6,7,15,51,11,12,42]

def test290 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,17,51,11,12,42]

def test291 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 14 → Fin 166 := ![23,23,1,17,3,4,5,6,7,15,51,11,12,42]

def test292 : PaidTree.Plan ledger 14 :=
  (.endCut face191)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 14 → Fin 166 := ![23,23,1,2,17,4,5,6,7,15,51,11,12,42]

def test293 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 14 → Fin 166 := ![23,23,17,2,3,4,5,6,7,15,51,11,12,42]

def test294 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 9 (.fork r47 12 9 (.endCut face200) (.endCut face132)) (.endCut face132))

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,17,6,7,15,51,11,12,42]

def test295 : PaidTree.Plan ledger 14 :=
  (.fork r103 13 12 (.fork r21 12 9 (.endCut face174) (.endCut face132)) (.endCut face174))

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,15,51,11,12,42]

theorem node296 : Proves ledger selector296 := by
  refine divide (g := {5,9,3,4,2,6}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 17) node290 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node291 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node292 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node293 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node294 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node295 (by decide +kernel)

def selector297 : Fin 14 → Fin 166 := ![23,23,83,2,3,4,5,6,7,22,18,11,12,13]

def test297 : PaidTree.Plan ledger 14 :=
  (.endCut face207)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 14 → Fin 166 := ![23,23,1,2,3,83,5,6,7,22,18,11,12,13]

def test298 : PaidTree.Plan ledger 14 :=
  (.endCut face202)

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 14 → Fin 166 := ![23,23,1,2,83,4,5,6,7,22,18,11,12,13]

def test299 : PaidTree.Plan ledger 14 :=
  (.endCut face203)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,22,83,11,12,13]

def test300 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 14 → Fin 166 := ![23,23,1,83,3,4,5,6,7,22,18,11,12,13]

def test301 : PaidTree.Plan ledger 14 :=
  (.fork r105 12 3 (.fork r104 11 3 (.endCut face208) (.endCut face208)) (.endCut face206))

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 14 → Fin 166 := ![23,23,1,2,3,4,5,6,7,22,18,11,12,13]

theorem node302 : Proves ledger selector302 := by
  refine divide (g := {2,5,4,10,3}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 83) node297 (by decide +kernel)
  · exact take_child (i := 5) (t := 83) node298 (by decide +kernel)
  · exact take_child (i := 4) (t := 83) node299 (by decide +kernel)
  · exact take_child (i := 10) (t := 83) node300 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node301 (by decide +kernel)

def selector303 : Fin 14 → Fin 166 := ![14,14,1,2,83,4,5,6,7,18,9,11,12,13]

def test303 : PaidTree.Plan ledger 14 :=
  (.endCut face203)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 14 → Fin 166 := ![14,14,83,2,3,4,5,6,7,18,9,11,12,13]

def test304 : PaidTree.Plan ledger 14 :=
  (.endCut face207)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 14 → Fin 166 := ![14,14,1,2,3,83,5,6,7,18,9,11,12,13]

def test305 : PaidTree.Plan ledger 14 :=
  (.endCut face202)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 14 → Fin 166 := ![14,14,1,2,3,4,5,6,7,83,9,11,12,13]

def test306 : PaidTree.Plan ledger 14 :=
  (.endCut face132)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 14 → Fin 166 := ![14,14,1,83,3,4,5,6,7,18,9,11,12,13]

def test307 : PaidTree.Plan ledger 14 :=
  (.fork r50 12 7 (.endCut face208) (.fork r105 12 3 (.endCut face208) (.endCut face76)))

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 14 → Fin 166 := ![14,14,1,2,3,4,5,6,7,18,9,11,12,13]

theorem node308 : Proves ledger selector308 := by
  refine divide (g := {4,2,5,9,3}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 83) node303 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node304 (by decide +kernel)
  · exact take_child (i := 5) (t := 83) node305 (by decide +kernel)
  · exact take_child (i := 9) (t := 83) node306 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node307 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
