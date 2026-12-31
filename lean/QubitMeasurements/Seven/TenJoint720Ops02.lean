import QubitMeasurements.Seven.TenJoint720Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector218 : Fin 15 → Fin 191 := ![0,1,2,75,3,15,79,7,8,9,10,11,12,13,14]

theorem node218 : Proves ledger selector218 := by
  refine divide (g := {2,5,0,9,7,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 17) node194 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node195 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node196 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node197 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node198 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node217 (by decide +kernel)

def selector219 : Fin 15 → Fin 191 := ![56,1,2,75,79,15,48,7,8,9,10,11,12,13,14]

def test219 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 15 → Fin 191 := ![49,1,2,75,79,56,48,7,8,9,10,11,12,18,14]

def test220 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 15 → Fin 191 := ![0,1,2,75,79,56,48,7,8,49,10,11,12,18,14]

def test221 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node221 : Proves ledger selector221 :=
  PaidTree.accepted (P := test221) (by decide +kernel)

def selector222 : Fin 15 → Fin 191 := ![0,1,49,75,79,56,48,7,8,9,10,11,12,18,14]

def test222 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face192) (.endCut face125))

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 15 → Fin 191 := ![0,1,2,75,79,56,48,49,8,9,10,11,12,18,14]

def test223 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face29) (.fork r30 7 12 (.endCut face29) (.endCut face296)))

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 15 → Fin 191 := ![0,1,2,75,79,56,49,7,8,9,10,11,12,18,14]

def test224 : PaidTree.Plan ledger 15 :=
  (.fork r71 1 6 (.fork r60 6 13 (.fork r76 13 1 (.endCut face505) (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.endCut face136)))) (.fork r28 6 11 (.endCut face505) (.fork r34 6 14 (.endCut face505) (.endCut face154)))) (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face192) (.endCut face505)))))

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 15 → Fin 191 := ![0,1,2,75,79,56,48,7,8,9,10,11,12,18,14]

theorem node225 : Proves ledger selector225 := by
  refine divide (g := {0,9,2,7,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node220 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node221 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node222 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node223 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node224 (by decide +kernel)

def selector226 : Fin 15 → Fin 191 := ![0,1,2,75,79,56,48,7,8,9,10,11,12,13,14]

def test226 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector225 node225))

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,48,7,8,56,10,11,12,13,14]

def test227 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 15 → Fin 191 := ![0,1,56,75,79,15,48,7,8,9,10,11,12,13,14]

def test228 : PaidTree.Plan ledger 15 :=
  (.endCut face192)

theorem node228 : Proves ledger selector228 :=
  PaidTree.accepted (P := test228) (by decide +kernel)

def selector229 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,48,56,8,9,10,11,12,13,14]

def test229 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 15 → Fin 191 := ![16,56,2,75,79,15,73,7,8,9,10,11,12,13,14]

def test230 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 15 → Fin 191 := ![0,56,16,75,79,15,73,7,8,9,10,11,12,13,14]

def test231 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 15 → Fin 191 := ![0,56,2,75,79,16,73,7,8,9,10,11,12,13,14]

def test232 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.endCut face136))))

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,73,7,8,16,10,11,12,13,14]

def test233 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,73,16,8,9,10,11,12,13,14]

def test234 : PaidTree.Plan ledger 15 :=
  (.fork r11 7 11 (.endCut face29) (.fork r77 7 6 (.endCut face29) (.endCut face224)))

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,73,7,8,9,10,11,12,13,14]

theorem node235 : Proves ledger selector235 := by
  refine divide (g := {0,2,5,9,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node230 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node231 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node232 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node233 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node234 (by decide +kernel)

def selector236 : Fin 15 → Fin 191 := ![49,56,2,75,79,15,48,7,8,9,10,93,12,18,14]

def test236 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 15 → Fin 191 := ![0,56,49,75,79,15,48,7,8,9,10,93,12,18,14]

def test237 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,48,7,8,49,10,93,12,18,14]

def test238 : PaidTree.Plan ledger 15 :=
  (.endCut face404)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,48,49,8,9,10,93,12,18,14]

def test239 : PaidTree.Plan ledger 15 :=
  (.endCut face679)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 15 → Fin 191 := ![16,56,2,75,79,15,49,7,8,9,10,93,12,18,66]

def test240 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 15 → Fin 191 := ![0,56,16,75,79,15,49,7,8,9,10,93,12,18,66]

def test241 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,49,7,8,16,10,93,12,18,66]

def test242 : PaidTree.Plan ledger 15 :=
  (.endCut face226)

theorem node242 : Proves ledger selector242 :=
  PaidTree.accepted (P := test242) (by decide +kernel)

def selector243 : Fin 15 → Fin 191 := ![0,56,2,75,79,16,49,7,8,9,10,93,12,18,66]

def test243 : PaidTree.Plan ledger 15 :=
  (.fork r60 6 13 (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.endCut face663))) (.fork r30 6 12 (.endCut face627) (.endCut face227)))

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,49,16,8,9,10,93,12,18,66]

def test244 : PaidTree.Plan ledger 15 :=
  (.endCut face228)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,49,7,8,9,10,93,12,18,66]

theorem node245 : Proves ledger selector245 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node240 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node241 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node242 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node243 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node244 (by decide +kernel)

def selector246 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,49,7,8,9,10,93,12,18,14]

def test246 : PaidTree.Plan ledger 15 :=
  (.fork r55 0 14 (.endCut face465) (.proved selector245 node245))

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,48,7,8,9,10,93,12,18,14]

theorem node247 : Proves ledger selector247 := by
  refine divide (g := {0,2,9,7,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node236 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node237 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node238 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node239 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node246 (by decide +kernel)

def selector248 : Fin 15 → Fin 191 := ![0,56,2,75,79,15,48,7,8,9,10,11,12,13,14]

def test248 : PaidTree.Plan ledger 15 :=
  (.fork r56 6 11 (.proved selector235 node235) (.fork r4 0 13 (.endCut face465) (.fork r53 0 11 (.endCut face465) (.proved selector247 node247))))

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 15 → Fin 191 := ![49,1,2,75,79,15,48,7,56,9,10,11,12,18,14]

def test249 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 15 → Fin 191 := ![0,1,49,75,79,15,48,7,56,9,10,11,12,18,14]

def test250 : PaidTree.Plan ledger 15 :=
  (.fork r71 1 2 (.endCut face294) (.endCut face101))

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,48,7,56,49,10,11,12,18,14]

def test251 : PaidTree.Plan ledger 15 :=
  (.endCut face295)

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,48,49,56,9,10,11,12,18,14]

def test252 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face29) (.fork r30 7 12 (.endCut face29) (.endCut face296)))

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 15 → Fin 191 := ![16,1,2,75,79,15,98,7,56,9,10,11,12,18,66]

def test253 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node253 : Proves ledger selector253 :=
  PaidTree.accepted (P := test253) (by decide +kernel)

def selector254 : Fin 15 → Fin 191 := ![0,1,16,75,79,15,98,7,56,9,10,11,12,18,66]

def test254 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,98,7,56,16,10,11,12,18,66]

def test255 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,98,16,56,9,10,11,12,18,66]

def test256 : PaidTree.Plan ledger 15 :=
  (.fork r5 7 1 (.endCut face29) (.endCut face222))

theorem node256 : Proves ledger selector256 :=
  PaidTree.accepted (P := test256) (by decide +kernel)

def selector257 : Fin 15 → Fin 191 := ![0,1,2,75,79,16,98,7,56,9,10,11,12,18,66]

def test257 : PaidTree.Plan ledger 15 :=
  (.fork r6 5 13 (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r78 0 5 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))))) (.fork r47 1 5 (.fork r11 5 11 (.endCut face136) (.endCut face663)) (.fork r78 0 13 (.endCut face465) (.endCut face505))))

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,98,7,56,9,10,11,12,18,66]

theorem node258 : Proves ledger selector258 := by
  refine divide (g := {0,2,9,7,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node253 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node254 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node255 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node256 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node257 (by decide +kernel)

def selector259 : Fin 15 → Fin 191 := ![16,1,2,75,79,15,52,7,56,9,10,11,12,98,66]

def test259 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 15 → Fin 191 := ![0,1,16,75,79,15,52,7,56,9,10,11,12,98,66]

def test260 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,52,7,56,16,10,11,12,98,66]

def test261 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 15 → Fin 191 := ![0,1,2,75,79,16,52,7,56,9,10,11,12,98,66]

def test262 : PaidTree.Plan ledger 15 :=
  (.fork r11 5 11 (.endCut face505) (.endCut face627))

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,52,16,56,9,10,11,12,98,66]

def test263 : PaidTree.Plan ledger 15 :=
  (.endCut face235)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,52,7,56,9,10,11,12,98,66]

theorem node264 : Proves ledger selector264 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node259 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node260 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node261 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node262 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node263 (by decide +kernel)

def selector265 : Fin 15 → Fin 191 := ![17,1,2,75,79,15,113,7,56,9,10,52,12,98,66]

def test265 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 15 → Fin 191 := ![0,1,17,75,79,15,113,7,56,9,10,52,12,98,66]

def test266 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,113,7,56,17,10,52,12,98,66]

def test267 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 15 → Fin 191 := ![0,1,2,75,79,17,113,7,56,9,10,52,12,98,66]

def test268 : PaidTree.Plan ledger 15 :=
  (.endCut face505)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,113,17,56,9,10,52,12,98,66]

def test269 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 15 → Fin 191 := ![16,17,2,75,79,15,113,7,56,9,10,52,90,98,99]

def test270 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 15 → Fin 191 := ![0,17,16,75,79,15,113,7,56,9,10,52,90,98,99]

def test271 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 15 → Fin 191 := ![0,17,2,75,79,15,113,7,56,16,10,52,90,98,99]

def test272 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 15 → Fin 191 := ![0,17,2,75,79,16,113,7,56,9,10,52,90,98,99]

def test273 : PaidTree.Plan ledger 15 :=
  (.endCut face627)

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 15 → Fin 191 := ![0,17,2,75,79,15,113,16,56,9,10,52,90,98,99]

def test274 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 15 → Fin 191 := ![0,17,2,75,79,15,113,7,56,9,10,52,90,98,99]

theorem node275 : Proves ledger selector275 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node270 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node271 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node272 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node273 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node274 (by decide +kernel)

def selector276 : Fin 15 → Fin 191 := ![0,17,2,75,79,15,113,7,56,9,10,52,12,98,66]

def test276 : PaidTree.Plan ledger 15 :=
  (.fork r80 0 14 (.endCut face465) (.fork r79 4 12 (.endCut face267) (.proved selector275 node275)))

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,113,7,56,9,10,52,12,98,66]

theorem node277 : Proves ledger selector277 := by
  refine divide (g := {0,2,9,5,7,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 17) node265 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node266 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node267 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node268 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node269 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node276 (by decide +kernel)

def selector278 : Fin 15 → Fin 191 := ![80,1,2,75,79,15,51,7,56,9,10,52,12,98,113]

def test278 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 15 → Fin 191 := ![0,1,80,75,79,15,51,7,56,9,10,52,12,98,113]

def test279 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,51,7,56,80,10,52,12,98,113]

def test280 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 15 → Fin 191 := ![0,1,2,75,79,80,51,7,56,9,10,52,12,98,113]

def test281 : PaidTree.Plan ledger 15 :=
  (.endCut face505)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,51,80,56,9,10,52,12,98,113]

def test282 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 15 → Fin 191 := ![0,1,2,75,80,15,51,7,56,9,10,52,12,98,113]

def test283 : PaidTree.Plan ledger 15 :=
  (.endCut face247)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 15 → Fin 191 := ![16,80,2,75,79,15,51,7,56,9,10,52,90,98,113]

def test284 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 15 → Fin 191 := ![0,80,16,75,79,15,51,7,56,9,10,52,90,98,113]

def test285 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,51,7,56,16,10,52,90,98,113]

def test286 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 15 → Fin 191 := ![0,80,2,75,79,16,51,7,56,9,10,52,90,98,113]

def test287 : PaidTree.Plan ledger 15 :=
  (.endCut face627)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,51,16,56,9,10,52,90,98,113]

def test288 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,51,7,56,9,10,52,90,98,113]

theorem node289 : Proves ledger selector289 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node284 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node285 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node286 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node287 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node288 (by decide +kernel)

def selector290 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,51,7,56,9,10,52,12,98,113]

def test290 : PaidTree.Plan ledger 15 :=
  (.fork r79 4 12 (.endCut face215) (.proved selector289 node289))

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,51,7,56,9,10,52,12,98,113]

theorem node291 : Proves ledger selector291 := by
  refine divide (g := {0,2,9,5,7,4,1}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 80) node278 (by decide +kernel)
  · exact take_child (i := 2) (t := 80) node279 (by decide +kernel)
  · exact take_child (i := 9) (t := 80) node280 (by decide +kernel)
  · exact take_child (i := 5) (t := 80) node281 (by decide +kernel)
  · exact take_child (i := 7) (t := 80) node282 (by decide +kernel)
  · exact take_child (i := 4) (t := 80) node283 (by decide +kernel)
  · exact take_child (i := 1) (t := 80) node290 (by decide +kernel)

def selector292 : Fin 15 → Fin 191 := ![16,50,2,75,79,15,114,7,56,9,10,52,51,98,113]

def test292 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 15 → Fin 191 := ![0,50,16,75,79,15,114,7,56,9,10,52,51,98,113]

def test293 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 15 → Fin 191 := ![0,50,2,75,79,15,114,7,56,16,10,52,51,98,113]

def test294 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 15 → Fin 191 := ![0,50,2,75,79,16,114,7,56,9,10,52,51,98,113]

def test295 : PaidTree.Plan ledger 15 :=
  (.endCut face627)

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 15 → Fin 191 := ![0,50,2,75,79,15,114,16,56,9,10,52,51,98,113]

def test296 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 15 → Fin 191 := ![0,50,2,75,79,15,114,7,56,9,10,52,51,98,113]

theorem node297 : Proves ledger selector297 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node292 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node293 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node294 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node295 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node296 (by decide +kernel)

def selector298 : Fin 15 → Fin 191 := ![80,1,2,75,79,15,50,7,56,9,10,52,51,98,113]

def test298 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 15 → Fin 191 := ![0,1,80,75,79,15,50,7,56,9,10,52,51,98,113]

def test299 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,50,7,56,80,10,52,51,98,113]

def test300 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,50,80,56,9,10,52,51,98,113]

def test301 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 15 → Fin 191 := ![0,1,2,75,80,15,50,7,56,9,10,52,51,98,113]

def test302 : PaidTree.Plan ledger 15 :=
  (.endCut face247)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 15 → Fin 191 := ![0,1,2,75,79,80,50,7,56,9,10,52,51,98,113]

def test303 : PaidTree.Plan ledger 15 :=
  (.endCut face505)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 15 → Fin 191 := ![16,80,2,75,79,15,107,7,56,9,10,52,51,98,113]

def test304 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 15 → Fin 191 := ![0,80,16,75,79,15,107,7,56,9,10,52,51,98,113]

def test305 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,107,7,56,16,10,52,51,98,113]

def test306 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 15 → Fin 191 := ![0,80,2,75,79,16,107,7,56,9,10,52,51,98,113]

def test307 : PaidTree.Plan ledger 15 :=
  (.endCut face627)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,107,16,56,9,10,52,51,98,113]

def test308 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,107,7,56,9,10,52,51,98,113]

theorem node309 : Proves ledger selector309 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node304 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node305 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node306 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node307 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node308 (by decide +kernel)

def selector310 : Fin 15 → Fin 191 := ![0,80,2,75,79,15,50,7,56,9,10,52,51,98,113]

def test310 : PaidTree.Plan ledger 15 :=
  (.fork r84 6 13 (.proved selector309 node309) (.fork r83 0 11 (.endCut face465) (.endCut face255)))

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,50,7,56,9,10,52,51,98,113]

theorem node311 : Proves ledger selector311 := by
  refine divide (g := {0,2,9,7,4,5,1}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 80) node298 (by decide +kernel)
  · exact take_child (i := 2) (t := 80) node299 (by decide +kernel)
  · exact take_child (i := 9) (t := 80) node300 (by decide +kernel)
  · exact take_child (i := 7) (t := 80) node301 (by decide +kernel)
  · exact take_child (i := 4) (t := 80) node302 (by decide +kernel)
  · exact take_child (i := 5) (t := 80) node303 (by decide +kernel)
  · exact take_child (i := 1) (t := 80) node310 (by decide +kernel)

def selector312 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,49,7,56,9,10,11,12,18,14]

def test312 : PaidTree.Plan ledger 15 :=
  (.fork r55 0 14 (.endCut face465) (.fork r60 6 13 (.proved selector258 node258) (.fork r28 6 11 (.proved selector264 node264) (.fork r85 6 14 (.proved selector277 node277) (.fork r30 6 12 (.proved selector291 node291) (.fork r71 1 6 (.fork r82 6 11 (.proved selector297 node297) (.fork r81 1 10 (.endCut face335) (.endCut face333))) (.proved selector311 node311)))))))

theorem node312 : Proves ledger selector312 :=
  PaidTree.accepted (P := test312) (by decide +kernel)

def selector313 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,48,7,56,9,10,11,12,18,14]

theorem node313 : Proves ledger selector313 := by
  refine divide (g := {0,2,9,7,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node249 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node250 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node251 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node252 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node312 (by decide +kernel)

def selector314 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,48,7,56,9,10,11,12,13,14]

def test314 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector313 node313))

theorem node314 : Proves ledger selector314 :=
  PaidTree.accepted (P := test314) (by decide +kernel)

def selector315 : Fin 15 → Fin 191 := ![0,1,2,75,79,15,48,7,8,9,10,11,12,13,14]

theorem node315 : Proves ledger selector315 := by
  refine divide (g := {0,5,9,2,7,1,8}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 56) node219 (by decide +kernel)
  · exact take_child (i := 5) (t := 56) node226 (by decide +kernel)
  · exact take_child (i := 9) (t := 56) node227 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node228 (by decide +kernel)
  · exact take_child (i := 7) (t := 56) node229 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node248 (by decide +kernel)
  · exact take_child (i := 8) (t := 56) node314 (by decide +kernel)

def selector316 : Fin 15 → Fin 191 := ![0,1,2,75,3,15,48,7,8,9,10,11,12,13,14]

def test316 : PaidTree.Plan ledger 15 :=
  (.fork r70 6 4 (.proved selector218 node218) (.proved selector315 node315))

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,48,75,8,9,10,11,12,13,14]

def test317 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 15 → Fin 191 := ![49,75,2,43,3,15,48,7,8,9,10,11,12,13,14]

def test318 : PaidTree.Plan ledger 15 :=
  (.endCut face256)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 15 → Fin 191 := ![0,75,49,43,3,15,48,7,8,9,10,11,12,13,14]

def test319 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,48,7,8,49,10,11,12,13,14]

def test320 : PaidTree.Plan ledger 15 :=
  (.fork r51 9 13 (.endCut face694) (.endCut face259))

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 15 → Fin 191 := ![0,75,30,43,3,15,78,7,8,9,10,11,12,13,14]

def test321 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 15 → Fin 191 := ![45,75,2,43,3,30,78,7,8,9,10,11,12,13,14]

def test322 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 15 → Fin 191 := ![0,75,45,43,3,30,78,7,8,9,10,11,12,13,14]

def test323 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 15 → Fin 191 := ![0,75,2,45,3,30,78,7,8,9,10,11,12,13,14]

def test324 : PaidTree.Plan ledger 15 :=
  (.endCut face571)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 15 → Fin 191 := ![0,75,2,43,3,30,78,7,8,45,10,11,12,13,14]

def test325 : PaidTree.Plan ledger 15 :=
  (.endCut face90)

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 15 → Fin 191 := ![0,75,2,43,3,30,78,45,8,9,10,11,12,13,14]

def test326 : PaidTree.Plan ledger 15 :=
  (.endCut face94)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 15 → Fin 191 := ![0,75,2,43,3,30,78,7,8,9,10,11,12,13,14]

theorem node327 : Proves ledger selector327 := by
  refine divide (g := {0,2,3,9,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node322 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node323 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node324 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node325 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node326 (by decide +kernel)

def selector328 : Fin 15 → Fin 191 := ![30,75,2,43,3,15,78,7,8,9,10,11,12,13,14]

def test328 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,78,7,8,30,10,11,12,13,14]

def test329 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,78,30,8,9,10,11,12,13,14]

def test330 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 15 → Fin 191 := ![0,75,16,43,3,15,78,7,30,9,10,11,12,13,14]

def test331 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 15 → Fin 191 := ![0,75,2,43,3,16,78,7,30,9,10,11,12,13,14]

def test332 : PaidTree.Plan ledger 15 :=
  (.endCut face261)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 15 → Fin 191 := ![16,75,2,43,3,15,78,7,30,9,10,11,12,13,14]

def test333 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,78,7,30,16,10,11,12,13,14]

def test334 : PaidTree.Plan ledger 15 :=
  (.endCut face90)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,78,16,30,9,10,11,12,13,14]

def test335 : PaidTree.Plan ledger 15 :=
  (.endCut face262)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,78,7,30,9,10,11,12,13,14]

theorem node336 : Proves ledger selector336 := by
  refine divide (g := {2,5,0,9,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node331 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node332 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node333 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node334 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node335 (by decide +kernel)

def selector337 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,78,7,8,9,10,11,12,13,14]

theorem node337 : Proves ledger selector337 := by
  refine divide (g := {2,5,0,9,7,8}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 30) node321 (by decide +kernel)
  · exact take_child (i := 5) (t := 30) node327 (by decide +kernel)
  · exact take_child (i := 0) (t := 30) node328 (by decide +kernel)
  · exact take_child (i := 9) (t := 30) node329 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node330 (by decide +kernel)
  · exact take_child (i := 8) (t := 30) node336 (by decide +kernel)

def selector338 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,49,7,8,9,10,11,12,13,14]

def test338 : PaidTree.Plan ledger 15 :=
  (.fork r89 6 8 (.proved selector337 node337) (.fork r28 6 11 (.fork r55 0 14 (.endCut face88) (.fork r88 8 11 (.endCut face215) (.fork r87 1 13 (.fork r86 5 4 (.endCut face267) (.endCut face267)) (.endCut face267)))) (.fork r51 6 13 (.fork r55 0 14 (.endCut face88) (.endCut face267)) (.fork r34 6 14 (.fork r55 0 14 (.endCut face88) (.endCut face267)) (.fork r30 6 12 (.endCut face267) (.fork r82 6 11 (.endCut face267) (.endCut face268)))))))

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,48,49,8,9,10,11,12,13,14]

def test339 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face29) (.fork r51 7 13 (.endCut face29) (.fork r34 7 14 (.endCut face29) (.fork r30 7 12 (.endCut face29) (.fork r89 7 8 (.endCut face29) (.fork r82 7 11 (.endCut face29) (.fork r54 7 13 (.endCut face29) (.endCut face270))))))))

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
