import QubitMeasurements.Seven.TenJoint1544AltOps00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector197 : Fin 13 → Fin 227 := ![77,78,79,113,132,95,83,84,85,97,87,88,98]

theorem node197 : Proves ledger selector197 := by
  refine divide (g := {6,10,2,5,1,8,0}) (t := 100) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 100) node190 (by decide +kernel)
  · exact take_child (i := 10) (t := 100) node191 (by decide +kernel)
  · exact take_child (i := 2) (t := 100) node192 (by decide +kernel)
  · exact take_child (i := 5) (t := 100) node193 (by decide +kernel)
  · exact take_child (i := 1) (t := 100) node194 (by decide +kernel)
  · exact take_child (i := 8) (t := 100) node195 (by decide +kernel)
  · exact take_child (i := 0) (t := 100) node196 (by decide +kernel)

def selector198 : Fin 13 → Fin 227 := ![77,78,79,113,130,95,83,84,132,97,87,88,98]

def test198 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node198 : Proves ledger selector198 :=
  PaidTree.accepted (P := test198) (by decide +kernel)

def selector199 : Fin 13 → Fin 227 := ![77,78,79,113,130,95,83,84,85,97,87,88,98]

theorem node199 : Proves ledger selector199 := by
  refine divide (g := {6,2,10,0,4,8}) (t := 132) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 132) node186 (by decide +kernel)
  · exact take_child (i := 2) (t := 132) node187 (by decide +kernel)
  · exact take_child (i := 10) (t := 132) node188 (by decide +kernel)
  · exact take_child (i := 0) (t := 132) node189 (by decide +kernel)
  · exact take_child (i := 4) (t := 132) node197 (by decide +kernel)
  · exact take_child (i := 8) (t := 132) node198 (by decide +kernel)

def selector200 : Fin 13 → Fin 227 := ![77,78,79,102,130,95,83,84,85,97,87,88,98]

theorem node200 : Proves ledger selector200 := by
  refine divide (g := {6,10,2,0,1,8,3}) (t := 113) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 113) node180 (by decide +kernel)
  · exact take_child (i := 10) (t := 113) node181 (by decide +kernel)
  · exact take_child (i := 2) (t := 113) node182 (by decide +kernel)
  · exact take_child (i := 0) (t := 113) node183 (by decide +kernel)
  · exact take_child (i := 1) (t := 113) node184 (by decide +kernel)
  · exact take_child (i := 8) (t := 113) node185 (by decide +kernel)
  · exact take_child (i := 3) (t := 113) node199 (by decide +kernel)

def selector201 : Fin 13 → Fin 227 := ![77,78,79,114,104,134,105,84,85,97,87,88,98]

def test201 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node201 : Proves ledger selector201 :=
  PaidTree.accepted (P := test201) (by decide +kernel)

def selector202 : Fin 13 → Fin 227 := ![77,78,79,114,104,134,83,84,85,97,105,88,98]

def test202 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node202 : Proves ledger selector202 :=
  PaidTree.accepted (P := test202) (by decide +kernel)

def selector203 : Fin 13 → Fin 227 := ![77,78,105,114,104,134,83,84,85,97,87,88,98]

def test203 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node203 : Proves ledger selector203 :=
  PaidTree.accepted (P := test203) (by decide +kernel)

def selector204 : Fin 13 → Fin 227 := ![105,78,79,114,104,134,83,84,85,97,87,88,98]

def test204 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node204 : Proves ledger selector204 :=
  PaidTree.accepted (P := test204) (by decide +kernel)

def selector205 : Fin 13 → Fin 227 := ![77,105,79,114,104,134,83,84,85,97,87,88,98]

def test205 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node205 : Proves ledger selector205 :=
  PaidTree.accepted (P := test205) (by decide +kernel)

def selector206 : Fin 13 → Fin 227 := ![77,78,79,114,104,134,83,84,105,97,87,88,98]

def test206 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node206 : Proves ledger selector206 :=
  PaidTree.accepted (P := test206) (by decide +kernel)

def selector207 : Fin 13 → Fin 227 := ![77,78,79,114,104,134,83,84,85,97,87,88,98]

theorem node207 : Proves ledger selector207 := by
  refine divide (g := {6,10,2,0,1,8}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node201 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node202 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node203 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node204 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node205 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node206 (by decide +kernel)

def selector208 : Fin 13 → Fin 227 := ![77,78,79,135,104,102,105,84,85,97,87,88,98]

def test208 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node208 : Proves ledger selector208 :=
  PaidTree.accepted (P := test208) (by decide +kernel)

def selector209 : Fin 13 → Fin 227 := ![77,78,79,135,104,102,83,84,85,97,105,88,98]

def test209 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node209 : Proves ledger selector209 :=
  PaidTree.accepted (P := test209) (by decide +kernel)

def selector210 : Fin 13 → Fin 227 := ![77,78,105,135,104,102,83,84,85,97,87,88,98]

def test210 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node210 : Proves ledger selector210 :=
  PaidTree.accepted (P := test210) (by decide +kernel)

def selector211 : Fin 13 → Fin 227 := ![105,78,79,135,104,102,83,84,85,97,87,88,98]

def test211 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node211 : Proves ledger selector211 :=
  PaidTree.accepted (P := test211) (by decide +kernel)

def selector212 : Fin 13 → Fin 227 := ![77,105,79,135,104,102,83,84,85,97,87,88,98]

def test212 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node212 : Proves ledger selector212 :=
  PaidTree.accepted (P := test212) (by decide +kernel)

def selector213 : Fin 13 → Fin 227 := ![77,78,79,135,104,102,83,84,105,97,87,88,98]

def test213 : PaidTree.Plan ledger 13 :=
  (.endCut face221)

theorem node213 : Proves ledger selector213 :=
  PaidTree.accepted (P := test213) (by decide +kernel)

def selector214 : Fin 13 → Fin 227 := ![77,78,79,135,104,102,83,84,85,97,87,88,98]

theorem node214 : Proves ledger selector214 := by
  refine divide (g := {6,10,2,0,1,8}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node208 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node209 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node210 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node211 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node212 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node213 (by decide +kernel)

def selector215 : Fin 13 → Fin 227 := ![77,78,79,134,104,135,105,84,85,97,87,88,98]

def test215 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node215 : Proves ledger selector215 :=
  PaidTree.accepted (P := test215) (by decide +kernel)

def selector216 : Fin 13 → Fin 227 := ![77,78,79,134,104,135,83,84,85,97,105,88,98]

def test216 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node216 : Proves ledger selector216 :=
  PaidTree.accepted (P := test216) (by decide +kernel)

def selector217 : Fin 13 → Fin 227 := ![77,78,105,134,104,135,83,84,85,97,87,88,98]

def test217 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node217 : Proves ledger selector217 :=
  PaidTree.accepted (P := test217) (by decide +kernel)

def selector218 : Fin 13 → Fin 227 := ![105,78,79,134,104,135,83,84,85,97,87,88,98]

def test218 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node218 : Proves ledger selector218 :=
  PaidTree.accepted (P := test218) (by decide +kernel)

def selector219 : Fin 13 → Fin 227 := ![77,105,79,134,104,135,83,84,85,97,87,88,98]

def test219 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node219 : Proves ledger selector219 :=
  PaidTree.accepted (P := test219) (by decide +kernel)

def selector220 : Fin 13 → Fin 227 := ![77,78,79,134,104,135,83,84,105,97,87,88,98]

def test220 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node220 : Proves ledger selector220 :=
  PaidTree.accepted (P := test220) (by decide +kernel)

def selector221 : Fin 13 → Fin 227 := ![77,78,79,134,104,135,83,84,85,97,87,88,98]

theorem node221 : Proves ledger selector221 := by
  refine divide (g := {6,10,2,0,1,8}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node215 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node216 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node217 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node218 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node219 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node220 (by decide +kernel)

def selector222 : Fin 13 → Fin 227 := ![77,78,79,136,114,102,105,84,85,97,87,88,98]

def test222 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node222 : Proves ledger selector222 :=
  PaidTree.accepted (P := test222) (by decide +kernel)

def selector223 : Fin 13 → Fin 227 := ![77,78,79,136,114,102,83,84,85,97,105,88,98]

def test223 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node223 : Proves ledger selector223 :=
  PaidTree.accepted (P := test223) (by decide +kernel)

def selector224 : Fin 13 → Fin 227 := ![77,78,105,136,114,102,83,84,85,97,87,88,98]

def test224 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node224 : Proves ledger selector224 :=
  PaidTree.accepted (P := test224) (by decide +kernel)

def selector225 : Fin 13 → Fin 227 := ![105,78,79,136,114,102,83,84,85,97,87,88,98]

def test225 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node225 : Proves ledger selector225 :=
  PaidTree.accepted (P := test225) (by decide +kernel)

def selector226 : Fin 13 → Fin 227 := ![77,78,79,136,114,102,83,84,105,97,87,88,98]

def test226 : PaidTree.Plan ledger 13 :=
  (.endCut face221)

theorem node226 : Proves ledger selector226 :=
  PaidTree.accepted (P := test226) (by decide +kernel)

def selector227 : Fin 13 → Fin 227 := ![77,105,79,136,114,102,83,84,85,97,87,88,98]

def test227 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node227 : Proves ledger selector227 :=
  PaidTree.accepted (P := test227) (by decide +kernel)

def selector228 : Fin 13 → Fin 227 := ![77,78,79,136,114,102,83,84,85,97,87,88,98]

theorem node228 : Proves ledger selector228 := by
  refine divide (g := {6,10,2,0,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node222 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node223 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node224 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node225 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node226 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node227 (by decide +kernel)

def selector229 : Fin 13 → Fin 227 := ![77,78,79,118,114,136,105,84,85,97,87,88,98]

def test229 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node229 : Proves ledger selector229 :=
  PaidTree.accepted (P := test229) (by decide +kernel)

def selector230 : Fin 13 → Fin 227 := ![77,78,79,118,114,136,83,84,85,97,105,88,98]

def test230 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node230 : Proves ledger selector230 :=
  PaidTree.accepted (P := test230) (by decide +kernel)

def selector231 : Fin 13 → Fin 227 := ![77,78,105,118,114,136,83,84,85,97,87,88,98]

def test231 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node231 : Proves ledger selector231 :=
  PaidTree.accepted (P := test231) (by decide +kernel)

def selector232 : Fin 13 → Fin 227 := ![105,78,79,118,114,136,83,84,85,97,87,88,98]

def test232 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node232 : Proves ledger selector232 :=
  PaidTree.accepted (P := test232) (by decide +kernel)

def selector233 : Fin 13 → Fin 227 := ![77,78,79,118,114,136,83,84,105,97,87,88,98]

def test233 : PaidTree.Plan ledger 13 :=
  (.endCut face221)

theorem node233 : Proves ledger selector233 :=
  PaidTree.accepted (P := test233) (by decide +kernel)

def selector234 : Fin 13 → Fin 227 := ![77,105,79,118,114,136,83,84,85,97,87,88,98]

def test234 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node234 : Proves ledger selector234 :=
  PaidTree.accepted (P := test234) (by decide +kernel)

def selector235 : Fin 13 → Fin 227 := ![77,78,79,118,114,136,83,84,85,97,87,88,98]

theorem node235 : Proves ledger selector235 := by
  refine divide (g := {6,10,2,0,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node229 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node230 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node231 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node232 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node233 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node234 (by decide +kernel)

def selector236 : Fin 13 → Fin 227 := ![77,78,79,128,118,102,105,84,85,97,87,88,116]

def test236 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node236 : Proves ledger selector236 :=
  PaidTree.accepted (P := test236) (by decide +kernel)

def selector237 : Fin 13 → Fin 227 := ![77,78,79,128,118,102,83,84,85,97,105,88,116]

def test237 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node237 : Proves ledger selector237 :=
  PaidTree.accepted (P := test237) (by decide +kernel)

def selector238 : Fin 13 → Fin 227 := ![105,78,79,128,118,102,83,84,85,97,87,88,116]

def test238 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node238 : Proves ledger selector238 :=
  PaidTree.accepted (P := test238) (by decide +kernel)

def selector239 : Fin 13 → Fin 227 := ![77,78,105,128,118,102,83,84,85,97,87,88,116]

def test239 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node239 : Proves ledger selector239 :=
  PaidTree.accepted (P := test239) (by decide +kernel)

def selector240 : Fin 13 → Fin 227 := ![77,105,79,128,118,102,83,84,85,97,87,88,116]

def test240 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node240 : Proves ledger selector240 :=
  PaidTree.accepted (P := test240) (by decide +kernel)

def selector241 : Fin 13 → Fin 227 := ![77,78,79,128,118,102,83,84,105,97,87,88,116]

def test241 : PaidTree.Plan ledger 13 :=
  (.fork r53 3 8 (.endCut face221) (.endCut face227))

theorem node241 : Proves ledger selector241 :=
  PaidTree.accepted (P := test241) (by decide +kernel)

def selector242 : Fin 13 → Fin 227 := ![77,78,79,128,118,102,83,84,85,97,87,88,116]

theorem node242 : Proves ledger selector242 := by
  refine divide (g := {6,10,0,2,1,8}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node236 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node237 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node238 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node239 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node240 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node241 (by decide +kernel)

def selector243 : Fin 13 → Fin 227 := ![77,78,79,90,128,102,99,84,85,97,87,88,116]

def test243 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node243 : Proves ledger selector243 :=
  PaidTree.accepted (P := test243) (by decide +kernel)

def selector244 : Fin 13 → Fin 227 := ![77,78,79,90,128,102,83,84,85,97,99,88,116]

def test244 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node244 : Proves ledger selector244 :=
  PaidTree.accepted (P := test244) (by decide +kernel)

def selector245 : Fin 13 → Fin 227 := ![77,78,99,90,128,102,83,84,85,97,87,88,116]

def test245 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node245 : Proves ledger selector245 :=
  PaidTree.accepted (P := test245) (by decide +kernel)

def selector246 : Fin 13 → Fin 227 := ![99,78,79,90,128,102,83,84,85,97,87,88,116]

def test246 : PaidTree.Plan ledger 13 :=
  (.fork r54 9 10 (.endCut face36) (.endCut face77))

theorem node246 : Proves ledger selector246 :=
  PaidTree.accepted (P := test246) (by decide +kernel)

def selector247 : Fin 13 → Fin 227 := ![77,78,79,99,128,102,105,84,85,97,87,88,116]

def test247 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node247 : Proves ledger selector247 :=
  PaidTree.accepted (P := test247) (by decide +kernel)

def selector248 : Fin 13 → Fin 227 := ![77,78,79,99,128,102,83,84,85,97,105,88,116]

def test248 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node248 : Proves ledger selector248 :=
  PaidTree.accepted (P := test248) (by decide +kernel)

def selector249 : Fin 13 → Fin 227 := ![77,78,105,99,128,102,83,84,85,97,87,88,116]

def test249 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node249 : Proves ledger selector249 :=
  PaidTree.accepted (P := test249) (by decide +kernel)

def selector250 : Fin 13 → Fin 227 := ![105,78,79,99,128,102,83,84,85,97,87,88,116]

def test250 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node250 : Proves ledger selector250 :=
  PaidTree.accepted (P := test250) (by decide +kernel)

def selector251 : Fin 13 → Fin 227 := ![77,78,79,99,128,102,83,84,105,97,87,88,116]

def test251 : PaidTree.Plan ledger 13 :=
  (.fork r53 4 8 (.endCut face221) (.endCut face227))

theorem node251 : Proves ledger selector251 :=
  PaidTree.accepted (P := test251) (by decide +kernel)

def selector252 : Fin 13 → Fin 227 := ![77,105,79,99,128,102,83,84,85,97,87,88,116]

def test252 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node252 : Proves ledger selector252 :=
  PaidTree.accepted (P := test252) (by decide +kernel)

def selector253 : Fin 13 → Fin 227 := ![77,78,79,99,128,102,83,84,85,97,87,88,116]

theorem node253 : Proves ledger selector253 := by
  refine divide (g := {6,10,2,0,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node247 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node248 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node249 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node250 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node251 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node252 (by decide +kernel)

def selector254 : Fin 13 → Fin 227 := ![77,99,79,90,128,102,83,84,85,97,87,88,116]

def test254 : PaidTree.Plan ledger 13 :=
  (.endCut face226)

theorem node254 : Proves ledger selector254 :=
  PaidTree.accepted (P := test254) (by decide +kernel)

def selector255 : Fin 13 → Fin 227 := ![77,78,79,90,128,102,83,84,99,97,87,88,116]

def test255 : PaidTree.Plan ledger 13 :=
  (.endCut face227)

theorem node255 : Proves ledger selector255 :=
  PaidTree.accepted (P := test255) (by decide +kernel)

def selector256 : Fin 13 → Fin 227 := ![77,78,79,90,128,102,83,84,85,97,87,88,116]

theorem node256 : Proves ledger selector256 := by
  refine divide (g := {6,10,2,0,3,1,8}) (t := 99) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 99) node243 (by decide +kernel)
  · exact take_child (i := 10) (t := 99) node244 (by decide +kernel)
  · exact take_child (i := 2) (t := 99) node245 (by decide +kernel)
  · exact take_child (i := 0) (t := 99) node246 (by decide +kernel)
  · exact take_child (i := 3) (t := 99) node253 (by decide +kernel)
  · exact take_child (i := 1) (t := 99) node254 (by decide +kernel)
  · exact take_child (i := 8) (t := 99) node255 (by decide +kernel)

def selector257 : Fin 13 → Fin 227 := ![77,78,79,139,95,82,100,84,85,97,87,88,98]

def test257 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 13 → Fin 227 := ![77,100,79,139,95,82,83,84,85,97,87,88,98]

def test258 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 13 → Fin 227 := ![77,78,79,139,95,82,83,84,85,97,100,88,98]

def test259 : PaidTree.Plan ledger 13 :=
  (.endCut face111)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 13 → Fin 227 := ![77,78,79,139,95,82,83,84,100,97,87,88,98]

def test260 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 13 → Fin 227 := ![77,78,79,139,100,82,83,84,85,97,87,88,98]

def test261 : PaidTree.Plan ledger 13 :=
  (.endCut face70)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 13 → Fin 227 := ![77,78,100,139,95,82,83,84,85,97,87,88,98]

def test262 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node262 : Proves ledger selector262 :=
  PaidTree.accepted (P := test262) (by decide +kernel)

def selector263 : Fin 13 → Fin 227 := ![100,78,79,139,95,82,83,84,85,97,87,88,98]

def test263 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 13 → Fin 227 := ![77,78,79,139,95,82,83,84,85,97,87,88,98]

theorem node264 : Proves ledger selector264 := by
  refine divide (g := {6,1,10,8,4,2,0}) (t := 100) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 100) node257 (by decide +kernel)
  · exact take_child (i := 1) (t := 100) node258 (by decide +kernel)
  · exact take_child (i := 10) (t := 100) node259 (by decide +kernel)
  · exact take_child (i := 8) (t := 100) node260 (by decide +kernel)
  · exact take_child (i := 4) (t := 100) node261 (by decide +kernel)
  · exact take_child (i := 2) (t := 100) node262 (by decide +kernel)
  · exact take_child (i := 0) (t := 100) node263 (by decide +kernel)

def selector265 : Fin 13 → Fin 227 := ![77,78,79,139,102,95,131,84,85,97,87,88,116]

def test265 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 13 → Fin 227 := ![77,78,79,139,102,95,83,84,85,97,131,88,116]

def test266 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 13 → Fin 227 := ![77,78,131,139,102,95,83,84,85,97,87,88,116]

def test267 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 13 → Fin 227 := ![77,78,79,139,131,95,100,84,85,97,87,88,116]

def test268 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 13 → Fin 227 := ![77,78,79,139,131,95,83,84,85,97,100,88,116]

def test269 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 13 → Fin 227 := ![77,78,79,139,131,100,83,84,85,97,87,88,116]

def test270 : PaidTree.Plan ledger 13 :=
  (.endCut face191)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 13 → Fin 227 := ![77,78,100,139,131,95,83,84,85,97,87,88,116]

def test271 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 13 → Fin 227 := ![77,100,79,139,131,95,83,84,85,97,87,88,116]

def test272 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 13 → Fin 227 := ![77,78,79,139,131,95,83,84,100,97,87,88,116]

def test273 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 13 → Fin 227 := ![100,78,79,139,131,95,83,84,85,97,87,88,116]

def test274 : PaidTree.Plan ledger 13 :=
  (.endCut face289)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 13 → Fin 227 := ![77,78,79,139,131,95,83,84,85,97,87,88,116]

theorem node275 : Proves ledger selector275 := by
  refine divide (g := {6,10,5,2,1,8,0}) (t := 100) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 100) node268 (by decide +kernel)
  · exact take_child (i := 10) (t := 100) node269 (by decide +kernel)
  · exact take_child (i := 5) (t := 100) node270 (by decide +kernel)
  · exact take_child (i := 2) (t := 100) node271 (by decide +kernel)
  · exact take_child (i := 1) (t := 100) node272 (by decide +kernel)
  · exact take_child (i := 8) (t := 100) node273 (by decide +kernel)
  · exact take_child (i := 0) (t := 100) node274 (by decide +kernel)

def selector276 : Fin 13 → Fin 227 := ![77,131,79,139,102,95,83,84,85,97,87,88,116]

def test276 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 13 → Fin 227 := ![131,78,79,139,102,95,83,84,85,97,87,88,116]

def test277 : PaidTree.Plan ledger 13 :=
  (.endCut face289)

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 13 → Fin 227 := ![77,78,79,139,102,95,83,84,85,97,87,88,116]

theorem node278 : Proves ledger selector278 := by
  refine divide (g := {6,10,2,4,1,0}) (t := 131) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 131) node265 (by decide +kernel)
  · exact take_child (i := 10) (t := 131) node266 (by decide +kernel)
  · exact take_child (i := 2) (t := 131) node267 (by decide +kernel)
  · exact take_child (i := 4) (t := 131) node275 (by decide +kernel)
  · exact take_child (i := 1) (t := 131) node276 (by decide +kernel)
  · exact take_child (i := 0) (t := 131) node277 (by decide +kernel)

def selector279 : Fin 13 → Fin 227 := ![77,78,79,139,133,102,83,84,85,97,112,88,116]

def test279 : PaidTree.Plan ledger 13 :=
  (.endCut face271)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 13 → Fin 227 := ![77,78,79,139,133,102,112,84,85,97,87,88,116]

def test280 : PaidTree.Plan ledger 13 :=
  (.endCut face247)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 13 → Fin 227 := ![77,78,112,139,133,102,83,84,85,97,87,88,116]

def test281 : PaidTree.Plan ledger 13 :=
  (.endCut face160)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 13 → Fin 227 := ![77,78,79,139,133,102,83,84,112,97,87,88,116]

def test282 : PaidTree.Plan ledger 13 :=
  (.fork r64 4 8 (.fork r62 5 8 (.endCut face249) (.fork r61 1 4 (.endCut face220) (.endCut face251))) (.fork r61 1 8 (.endCut face220) (.fork r63 0 8 (.endCut face36) (.endCut face227))))

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 13 → Fin 227 := ![77,78,79,139,133,102,83,84,85,97,87,88,116]

theorem node283 : Proves ledger selector283 := by
  refine divide (g := {10,6,2,8}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 112) node279 (by decide +kernel)
  · exact take_child (i := 6) (t := 112) node280 (by decide +kernel)
  · exact take_child (i := 2) (t := 112) node281 (by decide +kernel)
  · exact take_child (i := 8) (t := 112) node282 (by decide +kernel)

def selector284 : Fin 13 → Fin 227 := ![77,78,79,139,99,133,140,84,85,97,87,88,116]

def test284 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 13 → Fin 227 := ![77,78,140,139,99,133,83,84,85,97,87,88,116]

def test285 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 13 → Fin 227 := ![77,78,79,139,99,133,83,84,85,97,140,88,116]

def test286 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 13 → Fin 227 := ![140,78,79,139,99,133,83,84,85,97,87,88,116]

def test287 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 13 → Fin 227 := ![77,78,79,139,99,140,83,84,85,97,87,88,116]

def test288 : PaidTree.Plan ledger 13 :=
  (.endCut face191)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 13 → Fin 227 := ![77,140,79,139,99,133,83,84,85,97,87,88,116]

def test289 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 13 → Fin 227 := ![77,78,79,139,99,133,83,84,140,97,87,88,116]

def test290 : PaidTree.Plan ledger 13 :=
  (.endCut face227)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 13 → Fin 227 := ![77,78,79,139,99,133,83,84,85,97,87,88,116]

theorem node291 : Proves ledger selector291 := by
  refine divide (g := {6,2,10,0,5,1,8}) (t := 140) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 140) node284 (by decide +kernel)
  · exact take_child (i := 2) (t := 140) node285 (by decide +kernel)
  · exact take_child (i := 10) (t := 140) node286 (by decide +kernel)
  · exact take_child (i := 0) (t := 140) node287 (by decide +kernel)
  · exact take_child (i := 5) (t := 140) node288 (by decide +kernel)
  · exact take_child (i := 1) (t := 140) node289 (by decide +kernel)
  · exact take_child (i := 8) (t := 140) node290 (by decide +kernel)

def selector292 : Fin 13 → Fin 227 := ![77,78,79,139,90,133,99,84,85,97,87,88,116]

def test292 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 13 → Fin 227 := ![77,78,79,139,90,133,83,84,85,97,99,88,116]

def test293 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 13 → Fin 227 := ![77,78,99,139,90,133,83,84,85,97,87,88,116]

def test294 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 13 → Fin 227 := ![99,78,79,139,90,133,83,84,85,97,87,88,116]

def test295 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 13 → Fin 227 := ![77,99,79,139,90,133,83,84,85,97,87,88,116]

def test296 : PaidTree.Plan ledger 13 :=
  (.endCut face229)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 13 → Fin 227 := ![77,78,79,139,90,133,83,84,99,97,87,88,116]

def test297 : PaidTree.Plan ledger 13 :=
  (.endCut face227)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 13 → Fin 227 := ![77,78,79,139,90,133,83,84,85,97,87,88,116]

theorem node298 : Proves ledger selector298 := by
  refine divide (g := {4,6,10,2,0,1,8}) (t := 99) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 99) node291 (by decide +kernel)
  · exact take_child (i := 6) (t := 99) node292 (by decide +kernel)
  · exact take_child (i := 10) (t := 99) node293 (by decide +kernel)
  · exact take_child (i := 2) (t := 99) node294 (by decide +kernel)
  · exact take_child (i := 0) (t := 99) node295 (by decide +kernel)
  · exact take_child (i := 1) (t := 99) node296 (by decide +kernel)
  · exact take_child (i := 8) (t := 99) node297 (by decide +kernel)

def selector299 : Fin 13 → Fin 227 := ![77,78,79,145,95,82,148,84,85,97,87,88,139]

def test299 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 13 → Fin 227 := ![77,78,148,145,95,82,83,84,85,97,87,88,139]

def test300 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 13 → Fin 227 := ![77,148,79,145,95,82,83,84,85,97,87,88,139]

def test301 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 13 → Fin 227 := ![77,78,79,145,95,82,83,84,85,97,148,88,139]

def test302 : PaidTree.Plan ledger 13 :=
  (.endCut face271)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 13 → Fin 227 := ![77,78,79,148,95,82,100,84,85,97,87,88,139]

def test303 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 13 → Fin 227 := ![77,78,100,148,95,82,83,84,85,97,87,88,139]

def test304 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 13 → Fin 227 := ![77,78,79,148,100,82,83,84,85,97,87,88,139]

def test305 : PaidTree.Plan ledger 13 :=
  (.endCut face191)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 13 → Fin 227 := ![77,78,79,148,95,82,83,84,85,97,100,88,139]

def test306 : PaidTree.Plan ledger 13 :=
  (.endCut face111)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 13 → Fin 227 := ![77,100,79,148,95,82,83,84,85,97,87,88,139]

def test307 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 13 → Fin 227 := ![77,78,79,148,95,82,83,84,100,97,87,88,139]

def test308 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 13 → Fin 227 := ![100,78,79,148,95,82,83,84,85,97,87,88,139]

def test309 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 13 → Fin 227 := ![77,78,79,148,95,82,83,84,85,97,87,88,139]

theorem node310 : Proves ledger selector310 := by
  refine divide (g := {6,2,4,10,1,8,0}) (t := 100) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 100) node303 (by decide +kernel)
  · exact take_child (i := 2) (t := 100) node304 (by decide +kernel)
  · exact take_child (i := 4) (t := 100) node305 (by decide +kernel)
  · exact take_child (i := 10) (t := 100) node306 (by decide +kernel)
  · exact take_child (i := 1) (t := 100) node307 (by decide +kernel)
  · exact take_child (i := 8) (t := 100) node308 (by decide +kernel)
  · exact take_child (i := 0) (t := 100) node309 (by decide +kernel)

def selector311 : Fin 13 → Fin 227 := ![77,78,79,145,95,82,83,84,85,97,87,148,139]

def test311 : PaidTree.Plan ledger 13 :=
  (.endCut face275)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 13 → Fin 227 := ![77,78,79,145,95,82,83,84,148,97,87,88,139]

def test312 : PaidTree.Plan ledger 13 :=
  (.endCut face281)

theorem node312 : Proves ledger selector312 :=
  PaidTree.accepted (P := test312) (by decide +kernel)

def selector313 : Fin 13 → Fin 227 := ![77,78,79,145,95,82,83,84,85,97,87,88,139]

theorem node313 : Proves ledger selector313 := by
  refine divide (g := {6,2,1,10,3,11,8}) (t := 148) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 148) node299 (by decide +kernel)
  · exact take_child (i := 2) (t := 148) node300 (by decide +kernel)
  · exact take_child (i := 1) (t := 148) node301 (by decide +kernel)
  · exact take_child (i := 10) (t := 148) node302 (by decide +kernel)
  · exact take_child (i := 3) (t := 148) node310 (by decide +kernel)
  · exact take_child (i := 11) (t := 148) node311 (by decide +kernel)
  · exact take_child (i := 8) (t := 148) node312 (by decide +kernel)

def selector314 : Fin 13 → Fin 227 := ![77,78,79,80,149,150,147,84,85,97,87,88,139]

def test314 : PaidTree.Plan ledger 13 :=
  (.endCut face216)

theorem node314 : Proves ledger selector314 :=
  PaidTree.accepted (P := test314) (by decide +kernel)

def selector315 : Fin 13 → Fin 227 := ![77,78,147,80,149,150,83,84,85,97,87,88,139]

def test315 : PaidTree.Plan ledger 13 :=
  (.endCut face231)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 13 → Fin 227 := ![77,147,79,80,149,150,83,84,85,97,87,88,139]

def test316 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 13 → Fin 227 := ![147,78,79,80,149,150,83,84,85,97,87,88,139]

def test317 : PaidTree.Plan ledger 13 :=
  (.endCut face304)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 13 → Fin 227 := ![77,78,79,80,149,150,83,84,147,97,87,88,139]

def test318 : PaidTree.Plan ledger 13 :=
  (.endCut face281)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 13 → Fin 227 := ![77,78,79,80,149,150,83,84,85,97,87,88,139]

theorem node319 : Proves ledger selector319 := by
  refine divide (g := {6,2,1,0,8}) (t := 147) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 147) node314 (by decide +kernel)
  · exact take_child (i := 2) (t := 147) node315 (by decide +kernel)
  · exact take_child (i := 1) (t := 147) node316 (by decide +kernel)
  · exact take_child (i := 0) (t := 147) node317 (by decide +kernel)
  · exact take_child (i := 8) (t := 147) node318 (by decide +kernel)

def selector320 : Fin 13 → Fin 227 := ![77,78,79,80,150,144,147,84,85,97,87,88,139]

def test320 : PaidTree.Plan ledger 13 :=
  (.endCut face216)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 13 → Fin 227 := ![77,78,147,80,150,144,83,84,85,97,87,88,139]

def test321 : PaidTree.Plan ledger 13 :=
  (.endCut face231)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 13 → Fin 227 := ![77,147,79,80,150,144,83,84,85,97,87,88,139]

def test322 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 13 → Fin 227 := ![147,78,79,80,150,144,83,84,85,97,87,88,139]

def test323 : PaidTree.Plan ledger 13 :=
  (.endCut face304)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 13 → Fin 227 := ![77,78,79,80,150,144,83,84,147,97,87,88,139]

def test324 : PaidTree.Plan ledger 13 :=
  (.endCut face281)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 13 → Fin 227 := ![77,78,79,80,150,144,83,84,85,97,87,88,139]

theorem node325 : Proves ledger selector325 := by
  refine divide (g := {6,2,1,0,8}) (t := 147) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 147) node320 (by decide +kernel)
  · exact take_child (i := 2) (t := 147) node321 (by decide +kernel)
  · exact take_child (i := 1) (t := 147) node322 (by decide +kernel)
  · exact take_child (i := 0) (t := 147) node323 (by decide +kernel)
  · exact take_child (i := 8) (t := 147) node324 (by decide +kernel)

def selector326 : Fin 13 → Fin 227 := ![77,78,79,144,150,151,147,84,85,97,87,88,139]

def test326 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 13 → Fin 227 := ![77,78,147,144,150,151,83,84,85,97,87,88,139]

def test327 : PaidTree.Plan ledger 13 :=
  (.endCut face231)

theorem node327 : Proves ledger selector327 :=
  PaidTree.accepted (P := test327) (by decide +kernel)

def selector328 : Fin 13 → Fin 227 := ![77,147,79,144,150,151,83,84,85,97,87,88,139]

def test328 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 13 → Fin 227 := ![147,78,79,144,150,151,83,84,85,97,87,88,139]

def test329 : PaidTree.Plan ledger 13 :=
  (.endCut face304)

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 13 → Fin 227 := ![77,78,79,144,150,151,83,84,147,97,87,88,139]

def test330 : PaidTree.Plan ledger 13 :=
  (.endCut face281)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 13 → Fin 227 := ![77,78,79,144,150,151,83,84,85,97,87,88,139]

theorem node331 : Proves ledger selector331 := by
  refine divide (g := {6,2,1,0,8}) (t := 147) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 147) node326 (by decide +kernel)
  · exact take_child (i := 2) (t := 147) node327 (by decide +kernel)
  · exact take_child (i := 1) (t := 147) node328 (by decide +kernel)
  · exact take_child (i := 0) (t := 147) node329 (by decide +kernel)
  · exact take_child (i := 8) (t := 147) node330 (by decide +kernel)

def selector332 : Fin 13 → Fin 227 := ![77,78,79,144,151,95,147,84,85,97,87,88,139]

def test332 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 13 → Fin 227 := ![77,78,147,144,151,95,83,84,85,97,87,88,139]

def test333 : PaidTree.Plan ledger 13 :=
  (.endCut face231)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 13 → Fin 227 := ![77,147,79,144,151,95,83,84,85,97,87,88,139]

def test334 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 13 → Fin 227 := ![77,78,79,144,151,95,83,84,147,97,87,88,139]

def test335 : PaidTree.Plan ledger 13 :=
  (.endCut face281)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 13 → Fin 227 := ![147,78,79,144,151,95,83,84,85,97,87,88,139]

def test336 : PaidTree.Plan ledger 13 :=
  (.endCut face289)

theorem node336 : Proves ledger selector336 :=
  PaidTree.accepted (P := test336) (by decide +kernel)

def selector337 : Fin 13 → Fin 227 := ![77,78,79,144,151,95,83,84,85,97,87,88,139]

theorem node337 : Proves ledger selector337 := by
  refine divide (g := {6,2,1,8,0}) (t := 147) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 147) node332 (by decide +kernel)
  · exact take_child (i := 2) (t := 147) node333 (by decide +kernel)
  · exact take_child (i := 1) (t := 147) node334 (by decide +kernel)
  · exact take_child (i := 8) (t := 147) node335 (by decide +kernel)
  · exact take_child (i := 0) (t := 147) node336 (by decide +kernel)

def selector338 : Fin 13 → Fin 227 := ![77,78,79,149,102,95,113,84,85,97,87,88,139]

def test338 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 13 → Fin 227 := ![77,78,79,149,102,95,83,84,85,97,113,88,139]

def test339 : PaidTree.Plan ledger 13 :=
  (.endCut face287)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 13 → Fin 227 := ![77,78,113,149,102,95,83,84,85,97,87,88,139]

def test340 : PaidTree.Plan ledger 13 :=
  (.endCut face231)

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 13 → Fin 227 := ![113,78,79,149,102,95,83,84,85,97,87,88,139]

def test341 : PaidTree.Plan ledger 13 :=
  (.endCut face289)

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 13 → Fin 227 := ![77,78,79,149,113,95,146,84,85,97,87,88,139]

def test342 : PaidTree.Plan ledger 13 :=
  (.endCut face247)

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 13 → Fin 227 := ![77,78,146,149,113,95,83,84,85,97,87,88,139]

def test343 : PaidTree.Plan ledger 13 :=
  (.endCut face248)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 13 → Fin 227 := ![77,146,79,149,113,95,83,84,85,97,87,88,139]

def test344 : PaidTree.Plan ledger 13 :=
  (.endCut face292)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 13 → Fin 227 := ![77,78,79,149,113,95,83,84,146,97,87,88,139]

def test345 : PaidTree.Plan ledger 13 :=
  (.endCut face293)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 13 → Fin 227 := ![77,78,79,149,113,95,83,84,85,97,87,88,139]

theorem node346 : Proves ledger selector346 := by
  refine divide (g := {6,2,1,8}) (t := 146) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 146) node342 (by decide +kernel)
  · exact take_child (i := 2) (t := 146) node343 (by decide +kernel)
  · exact take_child (i := 1) (t := 146) node344 (by decide +kernel)
  · exact take_child (i := 8) (t := 146) node345 (by decide +kernel)

def selector347 : Fin 13 → Fin 227 := ![77,78,79,149,102,95,83,84,113,97,87,88,139]

def test347 : PaidTree.Plan ledger 13 :=
  (.endCut face423)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 13 → Fin 227 := ![77,113,79,149,102,95,83,84,85,97,87,88,139]

def test348 : PaidTree.Plan ledger 13 :=
  (.endCut face244)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 13 → Fin 227 := ![77,78,79,149,102,95,83,84,85,97,87,88,139]

theorem node349 : Proves ledger selector349 := by
  refine divide (g := {6,10,2,0,4,8,1}) (t := 113) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 113) node338 (by decide +kernel)
  · exact take_child (i := 10) (t := 113) node339 (by decide +kernel)
  · exact take_child (i := 2) (t := 113) node340 (by decide +kernel)
  · exact take_child (i := 0) (t := 113) node341 (by decide +kernel)
  · exact take_child (i := 4) (t := 113) node346 (by decide +kernel)
  · exact take_child (i := 8) (t := 113) node347 (by decide +kernel)
  · exact take_child (i := 1) (t := 113) node348 (by decide +kernel)

def selector350 : Fin 13 → Fin 227 := ![77,78,131,80,90,102,83,84,85,97,87,88,139]

def test350 : PaidTree.Plan ledger 13 :=
  (.endCut face231)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 13 → Fin 227 := ![77,78,79,80,90,102,83,84,85,97,131,88,139]

def test351 : PaidTree.Plan ledger 13 :=
  (.endCut face296)

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 13 → Fin 227 := ![77,78,79,80,90,102,131,84,85,97,87,88,139]

def test352 : PaidTree.Plan ledger 13 :=
  (.endCut face216)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 13 → Fin 227 := ![77,131,79,80,90,102,83,84,85,97,87,88,139]

def test353 : PaidTree.Plan ledger 13 :=
  (.fork r71 8 1 (.endCut face418) (.endCut face229))

theorem node353 : Proves ledger selector353 :=
  PaidTree.accepted (P := test353) (by decide +kernel)

def selector354 : Fin 13 → Fin 227 := ![77,78,79,80,153,131,83,84,85,97,87,88,152]

def test354 : PaidTree.Plan ledger 13 :=
  (.endCut face299)

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 13 → Fin 227 := ![77,78,153,80,90,131,83,84,85,97,87,88,152]

def test355 : PaidTree.Plan ledger 13 :=
  (.fork r72 6 9 (.endCut face216) (.endCut face392))

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 13 → Fin 227 := ![153,78,79,80,90,131,83,84,85,97,87,88,152]

def test356 : PaidTree.Plan ledger 13 :=
  (.fork r72 6 9 (.endCut face216) (.endCut face303))

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 13 → Fin 227 := ![77,78,79,80,90,131,83,84,85,97,87,88,152]

theorem node357 : Proves ledger selector357 := by
  refine divide (g := {4,2,0}) (t := 153) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 153) node354 (by decide +kernel)
  · exact take_child (i := 2) (t := 153) node355 (by decide +kernel)
  · exact take_child (i := 0) (t := 153) node356 (by decide +kernel)

def selector358 : Fin 13 → Fin 227 := ![77,78,79,80,90,131,83,84,85,97,87,88,139]

def test358 : PaidTree.Plan ledger 13 :=
  (.fork r73 0 12 (.endCut face304) (.proved selector357 node357))

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 13 → Fin 227 := ![131,78,79,80,90,102,83,84,85,97,87,88,139]

def test359 : PaidTree.Plan ledger 13 :=
  (.endCut face304)

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 13 → Fin 227 := ![77,78,79,80,90,102,83,84,85,97,87,88,139]

theorem node360 : Proves ledger selector360 := by
  refine divide (g := {2,10,6,1,5,0}) (t := 131) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 131) node350 (by decide +kernel)
  · exact take_child (i := 10) (t := 131) node351 (by decide +kernel)
  · exact take_child (i := 6) (t := 131) node352 (by decide +kernel)
  · exact take_child (i := 1) (t := 131) node353 (by decide +kernel)
  · exact take_child (i := 5) (t := 131) node358 (by decide +kernel)
  · exact take_child (i := 0) (t := 131) node359 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
