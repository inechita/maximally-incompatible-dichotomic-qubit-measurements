import QubitMeasurements.Seven.FourteenRay

/-!
# Global primitive directions, part 1
-/

namespace QubitSettings.Seven.Census.Fourteen

/-- A globally verified vector and its primitive character data. -/
structure Seed where
  slack : ℕ
  code : ℕ
  fits : Fits slack code

set_option maxHeartbeats 6000000 in
theorem fit000 : Fits 777598423893966402839416631757467811840 21081993776716129427 := by
  decide +kernel

def seed000 : Seed := ⟨_, _, fit000⟩

set_option maxHeartbeats 6000000 in
theorem fit001 : Fits 49012626809968383551151905292093090693120 21081997624067302547 := by
  decide +kernel

def seed001 : Seed := ⟨_, _, fit001⟩

set_option maxHeartbeats 6000000 in
theorem fit002 : Fits 353980082516367900613862192393011373015040 21082028402876687507 := by
  decide +kernel

def seed002 : Seed := ⟨_, _, fit002⟩

set_option maxHeartbeats 6000000 in
theorem fit003 : Fits 3136808115837263493811093562188890699202560 21081988830121763987 := by
  decide +kernel

def seed003 : Seed := ⟨_, _, fit003⟩

set_option maxHeartbeats 6000000 in
theorem fit004 : Fits 3185043144223337910959406050849226322083840 21081992677472937107 := by
  decide +kernel

def seed004 : Seed := ⟨_, _, fit004⟩

set_option maxHeartbeats 6000000 in
theorem fit005 : Fits 3185820552757518193803509676434670842019840 21081993158391833747 := by
  decide +kernel

def seed005 : Seed := ⟨_, _, fit005⟩

set_option maxHeartbeats 6000000 in
theorem fit006 : Fits 11318308930609150874081034240 21081993227094533211 := by
  decide +kernel

def seed006 : Seed := ⟨_, _, fit006⟩

set_option maxHeartbeats 6000000 in
theorem fit007 : Fits 5938802781935188935722841723859293643923196477440 21099972372514546835 := by
  decide +kernel

def seed007 : Seed := ⟨_, _, fit007⟩

set_option maxHeartbeats 6000000 in
theorem fit008 : Fits 47510399954737642183155377171028980028609386250240 21064013944239760531 := by
  decide +kernel

def seed008 : Seed := ⟨_, _, fit008⟩

set_option maxHeartbeats 6000000 in
theorem fit009 : Fits 13795827167565459138172553111584470370046526131967885312 21079741427282977427 := by
  decide +kernel

def seed009 : Seed := ⟨_, _, fit009⟩

set_option maxHeartbeats 6000000 in
theorem fit010 : Fits 52626904222159482582839381533757556814416917299200 21079745756609979539 := by
  decide +kernel

def seed010 : Seed := ⟨_, _, fit010⟩

set_option maxHeartbeats 6000000 in
theorem fit011 : Fits 53436153614911327790176119638408658531194335395840 21081711752237360275 := by
  decide +kernel

def seed011 : Seed := ⟨_, _, fit011⟩

set_option maxHeartbeats 6000000 in
theorem fit012 : Fits 53436153615688736324356402482512284116638855331840 21081712233156256915 := by
  decide +kernel

def seed012 : Seed := ⟨_, _, fit012⟩

set_option maxHeartbeats 6000000 in
theorem fit013 : Fits 3185820552757518193802835052731825169367040 21081993158377153235 := by
  decide +kernel

def seed013 : Seed := ⟨_, _, fit013⟩

set_option maxHeartbeats 6000000 in
theorem fit014 : Fits 11318308255985448028408381440 21081993227079852699 := by
  decide +kernel

def seed014 : Seed := ⟨_, _, fit014⟩

set_option maxHeartbeats 6000000 in
theorem fit015 : Fits 99612216093633531343768353450486812419289561082343198720 19929071722490041491 := by
  decide +kernel

def seed015 : Seed := ⟨_, _, fit015⟩

end QubitSettings.Seven.Census.Fourteen
