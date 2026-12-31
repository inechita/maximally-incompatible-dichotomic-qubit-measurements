import QubitMeasurements.Seven.CensusWalkWinner

/-! Three distinct literal masks cover the six table occurrences in the upper partition. Equalities of whole masks are checked in the direction from the canonical key. Word indices are zero based. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open Transport (mask)
open CubeWinner (key)

def perm0 : Equiv.Perm (Fin 7) where
  toFun := ![1,3,6,0,2,4,5]
  invFun := ![3,0,4,1,5,6,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def units0 : Fin 7 → ℤˣ := ![-1,-1,-1,1,-1,-1,-1]

set_option maxHeartbeats 3200000 in
theorem binding0 : mask perm0 units0 (unpack key) = unpack 12696070262102196363 := by
  decide +kernel

def perm1 : Equiv.Perm (Fin 7) where
  toFun := ![0,2,5,1,6,3,4]
  invFun := ![0,3,1,5,6,2,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def units1 : Fin 7 → ℤˣ := ![1,1,1,-1,-1,1,1]

set_option maxHeartbeats 3200000 in
theorem binding1 : mask perm1 units1 (unpack key) = unpack 15037801332993982602 := by
  decide +kernel

def perm2 : Equiv.Perm (Fin 7) where
  toFun := ![1,3,5,0,2,4,6]
  invFun := ![3,0,4,1,5,2,6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def units2 : Fin 7 → ℤˣ := ![-1,-1,-1,1,-1,-1,-1]

set_option maxHeartbeats 3200000 in
theorem binding2 : mask perm2 units2 (unpack key) = unpack 15010920616599519373 := by
  decide +kernel

def high : Matcher := fun t _ => decide (t = 12696070262102196363 ∨ t = 15037801332993982602 ∨ t = 15010920616599519373)

theorem high_sound (t z : ℕ) (h : high t z = true) : Orbit key (unpack t) := by
  simp only [high,decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨perm0,units0,binding0⟩
  · exact ⟨perm1,units1,binding1⟩
  · exact ⟨perm2,units2,binding2⟩

def Shown (S : Finset W) : Prop := ∃ t, high t 0 = true ∧ S = unpack t

theorem Shown.orbit {S : Finset W} (h : Shown S) : Orbit key S := by
  obtain ⟨t,ht,rfl⟩ := h
  exact high_sound t 0 ht

theorem shows_mask (t z : ℕ) (h : high t z = true) : Shown (unpack t) := ⟨t,h,rfl⟩

def Top (a : Fin 11) : Prop := Covers a 6 Shown

end QubitSettings.Seven.Census.Deletion
