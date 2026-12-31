import QubitMeasurements.Seven.ChamberMapWitness

/-! Twenty free signs in colexicographic order. Both children of a prefix retain every previously fixed sign. The initial fifteen positive triples need no branching. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

abbrev Triple := Fin 7 × Fin 7 × Fin 7

def ix (i j k : Fin 7) : ℕ :=
  (k.val - 1) * (k.val - 2) * (k.val - 3) / 6 +
  (j.val - 1) * (j.val - 2) / 2 + (i.val - 1)

def order : List Triple :=
  [(1,2,3), (1,2,4), (1,3,4), (2,3,4), (1,2,5), (1,3,5), (2,3,5), (1,4,5), (2,4,5), (3,4,5), (1,2,6), (1,3,6), (2,3,6), (1,4,6), (2,4,6), (3,4,6), (1,5,6), (2,5,6), (3,5,6), (4,5,6)]

theorem indexing : ∀ i j k : Fin 7, 0 < i → i < j → j < k →
    ix i j k < 20 ∧ order[ix i j k]? = some (i,j,k) := by decide +kernel

def bits (q : ℕ) : Signs := fun i j k =>
  if i = 0 then 1 else if q.testBit (ix i j k) then -1 else 1

def Known (x : Cols) (n q : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → i = 0 ∨ ix i j k < n →
    (sign x i j k ↔ bits q i j k = 1)

theorem start {x : Cols} (hn : Normal x) : Known x 0 0 := by
  intro i j k hij hjk h
  have hi := h.resolve_right (Nat.not_lt_zero _)
  subst i
  exact iff_of_true (hn j k hij hjk) rfl

theorem advance {x : Cols} {n q : ℕ} (hp : Known x n q) :
    Known x (n+1) q ∨ Known x (n+1) (2^n + q) := by
  by_cases h : Known x (n+1) q
  · exact .inl h
  right
  unfold Known at h
  simp only [not_forall] at h
  obtain ⟨a,b,c,hab,hbc,ha,he⟩ := h
  have ha0 : a ≠ 0 := fun e => he (hp a b c hab hbc (.inl e))
  have ha' : ix a b c = n := by
    have hge : ¬ ix a b c < n := fun e => he (hp a b c hab hbc (.inr e))
    omega
  intro i j k hij hjk hq
  by_cases hi : i = 0
  · rw [hp i j k hij hjk (.inl hi)]
    simp [bits,hi]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hq.resolve_left hi)) with lt | eq
  · rw [hp i j k hij hjk (.inr lt)]
    simp only [bits,Nat.testBit_two_pow_add_gt lt]
  have u := (indexing i j k (by omega) hij hjk).2
  have v := (indexing a b c (by omega) hab hbc).2
  rw [eq] at u
  rw [ha'] at v
  obtain ⟨rfl,rfl,rfl⟩ := (show i = a ∧ j = b ∧ k = c by simpa using u.symm.trans v)
  simp only [bits,if_neg hi,eq,Nat.testBit_two_pow_add_eq] at he ⊢
  cases hbit : q.testBit n <;> simp [hbit] at he ⊢ <;> tauto

theorem finish {x : Cols} {q : ℕ} (hx : Generic x) (hp : Known x 20 q) : Fits x (bits q) := by
  intro i j k hij hjk
  have h := hp i j k hij hjk (by
    by_cases e : i = 0
    · exact .inl e
    exact .inr (indexing i j k (by omega) hij hjk).1)
  have hne := hx i j k hij.ne (hij.trans hjk).ne hjk.ne
  unfold sign at h
  have hb : bits q i j k = 1 ∨ bits q i j k = -1 := by unfold bits; split_ifs <;> simp
  rcases hb with a | a
  · simpa [a] using h.mpr a
  · have hn := lt_of_le_of_ne (le_of_not_gt (mt h.mp (by simp [a]))) hne
    simpa [a] using hn

end QubitSettings.Seven.Census.Arrangement
