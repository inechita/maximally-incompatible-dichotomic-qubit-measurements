import QubitMeasurements.Seven.ChamberMapActions
import Mathlib.Data.Fin.Tuple.Sort

/-! Choose a pivot and a reference column, then reorient the remaining five columns into one half-plane. A quotient of two determinants orders those five columns without ties. Signs are integer units. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

def Normal (x : Cols) : Prop := ∀ i j : Fin 7, 0 < i → i < j → 0 < det (x 0) (x i) (x j)

def tail (i : Fin 5) : Fin 7 := i.succ.succ

def lift {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 fun i => (p i).succ
  invFun := Fin.cases 0 fun i => (p.symm i).succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

theorem lift_tail (p : Equiv.Perm (Fin 5)) (i : Fin 5) :
    lift (lift p) (tail i) = tail (p i) := rfl

theorem tail_other (i : Fin 5) : 0 ≠ tail i ∧ 1 ≠ tail i := by
  revert i
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem plucker (p q r a b : E) :
    det p q a * det p r b - det p q b * det p r a = det p q r * det p a b := by
  unfold det
  ring

theorem orient_tail {x : Cols} (hx : Generic x) :
    ∃ (y : Cols) (d : Fin 7 → ℤˣ), Relabel x y (Equiv.refl _) d ∧
      ∀ i, 0 < det (y 0) (y 1) (y (tail i)) := by
  let d : Fin 7 → ℤˣ := fun i =>
    if i = 0 ∨ i = 1 ∨ 0 < det (x 0) (x 1) (x i) then 1 else -1
  refine ⟨fun i => d i • x i,d,fun _ => rfl,fun i => ?_⟩
  have h0 : d 0 = 1 := if_pos (.inl rfl)
  have h1 : d 1 = 1 := if_pos (.inr (.inl rfl))
  have q := tail_other i
  have hn := hx 0 1 (by exact tail i) (by decide) q.1 q.2
  rw [det_units,h0,h1]
  rcases hn.lt_or_gt with h | h
  · have hm : d (tail i) = -1 :=
      if_neg (not_or.mpr ⟨Ne.symm q.1,not_or.mpr ⟨Ne.symm q.2,h.not_gt⟩⟩)
    rw [hm]
    norm_num
    exact h
  · rw [show d (tail i) = 1 from if_pos (.inr (.inr h))]
    norm_num
    exact h

theorem sorted_tail {x : Cols} (hx : Generic x)
    (h : ∀ i, 0 < det (x 0) (x 1) (x (tail i))) :
    ∃ p : Equiv.Perm (Fin 5), ∀ i j, i < j →
      0 < det (x 0) (x (tail (p i))) (x (tail (p j))) := by
  let A := fun i => det (x 0) (x 1) (x (tail i))
  let B := fun i => det (x 0) (x (tail 0)) (x (tail i))
  let p := Tuple.sort (fun i => B i / A i)
  refine ⟨p, fun i j hij => ?_⟩
  have hle : B (p i) / A (p i) ≤ B (p j) / A (p j) :=
    Tuple.monotone_sort (fun i => B i / A i) hij.le
  have hcross := (div_le_div_iff₀ (h _) (h _)).mp hle
  have hp := plucker (x 0) (x 1) (x (tail 0)) (x (tail (p i))) (x (tail (p j)))
  have ht : tail (p i) ≠ tail (p j) := by
    intro he
    exact hij.ne (p.injective (Fin.succ_injective _ (Fin.succ_injective _ he)))
  have hn := hx 0 _ _ (tail_other (p i)).1 (tail_other (p j)).1 ht
  unfold B at hcross
  apply lt_of_le_of_ne _ hn.symm
  by_contra! hneg
  have hp0 := mul_neg_of_pos_of_neg (h 0) hneg
  linarith only [hp,hcross,hp0]

end QubitSettings.Seven.Census.Arrangement
