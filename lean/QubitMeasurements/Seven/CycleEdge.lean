import QubitMeasurements.Seven.CycleFactor
import QubitMeasurements.Seven.CycleNode
import QubitMeasurements.Seven.Minor14Matching

/-!
# Certification of the sign of an edge

The distinguished cubic monomial has three strictly positive factors.
A zero test matches the two entire lists with multiplicities.
-/

namespace QubitSettings.Seven.Census.Cycle

open Minor
local notation "V3" => EuclideanSpace ℝ (Fin 3)

structure Edge (n : ℕ) where
  negative : Bool
  factors : Fin 3 → Factor n
  rest : List ℕ
  order : ℕ

variable {n : ℕ}

def Edge.leading (e : Edge n) (t : Labels n) : ℕ :=
  (e.factors 0).label t * (e.factors 1).label t * (e.factors 2).label t

def verify (t : Labels n) (D : Directions n) (u w : Node) (e : Edge n) : Bool :=
  let p := pair t D u w
  let a := if e.negative then p.neg else p.pos
  let b := if e.negative then p.pos else p.neg
  decide (∀ i, (e.factors i).valid D = true) &&
    Matching.verify a (e.leading t :: (e.rest ++ b)) e.order

def verifyZero (t : Labels n) (D : Directions n) (u w : Node) (order : ℕ) : Bool :=
  let p := pair t D u w
  Matching.verify p.pos p.neg order

variable {t : Labels n} {D : Directions n} {x : Fin 7 → V3} {c : Fin n → ℝ}

theorem edge_sign_strict (ht : t.Good)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) (u w : Node) (e : Edge n) (h : verify t D u w e = true) :
    0 < if e.negative then -(value x u * value x w) else value x u * value x w := by
  obtain ⟨v, hv, hr, hd⟩ := ht.assign c (fun i => ‖x i‖ ^ 2)
    (fun i => (hc i).le) (fun _ => sq_nonneg _)
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  have hf (i) := Factor.positive ht hg hc hr hd (h.1 i)
  have hw : 0 < mon v (e.leading t) := by
    rw [Edge.leading, mon_mul, mon_mul]
    exact mul_pos (mul_pos (hf 0) (hf 1)) (hf 2)
  rw [← pair_eval ht hg hr hd]
  exact Terms.perm_sign (rest := e.rest) (Matching.verify_perm h.2) hv hw

theorem edge_zero (ht : t.Good)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 ≤ c i) {u w : Node} {order : ℕ}
    (h : verifyZero t D u w order = true) : value x u * value x w = 0 := by
  obtain ⟨v, _, hr, hd⟩ := ht.assign c (fun i => ‖x i‖ ^ 2) hc (fun _ => sq_nonneg _)
  have hp : (pair t D u w).pos.Perm (pair t D u w).neg := Matching.verify_perm h
  rw [← pair_eval ht hg hr hd, Terms.eval, sub_eq_zero]
  exact (hp.map (mon v)).sum_eq

theorem edge_ne (ht : t.Good)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) {u w : Node} {e : Edge n} (h : verify t D u w e = true) :
    value x u * value x w ≠ 0 := by
  intro he
  have hs := edge_sign_strict ht hg hc u w e h
  simp [he] at hs

end QubitSettings.Seven.Census.Cycle
