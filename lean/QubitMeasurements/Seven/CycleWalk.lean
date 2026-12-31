import QubitMeasurements.Seven.CyclePath
import QubitMeasurements.Seven.CycleEdge

/-!
# Closed walks of triple products

The last step must return to the declared start. A cycle with an odd
number of negative edges is incompatible with any realization in three
dimensions. A separate test handles a forced zero and two strict edges.
-/

namespace QubitSettings.Seven.Census.Cycle

open Minor
local notation "V3" => EuclideanSpace ℝ (Fin 3)

structure Walk (n : ℕ) where
  start : Node
  steps : List (Edge n × Node)

variable {n : ℕ}

def path (t : Labels n) (D : Directions n) : Node → Node → List (Edge n × Node) → Bool
  | u, w, [] => decide (u = w)
  | u, w, (e, v) :: xs => verify t D u v e && path t D v w xs

def Walk.check (s : Walk n) (t : Labels n) (D : Directions n) : Bool :=
  odd Edge.negative s.steps && path t D s.start s.start s.steps

/-- Preserve the supplied order and omit only the repeated start at the end. -/
def Walk.codes (s : Walk n) : List (ℕ × ℕ × ℤ) :=
  (s.start :: (s.steps.map Prod.snd).dropLast).map Node.code

variable {t : Labels n} {D : Directions n} {x : Fin 7 → V3} {c : Fin n → ℝ}

theorem chain_of_path {u w : Node} {xs : List (Edge n × Node)}
    (h : path t D u w xs = true) :
    Chain (fun a b e => verify t D a b e = true) u w xs := by
  induction xs generalizing u with
  | nil => simpa [path, Chain] using h
  | cons head xs ih =>
    obtain ⟨e, v⟩ := head
    simp only [path, Bool.and_eq_true] at h
    exact ⟨h.1, ih h.2⟩

theorem Walk.exclude {s : Walk n} (ht : t.Good) (hs : s.check t D = true)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) : False := by
  simp only [check, Bool.and_eq_true] at hs
  exact no_cycle (value x) (edge_sign_strict ht hg hc) (chain_of_path hs.2) hs.1

/-- An exact zero on a,b contradicts strict signs on a,u and b,w.
No signs are assigned to a vanishing product. -/
theorem exclude_zero (ht : t.Good) {a b u w : Node} {order : ℕ} {e f : Edge n}
    (h0 : verifyZero t D a b order = true)
    (he : verify t D a u e = true) (hf : verify t D b w f = true)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) : False :=
  no_zero (value x) (edge_zero ht hg (fun i => (hc i).le) h0)
    (edge_ne ht hg hc he) (edge_ne ht hg hc hf)

end QubitSettings.Seven.Census.Cycle
