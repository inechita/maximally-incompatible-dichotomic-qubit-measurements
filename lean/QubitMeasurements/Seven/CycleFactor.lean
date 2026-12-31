import QubitMeasurements.Seven.Minor14Sign

/-!
# Strict factors of a determinant term

A squared length may be used as a strict factor only with a certified
nonzero pairing in its own row. Other diagonal entries may vanish.
-/

namespace QubitSettings.Seven.Census.Cycle

open Minor
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {n : ℕ}

inductive Factor (n : ℕ)
  | ray (r : Fin n)
  | diag (i j : Fin 7) (s : ℤ)

def Factor.label (t : Labels n) : Factor n → ℕ
  | .ray r => t.ray r
  | .diag i _ _ => t.diag i

def Factor.valid (D : Directions n) : Factor n → Bool
  | .ray _ => true
  | .diag i j s => decide (i ≠ j ∧ (∀ r, 0 ≤ s * D r i j) ∧ (∃ r, 0 < s * D r i j))

variable {D : Directions n} {c : Fin n → ℝ} {x : Fin 7 → V3}

theorem strict_pair {i j : Fin 7} {s : ℤ} (hij : i ≠ j)
    (h : ∀ r, 0 ≤ s * D r i j) (hs : ∃ r, 0 < s * D r i j)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ r, 0 < c r) : 0 < (s : ℝ) * inner ℝ (x i) (x j) := by
  have e := hg i j
  dsimp only at e
  rw [e, if_neg hij, Finset.mul_sum]
  obtain ⟨r, hr⟩ := hs
  refine Finset.sum_pos' (fun k _ => ?_) ⟨r, Finset.mem_univ _, ?_⟩
  · rw [mul_left_comm]
    exact mul_nonneg (hc k).le (by exact_mod_cast h k)
  · rw [mul_left_comm]
    exact mul_pos (hc r) (by exact_mod_cast hr)

theorem Factor.positive {t : Labels n} {v : ℕ → ℝ} (ht : t.Good)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ r, 0 < c r)
    (hr : ∀ i, v (t.ray i) = c i) (hd : ∀ i, v (t.diag i) = ‖x i‖ ^ 2)
    {a : Factor n} (ha : a.valid D = true) : 0 < mon v (a.label t) := by
  cases a with
  | ray r =>
    rw [label, mon_atom _ (ht.1 _), hr]
    exact hc r
  | diag i j s =>
    simp only [valid, decide_eq_true_eq] at ha
    have h := strict_pair ha.1 ha.2.1 ha.2.2 hg hc
    have hn : x i ≠ 0 := by
      intro he
      simp [he] at h
    rw [label, mon_atom _ (ht.2.1 _), hd]
    exact pow_pos (norm_pos_iff.mpr hn) _

end QubitSettings.Seven.Census.Cycle
