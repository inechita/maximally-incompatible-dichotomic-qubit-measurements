import QubitMeasurements.Seven.MinorModel

/-!
# Strict signs from cancellation with multiplicity

The permutation matches every term on the opposite side, including
repeated monomials. The unmatched list starts with a positive product
of four ray coefficients. All other terms may evaluate to zero.
-/

namespace QubitSettings.Seven.Census.Minor

variable {n : ℕ}

def Test.Balanced (s : Test n) (t : Labels n) (D : Directions n) : Prop :=
  let p := determinant fun i j => entry t D (s.rows i) (s.cols j)
  let a := if s.negative then p.neg else p.pos
  let b := if s.negative then p.pos else p.neg
  a.Perm (s.leading t :: (s.rest ++ b))

/-- A permutation is sufficient regardless of the sorting method used. -/
theorem Terms.perm_sign {p : Terms} {negative : Bool} {w : ℕ} {rest : List ℕ}
    (h : (if negative then p.neg else p.pos).Perm
      (w :: (rest ++ (if negative then p.pos else p.neg))))
    {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : 0 < mon v w) :
    0 < if negative then -p.eval v else p.eval v := by
  let a := if negative then p.neg else p.pos
  let b := if negative then p.pos else p.neg
  have ht : total v a = mon v w + (total v rest + total v b) := by
    rw [← total_add]
    exact (h.map (mon v)).sum_eq
  have hr : 0 ≤ total v rest := List.sum_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact mon_nonneg hv _
  have hab : total v b < total v a := by linarith only [hw, ht, hr]
  cases negative <;> simp [a, b, eval] at hab ⊢ <;> linarith

/-- Common positive ray weights suffice for either strict sign even
with independent nonnegative diagonal entries. -/
theorem Test.sign_balanced {s : Test n} {t : Labels n} {D : Directions n}
    (ht : t.Good) (hs : s.Balanced t D)
    {g : Fin 7 → Fin 7 → ℝ} {c : Fin n → ℝ} {d : Fin 7 → ℝ}
    (hg : Represents D g c d) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 ≤ d i) :
    let A := Matrix.of fun i j => g (s.rows i) (s.cols j)
    0 < if s.negative then -A.det else A.det := by
  obtain ⟨v, hv, hr, he⟩ := ht.assign c d (fun i => (hc i).le) hd
  have hp (i : Fin n) : mon v (t.ray i) = c i := (mon_atom v (ht.1 i)).trans (hr i)
  have hw : 0 < mon v (s.leading t) := by
    simp only [leading, mon_mul, hp]
    exact mul_pos (mul_pos (mul_pos (hc _) (hc _)) (hc _)) (hc _)
  let B : Entries := fun i j => entry t D (s.rows i) (s.cols j)
  let A := Matrix.of fun i j => g (s.rows i) (s.cols j)
  have ha : ∀ i j, (B i j).eval v = A i j := by
    intro i j
    simp only [A, B, Matrix.of_apply, entry, hg _ _]
    split
    · rw [Terms.eval_atom, mon_atom v (ht.2.1 _), he, Int.cast_one, one_mul]
    · rw [Terms.eval_linear]
      exact Finset.sum_congr rfl fun r _ => by rw [hp, mul_comm]
  change 0 < if s.negative then -A.det else A.det
  rw [← determinant_eval ha]
  exact Terms.perm_sign (rest := s.rest) hs hv hw

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Vanishing of the cross Gram minor excludes the balanced certificate. -/
theorem Test.exclude_balanced {s : Test n} {t : Labels n} {D : Directions n}
    (ht : t.Good) (hs : s.Balanced t D)
    {x : Fin 7 → V3} {c : Fin n → ℝ}
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) : False := by
  have h := Test.sign_balanced ht hs hg hc (fun i => sq_nonneg _)
  change 0 < if s.negative then -(block x s.rows s.cols).det else (block x s.rows s.cols).det at h
  simp [block_det] at h

end QubitSettings.Seven.Census.Minor
