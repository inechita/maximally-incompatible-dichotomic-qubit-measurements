import QubitMeasurements.Seven.Minor14Sign

/-!
# Signs of products along a chain

A strict edge sign records whether exactly one endpoint value is negative.
Interior vertices cancel in pairs under exclusive or, without requiring
the vertices or the labels to be distinct.
-/

namespace QubitSettings.Seven.Census.Cycle

variable {α β : Type*}

/-- Each step stores its certificate and its destination. -/
def Chain (edge : α → α → β → Prop) : α → α → List (β × α) → Prop
  | u, v, [] => u = v
  | u, v, (c, w) :: xs => edge u w c ∧ Chain edge w v xs

def odd (neg : β → Bool) : List (β × α) → Bool
  | [] => false
  | (c, _) :: xs => neg c ^^ odd neg xs

private theorem edge_sign {a b : ℝ} {s : Bool}
    (h : 0 < if s then -(a * b) else a * b) :
    s = (decide (a < 0) ^^ decide (b < 0)) := by
  cases s with
  | false =>
    change 0 < a * b at h
    rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha.not_gt, hb.not_gt]
    · simp [ha, hb]
  | true =>
    change 0 < -(a * b) at h
    rcases mul_neg_iff.mp (neg_pos.mp h) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha.not_gt, hb]
    · simp [ha, hb.not_gt]

/-- The empty chain may sit at a zero. A strict sign on a nonempty
chain rules out either factor of every edge being zero. -/
theorem endpoint {edge : α → α → β → Prop} {neg : β → Bool} (f : α → ℝ)
    (hs : ∀ u v c, edge u v c → 0 < if neg c then -(f u * f v) else f u * f v)
    {u v : α} {xs : List (β × α)} (hc : Chain edge u v xs) :
    odd neg xs = (decide (f u < 0) ^^ decide (f v < 0)) := by
  induction xs generalizing u with
  | nil =>
    change u = v at hc
    rw [odd, hc, Bool.xor_self]
  | cons head xs ih =>
    obtain ⟨c, w⟩ := head
    obtain ⟨he, ht⟩ := hc
    rw [odd, edge_sign (hs u w c he), ih ht, Bool.xor_assoc,
      ← Bool.xor_assoc (decide (f w < 0)), Bool.xor_self, Bool.false_xor]

theorem no_cycle {edge : α → α → β → Prop} {neg : β → Bool} (f : α → ℝ)
    (hs : ∀ u v c, edge u v c → 0 < if neg c then -(f u * f v) else f u * f v)
    {u : α} {xs : List (β × α)} (hc : Chain edge u u xs) (ho : odd neg xs = true) :
    False := by
  rw [endpoint f hs hc, Bool.xor_self] at ho
  contradiction

/-- A zero product contradicts separate nonvanishing of its two factors. -/
theorem no_zero (f : α → ℝ) {a b c d : α} (hab : f a * f b = 0)
    (hac : f a * f c ≠ 0) (hbd : f b * f d ≠ 0) : False :=
  mul_ne_zero (left_ne_zero_of_mul hac) (left_ne_zero_of_mul hbd) hab

end QubitSettings.Seven.Census.Cycle
