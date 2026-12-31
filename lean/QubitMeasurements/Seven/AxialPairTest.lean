import QubitMeasurements.Seven.AxialPairJoint

/-! Uniqueness for the native signed rank equations. The score exclusion already holds independently of any choice of root. -/

namespace QubitSettings.Seven.Census.Thirteen.AxialPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

open SplitPair (invZ invG)

variable {p q r s : ℝ}

/-- With q fixed, increasing p strictly decreases the two factors on the
left and increases the two factors on the right. All four are positive. -/
theorem Root.not_lt (h : Root w p q) (k : Root w r q)
    (hx : 0 < left w) (hy : 0 < right w) (ho : 0 < gap w) : ¬ p < r := by
  intro lt
  have h₁ : s24 w p q < s24 w r q := by
    unfold s24
    have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt (add_pos hx ho)) (add_pos hy ho)
    linarith only [ht]
  have h₂ : s35 w p q < s35 w r q := by
    unfold s35
    have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt hx) hy
    linarith only [ht]
  have h₃ : s25 w r q < s25 w p q := by
    unfold s25
    have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt hy) (add_pos hx ho)
    linarith only [ht]
  have h₄ : s34 w r q < s34 w p q := by
    unfold s34
    have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt hx) (add_pos hy ho)
    linarith only [ht]
  obtain ⟨a,_,c,_⟩ := h.heights
  obtain ⟨_,b,_,d⟩ := k.heights
  have increase := (mul_lt_mul_of_pos_left h₂ a).trans (mul_lt_mul_of_pos_right h₁ b)
  have decrease := (mul_lt_mul_of_pos_right h₃ d).trans (mul_lt_mul_of_pos_left h₄ c)
  rw [k.crossed,h.crossed] at decrease
  exact increase.not_ge decrease.le

theorem Root.unique (h : Root w p q) (k : Root w r s)
    (hx : 0 < left w) (hy : 0 < right w) (ho : 0 < gap w) : p = r ∧ q = s := by
  have hn : 0 < denominator w :=
    pos_of_mul_pos_right (h.axis.symm ▸ mul_pos hy ho : 0 < q * denominator w) h.pos.2.le
  have eq : q = s := mul_right_cancel₀ hn.ne' (h.axis.trans k.axis.symm)
  subst s
  exact ⟨le_antisymm (le_of_not_gt (k.not_lt h hx hy ho)) (le_of_not_gt (h.not_lt k hx hy ho)),rfl⟩

theorem Expansion.root_iff (h : Expansion x w) :
    Root w p q ↔ p = invZ x ∧ q = invG x := by
  refine ⟨fun k => k.unique h.root h.left_pos h.right_pos h.gap_pos,?_⟩
  rintro ⟨rfl,rfl⟩
  exact h.root

theorem Expansion.unique_axes (h : Expansion x w) {y : Fin 7 → V3} (k : Expansion y w) :
    invZ y = invZ x ∧ invG y = invG x := h.root_iff.mp k.root

end

end QubitSettings.Seven.Census.Thirteen.AxialPair
