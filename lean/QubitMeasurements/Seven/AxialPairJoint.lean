import QubitMeasurements.Seven.AxialPairShadow

/-! The offset enters both final-axis projections. Use the orthogonal column sum to fix that axis independently. -/

namespace QubitSettings.Seven.Census.Thirteen.AxialPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

open SplitPair (z hsum height shadow invZ invG)

def denominator (w : Fin 11 → ℝ) :=
  (w 9 + w 10) * ((right w + gap w) * (west w + corner w) + right w * (east w + offset w))

def s23 (w : Fin 11 → ℝ) (p q : ℝ) :=
  left w + p * left w * (left w + gap w) - q * (west w + offset w) * (east w + corner w)

def s24 (w : Fin 11 → ℝ) (p q : ℝ) :=
  gap w + offset w + p * (left w + gap w) * (right w + gap w) + q * (west w + offset w) * (east w + offset w)

def s25 (w : Fin 11 → ℝ) (p q : ℝ) :=
  west w - p * right w * (left w + gap w) + q * (west w + offset w) * (west w + corner w)

def s34 (w : Fin 11 → ℝ) (p q : ℝ) :=
  east w - p * left w * (right w + gap w) + q * (east w + offset w) * (east w + corner w)

def s35 (w : Fin 11 → ℝ) (p q : ℝ) :=
  corner w + p * left w * right w + q * (east w + corner w) * (west w + corner w)

def s45 (w : Fin 11 → ℝ) (p q : ℝ) :=
  right w + p * right w * (right w + gap w) - q * (east w + offset w) * (west w + corner w)

/-- The sum of the first two columns is orthogonal to the common height direction.
Eliminate its Z component using the last two height columns. -/
theorem Expansion.axis_equation (h : Expansion x w) :
    invG x * denominator w = right w * gap w := by
  have e := h.entries
  have hg : inner ℝ (x 6) (SplitPair.total x) = -2 * (w 9 + w 10) := by
    rw [real_inner_comm,SplitPair.total,inner_add_left,e.g06,e.g16]
    ring
  have he : inner ℝ (SplitPair.total x) (x 4) = right w - gap w := by
    rw [SplitPair.total,inner_add_left,e.g04,e.g14,right,gap]
    ring
  have hf : inner ℝ (SplitPair.total x) (x 5) = -right w := by
    rw [SplitPair.total,inner_add_left,e.g05,e.g15,right]
    ring
  have a := h.total_resolution 4
  have b := h.total_resolution 5
  rw [he,hg,e.chord.2.2.2,e.last.2.2.2] at a
  rw [hf,hg,e.chord.2.1,e.last.2.1] at b
  unfold denominator
  linear_combination (right w / 2) * a + ((right w + gap w) / 2) * b

theorem Expansion.denominator_pos (h : Expansion x w) : 0 < denominator w := by
  have hp := mul_pos h.right_pos h.gap_pos
  rw [← h.axis_equation] at hp
  exact pos_of_mul_pos_right hp h.inverses.2.le

theorem Expansion.products (h : Expansion x w) :
    shadow x 2 3 = s23 w (invZ x) (invG x) ∧
    shadow x 2 4 = s24 w (invZ x) (invG x) ∧
    shadow x 2 5 = s25 w (invZ x) (invG x) ∧
    shadow x 3 4 = s34 w (invZ x) (invG x) ∧
    shadow x 3 5 = s35 w (invZ x) (invG x) ∧
    shadow x 4 5 = s45 w (invZ x) (invG x) := by
  have e := h.entries
  obtain ⟨a,b,c,d⟩ := e.chord
  obtain ⟨f,g,k,l⟩ := e.last
  simp only [shadow,a,b,c,d,f,g,k,l,e.g23,e.g24,e.g25,e.g34,e.g35,e.g45,
    s23,s24,s25,s34,s35,s45,left,right,gap,offset,corner,west,east]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

structure Root (w : Fin 11 → ℝ) (p q : ℝ) : Prop where
  pos : 0 < p ∧ 0 < q
  axis : q * denominator w = right w * gap w
  heights : 0 < s24 w p q ∧ 0 < s35 w p q ∧ 0 < s25 w p q ∧ 0 < s34 w p q
  paired : s23 w p q * s45 w p q = s24 w p q * s35 w p q
  crossed : s25 w p q * s34 w p q = s24 w p q * s35 w p q

theorem Expansion.root (h : Expansion x w) : Root w (invZ x) (invG x) := by
  obtain ⟨a,b,c,d,e,f⟩ := h.products
  obtain ⟨hc,hd,he,hf⟩ := h.all_heights
  refine ⟨h.inverses,h.axis_equation,?_,?_,?_⟩
  · rw [← b,← e,← c,← d]
    exact ⟨h.shadow_pos hc he,h.shadow_pos hd hf,h.shadow_pos hc hf,h.shadow_pos hd he⟩
  · rw [← a,← f,← b,← e]
    exact h.joint.1
  · rw [← c,← d,← b,← e]
    exact h.joint.2

end

end QubitSettings.Seven.Census.Thirteen.AxialPair
