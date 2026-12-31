import QubitMeasurements.Seven.CrossPairWeights

/-! Two planes with opposite orientations share the same strictly positive mixed entry. -/

namespace QubitSettings.Seven.Census.Thirteen.CrossPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 12 → ℝ}

def z (x : Fin 7 → V3) := x 0 - x 1
def s (x : Fin 7 → V3) := x 2 + x 5
def t (x : Fin 7 → V3) := x 3 + x 4

theorem Entries.last (e : Entries x w) :
    inner ℝ (x 6) (z x) = 0 ∧ inner ℝ (x 6) (s x) = 0 ∧ inner ℝ (x 6) (t x) = 0 := by
  rw [real_inner_comm (z x) (x 6),real_inner_comm (s x) (x 6),real_inner_comm (t x) (x 6),
    z,s,t,inner_sub_left,inner_add_left,inner_add_left,e.g06,e.g16,e.g26,e.g56,e.g36,e.g46]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem Entries.chord (e : Entries x w) :
    inner ℝ (z x) (x 2) = -(left w + gap w) ∧ inner ℝ (z x) (x 5) = -right w ∧
    inner ℝ (z x) (x 3) = left w ∧ inner ℝ (z x) (x 4) = right w + gap w := by
  simp only [z,inner_sub_left,e.g02,e.g12,e.g05,e.g15,e.g03,e.g13,e.g04,e.g14,
    left,right,gap]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Entries.cross (e : Entries x w) :
    inner ℝ (x 2) (t x) = left w + gap w ∧ inner ℝ (x 5) (t x) = right w ∧
    inner ℝ (x 3) (s x) = left w ∧ inner ℝ (x 4) (s x) = right w + gap w := by
  simp only [s,t,inner_add_right]
  rw [real_inner_comm (x 3) (x 5),real_inner_comm (x 4) (x 5),
    real_inner_comm (x 2) (x 3),real_inner_comm (x 2) (x 4),
    e.g23,e.g24,e.g35,e.g45,left,right,gap]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Expansion.normals (h : Expansion x w) : z x + t x ≠ 0 ∧ s x - z x ≠ 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := h.entries.chord
  obtain ⟨hl,hr⟩ := h.sides
  have hg := h.strict_weights.1
  constructor
  · intro he
    have hp : 0 < inner ℝ (z x + t x) (t x) := by
      rw [inner_add_left,real_inner_self_eq_norm_sq,t,inner_add_right,hc,hd]
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hl
        (add_pos_of_nonneg_of_pos hr hg)) (sq_nonneg _)
    rw [he,inner_zero_left] at hp
    exact lt_irrefl _ hp
  · intro he
    have hp : 0 < inner ℝ (s x - z x) (s x) := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq,s,inner_add_right,ha,hb]
      linarith only [sq_nonneg ‖x 2 + x 5‖,hl,hr,hg]
    rw [he,inner_zero_left] at hp
    exact lt_irrefl _ hp

theorem Expansion.west_eq (h : Expansion x w) :
    (‖x 2‖^2+west w)*right w = (‖x 5‖^2+west w)*(left w+gap w) := by
  have e := h.entries
  obtain ⟨ha,hb,_,_⟩ := e.chord
  obtain ⟨hc,hd,_,_⟩ := e.cross
  obtain ⟨hz,_,ht⟩ := e.last
  have he := ThirdPole.three_plane (c := -x 2) (f := x 5) h.normals.1 h.strict_weights.2.1
    (by rw [inner_neg_left,inner_add_right,real_inner_comm (z x) (x 2),ha,hc]; ring)
    (by rw [inner_add_right,real_inner_comm (z x) (x 5),hb,hd]; ring)
    (by rw [inner_add_right,hz,ht,add_zero])
    (by rw [inner_neg_left,e.g25]; rfl)
    (by rw [inner_neg_right,real_inner_comm,e.g26,west]; ring)
    (by rw [real_inner_comm,e.g56]; rfl) ht
  rw [norm_neg,hd,inner_neg_left,hc] at he
  linarith only [he]

theorem Expansion.east_eq (h : Expansion x w) :
    (‖x 4‖^2+east w)*left w = (‖x 3‖^2+east w)*(right w+gap w) := by
  have e := h.entries
  obtain ⟨_,_,ha,hb⟩ := e.chord
  obtain ⟨_,_,hc,hd⟩ := e.cross
  obtain ⟨hz,hs,_⟩ := e.last
  have he := ThirdPole.three_plane (c := x 4) (f := -x 3) h.normals.2 h.strict_weights.2.2
    (by rw [inner_sub_right,real_inner_comm (z x) (x 4),hb,hd,sub_self])
    (by rw [inner_neg_left,inner_sub_right,real_inner_comm (z x) (x 3),ha,hc]; ring)
    (by rw [inner_sub_right,hz,hs,sub_self])
    (by rw [inner_neg_right,real_inner_comm,e.g34]; rfl)
    (by rw [real_inner_comm,e.g46]; rfl)
    (by rw [inner_neg_right,real_inner_comm,e.g36,east]; ring) hs
  rw [norm_neg,hd,inner_neg_left,hc] at he
  linarith only [he]

end

end QubitSettings.Seven.Census.Thirteen.CrossPair
