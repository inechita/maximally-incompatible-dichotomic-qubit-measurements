import QubitMeasurements.Seven.ThirdPoleExclude

/-! Two native coplanarity constraints on any remaining tuple, retaining the two different Gram weights. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open SharedAxis (left right chord)

theorem three_plane {n c f g z : V3} {v : ℝ}
    (hn : n ≠ 0) (hv : 0 < v)
    (hc : inner ℝ c n = 0) (hf : inner ℝ f n = 0) (hg : inner ℝ g n = 0)
    (hcf : inner ℝ c f = -v) (hgc : inner ℝ g c = v)
    (hgf : inner ℝ g f = v) (hgz : inner ℝ g z = 0) :
    (‖c‖^2+v)*inner ℝ f z + (‖f‖^2+v)*inner ℝ c z = 0 := by
  have h := cross_minor_zero ![n,c,f,g] ![n,c,f,z]
  rw [Minor.expand] at h
  simp [Minor.two,hc,hf,hg,hcf,real_inner_comm c f,hgc,hgf,hgz] at h
  apply mul_left_cancel₀ (mul_pos (pow_pos (norm_pos_iff.mpr hn) 2) hv).ne'
  linarith only [h]

variable {w : Fin 11 → ℝ}

def west (w : Fin 11 → ℝ) := w 1+w 8+w 10
def east (w : Fin 11 → ℝ) := w 8+w 9+w 10
def turn (x : Fin 7 → V3) (w : Fin 11 → ℝ) := inner ℝ (x 2) (x 3) - offset w

theorem Expansion.ends (h : Expansion x w) : 0 < west w ∧ 0 < east w := by
  have e : ∀ a, rays a (Slack.word 45) = ![0,1,0,0,0,0,0,0,1,0,1] a := by decide +kernel
  have f : ∀ a, rays a (Slack.word 38) = ![0,0,0,0,0,0,0,0,1,1,1] a := by decide +kernel
  unfold west east
  constructor
  · have hp := h.slack (Slack.word 45)
    have hm := h.toInput.miss (q := 45) (by decide +kernel)
    unfold row at hm
    simp only [e] at hp
    rw [sum11] at hp
    change _ = 8 * (w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((1 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ)) +
      w 9 * (((0 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ))) at hp
    norm_num at hp
    linarith only [hp,hm]
  · have hp := h.slack (Slack.word 38)
    have hm := h.toInput.miss (q := 38) (by decide +kernel)
    unfold row at hm
    simp only [f] at hp
    rw [sum11] at hp
    change _ = 8 * (w 0 * (((0 : ℤ) : ℝ)) + w 1 * (((0 : ℤ) : ℝ)) + w 2 * (((0 : ℤ) : ℝ)) +
      w 3 * (((0 : ℤ) : ℝ)) + w 4 * (((0 : ℤ) : ℝ)) + w 5 * (((0 : ℤ) : ℝ)) +
      w 6 * (((0 : ℤ) : ℝ)) + w 7 * (((0 : ℤ) : ℝ)) + w 8 * (((1 : ℤ) : ℝ)) +
      w 9 * (((1 : ℤ) : ℝ)) + w 10 * (((1 : ℤ) : ℝ))) at hp
    norm_num at hp
    linarith only [hp,hm]

theorem Expansion.west_eq (h : Expansion x w) :
    (‖x 2‖^2+west w)*right x = (‖x 5‖^2+west w)*(left x + turn x w) := by
  let n := chord x + x 3 + x 4
  have e := h.entries
  have hn : n ≠ 0 := by
    have hu : inner ℝ (x 0) n < 0 := by
      unfold n chord
      rw [inner_add_right,inner_add_right,inner_sub_right,e.g01,e.g03,e.g04,
        real_inner_self_eq_norm_sq]
      linarith only [h.component,h.pos 3,h.pos 10,sq_nonneg ‖x 0‖]
    intro hz
    rw [hz,inner_zero_right] at hu
    exact lt_irrefl _ hu
  have hc : inner ℝ (x 2) n = 0 := by
    unfold n chord
    rw [inner_add_right,inner_add_right,inner_sub_right,real_inner_comm (x 1) (x 2),
      real_inner_comm (x 0) (x 2),e.g12,e.g02,e.g23,e.g24]
    ring
  have hf : inner ℝ (x 5) n = 0 := by
    unfold n
    rw [real_inner_comm,inner_add_left,inner_add_left,← right,e.cross.2,e.g35,e.g45]
    ring
  have hg : inner ℝ (x 6) n = 0 := by
    unfold n
    rw [real_inner_comm,inner_add_left,inner_add_left,h.toInput.rectangle.2.1,e.g36,e.g46]
    ring
  have hz : inner ℝ (x 2) (chord x) = -(left x + turn x w) := by
    rw [real_inner_comm,e.cross.1,chord,inner_sub_left,e.g12,e.g02,turn,e.g23,offset]
    ring
  have he := three_plane (z := chord x) hn h.ends.1 hc hf hg
    (by rw [e.g25,west]; ring) (by rw [real_inner_comm,e.g26]; rfl)
    (by rw [real_inner_comm,e.g56]; rfl) (by rw [real_inner_comm,h.toInput.rectangle.2.1])
  rw [hz,real_inner_comm (chord x) (x 5),← right] at he
  linarith only [he]

theorem Expansion.east_eq (h : Expansion x w) :
    (‖x 3‖^2+east w)*left x = (‖x 4‖^2+east w)*(right x + turn x w) := by
  let n := -chord x + x 2 - x 5
  have e := h.entries
  have hn : n ≠ 0 := by
    have hu : 0 < inner ℝ (x 0) n := by
      unfold n chord
      rw [inner_sub_right,inner_add_right,inner_neg_right,inner_sub_right,
        real_inner_self_eq_norm_sq,e.g02,e.g05]
      linarith only [h.obtuse,h.pos 3,h.pos 10,sq_nonneg ‖x 0‖]
    intro hz
    rw [hz,inner_zero_right] at hu
    exact lt_irrefl _ hu
  have hc : inner ℝ (-x 3) n = 0 := by
    unfold n chord
    rw [inner_neg_left,inner_sub_right,inner_add_right,inner_neg_right,inner_sub_right,
      real_inner_comm (x 1) (x 3),real_inner_comm (x 0) (x 3),real_inner_comm (x 2) (x 3),
      e.g13,e.g03,e.g23,e.g35]
    ring
  have hf : inner ℝ (x 4) n = 0 := by
    unfold n
    rw [real_inner_comm,inner_sub_left,inner_add_left,inner_neg_left,← left,e.cross.1,
      real_inner_comm (x 4) (x 5),e.g24,e.g45]
    ring
  have hg : inner ℝ (x 6) n = 0 := by
    unfold n
    rw [real_inner_comm,inner_sub_left,inner_add_left,inner_neg_left,
      h.toInput.rectangle.2.1,e.g26,e.g56]
    ring
  have hz : inner ℝ (-x 3) (chord x) = -(right x + turn x w) := by
    rw [inner_neg_left,real_inner_comm,e.cross.2,chord,inner_sub_left,e.g13,e.g03,
      turn,e.g23,offset]
    ring
  have he := three_plane (z := chord x) hn h.ends.2 hc hf hg
    (by rw [inner_neg_left,e.g34]; rfl) (by rw [inner_neg_right,real_inner_comm,e.g36,east]; ring)
    (by rw [real_inner_comm,e.g46]; rfl) (by rw [real_inner_comm,h.toInput.rectangle.2.1])
  rw [hz,norm_neg,real_inner_comm (chord x) (x 4),← left] at he
  linarith only [he]

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
