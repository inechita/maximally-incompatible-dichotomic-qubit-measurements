import QubitMeasurements.Seven.ThirdPoleGram

/-! Original and restricted frame certificates. On the split cube ray 10 contributes forms 5 and 8. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 11 → ℝ}

def originalForms : Fin 11 → SixContacts.Form 7 :=
  ![⟨1,[(1,![0,1,0,0,-1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,-1,1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,1,-1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨7777770, [(117845,![11,6,-6,6,-6,0,0]),
      (6370,![0,37,-15,-18,-15,-33,0]),
      (143,![0,0,245,-150,60,132,-222]),
      (814,![0,0,0,65,-75,-18,57]),
      (18130,![0,0,0,0,11,12,-12]),
      (3367,![0,0,0,0,0,14,-3]),
      (629629,![0,0,0,0,0,0,1])]⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem original_fits : ∀ a, SixContacts.Fits (originalForms a) (rays a) := by
  decide +kernel

theorem Expansion.original (h : Expansion x w) : SixContacts.Bound x := by
  refine SixContacts.from_slack x originalForms rays (fun a => 8 * w a)
    original_fits (fun a => mul_nonneg (by norm_num) (h.pos a)) ?_
  intro s
  rw [h.slack,Finset.mul_sum]
  simp only [mul_assoc]


def adjusted (a : Fin 11) (s : Fin 6 → ℤˣ) : ℤ :=
  let q := fun i => rays i (SixContacts.split s)
  if a = 10 then q 10 - q 5 - q 8 else q a

def reweight (w : Fin 11 → ℝ) (a : Fin 11) : ℝ :=
  if a = 5 ∨ a = 8 then w a + w 10 else w a

def forms : Fin 11 → Fin 6 → ℤ :=
  ![![1,0,0,1,1,0],
    ![0,1,0,0,1,-1],
    ![1,-1,0,1,0,0],
    ![1,-1,1,0,0,0],
    ![0,0,0,0,0,0],
    ![1,0,1,0,1,0],
    ![1,-1,1,0,0,0],
    ![0,0,0,0,0,0],
    ![0,1,-1,1,1,-1],
    ![0,0,1,-1,0,1],
    ![0,0,0,0,0,0]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem adjusted_fits : Twin.FitsTable forms adjusted := by decide +kernel


theorem Expansion.reweight_pos (h : Expansion x w) (a : Fin 11) : 0 ≤ reweight w a := by
  unfold reweight
  split
  · exact add_nonneg (h.pos _) (h.pos _)
  · exact h.pos _

theorem Expansion.restrict (h : Expansion x w) (s : Fin 6 → ℤˣ) :
    1 - ‖∑ i, s i • merge x i‖^2 = 8 * ∑ a, reweight w a * (adjusted a s : ℝ) := by
  rw [merge_eq,h.slack,sum11,sum11]
  simp (config := {decide := true}) [reweight,adjusted]
  ring

theorem Expansion.frame (h : Expansion x w) {u : Fin 6 → V3} (hu : Directions (merge x) u) :
    2 * errorSq (merge x) u + 2 * ∑ a, reweight w a * ‖Twin.image (forms a) u‖^2 ≤
      Twin.allowance (merge x) :=
  Rectangle.full_charge hu forms adjusted _ adjusted_fits h.reweight_pos h.restrict

theorem Expansion.merged (h : Expansion x w) : SixContacts.Bound (merge x) := by
  obtain ⟨u,hu⟩ := directions_exist (merge x)
  have hf := h.frame hu
  have hp : 0 ≤ ∑ a, reweight w a * ‖Twin.image (forms a) u‖^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (h.reweight_pos a) (sq_nonneg _)
  unfold Twin.allowance at hf
  unfold SixContacts.Bound
  linarith only [hf,hp,A4.error_nonneg (merge x) u]

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
