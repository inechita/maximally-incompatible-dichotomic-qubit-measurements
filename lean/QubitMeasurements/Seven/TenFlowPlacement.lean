import QubitMeasurements.Seven.TenFlowArc
import QubitMeasurements.Seven.TenFlowMarked

/-! For the negative left midpoint use −H as the horizontal coordinate.
This exchanges the tight and slack probes without reordering any lengths. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
open Thirteen.Doubled (Tri)
open Thirteen.A4 (row)
open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2100000

variable {A H C F Y : V}

theorem flat_dot (t : Tri H C A) (ha : 0 < ‖A‖) (hh : 0 < ‖H‖)
    (hc : 0 < ‖C‖^2) (hf : inner ℝ C F = 0) (Z : V) :
    inner ℝ F Z = height A F * height A Z + height H F * height H Z := by
  have e (X D : V) (hd : 0 < ‖D‖) : inner ℝ D X = ‖D‖*height D X := by
    rw [real_inner_comm, height_eq X hd]
  have he := polarize_flat (X := Z) t hc hf
  rw [e F H hh,e Z H hh,e F A ha,e Z A ha] at he
  apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hh)).ne'
  linarith only [he]

theorem arc_of_flat {B c : ℝ} (t : Tri H C A)
    (ha : 0 < ‖A‖) (hh : 0 < ‖H‖) (hc : 0 < ‖C‖^2) (hf : inner ℝ C F = 0)
    (hq : 0 < height A F) (hb : height A F < B) (hv : height A Y = ‖A‖+B)
    (hs : 0 ≤ c) (he : ‖Y+H‖^2 = 1-2*c) (hl : ‖Y-F‖^2 = 1)
    (hr : ‖F‖^2+2*‖A‖*height A F = ‖H‖^2) :
    Arc ‖A‖ ‖H‖ B (-height H Y) c (height A F) (height H F) := by
  have hp := flat_dot t ha hh hc hf F
  rw [real_inner_self_eq_norm_sq] at hp
  refine ⟨ha,hh,hq,hb,hs,by linarith only [hp,hr],?_⟩
  rw [norm_add_sq_real,height_eq Y hh] at he
  rw [norm_sub_sq_real,real_inner_comm F Y,flat_dot t ha hh hc hf,hv] at hl
  linarith only [hl,he,hr]

theorem flow_words {d : Site} (hd : d ∈ flowSites) :
    17 ∈ d.S ∧ 29 ∉ d.S ∧ (19 ∈ d.S ∨ 28 ∈ d.S) := by
  simp only [flowSites,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

theorem value29 (x : Fin 7 → V) :
    row x 29 = (x 1-x 2)-(x 3+x 4)+(x 5-x 6)+x 0 := by
  have h : Slack.word 29 = ![1,1,-1,-1,-1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

variable {x : Fin 7 → V} {p : Fin 64} {L M : V}

theorem Ready.flat_right (h : Ready x p true L M) :
    inner ℝ ((x 1+x 2)-(x 3+x 4)) (x 5-x 6) = 0 ∧
    ‖x 5-x 6‖^2+2*‖x 0‖*height (x 0) (x 5-x 6) = ‖x 5+x 6‖^2 := by
  have e : inner ℝ (-((x 1+x 2)-(x 3+x 4))) (x 5-x 6) = 0 := h.right_status
  have hp := (h.right.geometry (reversed h.plane.right) h.plane.axis).2.2.2
  rw [e] at hp
  rw [inner_neg_left,neg_eq_zero] at e
  refine ⟨e,?_⟩
  rw [norm_sub_sq_real,norm_add_sq_real]
  rw [norm_add_sq_real] at hp
  linarith only [hp]

def Placement (x : Fin 7 → V) (S : Finset (Fin 64)) : Prop :=
  let A := x 0
  let F := x 5-x 6
  let H := x 5+x 6
  let N := x 3+x 4
  let X := (x 1-x 2)+F
  let B := height A (x 1-x 2)+height A F
  (19 ∈ S ∧ Arc ‖A‖ ‖H‖ B (-height H (X+A+(N-H))) 0 (height A F) (height H F)) ∨
    (28 ∈ S ∧ 0 < 2*inner ℝ X N ∧
      Arc ‖A‖ ‖H‖ B (-height (-H) (X+A-(N-H))) (2*inner ℝ X N) (height A F)
        (height (-H) F))

theorem Ready.outer {S : Finset (Fin 64)} (h : Ready x p true L M) (w : Live x S)
    (hw : 17 ∈ S ∧ 29 ∉ S ∧ (19 ∈ S ∨ 28 ∈ S)) : Placement x S := by
  let A := x 0
  let F := x 5-x 6
  let D := x 1-x 2
  let H := x 5+x 6
  let N := x 3+x 4
  let X := D+F
  let C := (x 1+x 2)-N
  let B := height A D + height A F
  have ha : 0 < ‖A‖ := h.plane.axis
  have hh : 0 < ‖H‖ := h.frame.right.gpos
  have hc : 0 < ‖C‖^2 := h.plane.midpoints.2.2
  have hq : 0 < height A F := h.frame.right.qpos
  have hb : height A F < B := lt_add_of_pos_left _ h.frame.left.qpos
  have hn : inner ℝ N A = 0 := h.plane.marked.yd
  have hr : inner ℝ H A = 0 := h.plane.right.yd
  have ht : ‖X+A+N‖^2 = 1 := by
    rw [show X+A+N = row x 17 by rw [value17]; unfold X A N D F; abel]
    exact w.edge hw.1
  have hs : ‖X+A-N‖^2 < 1 := by
    rw [show X+A-N = row x 29 by rw [value29]; unfold X A N D F; abel]
    exact w.spare hw.2.1
  have e : ‖X+A-N‖^2 = 1-2*(2*inner ℝ X N) := by
    rw [norm_add_sq_real (X+A),inner_add_left,real_inner_comm N A,hn] at ht
    rw [norm_sub_sq_real (X+A),inner_add_left,real_inner_comm N A,hn]
    linarith only [ht]
  have hv : inner ℝ (X+A) A = ‖A‖*(‖A‖+B) := by
    unfold X B
    rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,height_eq D ha,height_eq F ha]
    ring
  obtain ⟨hflat,hcircle⟩ := h.flat_right
  rcases hw.2.2 with h19|h28
  · refine .inl ⟨h19,?_⟩
    refine arc_of_flat (Y := X+A+(N-H)) (B := B) (c := 0) h.plane.right ha hh hc
      hflat hq hb ?_ le_rfl ?_ ?_ hcircle
    · apply mul_left_cancel₀ ha.ne'
      rw [← height_eq _ ha,inner_add_left,inner_sub_left,hn,hr,hv]
      ring
    · rw [show X+A+(N-H)+H = X+A+N by abel,ht]; norm_num
    · rw [show X+A+(N-H)-F = row x 19 by rw [value19]; unfold X D F A N H; abel]
      exact w.edge h19
  · have hn' : Tri (-H) C A := by
      have t : Tri H C A := h.plane.right
      exact ⟨by rw [inner_neg_left,t.yc,neg_zero],by rw [inner_neg_left,t.yd,neg_zero],
        t.cd,by rw [norm_neg]; exact t.rad⟩
    have hz : 0 < 2*inner ℝ X N := by linarith only [e,hs]
    have ht' : Arc ‖A‖ ‖-H‖ B (-height (-H) (X+A-(N-H))) (2*inner ℝ X N)
        (height A F) (height (-H) F) := by
      refine arc_of_flat hn' ha (by rwa [norm_neg]) hc hflat hq hb ?_ hz.le ?_ ?_ ?_
      · apply mul_left_cancel₀ ha.ne'
        rw [← height_eq _ ha,inner_sub_left,inner_sub_left,hn,hr,hv]
        ring
      · rw [show X+A-(N-H)+ -H = X+A-N by abel]
        exact e
      · rw [show X+A-(N-H)-F = row x 28 by rw [value28]; unfold X D F A N H; abel]
        exact w.edge h28
      · rw [norm_neg]; exact hcircle
    rw [norm_neg] at ht'
    exact .inr ⟨h28,hz,ht'⟩

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
