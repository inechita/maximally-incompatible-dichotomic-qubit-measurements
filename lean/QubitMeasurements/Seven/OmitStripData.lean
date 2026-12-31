import QubitMeasurements.Seven.OmitStrips

/-! The three oriented faces in the actual seven-column input. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

def debt0 (x : Fin 7 → V3) := -inner ℝ (x 1) (x 2)
def debt1 (x : Fin 7 → V3) := -inner ℝ (x 2) (x 0)
def debt2 (x : Fin 7 → V3) := -inner ℝ (x 0) (x 1)

def pos0 (x : Fin 7 → V3) := north (x 0) (P x) (common x) (debt1 x) (debt2 x)
def neg0 (x : Fin 7 → V3) := south (x 0) (P x) (common x)

theorem strip0 (hi : Omissions.Input x) :
    Strip (x 0) (x 3) (x 4) (x 5) (x 6) (debt1 x) (debt2 x) (pos0 x) (neg0 x) := by
  have hb := body_square hi
  have hm := mass hi
  unfold Tb Z at hb
  unfold S D Z at hm
  have ht := contrast0 hi
  rw [inner_add_left,add_sub_cancel_left] at ht
  refine strip (face0 hi) (face1 hi) (face2 hi) ?_ ?_ ?_ ?_ ht ?_ ?_
  · unfold P; abel
  · unfold Q; abel
  · unfold T; abel
  · unfold common; abel
  · linarith only [hb]
  · simp only [debt1,debt2]
    linarith only [hm]

def pos1 (x : Fin 7 → V3) := north (x 1) (Q x) (common x) (debt2 x) (debt0 x)
def neg1 (x : Fin 7 → V3) := south (x 1) (Q x) (common x)

theorem strip1 (hi : Omissions.Input x) :
    Strip (x 1) (x 3) (x 5) (x 6) (x 4) (debt2 x) (debt0 x) (pos1 x) (neg1 x) := by
  have hb := body_square hi
  have hm := mass hi
  unfold Tb Z at hb
  unfold S D Z at hm
  have ht := contrast1 hi
  rw [inner_add_left,add_sub_cancel_left] at ht
  refine strip (face1 hi) (face2 hi) (face0 hi) ?_ ?_ ?_ ?_ ht ?_ ?_
  · unfold Q; abel
  · unfold T; abel
  · unfold P; abel
  · unfold common; abel
  · linarith only [hb]
  · simp only [debt0,debt2]
    linarith only [hm]

def pos2 (x : Fin 7 → V3) := north (x 2) (T x) (common x) (debt0 x) (debt1 x)
def neg2 (x : Fin 7 → V3) := south (x 2) (T x) (common x)

theorem strip2 (hi : Omissions.Input x) :
    Strip (x 2) (x 3) (x 6) (x 4) (x 5) (debt0 x) (debt1 x) (pos2 x) (neg2 x) := by
  have hb := body_square hi
  have hm := mass hi
  unfold Tb Z at hb
  unfold S D Z at hm
  have ht := contrast2 hi
  rw [inner_add_left,add_sub_cancel_left] at ht
  refine strip (face2 hi) (face0 hi) (face1 hi) ?_ ?_ ?_ ?_ ht ?_ ?_
  · unfold T; abel
  · unfold P; abel
  · unfold Q; abel
  · unfold common; abel
  · linarith only [hb]
  · simp only [debt0,debt1]
    linarith only [hm]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
