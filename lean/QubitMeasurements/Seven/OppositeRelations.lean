import QubitMeasurements.Seven.OppositeQuad

/-! Eliminate the thirteen exact contact equations. Both A and B interact with the last body column through the third omission. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def pA (x : Fin 7 → V3) := inner ℝ (x 3) (x 4)
def qA (x : Fin 7 → V3) := -inner ℝ (x 5) (x 6)
def pB (x : Fin 7 → V3) := inner ℝ (x 3) (x 5)
def qB (x : Fin 7 → V3) := -inner ℝ (x 4) (x 6)
def pC (x : Fin 7 → V3) := inner ℝ (x 3) (x 6)
def qC (x : Fin 7 → V3) := -inner ℝ (x 4) (x 5)

def weights (x : Fin 7 → V3) := pA x + qA x + pB x + qB x + pC x + qC x

structure Relations (x : Fin 7 → V3) : Prop where
  trace : S x + Tb x + 2*(weights x + D x) = 1
  h03 : inner ℝ (x 0) (x 3) = pA x+debt1 x
  h04 : inner ℝ (x 0) (x 4) = -pA x
  h05 : inner ℝ (x 0) (x 5) = qA x
  h06 : inner ℝ (x 0) (x 6) = qA x+debt2 x
  h13 : inner ℝ (x 1) (x 3) = pB x+debt0 x
  h14 : inner ℝ (x 1) (x 4) = qB x
  h15 : inner ℝ (x 1) (x 5) = -pB x
  h16 : inner ℝ (x 1) (x 6) = qB x+debt2 x
  h23 : inner ℝ (x 2) (x 3) = pC x+debt0 x+debt1 x
  h24 : inner ℝ (x 2) (x 4) = qC x
  h25 : inner ℝ (x 2) (x 5) = qC x
  h26 : inner ℝ (x 2) (x 6) = -pC x
  d : 0 < debt0 x
  e : 0 < debt1 x
  f : 0 < debt2 x

variable {x : Fin 7 → V3}

set_option maxHeartbeats 5000000 in
theorem Input.relations (h : Opposite.Input x) : Relations x := by
  have h0 := h.hit (i:=0) (by decide +kernel)
  have h1 := h.hit (i:=1) (by decide +kernel)
  have h2 := h.hit (i:=2) (by decide +kernel)
  have h3 := h.hit (i:=3) (by decide +kernel)
  have h4 := h.hit (i:=4) (by decide +kernel)
  have h5 := h.hit (i:=5) (by decide +kernel)
  have h6 := h.hit (i:=6) (by decide +kernel)
  have h7 := h.miss (i:=7) (by decide +kernel)
  have h8 := h.hit (i:=8) (by decide +kernel)
  have h9 := h.hit (i:=9) (by decide +kernel)
  have h10 := h.hit (i:=10) (by decide +kernel)
  have h11 := h.miss (i:=11) (by decide +kernel)
  have h12 := h.miss (i:=12) (by decide +kernel)
  have h13 := h.hit (i:=13) (by decide +kernel)
  have h14 := h.hit (i:=14) (by decide +kernel)
  have h15 := h.hit (i:=15) (by decide +kernel)
  change quad x (sg 1) (sg 1) (sg 1) (sg 1) (sg 1) (sg 1) (sg 1) = 1 at h0
  change quad x (sg 1) (sg (-1)) (sg (-1)) (sg (-1)) (sg (-1)) (sg 1) (sg 1) = 1 at h1
  change quad x (sg (-1)) (sg 1) (sg (-1)) (sg (-1)) (sg 1) (sg (-1)) (sg 1) = 1 at h2
  change quad x (sg (-1)) (sg (-1)) (sg 1) (sg (-1)) (sg 1) (sg 1) (sg (-1)) = 1 at h3
  change quad x (sg 1) (sg 1) (sg 1) (sg 1) (sg (-1)) (sg 1) (sg 1) = 1 at h4
  change quad x (sg 1) (sg (-1)) (sg 1) (sg 1) (sg (-1)) (sg 1) (sg 1) = 1 at h5
  change quad x (sg 1) (sg 1) (sg (-1)) (sg 1) (sg (-1)) (sg 1) (sg 1) = 1 at h6
  change quad x (sg 1) (sg (-1)) (sg (-1)) (sg 1) (sg (-1)) (sg 1) (sg 1) < 1 at h7
  change quad x (sg 1) (sg 1) (sg 1) (sg 1) (sg 1) (sg (-1)) (sg 1) = 1 at h8
  change quad x (sg 1) (sg 1) (sg (-1)) (sg 1) (sg 1) (sg (-1)) (sg 1) = 1 at h9
  change quad x (sg (-1)) (sg 1) (sg 1) (sg 1) (sg 1) (sg (-1)) (sg 1) = 1 at h10
  change quad x (sg (-1)) (sg 1) (sg (-1)) (sg 1) (sg 1) (sg (-1)) (sg 1) < 1 at h11
  change quad x (sg 1) (sg 1) (sg 1) (sg 1) (sg 1) (sg 1) (sg (-1)) < 1 at h12
  change quad x (sg (-1)) (sg 1) (sg 1) (sg 1) (sg 1) (sg 1) (sg (-1)) = 1 at h13
  change quad x (sg 1) (sg (-1)) (sg 1) (sg 1) (sg 1) (sg 1) (sg (-1)) = 1 at h14
  change quad x (sg (-1)) (sg (-1)) (sg 1) (sg 1) (sg 1) (sg 1) (sg (-1)) = 1 at h15
  have sgp : sg 1 = 1 := by simp [sg]
  have sgn : sg (-1) = -1 := by simp [sg]
  simp only [sgp,sgn,quad,neg_sq,one_pow,mul_neg,mul_one,neg_neg] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  constructor
  all_goals simp only [S,Tb,D,weights,pA,qA,pB,qB,pC,qC,debt0,debt1,debt2,
    real_inner_comm (x 0) (x 2)]
  · linarith only [h0,h1,h2,h3,h5,h6,h9,h10,h13,h14]
  · linarith only [h2,h3,h8,h9,h10,h15]
  · linarith only [h2,h3,h9,h14]
  · linarith only [h0,h1,h8,h13]
  · linarith only [h0,h1,h10,h13,h14,h15]
  · linarith only [h1,h3,h4,h5,h6,h15]
  · linarith only [h0,h2,h4,h14]
  · linarith only [h1,h3,h6,h13]
  · linarith only [h0,h2,h5,h13,h14,h15]
  · linarith only [h1,h2,h4,h5,h6,h8,h9,h10]
  · linarith only [h0,h3,h4,h9]
  · linarith only [h0,h3,h6,h8]
  · linarith only [h1,h2,h5,h10]
  · linarith only [h4,h5,h6,h7]
  · linarith only [h8,h9,h10,h11]
  · linarith only [h12,h13,h14,h15]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
