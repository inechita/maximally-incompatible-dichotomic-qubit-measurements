import QubitMeasurements.Seven.DoubleScene

/-! Two orthogonal triples sharing a common axis. No nondegeneracy is assumed. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Tri (y c d : V3) : Prop where
  yc : inner ℝ y c = 0
  yd : inner ℝ y d = 0
  cd : inner ℝ c d = 0
  rad : ‖y‖^2 + ‖c‖^2 + ‖d‖^2 = 1

theorem triple (y c d : V3) (hp : ‖y + c + d‖^2 = 1) (hm : ‖y + c - d‖^2 = 1)
    (hn : ‖-y + c + d‖^2 = 1) (ho : ‖-y + c - d‖^2 = 1) : Tri y c d := by
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_neg_left,
    norm_neg] at hp hm hn ho
  constructor <;> linarith

variable {y c D X N V R E : V3}

theorem Scene.first (h : Scene y c D X N V R E) : Tri y c D :=
  triple y c D h.h2 h.h3 h.h4 h.h5

theorem Scene.second (h : Scene y c D X N V R E) : Tri y N V := by
  have he (u : V3) : u + N + V = u + c - D := by rw [h.sum,h.diff]; abel
  exact triple y N V (by rw [he,h.h3]) h.h6 (by rw [he,h.h5]) h.h7

theorem Scene.pivot (h : Scene y c D X N V R E) :
    inner ℝ y X = 0 ∧ inner ℝ X D ≤ 0 ∧
    inner ℝ X N = -inner ℝ X D ∧ inner ℝ c X = ‖X‖ ^ 2 - inner ℝ X D ∧
    ‖c‖^2 = ‖N‖^2 + ‖X‖^2 - 2 * inner ℝ X D ∧ ‖D‖^2 ≤ ‖V‖^2 := by
  have hy := h.first.yc
  have hd := h.first.cd
  have hn := h.second.cd
  rw [h.sum, inner_add_right,h.second.yc,add_zero] at hy
  rw [h.sum,inner_add_left] at hd
  rw [h.diff,inner_sub_right,real_inner_comm X N] at hn
  have he : ‖y + N - X + D‖^2 = 1 := by
    convert h.h6 using 2
    rw [h.diff]; abel
  have hl := h.revD
  rw [norm_add_sq_real, inner_sub_left, inner_add_left,h.first.yd] at he
  rw [norm_sub_sq_real, inner_sub_left, inner_add_left,h.first.yd] at hl
  have hx : inner ℝ X D ≤ 0 := by linarith
  refine ⟨hy,hx,by linarith,?_,?_,?_⟩
  · rw [h.sum,inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm X N]; linarith
  · rw [h.sum,norm_add_sq_real]; linarith
  · rw [h.diff,norm_sub_sq_real]; linarith [sq_nonneg ‖X‖]

theorem Scene.extra (h : Scene y c D X N V R E) :
    inner ℝ R V = 0 ∧ ‖R‖^2 + 2 * inner ℝ y R = ‖N‖^2 ∧ 0 ≤ inner ℝ y R := by
  have hp := h.h9
  have hn := h.h8
  have hr := h.rev
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_neg_left,
    norm_neg,h.second.yd] at hp hn hr
  have ht := h.second.rad
  exact ⟨by linarith,by linarith,by linarith⟩

end

end QubitSettings.Seven.Census.Thirteen.Doubled
