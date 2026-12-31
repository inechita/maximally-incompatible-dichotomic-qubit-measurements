import QubitMeasurements.Seven.TenMilestone83

/-! Normalize the two angular parameters to open unit intervals. The clipping
constraint is redundant on the lower panel. The upper panel starts exactly
at the bend when it is needed, including the common-edge equality. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support.Axis
noncomputable section
set_option maxHeartbeats 5000000

variable {x p t : ℝ}

def slopeAt (x v : ℝ) := (1-x^2)*v/(2*x)
def heightAt (x t u : ℝ) := (1+x^2)*((1-x^2)-2*x*t)*u/(2*x+(1-x^2)*t)

theorem tilt_coordinates (hx : 0 < x) (hx' : x < 1) (hp : 0 < p) (ht : 0 < t)
    (h : 2*x*((1+x^2)*t+p)+(1-x^2)*p*t < (1-x^2)*(1+x^2)) :
    0 < 1+x^2-p*t ∧ 0 < 1+x^2-x*p ∧
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      slopeAt x v = t ∧ heightAt x t u = p := by
  have hb : 0 < 1-x^2 := by nlinarith
  have hR : 0 < 1+x^2 := by positivity
  have hp' : 0 < 2*x+(1-x^2)*t := by positivity
  have le : p*(2*x+(1-x^2)*t) < (1+x^2)*((1-x^2)-2*x*t) := by linarith only [h]
  have hs : 0 < (1-x^2)-2*x*t :=
    pos_of_mul_pos_right ((mul_pos hp hp').trans le) hR.le
  refine ⟨?_,?_,p*(2*x+(1-x^2)*t)/((1+x^2)*((1-x^2)-2*x*t)),2*x*t/(1-x^2),
    div_pos (mul_pos hp hp') (mul_pos hR hs),(div_lt_one (mul_pos hR hs)).mpr le,
    by positivity,(div_lt_one hb).mpr (sub_pos.mp hs),?_,?_⟩
  · apply pos_of_mul_pos_right _ hb.le
    linarith only [h,mul_pos (show 0 < 2*x by positivity) (add_pos (mul_pos hR ht) hp)]
  · linarith only [h,hR,mul_pos hR (sq_pos_of_pos hx),mul_pos (mul_pos hb hp) ht,
      mul_pos (mul_pos (show 0 < 2*x by positivity) hR) ht]
  · unfold slopeAt
    field_simp
  · unfold heightAt
    rw [mul_div_cancel₀ _ (mul_pos hR hs).ne',mul_div_cancel_right₀ _ hp'.ne']

theorem clipping (f : Frame) (hR : 0 < f.R) (hb : 0 < f.b) (hp : 0 < f.p)
    (ht : 0 < t) (hd : 0 < f.R-f.p*t) (he : 0 < f.R-x*f.p) :
    min (bend f t) (cutoff f t x) = min (bend f t) (23/25) ∧
      (bend f t < cutoff f t x ↔ bend f t < 23/25) := by
  unfold cutoff
  split
  · rename_i h
    have hl : 0 < (x-t)*bar f t := mul_pos (sub_pos.mpr h)
      (add_pos (mul_pos hR ht) hp)
    have hu : bend f t < f.b*t*(1+x*t)/((x-t)*bar f t) := by
      apply (div_lt_div_iff₀ hd hl).mpr
      unfold bar
      linarith only [mul_pos (mul_pos hb ht) (mul_pos he (show 0 < 1+t^2 by positivity))]
    rw [← min_assoc,min_eq_left ((min_le_left _ _).trans hu.le),lt_min_iff,and_iff_left hu]
    exact ⟨rfl,Iff.rfl⟩
  · exact ⟨rfl,Iff.rfl⟩

/-- A remaining sufficient sign test on three bounded independent
coordinates. Each tensor tile checks degree 11 by 6, with both edges. -/
def Panels : Prop :=
  ∀ x u v : ℝ, 7/25 < x → x < 561/1000 → 0 < u → u < 1 → 0 < v → v < 1 →
    let t := slopeAt x v
    let f := anchor x (heightAt x t u)
    5217/10000*f.R < f.a → 5217/10000*f.R < f.b →
    Tiling (patch f t 0 0 (right f t x)) 0 (min (bend f t) (23/25)) ∧
      (bend f t < 23/25 →
        Tiling (patch f t (intercept f t) (rate f t) (right f t x))
          (bend f t) (cutoff f t x))

theorem to_three (g : Panels) : Three := by
  intro x p t hx hu hp ht f ha hb hh
  have hpos : 0 < x := by linarith only [hx]
  have hone : x < 1 := by linarith only [hu]
  obtain ⟨hd,he,u,v,h₁,h₂,h₃,h₄,et,ep⟩ :=
    tilt_coordinates hpos hone hp ht hh
  have h := g x u v hx hu h₁ h₂ h₃ h₄
  dsimp only at h
  rw [et,ep] at h
  obtain ⟨hc,hc'⟩ := clipping f (by unfold f anchor; dsimp; positivity)
    (show 0 < 1-x^2 by nlinarith) hp ht hd he
  rw [hc,hc']
  exact h ha hb

theorem panels_sound (g : Panels) : WideNegative := three_sound (to_three g)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support.Axis

namespace QubitSettings.Seven.Census.Deletion.Ten.Milestone83
open Displacement Displacement.Double Tail.Polar

theorem double_flip (h : Support.Axis.Panels) {d : Site}
    (hd : d = site1794 ∨ d = site2170) :
    Nine.Canonical (· < R 7) d.key := by
  apply (exclusion_iff d).mpr
  intro y hy
  exact (wide_strict (Support.Axis.panels_sound h) hd hy).trans_le benchmark_le_R

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem double_signed (h : Support.Axis.Panels) {d : Site}
    (hd : d = site1794 ∨ d = site2170)
    (σ : Equiv.Perm (Fin 7)) (δ : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ δ (unpack d.key))) : normSum x < R 7 :=
  Nine.signed (double_flip h hd) σ δ hc he

theorem double_ratio (h : Support.Axis.Panels) {d : Site}
    (hd : d = site1794 ∨ d = site2170)
    (σ : Equiv.Perm (Fin 7)) (δ : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ δ (unpack d.key))) :
    normSum x / maxSignedSum x < R 7 :=
  Nine.signed_ratio (double_flip h hd) σ δ hx he

end QubitSettings.Seven.Census.Deletion.Ten.Milestone83
