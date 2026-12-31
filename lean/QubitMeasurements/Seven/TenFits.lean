import QubitMeasurements.Seven.TenBend

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 3000000

/-- Two nested Euclidean inequalities. A rational witness suffices at each corner. -/
def Fits (x t U : ℝ) : Prop :=
  ∃ v : ℝ, 0 ≤ v ∧ x^2+t^2 ≤ v^2 ∧ t^2+(v-x)^2 ≤ U^2 ∧ 0 ≤ U

variable {u v x y t s U V : ℝ}

theorem disk_blend {a b c d p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : a^2+b^2 ≤ p^2) (hc : c^2+d^2 ≤ q^2) :
    (u*a+v*c)^2+(u*b+v*d)^2 ≤ (u*p+v*q)^2 := by
  have h : a*c+b*d ≤ p*q := by
    apply le_of_sq_le_sq _ (mul_nonneg hp hq)
    linarith only [mul_le_mul ha hc (add_nonneg (sq_nonneg c) (sq_nonneg d))
      (sq_nonneg p),sq_nonneg (a*d-b*c)]
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg u),
    mul_le_mul_of_nonneg_left hc (sq_nonneg v), mul_le_mul_of_nonneg_left h (mul_nonneg hu hv)]

theorem Fits.blend (h : Fits x t U) (k : Fits y s V) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Fits (u*x+v*y) (u*t+v*s) (u*U+v*V) := by
  obtain ⟨p,hp,ha,hb,hU⟩ := h
  obtain ⟨q,hq,hc,hd,hV⟩ := k
  refine ⟨u*p+v*q,add_nonneg (mul_nonneg hu hp) (mul_nonneg hv hq),
    disk_blend hu hv hp hq ha hc,?_,add_nonneg (mul_nonneg hu hU) (mul_nonneg hv hV)⟩
  linarith only [disk_blend hu hv hU hV hb hd]

theorem mix {l h z : ℝ} (hh : l < h) (hl : l ≤ z) (hr : z ≤ h) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ u*l+v*h=z := by
  have hp := sub_pos.mpr hh
  refine ⟨(h-z)/(h-l),(z-l)/(h-l),div_nonneg (sub_nonneg.mpr hr) hp.le,
    div_nonneg (sub_nonneg.mpr hl) hp.le,?_,?_⟩
  · rw [← add_div,div_eq_iff hp.ne']
    ring
  · field_simp
    ring

def base (n m x : ℝ) := (n+(m-1)*x-519/1000)/2
def line (n m b c x t : ℝ) :=
  base n m x + b*((t-1/2)+(c-1/2)*(2*t-c-1/2)/4)

variable {n m b c : ℝ}

theorem on_line (h : Fits x t (line n m b c x t)) (k : Fits y s (line n m b c y s))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ho : u+v=1) :
    Fits (u*x+v*y) (u*t+v*s) (line n m b c (u*x+v*y) (u*t+v*s)) := by
  rw [show line n m b c (u*x+v*y) (u*t+v*s) =
      u*line n m b c x t + v*line n m b c y s by
        rw [show v=1-u by linarith]
        unfold line base
        ring]
  exact h.blend k hu hv

theorem rectangle {l h i j : ℝ} (hn : 0 ≤ b)
    (hd : l < h) (hw : i < j) (hl : l ≤ x) (hh : x ≤ h) (hi : i ≤ t) (hj : t ≤ j)
    (h₁ : Fits l i (line n m b c l i)) (h₂ : Fits l j (line n m b c l j))
    (h₃ : Fits h i (line n m b c h i)) (h₄ : Fits h j (line n m b c h j)) :
    Fits x t (base n m x + b*bend t) := by
  obtain ⟨u,v,hu,hv,ho,he⟩ := mix hd hl hh
  obtain ⟨r,s,hr,hs,ht,hf⟩ := mix hw hi hj
  have h₅ := on_line h₁ h₂ hr hs ht
  have h₆ := on_line h₃ h₄ hr hs ht
  rw [hf,← add_mul,ht,one_mul] at h₅ h₆
  have h₇ := on_line h₅ h₆ hu hv ho
  rw [he,← add_mul,ho,one_mul] at h₇
  obtain ⟨p,hp,ha,hb,hc⟩ := h₇
  have hle : line n m b c x t ≤ base n m x + b*bend t := by
    unfold line bend
    linarith only [mul_nonneg hn (sq_nonneg (t-c))]
  exact ⟨p,hp,ha,hb.trans (pow_le_pow_left₀ hc hle 2),hc.trans hle⟩

def Support (x : ℝ) : Prop :=
  ∃ n m b : ℝ, n^2+m^2 ≤ (47767/25000)^2 ∧ 5/4 ≤ b ∧ 519/1000 ≤ base n m x ∧
    ∀ t, 1/4 ≤ t → t ≤ 23/25 → Fits x t (base n m x + b*bend t)

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
