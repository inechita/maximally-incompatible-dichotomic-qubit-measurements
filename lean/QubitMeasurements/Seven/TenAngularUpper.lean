import QubitMeasurements.Seven.TenAngularAxis

/-! A second angular cut, from a supporting plane of the six-column
ellipsoid. The chord of the first-pair gain and a tangent for the
second gain are used simultaneously on the entire retained sector. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (benchmark_lower)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000

theorem disk_chord {a f ρ : ℝ} (hr : 0 < ρ)
    (h : 4*ρ^2*a^2 = 4*ρ^2*f^2 - f^4)
    (ha : 5217/10000*ρ < a) (hl : 54/100*ρ ≤ f) (hu : f ≤ 98/100*ρ) :
    f ≤ 132/100*a-143/1000*ρ := by
  have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have hf : 0 < f := by linarith only [hl,hr]
  have hq : (f+143/1000*ρ)^2 ≤ (132/100*a)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    linarith only [h,mul_nonneg hp (sq_nonneg f),mul_nonneg hp (sq_nonneg ρ),
      mul_nonneg hp (mul_pos hf hr).le,mul_le_mul_of_nonneg_right hl (pow_pos hr 3).le,
      mul_le_mul_of_nonneg_right hu (pow_pos hr 3).le,pow_pos hr 4]
  have hh : 0 < a := by linarith only [hr,ha]
  exact le_sub_iff_add_le.mpr (le_of_sq_le_sq hq (by positivity))

theorem two_price {a f g ρ : ℝ} (hr : 0 < ρ) (ht : a < 8531/10000*ρ)
    (hf : f ≤ 132/100*a-143/1000*ρ) (hg : g^2 < 2*ρ*(ρ-a)) :
    f+g < 96/100*a+82/100*g+262/1000*ρ := by
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [mul_le_mul_of_nonneg_left hf hr.le,mul_lt_mul_of_pos_left ht hr,
    hg,sq_nonneg (g-55/100*ρ),sq_nonneg ρ]

theorem six_plane {a u v w y z : ℝ}
    (h : 2*(a+u+v+w+y+z)^2+3*(a^2+u^2+v^2+w^2+y^2+z^2) ≤ 9) :
    96/100*a + 82/100*(u+v)+w+y+z < 1805/1000 := by
  have e (x b : ℝ) := sq_nonneg (x - 83/50*(b-56/75))
  linarith only [h,e a (96/100),e u (82/100),e v (82/100),e w 1,e y 1,e z 1,
    sq_nonneg (a+u+v+w+y+z-83/50*(28/25))]

variable {x : Fin 7 → V} {d : Site}

theorem price_plane (hc : maxSignedSum x ≤ 1) :
    96/100*‖Y x‖+82/100*(‖x 2‖+‖x 3‖)+‖x 4‖+‖x 5‖+‖x 6‖ < 1805/1000 := by
  have cap (s : Fin 6 → ℤˣ) : ‖∑ i, s i • merged x i‖ ≤ 1 := by
    have h := maxSignedSum_le_iff.mp hc ![s 0,s 0,s 1,s 2,s 3,s 4,s 5]
    simpa [Fin.sum_univ_succ,merged,smul_add,add_assoc] using h
  have h := SixVec.six_structural cap
  simp [Fin.sum_univ_succ,merged] at h
  unfold Y
  apply six_plane
  linarith only [h]

theorem radius_lower (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : 2/5 < ‖centre x‖ := by
  have hs := sector hd h hl
  obtain ⟨s,he,hlo,ha⟩ := hs.large
  have hr := hs.disk.rn
  have hw : 4*‖centre x‖^2*‖Y x‖^2 =
      4*‖centre x‖^2*(‖x 0‖+‖x 1‖)^2 - (‖x 0‖+‖x 1‖)^4 := by
    unfold Y
    rw [he.base,show (‖x 0‖+‖x 1‖)^4 = ((‖x 0‖+‖x 1‖)^2)^2 by ring,he.height]
    ring
  have h₁ : 54/100*‖centre x‖ ≤ ‖x 0‖+‖x 1‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he.height,mul_lt_mul_of_pos_right hlo (sq_pos_of_pos hr),sq_nonneg ‖centre x‖]
  have h₂ : ‖x 0‖+‖x 1‖ ≤ 98/100*‖centre x‖ := by
    have ht := hs.transverse
    unfold C at ht
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he.gain,mul_lt_mul_of_pos_left ht hr,sq_nonneg ‖centre x‖]
  have hp := two_price hr hs.high (disk_chord hr hw ha h₁ h₂) (second_pair_strict hd h hs.disk)
  have hb := benchmark_lower.trans_le hl
  rw [normSum,Fin.sum_univ_seven] at hb
  linarith only [hb,hp,price_plane h.1]

theorem axis_upper (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : ‖axis x‖ < 23/10*‖centre x‖ := by
  have hr := radius_lower hd h hl
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [angular_unit hd h,
    pow_lt_pow_left₀ hr (by norm_num) (by decide : (2 : ℕ) ≠ 0)]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
