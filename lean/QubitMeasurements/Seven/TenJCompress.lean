import QubitMeasurements.Seven.TenHexSegment

/-!
# Joint payment at a regular left pair

Use the two rises as Cauchy weights. Neither the smaller of the two
outer lengths nor a common lower bound for the individual slopes has
to be selected. The product test covers the balanced endpoint and every
admitted unequal split, including equality of the two endpoint values.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Compression
noncomputable section
set_option maxHeartbeats 2700000
variable {L a K g U V B T t lo hi : ℝ}

theorem rise_factor (p : Pair a K g) (h : p.gain ≤ rise a g*p.q) :
    p.cost^2 ≤ rise a g * (rise a g+2*a+p.q) := by
  unfold Pair.gain at h
  linarith only [h,rise_eq a g]

theorem joint_rises (s : Flow L) (h : s.left.gain ≤ rise s.a s.g*s.left.q) :
    let P := mass s.a s.g + mass s.a s.h
    (s.left.cost+s.right.cost)^2 ≤ P^2-4*s.a^2+(P-2*s.a)*(s.left.q+s.right.q) := by
  have hw := weighted_sq (rise_pos s.a s.left.gpos) (rise_pos s.a s.right.gpos)
    (rise_factor s.left h) (rise_factor s.right (s.right.regular s.apos.le s.regular).le)
  dsimp only [mass]
  linarith only [hw]

theorem joint_strict (s : Flow L) (h : s.left.gain ≤ rise s.a s.g*s.left.q)
    (hu : 0 ≤ U) (hp : (mass s.a s.g + mass s.a s.h)^2 ≤ V) (hv : V ≤ U^2)
    (hb : s.left.q+s.right.q ≤ B) (ht : 0 < T-s.a-s.marked.cost)
    (hs : V-4*s.a^2+(U-2*s.a)*B < (T-s.a-s.marked.cost)^2) : L < T := by
  have hm := le_of_sq_le_sq (hp.trans hv) hu
  have hz : 0 ≤ U-2*s.a := by
    unfold mass at hm
    linarith only [hm,rise_pos s.a s.left.gpos,rise_pos s.a s.right.gpos]
  have hw := joint_rises s h
  dsimp only at hw
  have hh : (s.left.cost+s.right.cost)^2 < (T-s.a-s.marked.cost)^2 := by
    linarith only [hw,hp,hs,mul_le_mul_of_nonneg_left hb hz,
      mul_le_mul_of_nonneg_right hm (add_pos s.left.qpos s.right.qpos).le]
  have h' := lt_of_pow_lt_pow_left₀ 2 ht.le hh
  linarith only [s.score,h']

/-- A symmetric cap on the mass, with an explicit lower product guard.
The guard may be supplied by 'low_of_floor'. -/
theorem joint_balanced (s : Frame L) (ht : s.K*t = s.z)
    (hl : lo ≤ s.g*s.h)
    (hk : 4*t*s.a^2 ≤ (1-t)^2*(s.K*(s.K-s.z)/2) + (1-t^2)*lo) :
    (mass s.a s.g + mass s.a s.h)^2 ≤ 4*s.a^2 + 2*s.K*(s.K-s.z) := by
  let p := s.K*(s.K-s.z)/2
  let w := s.g*s.h
  have h1 : t^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos s.Kpos)
    rw [← mul_pow,ht,mul_one]
    linarith only [s.marked.cpos]
  have h2 : t ≤ 1 := by linarith only [h1,sq_nonneg (t-1)]
  have hw : w ≤ p := universal_high s
  have hx : 0 ≤ w := (mul_pos s.left.gpos s.right.gpos).le
  have hd : s.g^2+s.h^2 = 2*p+2*t*(p-w) := by
    have he := frame_base s ht
    unfold base at he
    unfold p w
    linear_combination -he - (s.K-s.z)*ht
  have hb : 0 ≤ s.a^2+p-t*(p-w) := by
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hw) h2,hx,sq_nonneg s.a]
  have hc : 0 ≤ (1-t)^2*p+(1-t^2)*w-4*t*s.a^2 := by
    change lo ≤ w at hl
    change 4*t*s.a^2 ≤ (1-t)^2*p+(1-t^2)*lo at hk
    linarith only [hk,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1)]
  have he : mass s.a s.g * mass s.a s.h ≤ s.a^2+p-t*(p-w) := by
    apply le_of_sq_le_sq _ hb
    rw [mul_pow,mass_sq,mass_sq]
    have ef : s.g^2*s.h^2 = w^2 := by unfold w; ring
    linarith only [mul_nonneg (sub_nonneg.mpr hw) hc,
      congrArg (fun r : ℝ => s.a^2*r) hd,ef]
  have hp : 4*p = 2*s.K*(s.K-s.z) := by unfold p; ring
  linarith only [he,hd,mass_sq s.a s.g,mass_sq s.a s.h,hp]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Compression
