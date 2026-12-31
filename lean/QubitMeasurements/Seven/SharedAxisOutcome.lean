import QubitMeasurements.Seven.SharedAxisMinor

/-! An exact scalar benchmark comparison and a root-free upper bound on the pole projection. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 10 → ℝ}

def frameCost (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  let rem := max 0 (benchmark - ‖x 0‖ - ‖x 1‖)
  (∑ i, ‖merge x i‖^2) + 2 * charge w + 2/3 * (‖chord x‖ + rem)^2

theorem Expansion.competitive (h : Expansion x w) (ho : normSum x = R 7) :
    frameCost x w ≤ 3 := by
  let r := ‖x 2‖+‖x 3‖+‖x 4‖+‖x 5‖+‖x 6‖
  have hl : ‖x 0‖+‖x 1‖+r = R 7 := by
    rw [← ho]
    simp [r,normSum,Fin.sum_univ_succ,add_assoc]
  have hm : normSum (merge x) = ‖chord x‖ + r := by
    unfold chord
    rw [norm_sub_rev]
    simp [r,normSum,Fin.sum_univ_succ,merge,add_assoc]
  have hr : max 0 (benchmark - ‖x 0‖ - ‖x 1‖) ≤ r := by
    refine max_le (by unfold r; positivity) ?_
    linarith only [benchmark_le_R,hl]
  have hp := pow_le_pow_left₀ (add_nonneg (norm_nonneg (chord x)) (le_max_left _ _))
    (add_le_add (le_refl _) hr) 2
  have hb := h.budget
  rw [Twin.allowance,hm] at hb
  simp only [frameCost]
  linarith only [hp,hb]

theorem Entries.bound (h : Entries x w) :
    reach x ≤ ‖chord x‖^2 + left x + right x + ‖D x‖^2 / 2 := by
  have he := norm_sub_sq_real (x 2) (x 3)
  rw [h.g23] at he
  rw [h.reach_eq,h.cross.1,h.cross.2,D,norm_add_sq_real,h.g23,spineMass]
  linarith only [he,sq_nonneg ‖x 2 - x 3‖]

theorem Entries.radius (h : Entries x w) :
    ‖pole x + x 6‖^2 = ‖chord x‖^2 + ‖D x‖^2 + 2*(left x + right x) := by
  have h2 : inner ℝ (chord x) (x 2) = -w 1 - spineMass w := by
    rw [chord,inner_sub_left,h.g12,h.g02,spineMass]
    ring
  have h3 : inner ℝ (chord x) (x 3) = w 4 + spineMass w := by
    rw [chord,inner_sub_left,h.g13,h.g03,spineMass]
    ring
  rw [pole,sub_add_cancel,norm_add_sq_real,norm_sub_sq_real,inner_sub_left,h2,h3,
    D,norm_add_sq_real,h.g23,h.cross.1,h.cross.2,spineMass]
  ring

theorem projection_sq {a g : V3} (ha : 0 < ‖g‖^2) (hg : inner ℝ a g = 0)
    (v : V3) :
    ‖g‖^2 * inner ℝ a v ^ 2 + ‖a‖^2 * inner ℝ g v ^ 2 ≤ ‖g‖^2 * (‖a‖^2 * ‖v‖^2) := by
  let z := ‖g‖^2 • v - inner ℝ g v • g
  have hb : inner ℝ a z ^ 2 ≤ (‖a‖ * ‖z‖)^2 :=
    sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  have hz : ‖z‖^2 = ‖g‖^2 * (‖g‖^2 * ‖v‖^2 - inner ℝ g v ^ 2) := by
    unfold z
    rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm g v,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    ring
  rw [mul_pow,hz] at hb
  unfold z at hb
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hg,mul_zero,sub_zero] at hb
  apply le_of_mul_le_mul_left _ ha
  linarith only [hb]

theorem Expansion.bessel (h : Expansion x w) :
    ‖x 6‖^2 * reach x ^ 2 + ‖chord x‖^2 * (w 0 + w 8 + 2*w 9)^2 ≤
      ‖x 6‖^2 * (‖chord x‖^2 * (‖chord x‖^2 + ‖D x‖^2 + 2*(left x + right x))) := by
  have hh := projection_sq h.toInput.last_pos h.toInput.rectangle.2.1 (pole x + x 6)
  have he : inner ℝ (x 6) (pole x + x 6) = -(w 0 + w 8 + 2*w 9) := by
    rw [inner_add_right,real_inner_comm (pole x) (x 6),h.pole_last,
      real_inner_self_eq_norm_sq,mass]
    ring
  rw [he,neg_sq,inner_add_right,h.toInput.rectangle.2.1,add_zero,real_inner_comm,
    ← reach,h.entries.radius] at hh
  exact hh

theorem Expansion.projection (h : Expansion x w) :
    reach x ^ 2 ≤ ‖chord x‖^2 * (‖chord x‖^2 + ‖D x‖^2 + 2*(left x + right x)) := by
  exact le_of_mul_le_mul_left
    ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans h.bessel)
    h.toInput.last_pos

def radial (x : Fin 7 → V3) :=
  ‖chord x‖^2 * (‖chord x‖^2 + ‖D x‖^2 + 2*(left x + right x))

def multiplier (x : Fin 7 → V3) : ℝ :=
  if tilt x * inner ℝ (D x) (x 6) ≤ 0 then 1 else 2

def clears (x : Fin 7 → V3) : Prop :=
  (factor x * depth x)^2 < (multiplier x * coupling x)^2 * radial x

theorem Expansion.eliminate (h : Expansion x w) (ho : normSum x = R 7) : clears x := by
  have hi := h.toInput
  have hn := hi.necessary ho
  have hp := mul_pos (hi.factor_pos hn) hi.depth_pos
  have ht : factor x * depth x < multiplier x * coupling x * reach x := by
    unfold multiplier
    split
    · rename_i hs
      rw [one_mul]
      rw [hi.tilt_eq,h.entries.cross.1,h.entries.cross.2,D,inner_add_left,
        h.entries.g26,h.entries.g36] at hs
      apply h.opposing hn
      linarith only [hs]
    · exact h.symmetric_cut ho
  unfold clears radial
  refine lt_of_lt_of_le (pow_lt_pow_left₀ ht hp.le (by norm_num : (2 : ℕ) ≠ 0)) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h.projection (sq_nonneg _)

/-- All fields are necessary. There is no assumption of an optimizer inside this predicate. -/
structure Screen (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  order : Necessary x
  full : SixContacts.Bound x
  budget : frameCost x w ≤ 3
  component : w 9 < w 7
  bessel : ‖x 6‖^2 * reach x ^ 2 + ‖chord x‖^2 * (w 0 + w 8 + 2*w 9)^2 ≤
    ‖x 6‖^2 * radial x
  projected : mass x w * depth x < reach x * (w 7 - w 9)
  last : factor x * ‖D x‖^2 * (w 7-w 9) =
      coupling x * ‖D x‖^2 * mass x w + ‖x 0‖^2 * (w 4-w 1) * (w 0-w 8)
  signed : factor x * ‖D x‖^2 * (mass x w * depth x) <
    reach x * (coupling x * ‖D x‖^2 * mass x w + ‖x 0‖^2 * (w 4-w 1) * (w 0-w 8))
  cut : clears x

theorem Expansion.screen (h : Expansion x w) (ho : normSum x = R 7) : Screen x w :=
  ⟨h.toInput.necessary ho,h.original,h.competitive ho,h.signed_pos,h.bessel,h.minor,
    h.gradient_last (h.toInput.necessary ho),h.signed_cut (h.toInput.necessary ho),
    h.eliminate ho⟩

open Rectangle (normalize normalize_spec)

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem reduction66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679)))
    (ho : normSum x = R 7) :
    ∃ w, Expansion (bring σ d x) w ∧ Screen (bring σ d x) w := by
  obtain ⟨w,h⟩ := expand66 σ d hc he
  exact ⟨w,h,h.screen ((identify66 σ d hc he).1.trans ho)⟩

theorem reduction66_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 85933830679)))
    (ho : normSum x / maxSignedSum x = R 7) :
    ∃ w, Expansion (bring σ d (normalize x)) w ∧ Screen (bring σ d (normalize x)) w := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact reduction66 σ d hc ht (hl.trans ho)

theorem filter66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679)))
    (hf : ∀ w, Expansion (bring σ d x) w → ¬ Screen (bring σ d x) w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) fun ho => ?_
  obtain ⟨w,hw,hs⟩ := reduction66 σ d hc he ho
  exact hf w hw hs

theorem filter66_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 85933830679)))
    (hf : ∀ w, Expansion (bring σ d (normalize x)) w → ¬ Screen (bring σ d (normalize x)) w) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := normalize_spec hx he
  exact hl.symm.trans_lt (filter66 σ d hc ht hf)

theorem radial66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679)))
    (hf : ¬ clears (bring σ d x)) : normSum x < R 7 :=
  filter66 σ d hc he (fun _ _ h => hf h.cut)

theorem radial66_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 85933830679)))
    (hf : ¬ clears (bring σ d (normalize x))) :
    normSum x / maxSignedSum x < R 7 :=
  filter66_ratio σ d hx he (fun _ _ h => hf h.cut)


end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
