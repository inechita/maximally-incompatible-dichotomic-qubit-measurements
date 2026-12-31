import QubitMeasurements.Seven.SharedAxisFrame

/-! K85933830679 excludes optimality in the unit ball and in the homogeneous problem. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 10 → ℝ}

/-- No extra stationarity or positivity hypothesis is imposed on the screened tuple. -/
theorem Expansion.screen_ceiling (h : Expansion x w) (hs : Screen x w) :
    normSum x < 191/100 := by
  by_contra! hn
  let c := ‖x 0‖
  let b := ‖x 1‖
  let l := c+b
  let t := b/l
  let k := coupling x/(c*l)
  obtain ⟨hc,hb⟩ := h.toInput.positive
  have hl : 0 < l := add_pos hc hb
  have et : t*l = b := div_mul_cancel₀ _ hl.ne'
  have ek : k*(c*l) = coupling x := div_mul_cancel₀ _ (mul_pos hc hl).ne'
  have ht : 0 < t := div_pos hb hl
  have em : ‖chord x‖^2 = l^2-2*coupling x := by
    rw [chord,norm_sub_sq_real,real_inner_comm,coupling,payment]
    unfold l b c
    ring
  have hm : 0 < ‖chord x‖^2 := by
    rw [chord,norm_sub_sq_real,real_inner_comm]
    linarith only [h.toInput.obtuse,sq_nonneg ‖x 0‖,sq_nonneg ‖x 1‖]
  have ed : depth x = c*l - coupling x := by
    unfold depth coupling payment l c b
    ring
  obtain ⟨Q,hQ,hr,hcst⟩ := h.projections hs
  have hf := cost_fraction hl hc hm (show l = c+b from rfl) ek et em ed hcst
  have hz : 0 < Q := by
    apply pos_of_mul_pos_left _ (sq_nonneg ‖x 6‖)
    rw [hQ]
    exact pow_pos h.mass_pos 2
  have hk : 0 < k := pos_of_mul_pos_right (pos_of_mul_pos_left (hz.trans hf) ht.le)
    (by norm_num : (0:ℝ) ≤ 2)
  have hw : mass x w = ‖x 6‖^2 + excess w := by unfold mass excess; ring
  have hp := pole_budget hl (hs.short hn) hm h.toInput.last_pos
    (show l = c+b from rfl) ek et em hw hQ hr hf
  linarith only [hp,h.balance,h.frame_cap hs hn (l := l) (t := t) (k := k) rfl et ek hk em]

theorem strict_floor : 191/100 < R 7 := by
  refine lt_of_lt_of_le ?_ benchmark_le_R
  unfold benchmark
  linarith only [Omissions.root_bounds.1]

theorem Expansion.screen_strict (h : Expansion x w) (hs : Screen x w) :
    normSum x < R 7 := (h.screen_ceiling hs).trans strict_floor

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  exact (h.screen_strict (h.screen ho)).ne ho

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem exclude66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679))) :
    normSum x < R 7 := by
  obtain ⟨w,h⟩ := expand66 σ d hc he
  exact (identify66 σ d hc he).1.symm.trans_lt h.exclude

theorem exclude66_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 85933830679))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (exclude66 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
