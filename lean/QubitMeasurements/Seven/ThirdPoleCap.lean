import QubitMeasurements.Seven.ThirdPoleSchur

/-! Native frame barrier allowing the additional pole to spend its full side correction. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open SharedAxis (N D chord left right bridge pole depth reach coupling payment
  tailTrace sideTrace tailSum sum_split)

variable {w : Fin 11 → ℝ}
theorem Expansion.trace_cap (h : Expansion x w) (hn : 191/100 ≤ normSum x) :
    tailTrace x + ‖x 0‖^2 + ‖x 1‖^2 ≤ 568/1000 := by
  have hu := h.original
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 191/100) hn 2
  unfold SixContacts.Bound at hu
  simp [Fin.sum_univ_succ] at hu
  unfold tailTrace sideTrace
  linarith only [hh,hu]

theorem Expansion.merged_cap (h : Expansion x w) :
    tailTrace x + ‖chord x‖^2 + 2/3*(‖chord x‖+tailSum x)^2 ≤ 3 := by
  have hm : normSum (merge x) = ‖chord x‖ + tailSum x := by
    unfold chord
    rw [norm_sub_rev]
    simp [tailSum,normSum,Fin.sum_univ_succ,merge,add_assoc]
  have ht : (∑ i, ‖merge x i‖^2) = ‖chord x‖^2 + tailTrace x := by
    unfold chord
    rw [norm_sub_rev]
    simp [tailTrace,sideTrace,Fin.sum_univ_succ,merge,add_assoc]
  have hb := h.merged
  rw [SixContacts.Bound,hm,ht] at hb
  linarith only [hb]

theorem Expansion.short (h : Expansion x w) (hn : 191/100 ≤ normSum x) :
    ‖x 0‖ + ‖x 1‖ < 1 := by
  have hf := h.trace_cap hn
  rw [sum_split] at hn
  refine SharedAxis.span_short hf hn ?_
  simpa only [tailSum,tailTrace,sideTrace,add_assoc] using
    (SharedAxis.trace_face ‖x 2‖ ‖x 3‖ ‖x 4‖ ‖x 5‖ ‖x 6‖).1

theorem Expansion.frame_cap (h : Expansion x w)
    (hs : ‖x 1‖ < ‖x 0‖)
    (hx : left x + right x - (‖x 0‖+‖x 1‖)*offset w ≤ ‖x 1‖ * (‖x 0‖ - ‖x 1‖))
    (hn : 191/100 ≤ normSum x) {l t k : ℝ}
    (el : l = ‖x 0‖+‖x 1‖) (et : t*l = ‖x 1‖)
    (ek : k*(‖x 0‖*l) = coupling x) (hk : 0 < k)
    (em : ‖chord x‖^2 = l^2-2*coupling x) :
    tailTrace x + (left x + right x - l*offset w) + l - l*sideTrace x/2 - (l-t)*k ≤ 1 := by
  obtain ⟨hc,hb⟩ := h.lengths
  have hl : 0 < l := el.symm ▸ add_pos hc hb
  have hu : l < 1 := el.symm ▸ h.short hn
  have ht := pos_of_mul_pos_left (et.symm ▸ hb : 0 < t*l) hl.le
  have ht' : t < 1/2 := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [et,el,hs]
  have hk' : k < t := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hc hl).le
    rw [ek,mul_left_comm t,et,coupling,payment]
    linarith only [h.obtuse]
  have ec : ‖x 0‖ = (1-t)*l := by linarith only [et,el]
  have hf := h.trace_cap hn
  have hr := hn
  rw [sum_split,← el] at hr
  apply SharedAxis.budget_barrier hl hu ht ht' hk hk' (by unfold sideTrace; positivity)
  · rw [ec,← et] at hf
    linarith only [hf]
  · have ho : l^2 ≤ 2*‖chord x‖^2 := by
      rw [el,chord,norm_sub_sq_real,real_inner_comm]
      linarith only [h.obtuse,sq_nonneg (‖x 0‖-‖x 1‖)]
    rw [← ek] at em
    have he := SharedAxis.chord_loss hl (norm_nonneg _) hk.le hc hu em ho hr h.merged_cap
    rw [ec] at he
    linarith only [he]
  · rw [← el,ec,← et] at hx
    linarith only [hx]
  · have he : 6*tailSum x ^ 2 ≤ 13*(2*tailTrace x + sideTrace x) :=
      SharedAxis.side_cost ‖x 2‖ ‖x 3‖ ‖x 4‖ ‖x 5‖ ‖x 6‖
    have ha := pow_le_pow_left₀ (show 0 ≤ 191/100-l by linarith only [hu])
      (show 191/100-l ≤ tailSum x by linarith only [hr]) 2
    linarith only [he,ha]

def surplus (x : Fin 7 → V3) (w : Fin 11 → ℝ) :=
  left x + right x - (‖x 0‖+‖x 1‖)*offset w - ‖x 1‖*(‖x 0‖ - ‖x 1‖)

theorem Expansion.barrier (h : Expansion x w)
    (hs : ‖x 1‖ < ‖x 0‖) (hn : 191/100 ≤ normSum x) : 0 < surplus x w := by
  by_contra! hx
  unfold surplus at hx
  have ha := sub_nonpos.mp hx
  let l := ‖x 0‖ + ‖x 1‖
  let t := ‖x 1‖/l
  let k := coupling x/(‖x 0‖*l)
  have hl : 0 < l := add_pos h.lengths.1 h.lengths.2
  have et : t*l = ‖x 1‖ := div_mul_cancel₀ _ hl.ne'
  have ek : k*(‖x 0‖*l) = coupling x := div_mul_cancel₀ _ (mul_pos h.lengths.1 hl).ne'
  have em : ‖chord x‖^2 = l^2-2*coupling x := by
    rw [chord,norm_sub_sq_real,real_inner_comm,coupling,payment]
    unfold l
    ring
  obtain ⟨hk,hlt⟩ := h.loss (l := l) (t := t) (k := k) rfl (h.short hn) et ek em
  exact hlt.not_ge (h.frame_cap hs ha hn rfl et ek hk em)

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
