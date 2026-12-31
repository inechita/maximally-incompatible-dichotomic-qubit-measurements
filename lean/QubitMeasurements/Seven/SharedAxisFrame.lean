import QubitMeasurements.Seven.SharedAxisMix

/-! Apply the coupled scalar bound to lengths of the original and merged tuple. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


variable {w : Fin 10 → ℝ}

def tailSum (x : Fin 7 → V3) : ℝ := ‖x 2‖+‖x 3‖+‖x 4‖+‖x 5‖+‖x 6‖

theorem sum_split (x : Fin 7 → V3) :
    normSum x = ‖x 0‖+‖x 1‖+tailSum x := by
  simp [tailSum,normSum,Fin.sum_univ_succ,add_assoc]

theorem Screen.trace_cap (h : Screen x w) (hn : 191/100 ≤ normSum x) :
    tailTrace x + ‖x 0‖^2 + ‖x 1‖^2 ≤ 568/1000 := by
  have hu := h.full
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
  have hb := h.budget
  rw [Twin.allowance,hm,ht] at hb
  linarith only [hb,h.charge_nonneg]

theorem Screen.short (h : Screen x w) (hn : 191/100 ≤ normSum x) :
    ‖x 0‖ + ‖x 1‖ < 1 := by
  have hf := h.trace_cap hn
  rw [sum_split] at hn
  refine span_short hf hn ?_
  simpa only [tailSum,tailTrace,sideTrace,add_assoc] using
    (trace_face ‖x 2‖ ‖x 3‖ ‖x 4‖ ‖x 5‖ ‖x 6‖).1

theorem Expansion.frame_cap (h : Expansion x w) (hs : Screen x w)
    (hn : 191/100 ≤ normSum x) {l t k : ℝ}
    (el : l = ‖x 0‖+‖x 1‖) (et : t*l = ‖x 1‖)
    (ek : k*(‖x 0‖*l) = coupling x) (hk : 0 < k)
    (em : ‖chord x‖^2 = l^2-2*coupling x) :
    tailTrace x + (left x + right x) + l - l*sideTrace x/2 - (l-t)*k ≤ 1 := by
  obtain ⟨hc,hb⟩ := h.toInput.positive
  have hl : 0 < l := el.symm ▸ add_pos hc hb
  have hu : l < 1 := el.symm ▸ hs.short hn
  have ht := pos_of_mul_pos_left (et.symm ▸ hb : 0 < t*l) hl.le
  have ht' : t < 1/2 := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [et,el,hs.order.shorter]
  have hk' : k < t := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hc hl).le
    rw [ek,mul_left_comm t,et,coupling,payment]
    linarith only [h.toInput.obtuse]
  have ec : ‖x 0‖ = (1-t)*l := by linarith only [et,el]
  have hf := hs.trace_cap hn
  have hr := hn
  rw [sum_split,← el] at hr
  apply budget_barrier hl hu ht ht' hk hk' (by unfold sideTrace; positivity)
  · rw [ec,← et] at hf
    linarith only [hf]
  · have ho : l^2 ≤ 2*‖chord x‖^2 := by
      rw [el,chord,norm_sub_sq_real,real_inner_comm]
      linarith only [h.toInput.obtuse,sq_nonneg (‖x 0‖-‖x 1‖)]
    rw [← ek] at em
    have he := chord_loss hl (norm_nonneg _) hk.le hc hu em ho hr h.merged_cap
    rw [ec] at he
    linarith only [he]
  · have he := hs.order.cross
    rw [ec,← et] at he
    linarith only [he]
  · have he : 6*tailSum x ^ 2 ≤ 13*(2*tailTrace x + sideTrace x) :=
      side_cost ‖x 2‖ ‖x 3‖ ‖x 4‖ ‖x 5‖ ‖x 6‖
    have ha := pow_le_pow_left₀ (show 0 ≤ 191/100-l by linarith only [hu])
      (show 191/100-l ≤ tailSum x by linarith only [hr]) 2
    linarith only [he,ha]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
