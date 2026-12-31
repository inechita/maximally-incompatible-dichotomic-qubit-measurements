import QubitMeasurements.Seven.SingleProjection

/-! A completely general exclusion for the single agreeing row with the two frame budgets. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

theorem Scene.exclude {x : Fin 7 → V3} {s : Finset (Fin 64)} {r : Fin 64}
    (z : Scene x s r) (ho : normSum x = R 7) : False := by
  have hs : benchmark ≤ normSum x := ho.symm ▸ benchmark_le_R
  obtain ⟨hl,hf,hu⟩ := length_box hs z.full
  obtain ⟨v,hv⟩ := directions_exist x
  have hg := z.difference hv ho fun i => lt_trans (by norm_num) (hl i).1
  let t := ‖x 2‖ + ‖x 3‖ + ‖x 4‖ + ‖x 5‖ + ‖x 6‖
  have ht : t^2/5 ≤ ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 + ‖x 4‖ ^ 2 + ‖x 5‖ ^ 2 + ‖x 6‖ ^ 2 := by
    unfold t
    linarith only [sq_nonneg (‖x 2‖-‖x 3‖),
      sq_nonneg (‖x 2‖-‖x 4‖),
      sq_nonneg (‖x 2‖-‖x 5‖),
      sq_nonneg (‖x 2‖-‖x 6‖),
      sq_nonneg (‖x 3‖-‖x 4‖),
      sq_nonneg (‖x 3‖-‖x 5‖),
      sq_nonneg (‖x 3‖-‖x 6‖),
      sq_nonneg (‖x 4‖-‖x 5‖),
      sq_nonneg (‖x 4‖-‖x 6‖),
      sq_nonneg (‖x 5‖-‖x 6‖)]
  have ha : normSum x = pairLength x + t := by
    simp [normSum,pairLength,t,Fin.sum_univ_succ,add_assoc]
  have hb : normSum (SixContacts.merge x) = ‖x 0-x 1‖ + t := by
    simp [normSum,SixContacts.merge,t,Fin.sum_univ_succ,add_assoc]
  have hc := z.short
  rw [Twin.allowance,hb] at hc
  simp [SixContacts.merge,Fin.sum_univ_succ] at hc
  apply incompatible (lt_trans (by norm_num) hf) hu.le (norm_nonneg _) (t:=t) _ hg
  · linarith only [ht,hc]
  · rw [← ha]
    exact le_trans (by norm_num) (benchmark_lower.trans_le hs).le

end

end QubitSettings.Seven.Census.Thirteen.Single
