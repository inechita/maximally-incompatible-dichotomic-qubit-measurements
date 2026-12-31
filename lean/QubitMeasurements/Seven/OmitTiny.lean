import QubitMeasurements.Seven.OmitDeviation

/-! Construct all three cyclic estimates at once and control the common body sum. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem common_bound {A B C U V W H : V3} {d e f L : ℝ}
    (h : Tight A B C U d L) (k : Tight B C A V e L) (j : Tight C A B W f L)
    (hb : Four (A+U) (B+V) (C+W) H) : ‖H‖^2 ≤ L / 20 := by
  have hl : 0 < L := by linarith only [h.paid,h.nextA,h.lastA,h.total]
  have aux (x : ℝ) (hx : 85/100 ≤ x) : 2*(420*L)*(340*L)+340*L < 420*L*x := by
    have hp : 2*420*(340*L)+340 < 420*x := by linarith only [h.small,hx]
    linarith only [mul_lt_mul_of_pos_right hp hl]
  have ht := project_four (V:=H) (by positivity) (aux _ h.size.2) (aux _ k.size.2)
    (aux _ j.size.2) (h.cross k) (k.cross j) (j.cross h)
    (by rw [hb.u]; exact k.cross j)
    (by rw [hb.v,real_inner_comm (C+W) (A+U)]; exact j.cross h)
    (by rw [hb.w]; exact h.cross k)
  linarith only [ht,mul_le_mul_of_nonneg_right h.small hl.le,hl]

theorem minimum {z : Fin 7 → V3} (h : Bound z) (hl : benchmark ≤ normSum z)
    (i : Fin 7) : 77/1000 ≤ ‖z i‖ := by
  have hb : 0 ≤ A4.originalBudget z := by unfold Bound at h; unfold A4.originalBudget; linarith
  have hh := (Finset.single_le_sum (f := fun j => (‖z j‖ - (306:ℝ)/1000) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (A4.scatter z (306/1000) hb)
  linarith only [A4.benchmark_lower,hl,hh,sq_nonneg (normSum z-47767/25000),
    sq_nonneg (‖z i‖-77/1000)]

variable {z : Fin 7 → V3}

theorem prepare (x : Omissions.Input z) (hl : benchmark ≤ normSum z)
    (hd : D z ≤ 1/10000000) :
    Tight (z 0) (z 1) (z 2) (P z) (-inner ℝ (z 1) (z 2)) (D z) ∧
    Tight (z 1) (z 2) (z 0) (Q z) (-inner ℝ (z 2) (z 0)) (D z) ∧
    Tight (z 2) (z 0) (z 1) (T z) (-inner ℝ (z 0) (z 1)) (D z) := by
  have hm : S z ≤ 133/1000 := by
    linarith only [budget x hl,hd,sum_norm z,sq_nonneg ‖common z‖]
  have hv := minimum x.frame hl
  unfold S at hm
  have h0 := (face0 x).paid
  have h1 := (face1 x).paid
  have h2 := (face2 x).paid
  refine ⟨⟨face0 x,hv _,hv _,hv _,hm,?_,?_,?_,hd⟩,
    ⟨face1 x,hv _,hv _,hv _,by linarith only [hm],?_,?_,?_,hd⟩,
    ⟨face2 x,hv _,hv _,hv _,by linarith only [hm],?_,?_,?_,hd⟩⟩
  all_goals first | linarith only [h0,h1,h2] | (unfold D; ring)

theorem tiny (x : Omissions.Input z) (hl : benchmark ≤ normSum z)
    (hd : D z ≤ 1/10000000) : ‖common z‖^2 ≤ D z / 20 := by
  obtain ⟨h,k,j⟩ := prepare x hl hd
  exact common_bound h k j (body x)

end

end QubitSettings.Seven.Census.Thirteen.Omissions
