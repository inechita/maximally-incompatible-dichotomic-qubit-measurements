import QubitMeasurements.Seven.TenTwinRows
import QubitMeasurements.Seven.TenSparsePair

/-! Two marked splits at the canonical twelve-contact entry 542.
An axial first variation contradicts the angular test at both vertices. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Twin

open Thirteen.A4 (row)
open Thirteen.SixContacts (Place AtMax)
open Thirteen.CrossPair (order_of_matched)
local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1000000

theorem charge_le (B v : V) (h : 0 < ‖B‖) : ⟪B,v⟫ / ‖B‖ ≤ ‖v‖ := by
  rw [div_le_iff₀ h,mul_comm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem contradiction_of_turns {a z b c y k w B D : V} {f m L : ℝ}
    (h : Side a z b w f) (H : Side c y k w m)
    (hb : 0 < ‖B‖) (hd : 0 < ‖D‖) (hl : 9/5 ≤ L)
    (s : Stationary a z b c y k w B D f m L) : False := by
  have h₁ : 1 < ‖w‖ * L + 4 * (‖z‖/f)^3 := by
    apply h.strict hl
    have p := s (turn a b) (liftTurn a z b f) 0 0 (turn a b) 0 0 0
      (by simpa using h.angular) (by simpa using fixed c y k w)
    simp only [inner_zero_right,zero_div,add_zero,zero_mul] at p
    have q := charge_le B (-turn a b) hb
    rw [inner_neg_right,neg_div,norm_neg] at q
    linarith only [p,q]
  have h₂ : 1 < ‖w‖ * L + 4 * (‖y‖/m)^3 := by
    apply H.strict hl
    have p := s 0 0 (turn c k) (liftTurn c y k m) 0 (-turn c k) 0 0
      (by simpa using fixed a z b w) (by simpa using H.angular)
    simp only [inner_zero_right,zero_add,zero_div,add_zero,zero_mul,inner_neg_right,neg_div] at p
    linarith only [p,charge_le D (turn c k) hd]
  have q := s 0 (slide z f) 0 (slide y m) 0 0 w (‖w‖^2)
    (by simpa using h.axial) (by simpa using H.axial)
  simp only [inner_zero_right,zero_add,zero_div,add_zero,real_inner_self_eq_norm_sq,
    h.axial_price,H.axial_price] at q
  rw [show ‖w‖^2 / ‖w‖ = ‖w‖ by rw [sq,mul_div_cancel_right₀ _ h.axis.ne']] at q
  have p : 1 < ‖w‖ * L + 2 * (‖z‖/f)^3 + 2 * (‖y‖/m)^3 := by
    linarith only [h₁,h₂]
  linarith only [q,mul_lt_mul_of_pos_left p h.axis]

def key : Place :=
  ⟨⟨![4,5,2,3,1,0,6], ![5,4,2,3,0,1,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,1,-1]⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem binding542 :
    Transport.mask key.σ key.d localSet = unpack 940648235523 := by decide +kernel

theorem marks01 : Sparse.Pattern localSet 0 1 32 62 := by decide +kernel
theorem marks23 : Sparse.Pattern localSet 2 3 12 21 := by decide +kernel

theorem centre01 (x : Fin 7 → V) :
    Sparse.normal x 0 32 + Sparse.normal x 0 62 =
      (x 0-x 1+x 6) + (x 0-x 1+x 6) := by
  have hp : Slack.word 32 = ![1,-1,1,1,1,1,1] := by decide
  have hq : Slack.word 62 = ![1,-1,-1,-1,-1,-1,1] := by decide
  simp [Sparse.normal,row,hp,hq,Fin.sum_univ_succ,Units.smul_def]; abel

theorem centre23 (x : Fin 7 → V) :
    Sparse.normal x 2 12 + Sparse.normal x 2 21 =
      (x 2-x 3+x 6) + (x 2-x 3+x 6) := by
  have hp : Slack.word 12 = ![1,1,1,-1,-1,1,1] := by decide
  have hq : Slack.word 21 = ![1,1,-1,1,-1,1,-1] := by decide
  simp [Sparse.normal,row,hp,hq,Fin.sum_univ_succ,Units.smul_def]; abel

variable {x : Fin 7 → V}

theorem equal_lengths {i j : Fin 7} {p q : Fin 64} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x localSet) (ho : normSum x = R 7) (hp : ∀ r, 0 < ‖x r‖)
    (h : Sparse.Pattern localSet i j p q) : ‖x i‖ = ‖x j‖ := by
  obtain ⟨h₁,_,hi,hj,_⟩ := h
  apply le_antisymm
  · exact order_of_matched hc he ho hi ⟨p,h₁.1,h₁.2.1⟩ (hp _) (hp _)
  · have hs : Slack.word p i = -Slack.word p j := by rw [h₁.2.1,neg_neg]
    exact order_of_matched hc he ho hj ⟨p,h₁.1,hs⟩ (hp _) (hp _)

theorem local_bound (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x localSet) :
    normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) fun ho => ?_
  have low : 9/5 ≤ normSum x := by
    rw [ho]
    exact le_trans (by norm_num : (9:ℝ)/5 ≤ 47767/25000)
      (Thirteen.A4.benchmark_lower.le.trans benchmark_le_R)
  have hp (i : Fin 7) : 0 < ‖x i‖ := norm_pos_iff.mpr (nonzero_of_optimal hc ho i)
  have ha := equal_lengths hc he ho hp marks01
  have hb := equal_lengths hc he ho hp marks23
  obtain ⟨al,ah⟩ := Sparse.sparse_pair hc he ho hp marks01 (centre01 x)
  obtain ⟨cl,ch⟩ := Sparse.sparse_pair hc he ho hp marks23 (centre23 x)
  have e := rows x
  have tight (i : Fin 64) (hi : i ∈ localSet) : ‖row x i‖^2 = 1 :=
    (sub_eq_zero.mp ((he i).mpr hi)).symm
  refine contradiction_of_turns ?_ ?_ (hp 4) (hp 5) low (stationary hc ho he ha hb)
  · refine from_bases (hp 6) (hp 0) ha al ah ?_ ?_ ?_ ?_
    · rw [← e.r0]; exact tight _ (by decide)
    · rw [← e.r1]; exact tight _ (by decide)
    · rw [← e.r30]; exact tight _ (by decide)
    · rw [← e.r31]; exact tight _ (by decide)
  · refine from_bases (hp 6) (hp 2) hb cl ch ?_ ?_ ?_ ?_
    · have t := tight 29 (by decide)
      rw [e.r29,norm_neg] at t
      exact t
    · have t := tight 28 (by decide)
      rw [e.r28,norm_neg] at t
      exact t
    · rw [← e.r4]; exact tight _ (by decide)
    · rw [← e.r5]; exact tight _ (by decide)

theorem canonical542 : Nine.Canonical (· < R 7) 940648235523 := by
  intro y hc he
  rw [← binding542] at he
  have h := Transport.switch_related key.σ key.d y
  change normSum y < R 7
  rw [← h.length]
  exact local_bound (h.cap.trans_le hc) ((Transport.exact_switch_iff _ _ _ _).mpr he)

theorem signed542 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 940648235523))) :
    normSum x < R 7 := Nine.signed canonical542 σ d hc he

theorem ratio542 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 940648235523))) :
    normSum x / maxSignedSum x < R 7 := Nine.signed_ratio canonical542 σ d hx he

end QubitSettings.Seven.Census.Deletion.Ten.Twin
