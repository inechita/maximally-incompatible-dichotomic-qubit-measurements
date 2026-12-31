import QubitMeasurements.Seven.TenMotion

/-! A pair with at most one exceptional contact, including the free case.
The velocity is orthogonal to both columns. Its sign is chosen to give
a nonpositive first derivative at the exceptional row. This avoids any
assumption that the contact has positive price. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Motion

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 7
local notation "W" => Fin 64
open Thirteen.A4 (row move move_row)
open ContactRank (contacts exact_contacts)
variable {x : I → V} {S : Finset W}

/-- The second variation of the two lengths is positive. -/
theorem gain {a b n : V} (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    (hn : ‖n‖ ≤ 1) (h : ‖a+b‖ < 1) :
    (1 - 2 * ⟪a,n⟫) / ‖a‖ + (1 - 2 * ⟪b,n⟫) / ‖b‖ > 0 := by
  let w := ‖b‖ • a + ‖a‖ • b
  have e : ‖w‖^2 = ‖a‖*‖b‖*(‖a+b‖^2 - (‖a‖-‖b‖)^2) := by
    unfold w
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      Real.norm_of_nonneg hb.le,Real.norm_of_nonneg ha.le,norm_add_sq_real]
    ring
  have hsq : ‖w‖ ^ 2 < ‖a‖*‖b‖ := by
    rw [e]
    refine mul_lt_of_lt_one_right (mul_pos ha hb) ?_
    nlinarith only [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a+b),h]
  have hlt : 2 * ‖w‖ < ‖a‖ + ‖b‖ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith only [hsq,sq_nonneg (‖a‖ - ‖b‖)])
  have hw := ((le_abs_self _).trans (abs_real_inner_le_norm w n)).trans
    (mul_le_of_le_one_right (norm_nonneg w) hn)
  unfold w at hw
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at hw
  unfold w at hlt
  field_simp
  linarith only [hw,hlt]

def Lone (S : Finset W) : Prop :=
  ∀ t ∈ S, t = 0 ∨ Slack.word t 1 = -Slack.word t 0

instance (S : Finset W) : Decidable (Lone S) := by unfold Lone; infer_instance

theorem small_pair (hf : maxSignedSum x ≤ 1) (he : Transport.Exact x S) (hs : Lone S) :
    ‖x 0 + x 1‖ < 1 := by
  have h31 : (31 : W) ∉ S := fun ht => (by decide :
    ¬ ((31 : W) = 0 ∨ Slack.word 31 1 = -Slack.word 31 0)) (hs 31 ht)
  have ha := ((Transport.exact_iff_strict hf _).mp he).2 31 h31
  change 0 < 1 - ‖row x 31‖ ^ 2 at ha
  have hb : ‖row x 0‖ ≤ 1 := maxSignedSum_le_iff.mp hf _
  have hc : ‖row x 31‖ < 1 := by nlinarith only [ha]
  have h0 : Slack.word 0 = fun _ => 1 := by decide
  have h1 : Slack.word 31 = ![1,1,-1,-1,-1,-1,-1] := by decide
  have eq : row x 0 + row x 31 = (2 : ℝ) • (x 0 + x 1) := by
    rw [two_smul]
    simp [row,h0,h1,Fin.sum_univ_succ,Units.smul_def]
    abel
  have hu := norm_add_le (row x 0) (row x 31)
  rw [eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hu
  linarith only [hu,hb,hc]

noncomputable def together (u : V) : I → V := move 0 u

theorem paired (u : V) (s : W) :
    row (together u) s = Slack.word s 0 • u + Slack.word s 1 • u := by
  rw [together,move_row]
  simp [row]

theorem strict (hf : maxSignedSum x ≤ 1) (he : Transport.Exact x S) (hs : Lone S) :
    normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hf,rfl⟩) fun hl => ?_
  have hn := nonzero_of_optimal hf hl
  let n := row x 0
  have hcap : ‖n‖ ≤ 1 := maxSignedSum_le_iff.mp hf _
  obtain ⟨v,hv,h0,h1,ho⟩ := normal (x 0) (x 1) n
  have hder := weak hf hl (together v) (together ((-2 : ℝ) • n)) (by
    intro i
    fin_cases i <;> simp [together,move,h0,h1]) (by
    intro s h
    rw [paired,paired]
    rcases hs s ((he s).mp ((exact_contacts x s).mpr h)) with h'|h'
    · subst s
      have hz : ‖n‖ = 1 := (Finset.mem_filter.mp h).2
      have hw : Slack.word 0 0 = 1 := by decide
      have hw' : Slack.word 0 1 = 1 := by decide
      rw [hw,hw',one_smul,one_smul]
      change ⟪n,v+v⟫ ≤ 0 ∧ ‖v+v‖^2 + ⟪n,(-2 : ℝ) • n + (-2 : ℝ) • n⟫ ≤ 0
      rw [inner_add_right,← two_smul ℝ v,norm_smul,hv,inner_add_right,
        real_inner_smul_right,real_inner_self_eq_norm_sq,hz]
      norm_num
      linarith only [ho]
    · simp [h',Units.smul_def])
  have hp := gain (norm_pos_iff.mpr (hn 0)) (norm_pos_iff.mpr (hn 1)) hcap
    (small_pair hf he hs)
  simp [together,move,Fin.sum_univ_succ,real_inner_smul_right,hv] at hder
  exact hp.not_ge (by simpa only [sub_eq_add_neg] using hder)

theorem switched {k : ℕ} (σ : Equiv.Perm I) (d : I → ℤˣ)
    (hm : Transport.mask σ d S = unpack k) (hs : Lone S) :
    Nine.Canonical (· < R 7) k := by
  intro x hc he
  rw [← hm] at he
  have h := Transport.switch_related σ d x
  rw [← h.length]
  exact strict (h.cap.trans_le hc) ((Transport.exact_switch_iff _ _ _ _).mpr he) hs

end QubitSettings.Seven.Census.Deletion.Ten.Motion
