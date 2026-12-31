import QubitMeasurements.Seven.TenDispPrice

/-! Use the actual inequalities at the second contact, including the
possibility that neither single flip there stays active. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement

open Thirteen.A4 Thirteen.CrossPair
open Sparse (normal normal_inner)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 7
local notation "J" => Fin 64

set_option maxHeartbeats 2200000

def Active (S : Finset J) (q : J) (i : I) : Prop :=
  Transport.encode (Thirteen.SixContacts.flip (Slack.word q) i) ∈ S

instance (S : Finset J) (q : J) (i : I) : Decidable (Active S q i) := by
  unfold Active
  infer_instance

def Mark (S : Finset J) (i j k : I) (p q : J) : Prop :=
  p ∈ S ∧ q ∈ S ∧ Slack.word p j = -Slack.word p i ∧
    Slack.word q j = -Slack.word q i ∧ Active S p i ∧ Active S p j ∧
    Slack.word p k = -Slack.word p i ∧ Slack.word q k = Slack.word q i ∧
    ∀ r ∈ S, Slack.word r j = -Slack.word r i → r = p ∨ r = q

instance (S : Finset J) (i j k : I) (p q : J) : Decidable (Mark S i j k p q) := by
  unfold Mark
  infer_instance

variable {x u : I → V} {i j k : I} {S : Finset J} {p q : J}

theorem flip_iff (hu : Directions x u) (he : Transport.Exact x S)
    (hq : q ∈ S) (hi : 0 < ‖x i‖) :
    Active S q i ↔ inner ℝ (row x q) (Slack.word q i • u i) = ‖x i‖ := by
  refine ⟨fun ht => exact_cost hu he hq hi ht,fun h => ?_⟩
  have hb : ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((he q).mpr hq)).symm
  have hh := congrArg (fun a : ℝ => ‖x i‖ * a) h
  change ‖x i‖ * inner ℝ (row x q) (Slack.word q i • u i) = ‖x i‖ * ‖x i‖ at hh
  rw [← real_inner_smul_right,← comm_unit,← hu.along i] at hh
  unfold Active
  apply (he _).mp
  change 1 - ‖row x (Transport.encode (Thirteen.SixContacts.flip (Slack.word q) i))‖^2 = 0
  rw [flip_unit,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,
    real_inner_self_eq_norm_sq,norm_units_zsmul]
  linarith only [hh,hb]

def Contact (s ξ a : ℝ) (h : Prop) : Prop := ξ*a ≤ s ∧ (h ↔ ξ*a = s)

theorem resolve {F L R v : V} {f ξ μ a : ℝ} {h : Prop} (hp : Price F L R f ξ μ)
    (hf : 0 < f) (hl : inner ℝ L v = a) (hr : a ≤ inner ℝ R v)
    (hi : h ↔ inner ℝ R v = a) : Contact (inner ℝ F v) ξ a h := by
  have hm : 0 < μ := by linarith only [hf,hp.strict,hp.low]
  rw [hp.move,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_sub_left,hl]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hm.le (sub_nonneg.mpr hr)),by
    rw [hi]
    constructor
    · intro e
      rw [e,sub_self,mul_zero,add_zero]
    · intro e
      apply (mul_left_cancel₀ hm.ne')
      linarith only [e]⟩

structure Reduced (x u : I → V) (S : Finset J) (i j : I) (p q : J)
    (s ξ μ : ℝ) : Prop where
  dirs : Directions x u
  prices : Price (u i-u j) (normal x i p) (normal x i q) (‖x i‖+‖x j‖) ξ μ
  sq : ‖u i-u j‖^2 = 2*s
  length : (‖x i‖+‖x j‖)^2 - ‖x i+x j‖^2 = 2*‖x i‖*‖x j‖*s
  left : Contact s ξ ‖x i‖ (Active S q i)
  right : Contact s ξ ‖x j‖ (Active S q j)

theorem reduce (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x S)
    (ho : normSum x = R 7) (hp : ∀ r, 0 < ‖x r‖)
    (h : Mark S i j k p q) :
    ∃ (u : I → V) (s ξ μ : ℝ), Reduced x u S i j p q s ξ μ := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨h₁,h₂,hp',hq',hi,hj,hkp,hkq,rows⟩ := h
  have neg (a : ℤˣ) (y : V) : (-a) • y = -(a • y) := by simp [Units.smul_def]
  have hne : normal x i q ≠ normal x i p := by
    intro e
    have vl := unit_cost hu hc he h₁ (hp k)
    have vr := unit_cost hu hc he h₂ (hp k)
    rw [hkp,neg,inner_neg_right,← normal_inner] at vl
    rw [hkq,← normal_inner] at vr
    change ‖x k‖ ≤ -inner ℝ (normal x i p) (u k) at vl
    change ‖x k‖ ≤ inner ℝ (normal x i q) (u k) at vr
    rw [e] at vr
    linarith only [hp k,vl,vr]
  have ha := (flip_iff hu he h₁ (hp i)).mp hi
  have hb := (flip_iff hu he h₁ (hp j)).mp hj
  rw [hp',neg,inner_neg_right] at hb
  have ha' := unit_cost hu hc he h₂ (hp i)
  have hb' := unit_cost hu hc he h₂ (hp j)
  rw [hq',neg,inner_neg_right] at hb'
  have weight : 0 < ‖x i‖ + ‖x j‖ := add_pos (hp _) (hp _)
  have bn : inner ℝ (normal x i p) (u i-u j) = ‖x i‖ + ‖x j‖ := by
    rw [normal,inner_sub_right,normal_inner,normal_inner]
    linarith only [ha,hb]
  have br : ‖x i‖ + ‖x j‖ ≤ inner ℝ (normal x i q) (u i-u j) := by
    rw [normal,inner_sub_right,normal_inner,normal_inner]
    linarith only [ha',hb']
  have unit (r : J) (hr : r ∈ S) : ‖normal x i r‖^2 = 1 := by
    rw [normal,norm_units_zsmul]
    exact (sub_eq_zero.mp ((he r).mpr hr)).symm
  obtain ⟨ξ,μ,pr⟩ := prices (unit p h₁) (unit q h₂) hne weight bn br (by
    intro v hq hv
    exact Thirteen.SplitPair.flexible_test hu hc he ho (by
      intro r hr hsg
      rw [← normal_inner]
      rcases rows r hr hsg with rfl|rfl
      · exact hv
      · exact hq))
  let s := 1-inner ℝ (u i) (u j)
  refine ⟨u,s,ξ,μ,hu,pr,?_,?_,?_,?_⟩
  · rw [norm_sub_sq_real,hu.unit,hu.unit]
    unfold s
    ring
  · have prod : inner ℝ (x i) (x j) = ‖x i‖*‖x j‖*inner ℝ (u i) (u j) := by
      rw [mul_assoc,← real_inner_smul_right,← real_inner_smul_left,← hu.along,← hu.along]
    rw [norm_add_sq_real,prod]
    unfold s
    ring
  · have eq : s = inner ℝ (u i-u j) (u i) := by
      rw [inner_sub_left,real_inner_self_eq_norm_sq,hu.unit,real_inner_comm (u i) (u j)]
      unfold s
      ring
    rw [eq]
    apply resolve pr weight
    · rw [normal,normal_inner]; exact ha
    · rw [normal,normal_inner]; exact ha'
    · rw [normal,normal_inner]; exact flip_iff hu he h₂ (hp i)
  · have eq : s = inner ℝ (u i-u j) (-(u j)) := by
      rw [inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq,hu.unit]
      unfold s
      ring
    rw [eq]
    apply resolve pr weight
    · rw [inner_neg_right,normal,normal_inner]; exact hb
    · rw [inner_neg_right,normal,normal_inner]; exact hb'
    · have e := flip_iff hu he h₂ (hp j)
      rw [hq',neg,inner_neg_right] at e
      rw [inner_neg_right,normal,normal_inner]
      exact e

end QubitSettings.Seven.Census.Deletion.Ten.Displacement
