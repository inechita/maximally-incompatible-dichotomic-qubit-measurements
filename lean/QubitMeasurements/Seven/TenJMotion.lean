import QubitMeasurements.Seven.TenFlowChart
import QubitMeasurements.Seven.TenMotion

/-!
# A simultaneous displacement on the four flow masks

Moving the first outer pair changes rows 17, 21 and a single at 19 or 28.
Move the marked pair tangent to its own single and prescribe its first
variation at 21. This retains the marked price even if its first share
vanishes. The inequality uses optimality, not only the reduced model.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
open Thirteen.A4 (row Directions)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2300000

variable {x u : Fin 7 → V} {p : Fin 64} {L M : V} {s ξ μ : ℝ}
  {S : Finset (Fin 64)} {d : Site}

/-- The two new velocities have the same orientation at 21. -/
def JRows (S : Finset (Fin 64)) (p : Fin 64) : Prop :=
  Slack.word p 3 = 1 ∧ p ∈ S ∧ 21 ∈ S ∧
    ∀ t ∈ S,
      (Slack.word t 1 = Slack.word t 2 ∧ Slack.word t 3 = Slack.word t 4) ∨
      ((t = 17 ∨ t = 19 ∨ t = 28) ∧ Slack.word t 1 = 1 ∧
        Slack.word t 2 = -1 ∧ Slack.word t 3 = Slack.word t 4) ∨
      (t = p ∧ Slack.word t 1 = Slack.word t 2 ∧ Slack.word t 3 = 1 ∧
        Slack.word t 4 = -1) ∨ t = 21

instance (S : Finset (Fin 64)) (p : Fin 64) : Decidable (JRows S p) := by
  unfold JRows
  infer_instance

theorem jrows (hd : d ∈ flowSites) : JRows d.S d.p := by
  simp only [flowSites,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

namespace Joint

noncomputable def drift (v w : V) : Fin 7 → V := ![0,v,-v,w,-w,0,0]

theorem motion (v w : V) (t : Fin 64) :
    row (drift v w) t = (Slack.word t 1 • v - Slack.word t 2 • v) +
      (Slack.word t 3 • w - Slack.word t 4 • w) := by
  simp [row,drift,Fin.sum_univ_succ]
  abel

theorem inward {v w : V} (hs : JRows S p)
    (hv : ∀ t ∈ S, t = 17 ∨ t = 19 ∨ t = 28 → inner ℝ (row x t) v ≤ 0)
    (hw : inner ℝ (row x p) w = 0)
    (hq : inner ℝ (row x 21) v + inner ℝ (row x 21) w ≤ 0)
    {t : Fin 64} (ht : t ∈ S) : inner ℝ (row x t) (row (drift v w) t) ≤ 0 := by
  rw [motion]
  rcases hs.2.2.2 t ht with ⟨e,f⟩|⟨h,e,f,g⟩|⟨rfl,e,f,g⟩|rfl
  · simp [e,f]
  · have he : (-(1 : ℤˣ)) • v = -v := by simp [Units.smul_def]
    rw [e,f,g,he,one_smul,sub_self,add_zero,sub_neg_eq_add,inner_add_right]
    linarith only [hv t ht h]
  · have he : (-(1 : ℤˣ)) • w = -w := by simp [Units.smul_def]
    rw [e,f,g,he,one_smul,sub_self,zero_add,sub_neg_eq_add,inner_add_right,hw,zero_add]
  · have h : Slack.word 21 = ![1,1,-1,1,-1,1,-1] := by decide
    simp [h,Units.smul_def,inner_add_right]
    linarith only [hq]

theorem derivative (hl : Live x S) (ho : normSum x = R 7)
    (hu : Directions x u) (v w : V)
    (hi : ∀ t ∈ S, inner ℝ (row x t) (row (drift v w) t) ≤ 0) :
    inner ℝ (u 1-u 2) v + inner ℝ (u 3-u 4) w ≤ 0 := by
  have h := Motion.weak hl.cap ho (fun _ => 0) (drift v w) (by simp) (by
    intro t ht
    have ez : row (fun _ : Fin 7 => (0 : V)) t = 0 := by simp [row]
    rw [ez]
    have ht' := (hl.exactMask t).mp ((ContactRank.exact_contacts x t).mpr ht)
    simpa using hi t ht')
  have ha (i : Fin 7) (y : V) : inner ℝ (x i) y / ‖x i‖ = inner ℝ (u i) y := by
    apply (div_eq_iff (hl.pos i).ne').mpr
    rw [mul_comm,← real_inner_smul_left,← hu.along]
  simp [Fin.sum_univ_seven,drift,ha] at h
  rw [inner_sub_left,inner_sub_left]
  linarith only [h]

theorem prescribe {U Q A : V} (hu : ‖U‖^2 = 1) (hq : ‖Q‖^2 = 1)
    (ha : 0 < inner ℝ U A) (hb : inner ℝ U A < inner ℝ Q A) (b : ℝ) :
    ∃ w, inner ℝ U w = 0 ∧ inner ℝ Q w = b := by
  let r := A - inner ℝ U A • U
  have e : inner ℝ U r = 0 := by
    unfold r
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,mul_one,sub_self]
  have h : inner ℝ Q U ≤ 1 := by
    have h := sq_nonneg ‖Q-U‖
    rw [norm_sub_sq_real,hq,hu] at h
    linarith only [h]
  have k : 0 < inner ℝ Q r := by
    unfold r
    rw [inner_sub_right,real_inner_smul_right]
    linarith only [hb,mul_le_of_le_one_right ha.le h]
  exact ⟨(b / inner ℝ Q r) • r,by rw [real_inner_smul_right,e,mul_zero],
    by rw [real_inner_smul_right,div_mul_cancel₀ _ k.ne']⟩

end Joint

theorem Ready.j_heights (h : Ready x p true L M)
    (hs : JRows S p) :
    inner ℝ (row x p) (x 0) = h.frame.a*(h.frame.a+h.frame.marked.q) ∧
    inner ℝ (row x 21) (x 0) =
      h.frame.a*(h.frame.a+h.frame.left.q+h.frame.marked.q+h.frame.right.q) ∧
    ∀ t : Fin 64, t = 17 ∨ t = 19 ∨ t = 28 →
      h.frame.a*(h.frame.a+h.frame.left.q) ≤ inner ℝ (row x t) (x 0) := by
  have hp := h.first
  rw [Sparse.normal,hs.1,one_smul] at hp
  have e : inner ℝ (x 1-x 2) (x 0) = h.frame.a*h.frame.left.q := height_eq _ (h.pos 0)
  have f : inner ℝ (x 3-x 4) (x 0) = h.frame.a*h.frame.marked.q := height_eq _ (h.pos 0)
  have k : inner ℝ (x 5-x 6) (x 0) = h.frame.a*h.frame.right.q := height_eq _ (h.pos 0)
  have a : inner ℝ (x 0) (x 0) = h.frame.a^2 := real_inner_self_eq_norm_sq _
  refine ⟨?_,?_,?_⟩
  · rw [hp,inner_add_left,inner_add_left,f,h.triM.cd,a]
    ring
  · rw [value21,inner_add_left,inner_add_left,inner_add_left,e,f,k,a]
    ring
  · intro t ht
    rcases ht with rfl|rfl|rfl
    · rw [value17,inner_add_left,inner_add_left,inner_add_left,e,h.plane.marked.yd,k,a]
      linarith only [mul_pos h.frame.apos h.frame.right.qpos]
    · rw [value19,inner_add_left,inner_sub_left,inner_add_left,e,h.plane.marked.yd,
        h.plane.right.yd,a]
      linarith
    · rw [value28,inner_add_left,inner_add_left,inner_sub_left,e,h.plane.marked.yd,
        h.plane.right.yd,a]
      linarith

/-- Full supporting inequality. The marked velocity is allowed to
refund the entire slack of the left velocity at 21. -/
theorem Ready.j_support (h : Ready x p true L M) (hs : JRows S p)
    (hl : Live x S) (ho : normSum x = R 7)
    (hr : Reduced x u S 3 4 p 21 s ξ μ) (v : V)
    (hv : ∀ t ∈ S, t = 17 ∨ t = 19 ∨ t = 28 → inner ℝ (row x t) v ≤ 0) :
    inner ℝ (u 1-u 2) v ≤ μ * inner ℝ (row x 21) v := by
  obtain ⟨hu,hq,_⟩ := h.j_heights hs
  have a := h.frame.apos
  obtain ⟨w,hw,hw'⟩ := Joint.prescribe (A := x 0) (hl.edge hs.2.1) (hl.edge hs.2.2.1)
    (by rw [hu]; exact mul_pos a (add_pos a h.frame.marked.qpos))
    (by rw [hu,hq]; linarith only [mul_pos a h.frame.left.qpos,mul_pos a h.frame.right.qpos])
    (-inner ℝ (row x 21) v)
  have hder := Joint.derivative hl ho hr.dirs v w (fun _ ht =>
    Joint.inward hs hv hw (by rw [hw',add_neg_cancel]) ht)
  have ho' : Slack.word 21 3 = 1 := by decide
  rw [hr.prices.move,Sparse.normal,Sparse.normal,hs.1,ho',one_smul,one_smul,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_left (row x 21),hw,hw'] at hder
  linarith only [hder]

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
