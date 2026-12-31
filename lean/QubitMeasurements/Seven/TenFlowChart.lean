import QubitMeasurements.Seven.TenFlowRecover

/-! A common scalar chart on four flow masks. Its two orientations are
selected by membership of the physical singleton, with no size ordering. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 4200000
variable {z : ℝ}

def Sides (f : Frame z) (S : Finset (Fin 64)) (n t : ℝ) : Prop :=
  let d := f.h+f.g*f.z/f.K
  let B := f.left.q+f.right.q
  ∃ r, (19 ∈ S ∧ Arc f.a f.h B (d-t) 0 f.right.q r ∧ f.left.v = n-f.h*t+d*r) ∨
    (28 ∈ S ∧ Arc f.a f.h B (d+t) (2*n) f.right.q r ∧ f.left.v = -n+f.h*t+d*r)

def Chart (e : Flow z) (S : Finset (Fin 64)) : Prop :=
  Window e.toFrame ∧ 5/19 < e.g ∧ 5/19 < e.z ∧ 5/19 < e.h ∧
    ∃ μ t, let n := nPay e.marked.α e.marked.β e.ξ μ
           let m := mPay e.marked.α e.marked.β e.ξ μ e.marked.v (e.K^2-e.z^2)
           0 < μ ∧ 2*μ*(e.ξ-e.marked.cost) = e.ξ*(e.ξ-2*e.marked.α) ∧
           0 < n ∧ Shadow e.g e.z e.h e.K n m t ∧ Sides e.toFrame S n t

variable {L M : V} {x u : Fin 7 → V} {p : Fin 64} {d : Site}
  {S : Finset (Fin 64)} {s ξ μ : ℝ}

theorem Ready.sides (w : Ready x p true L M) (hl : Live x S) (ht : Placement x S) :
    Sides w.frame S (inner ℝ ((x 1-x 2)+(x 5-x 6)) (x 3+x 4))
      (height (x 5+x 6) ((x 1-x 2)+(x 5-x 6))) := by
  obtain ⟨ea,eb,ec,ed⟩ := side_credit w.plane w.frame.right.gpos
    w.flat_right.1 w.triL w.left.tight
  rcases ht with ⟨h,h'⟩|⟨h,_,h'⟩
  · rw [ea] at h'
    refine ⟨height (x 5+x 6) (x 5-x 6),.inl ⟨h,h',ec ?_⟩⟩
    rw [show (x 1-x 2)+((x 3+x 4)-(x 5+x 6))+x 0 = Thirteen.A4.row x 19 by rw [value19]; abel]
    exact hl.edge h
  · rw [eb] at h'
    refine ⟨height (-(x 5+x 6)) (x 5-x 6),.inr ⟨h,h',ed ?_⟩⟩
    rw [show (x 1-x 2)-((x 3+x 4)-(x 5+x 6))+x 0 = Thirteen.A4.row x 28 by rw [value28]; abel]
    exact hl.edge h

theorem flow_chart (hd : d ∈ flowSites) (h : Model d x) (hc : benchmark ≤ normSum x) :
    ∃ e : Flow (normSum x), Chart e d.S := by
  obtain ⟨hi,hj,hq,ht,ha,hb⟩ := flow_inputs hd
  have hs : d ∈ sites := by
    simp only [flowSites,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> simp [sites]
  have hp : d.p = 7 ∨ d.p = 52 := ht.2.2.1.imp And.left And.left
  obtain ⟨u,s,ξ,μ,hr⟩ := h.2.2.2
  rw [hi,hj,hq] at hr
  have live : Live x d.S := ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨L,M,w⟩ := live.extract ht
  obtain ⟨e,he⟩ := w.fixedFlow h.1 hr ha hb
  have hξ : e.ξ = ξ := by
    have he' := e.price
    change 2*e.toFrame.marked.α*e.toFrame.marked.β^2*e.ξ =
      e.toFrame.marked.cost^2-e.toFrame.z^2 at he'
    rw [he] at he'
    change 2*‖x 3‖*‖x 4‖^2*e.ξ = (‖x 3‖+‖x 4‖)^2 - ‖x 3+x 4‖^2 at he'
    rw [hr.length,(hr.flow ha hb).2.1] at he'
    apply mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (w.pos 3))
      (sq_pos_of_pos (w.pos 4))).ne'
    linarith only [he']
  have hw := same_frame hs h hc w
  obtain ⟨h₁,h₂,h₃⟩ := hw.floors hc
  obtain ⟨hn,hn'⟩ := w.flow_n hr ha hb
  have ht' := w.sides live (w.outer live (flow_words hd))
  rw [hn] at ht' hn'
  refine ⟨e,?_⟩
  unfold Chart
  rw [hξ,he]
  exact ⟨hw,h₁,h₂,h₃,μ,height (x 5+x 6) ((x 1-x 2)+(x 5-x 6)),
    (w.flow_prices_pos hr).2,(hr.flow ha hb).2.2.1,hn',w.shadow hp hr ha hb,ht'⟩

theorem chart_strict {k : ℕ} (hk : k ∈ flowKeys)
    (h : ∀ d ∈ flowSites, ∀ {z : ℝ} (e : Flow z), Chart e d.S →
      0 < e.toFrame.invoice benchmark) : Nine.Canonical (· < R 7) k := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
  apply (exclusion_iff d).mpr
  intro y hy
  rcases lt_or_ge (normSum y) benchmark with ht|ht
  · exact ht.trans_le benchmark_le_R
  obtain ⟨e,he⟩ := flow_chart hd hy ht
  exact ((he.1.comparison le_rfl).1.mp (h d hd e he)).trans_le benchmark_le_R

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
