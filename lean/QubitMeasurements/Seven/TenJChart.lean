import QubitMeasurements.Seven.TenJWeight

/-! Transfer the axial displacement on the native masks. The comparison
is only required for actual ties at the optimum. The selected-root
conclusion for the outer pair uses the two strict replacement prices. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 4200000
variable {z μ : ℝ}

theorem JWeight.selected {e : Frame z} (hw : JWeight e μ) (hm : 0 < μ) :
    ∃ s : ℝ, Selected e.left s ∧ 2*e.left.α^2 < s ∧ 2*e.left.β^2 < s := by
  have hq := hw.axial hm
  obtain ⟨r,ha,hb,hc,_⟩ := hw
  have hp := pow_lt_pow_left₀ ha (mul_pos (by norm_num : (0:ℝ)<2)
    e.left.αpos).le (by decide : (2 : ℕ) ≠ 0)
  have ht := pow_lt_pow_left₀ hb (mul_pos (by norm_num : (0:ℝ)<2)
    e.left.βpos).le (by decide : (2 : ℕ) ≠ 0)
  refine ⟨r^2/2,⟨?_,?_,hq⟩,?_,?_⟩ <;> linarith only [hp,ht,hc]

def JChart (e : Flow z) (S : Finset (Fin 64)) (μ : ℝ) : Prop :=
  Chart e S ∧ 0 < μ ∧
    2*μ*(e.ξ-e.marked.cost) = e.ξ*(e.ξ-2*e.marked.α) ∧ JWeight e.toFrame μ

theorem flow_jchart {d : Site} {x : Fin 7 → V} (hd : d ∈ flowSites) (h : Model d x)
    (ho : normSum x = R 7) : ∃ (e : Flow (normSum x)) (μ : ℝ), JChart e d.S μ := by
  have hc : benchmark ≤ normSum x := benchmark_le_R.trans_eq ho.symm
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
  refine ⟨e,μ,?_⟩
  unfold JChart Chart
  rw [hξ,he]
  exact ⟨⟨hw,h₁,h₂,h₃,μ,height (x 5+x 6) ((x 1-x 2)+(x 5-x 6)),
      (w.flow_prices_pos hr).2,(hr.flow ha hb).2.2.1,hn',w.shadow hp hr ha hb,ht'⟩,
    (w.flow_prices_pos hr).2,(hr.flow ha hb).2.2.1,
    w.j_weight (jrows hd) live ho hr (j_no_swap hd)⟩

theorem flow_jstrict {d : Site} (hd : d ∈ flowSites)
    (h : ∀ {z : ℝ} (e : Flow z) (μ : ℝ), JChart e d.S μ → z < benchmark) :
    Nine.Canonical (· < R 7) d.key := by
  apply (exclusion_iff d).mpr
  intro x hx
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hx.1,rfl⟩) fun ho => ?_
  obtain ⟨e,μ,he⟩ := flow_jchart hd hx ho
  exact (h e μ he).not_ge (benchmark_le_R.trans_eq ho.symm)

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
