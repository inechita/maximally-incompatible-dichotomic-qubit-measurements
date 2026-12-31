import QubitMeasurements.Seven.TenHexExtract

/-! The four flow masks and the mask with two missing replacements
have different denominator and height equations. The comparison inputs
are stated separately. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {x u : Fin 7 → V} {p : Fin 64} {L M : V}
  {S : Finset (Fin 64)} {s ξ μ : ℝ}

theorem Ready.fixedFlow (h : Ready x p true L M)
    (hc : maxSignedSum x ≤ 1) (hr : Reduced x u S 3 4 p 21 s ξ μ)
    (hi : ¬ Active S 21 3) (hj : Active S 21 4) :
    ∃ e : Flow (normSum x), e.toFrame = h.frame := by
  obtain ⟨horder,hs,_,hb⟩ := hr.flow hi hj
  refine ⟨⟨h.frame,h.right_status,h.left_status,h.budget hc h.triple,ξ,horder,hb,?_,?_⟩,rfl⟩
  · change 2*‖x 3‖*‖x 4‖^2*ξ = (‖x 3‖+‖x 4‖)^2 - ‖x 3+x 4‖^2
    rw [hr.length,hs]
    ring
  · have he := h.chord hr h.triple
    have hd : ξ^2 - 2*ξ*h.frame.marked.cost + 2*s = ξ*(ξ - 2*h.frame.marked.α) := by
      change ξ^2 - 2*ξ*(‖x 3‖+‖x 4‖) + 2*s = ξ*(ξ - 2*‖x 3‖)
      rw [hs]
      ring
    rw [hd] at he
    exact (by simpa only [mul_assoc] using he)

theorem Ready.formFlow (h : Ready x p true L M)
    (hc : maxSignedSum x ≤ 1) (hr : Reduced x u S 3 4 p 21 s ξ μ)
    (hi : ¬ Active S 21 3) (hj : Active S 21 4) :
    Nonempty (Flow (normSum x)) := by
  obtain ⟨e,_⟩ := h.fixedFlow hc hr hi hj
  exact ⟨e⟩

theorem Ready.formLoose (h : Ready x p false L M)
    (hc : maxSignedSum x ≤ 1) (hr : Reduced x u S 3 4 p 5 s ξ μ)
    (hi : ¬ Active S 5 3) (hj : ¬ Active S 5 4) :
    Nonempty (Loose (normSum x)) := by
  obtain ⟨ha,hb⟩ := hr.free hi hj
  exact ⟨⟨h.frame,h.left_status,h.right_status,h.budget hc h.loose,ξ,s,
    hr.prices.strict,ha,hb,hr.sq.symm.trans_le hr.prices.norm,
    hr.length.symm,h.chord hr h.loose⟩⟩

def flowSites : List Site := [site515,site1324,site2403,site2473]
def flowKeys : List ℕ := flowSites.map Site.key

theorem flow_inputs {d : Site} (hd : d ∈ flowSites) :
    d.i = 3 ∧ d.j = 4 ∧ d.q = 21 ∧ Profile d.S d.p true ∧
      (¬ Active d.S 21 3) ∧ Active d.S 21 4 := by
  simp only [flowSites,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

theorem flow_frame {d : Site} (hd : d ∈ flowSites) (h : Model d x) :
    Nonempty (Flow (normSum x)) := by
  obtain ⟨hc,he,hp,u,s,ξ,μ,hr⟩ := h
  obtain ⟨hi,hj,hq,ht,ha,hb⟩ := flow_inputs hd
  rw [hi,hj,hq] at hr
  obtain ⟨L,M,w⟩ := Live.extract ⟨hc,he,hp⟩ ht
  exact w.formFlow hc hr ha hb

theorem loose_inputs : Profile S748 7 false := by decide +kernel

theorem loose_frame (h : Model site748 x) : Nonempty (Loose (normSum x)) := by
  obtain ⟨hc,he,hp,u,s,ξ,μ,hr⟩ := h
  obtain ⟨L,M,w⟩ := Live.extract ⟨hc,he,hp⟩ loose_inputs
  exact w.formLoose hc hr native748.2.1 native748.2.2

theorem flow_compare (h : ∀ {z : ℝ}, Flow z → z < R 7)
    {k : ℕ} (hk : k ∈ flowKeys) : Nine.Canonical (· < R 7) k := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
  apply (exclusion_iff d).mpr
  intro y hy
  obtain ⟨f⟩ := flow_frame hd hy
  exact h f

theorem loose_compare (h : ∀ {z : ℝ}, Loose z → z < R 7) :
    Nine.Canonical (· < R 7) 3298542355795 := by
  apply (exclusion_iff site748).mpr
  intro y hy
  obtain ⟨f⟩ := loose_frame hy
  exact h f

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
