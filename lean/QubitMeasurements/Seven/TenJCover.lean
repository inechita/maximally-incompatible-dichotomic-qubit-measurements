import QubitMeasurements.Seven.TenJEnd
import QubitMeasurements.Seven.TenJPolynomial

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
open Compression
set_option maxHeartbeats 3400000


/-- A sufficient test at one product endpoint. The axis interval can
be a singleton. Distinct endpoints may use different tangent prices. -/
def Ticket (a f b P s Z V : ℝ) : Prop :=
  ∃ l h d p v w, l ≤ a ∧ a ≤ h ∧ 0 < d ∧ 0 < p ∧ V ≤ v+w*a^2 ∧
    Positive l h f b P s Z d p v w

def Certified (a K z A b s : ℝ) : Prop :=
  ∃ t w W r, K*t = z ∧ Compression.cut (K^2-z^2) t (5/19) w ≤ 0 ∧
    1-z^2-2*t*w ≤ W ∧ 0 < r ∧
    Ticket a (A+b) b (2*A*b) s (z^2) (W+r+w^2/r+(1+W/r)*a^2) ∧
    Ticket a (A+b) b (2*A*b) s (z^2) (4*a^2 + 2*K*(K-z))

variable {L V : ℝ}

theorem one_end (e : Flow L) (h : Window e.toFrame) (hl : benchmark ≤ L)
    (hv : (Compression.mass e.a e.g+Compression.mass e.a e.h)^2 ≤ V)
    (hc : Ticket e.a e.marked.cost e.marked.β e.marked.cross (e.marked.β*e.ξ) (e.z^2) V) :
    False := by
  obtain ⟨l,u,d,p,v,w,hl',hu,hd,hp,he,pos⟩ := hc
  obtain ⟨hm,hn⟩ := height_bound e hd
  exact sufficient e h hl hp hm hn (hv.trans he) (pos.holds hl' hu)

theorem sound (e : Flow L) (h : Window e.toFrame)
    (hc : Certified e.a e.K e.z e.marked.α e.marked.β (e.marked.β*e.ξ)) :
    L < benchmark := by
  by_contra! hl
  obtain ⟨hg,_,hh⟩ := h.floors hl
  obtain ⟨t,w,W,r,ht,hw,hW,hr,lo,hi⟩ := hc
  have hb {v : ℝ} := two_ends (V := v) e.toFrame ht hw hg.le hh.le hW hr
  rcases le_total (W+r+w^2/r+(1+W/r)*e.a^2) (4*e.a^2+2*e.K*(e.K-e.z)) with he|he
  · exact one_end e h hl (hb he le_rfl) hi
  · exact one_end e h hl (hb le_rfl he) lo

open Displacement
local notation "V3" => EuclideanSpace ℝ (Fin 3)

theorem flow_reduction
    (hc : ∀ a K z A b s, Domain a K z A b s → Certified a K z A b s)
    {d : Site} {x : Fin 7 → V3} (hd : d ∈ flowSites) (h : Model d x) :
    normSum x < benchmark := by
  by_contra! hl
  obtain ⟨e,he⟩ := flow_chart hd h hl
  exact hl.not_gt (sound e he.1 (hc _ _ _ _ _ _ (domain e he.1 hl)))

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
