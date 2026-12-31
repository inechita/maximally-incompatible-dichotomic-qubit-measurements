import QubitMeasurements.Seven.Ten471Cone

/-! The vertical coordinate is the axial length divided by the sum of
both radii. Interpolating homogeneously avoids dividing by either one. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

set_option maxHeartbeats 1800000

noncomputable section

def cubic (s : ℝ) := 3*s - 4*s^3
def chord (l r s : ℝ) := (3 - 4*(l^2 + l*r + r^2))*s + 4*l*r*(l+r)
def majorant (s : ℝ) := 1 - 9/2*s^2 + 2*s^4
def tangent (h s : ℝ) := majorant h + (s-h)*(-9*h + 8*h^3)
def target (j K a : ℝ) := (191/100) * (K*(1-j) + a*j)

def Estimates (l r j s K a : ℝ) : Prop :=
  Admits j (K*tangent ((l+r)/2) s) a (K*chord l r s) (3*s*K) (target j K a)

theorem vertical {l r j s K a L b α β : ℝ}
    (h : Estimates l r j s K a) (g : Estimates l r j s L b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : 0 < α+β) :
    Estimates l r j s (α*K+β*L) (α*a+β*b) := by
  unfold Estimates target at h g ⊢
  convert h.combine g hα hβ ht using 1 <;> ring

theorem horizontal {l r j K a α β : ℝ}
    (h : Estimates l r j l K a) (g : Estimates l r j r K a)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : α+β = 1) :
    Estimates l r j (α*l+β*r) K a := by
  unfold Estimates at h g ⊢
  have hm := h.combine g hα hβ (by linarith)
  have e : β = 1-α := by linarith
  rw [e] at hm ⊢
  unfold tangent chord at hm ⊢
  convert hm using 1 <;> ring

theorem weights {p q M a : ℝ} (hpq : p < q) (hp : p*M ≤ a) (hq : a ≤ q*M) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β = M ∧ α*p + β*q = a := by
  have h : 0 < q-p := sub_pos.mpr hpq
  refine ⟨(q*M-a)/(q-p),(a-p*M)/(q-p),
    div_nonneg (sub_nonneg.mpr hq) h.le,div_nonneg (sub_nonneg.mpr hp) h.le,?_,?_⟩
  · field_simp; ring
  · field_simp; ring

theorem column {l r j s K a p q : ℝ}
    (hl : Estimates l r j s (1-p) p) (hr : Estimates l r j s (1-q) q)
    (hpq : p < q) (hm : 0 < K+a) (hp : p*(K+a) ≤ a) (hq : a ≤ q*(K+a)) :
    Estimates l r j s K a := by
  obtain ⟨α,β,hα,hβ,ht,hw⟩ := weights hpq hp hq
  have h := vertical hl hr hα hβ (by linarith only [ht,hm])
  rwa [show α*(1-p)+β*(1-q) = K by linarith only [ht,hw],hw] at h

def Inside (s K a : ℝ) : Prop :=
  ∃ l r j, 0 ≤ l ∧ l ≤ s ∧ s ≤ r ∧ r ≤ 1 / 2 ∧ Estimates l r j s K a

def Covers (l r p q : ℝ) : Prop :=
  ∀ s K a : ℝ, 0 < K+a → l ≤ s → s ≤ r →
    p*(K+a) ≤ a → a ≤ q*(K+a) → Inside s K a

theorem four_corners {l r p q j : ℝ}
    (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1 / 2) (hpq : p < q)
    (ha : Estimates l r j l (1-p) p) (hb : Estimates l r j l (1-q) q)
    (hc : Estimates l r j r (1-p) p) (hd : Estimates l r j r (1-q) q) :
    Covers l r p q := by
  intro s K a hm hs ht hp hq
  obtain ⟨α,β,hα,hβ,he,hw⟩ := weights (M := 1) (a := s) hlr
    (by simpa using hs) (by simpa using ht)
  have h := horizontal (column ha hb hpq hm hp hq) (column hc hd hpq hm hp hq) hα hβ he
  rw [hw] at h
  exact ⟨l,r,j,h0,hs,ht,h1,h⟩

theorem cut_s {l r p q m : ℝ} (ha : Covers l m p q) (hb : Covers m r p q) :
    Covers l r p q := by
  intro s K a hm hs ht hp hq
  rcases le_total s m with e|e
  · exact ha s K a hm hs e hp hq
  · exact hb s K a hm e ht hp hq

theorem cut_axis {l r p q m : ℝ} (ha : Covers l r p m) (hb : Covers l r m q) :
    Covers l r p q := by
  intro s K a hm hs ht hp hq
  rcases le_total a (m*(K+a)) with e|e
  · exact ha s K a hm hs ht hp e
  · exact hb s K a hm hs ht e hq

end

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
