import QubitMeasurements.Seven.SplitGramShadow

/-! Eliminate all four heights at once. The two identities use the same inverse squared axis lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def pairedSide (X Y J K V U p q : ℝ) :=
  (X + p*X*(X+J) - q*V*(U+K)) * (Y + p*Y*(Y+J) - q*U*(V+K))

def crossSide (X Y J K V U p q : ℝ) :=
  (J + p*(X+J)*(Y+J) + q*V*U) * (K + p*X*Y + q*(U+K)*(V+K))

def margin (X Y J K p : ℝ) := (X*Y-J*K)*(1+p*(X+Y+J))-p*K*X*Y

def charge (X Y J K V U p : ℝ) :=
  X*U*(V+K) + Y*V*(U+K) + J*(U+K)*(V+K) + K*V*U +
    p*((X+J)*(V+K)+Y*V)*((Y+J)*(U+K)+X*U)

theorem cancel_heights (X Y J K V U p q : ℝ) :
    pairedSide X Y J K V U p q = crossSide X Y J K V U p q ↔
    margin X Y J K p = q * charge X Y J K V U p := by
  have eq : pairedSide X Y J K V U p q - crossSide X Y J K V U p q =
      margin X Y J K p - q * charge X Y J K V U p := by
    unfold pairedSide crossSide margin charge
    ring
  exact ⟨fun he => sub_eq_zero.mp (eq.symm.trans (sub_eq_zero.mpr he)),
    fun he => sub_eq_zero.mp (eq.trans (sub_eq_zero.mpr he))⟩

structure Joint (X Y J K V U p q : ℝ) : Prop where
  first : margin X Y J K p = q * charge X Y J K V U p
  second : margin V U K J q = p * charge V U K J Y X q

theorem Expansion.joint_eq (h : Expansion x w) :
    Joint (left w) (right w) (gap w) (loss w) (west w) (east w) (invZ x) (invG x) := by
  obtain ⟨h₁,h₂⟩ := h.joint
  have e := h.entries
  obtain ⟨a,b,c,d⟩ := e.chord
  obtain ⟨f,g,k,l⟩ := e.last
  simp only [shadow,a,b,c,d,f,g,k,l,e.g23,e.g24,e.g25,e.g34,e.g35,e.g45] at h₁ h₂
  constructor
  · apply (cancel_heights ..).mp
    unfold pairedSide crossSide
    simp only [left,right,gap,loss,west,east] at h₁ ⊢
    linarith only [h₁]
  · apply (cancel_heights ..).mp
    unfold pairedSide crossSide
    simp only [left,right,gap,loss,west,east] at h₂ ⊢
    linarith only [h₂]

theorem charge_pos {X Y J K V U p : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hj : 0 < J) (hk : 0 < K)
    (hv : 0 < V) (hu : 0 < U) (hp : 0 < p) : 0 < charge X Y J K V U p := by
  unfold charge
  positivity

theorem Joint.recover {X Y J K V U p q : ℝ} (h : Joint X Y J K V U p q)
    (hx : 0 < X) (hy : 0 < Y) (hj : 0 < J) (hk : 0 < K)
    (hv : 0 < V) (hu : 0 < U) (hp : 0 < p) (hq : 0 < q) :
    q = margin X Y J K p / charge X Y J K V U p ∧
    p = margin V U K J q / charge V U K J Y X q :=
  ⟨(eq_div_iff (charge_pos hx hy hj hk hv hu hp).ne').mpr h.first.symm,
    (eq_div_iff (charge_pos hv hu hk hj hy hx hq).ne').mpr h.second.symm⟩

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
