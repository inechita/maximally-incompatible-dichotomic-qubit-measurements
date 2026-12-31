import QubitMeasurements.Seven.MarkedClosedBound

/-!
# The marked closed face in the supplied coordinates

The same thirteen tight words occur with two additional contacts at
(15,21), and with one extra contact at (14,19) and (14,123).
The tests compare complete masks. A change of coordinates acts on
the tuple as well as the contact set.
-/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

open SixContacts (Place AtMax)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64

def higher : List ℕ := [5478633404872283159,169384875313,845524451021253]

def move21 : Place :=
  ⟨⟨![4,0,2,1,5,3,6],![1,3,2,5,0,4,6],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![-1,1,1,1,1,1,-1]⟩

def move19 : Place :=
  ⟨⟨![5,0,1,3,2,4,6],![1,2,4,3,5,0,6],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![-1,1,1,-1,-1,-1,-1]⟩

def move123 : Place :=
  ⟨⟨![4,5,1,0,6,2,3],![3,2,5,6,0,1,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![1,-1,1,1,1,1,-1]⟩

set_option maxHeartbeats 8000000 in
theorem lift_higher {k : ℕ} (hk : k ∈ higher) :
    ∃ (p : Place) (S : Finset W), local0812 ⊆ S ∧ S.card ≤ 15 ∧
      Transport.mask p.σ p.d S = unpack k := by
  simp only [higher,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact ⟨move21,insert 3 (insert 50 local0812),by decide +kernel⟩
  · exact ⟨move19,insert 50 local0812,by decide +kernel⟩
  · exact ⟨move123,insert 3 local0812,by decide +kernel⟩

variable {k : ℕ} {x : Fin 7 → V} (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem strict_higher (hk : k ∈ higher) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    normSum x < benchmark := by
  obtain ⟨p,S,ht,hn,hp⟩ := lift_higher hk
  let y := Transport.switch p.σ p.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related p.σ p.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y S := by
    unfold y
    rwa [Transport.exact_switch_iff,hp,Transport.exact_switch_iff]
  have hc' : maxSignedSum y ≤ 1 := (h₁.cap.trans h₂.cap).trans_le hc
  exact (h₁.length.trans h₂.length).symm.trans_lt (strict_of_subset hc' hy ht hn)

theorem strict_higher_ratio (hk : k ∈ higher) (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack k))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (strict_higher σ d hk hc ht)

end QubitSettings.Seven.Census.Thirteen.MarkedPair
