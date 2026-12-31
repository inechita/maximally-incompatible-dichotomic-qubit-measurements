import QubitMeasurements.Seven.TenDispChord

/-! A two-way optimizer test at all seven marked masks. Every reduction
keeps the exact contact set and includes equality at each active flip. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement

local notation "V" => EuclideanSpace ℝ (Fin 3)
open Transport (mask Exact switch)
open Thirteen.SixContacts (Place AtMax)
set_option maxHeartbeats 2200000

structure Site where
  key : ℕ
  S : Finset (Fin 64)
  place : Place
  i : Fin 7
  j : Fin 7
  k : Fin 7
  p : Fin 64
  q : Fin 64
  binding : mask place.σ place.d S = unpack key
  marked : Mark S i j k p q

def site515 : Site :=
  ⟨687212596539, S515, place515, 3, 4, 1, 52, 21, bind515, native515.1⟩

def site748 : Site :=
  ⟨3298542355795, S748, place748, 3, 4, 5, 7, 5, bind748, native748.1⟩

def site1324 : Site :=
  ⟨281483567815427, S1324, place1324, 3, 4, 5, 7, 21, bind1324, native1324.1⟩

def site1794 : Site :=
  ⟨4503617345234991, S1794, place1794, 0, 1, 4, 39, 32, bind1794, native1794.1⟩

def site2170 : Site :=
  ⟨36099715519091163, S2170, place2170, 0, 1, 4, 39, 32, bind2170, native2170.1⟩

def site2403 : Site :=
  ⟨72626050139423975, S2403, place2403, 3, 4, 5, 7, 21, bind2403, native2403.1⟩

def site2473 : Site :=
  ⟨144680337053650503, S2473, place2473, 3, 4, 1, 52, 21, bind2473, native2473.1⟩

def sites : List Site := [site515, site748, site1324, site1794, site2170, site2403, site2473]

theorem distinct : (sites.map Site.key).toFinset.card = 7 := by decide +kernel

def Model (d : Site) (x : Fin 7 → V) : Prop :=
  maxSignedSum x ≤ 1 ∧ Exact x d.S ∧ (∀ i, 0 < ‖x i‖) ∧
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ), Reduced x u d.S d.i d.j d.p d.q s ξ μ

variable {x : Fin 7 → V}

theorem transport (d : Site) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (unpack d.key)) (ho : normSum x = R 7) :
    Model d (switch d.place.σ d.place.d x) := by
  have ht := Transport.switch_related d.place.σ d.place.d x
  rw [← d.binding] at he
  have hm := (Transport.exact_switch_iff d.place.σ d.place.d x d.S).mpr he
  have hy := ht.cap.trans_le hc
  have hz := ht.length.trans ho
  have hp (r : Fin 7) := norm_pos_iff.mpr (nonzero_of_optimal hy hz r)
  exact ⟨hy,hm,hp,reduce hy hm hz hp d.marked⟩

theorem exclusion_iff (d : Site) :
    Nine.Canonical (· < R 7) d.key ↔
      ∀ y, Model d y → normSum y < R 7 := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := Transport.switch_surjective d.place.σ d.place.d y
    have ht := Transport.switch_related d.place.σ d.place.d x
    have he := (Transport.exact_switch_iff d.place.σ d.place.d x d.S).mp hy.2.1
    rw [d.binding] at he
    rw [ht.length]
    exact h x (ht.cap.symm.trans_le hy.1) he
  · intro h y hc he
    refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨y,hc,rfl⟩) fun ho => ?_
    exact (h _ (transport d hc he ho)).ne
      ((Transport.switch_related d.place.σ d.place.d y).length.trans ho)

def Tested (d : Site) (z : ℝ) : Prop :=
  z < R 7 ∨ ∃ y, Model d y ∧ normSum y = z

theorem tested (d : Site) : Nine.Canonical (Tested d) d.key := by
  intro y hc he
  rcases lt_or_eq_of_le ((isGreatest_R 7).2 ⟨y,hc,rfl⟩ : normSum y ≤ R 7) with h | h
  · exact .inl h
  · exact .inr ⟨_,transport d hc he h,(Transport.switch_related _ _ _).length⟩

theorem signed (d : Site) (σ : Equiv.Perm (Fin 7)) (e : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Exact x (mask σ e (unpack d.key))) :
    Tested d (normSum x) :=
  Nine.signed (tested d) σ e hc he

theorem ratio (d : Site) (σ : Equiv.Perm (Fin 7)) (e : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (mask σ e (unpack d.key))) :
    Tested d (normSum x / maxSignedSum x) :=
  Nine.signed_ratio (tested d) σ e hx he

end QubitSettings.Seven.Census.Deletion.Ten.Displacement
