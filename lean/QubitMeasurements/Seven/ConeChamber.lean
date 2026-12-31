import QubitMeasurements.Seven.ConeInteger
import QubitMeasurements.Seven.Omitted
import QubitMeasurements.Seven.ConeInterior

/-!
# Chamber cones in the coordinates of Appendix I

Instead of dropping the retained positions, keep all 64 slack coordinates.
The 22 samples determine the others, and retained samples are set to zero.
A chamber column at each omitted position initializes the orthant.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation

def chamberWords (a : Fin 11) : Finset Word := Finset.univ.image (tope a)

theorem chamberWords_eq (a : Fin 11) : chamberWords a = (template a).toFinset := by
  ext t
  simp only [chamberWords, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨k, rfl⟩
    rw [tope_eq]
    exact List.getElem_mem _
  · intro h
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp h
    refine ⟨⟨j, by simpa only [template_size] using hj⟩, ?_⟩
    rw [tope_eq]
    exact hjt

theorem tope_injective (a : Fin 11) : Function.Injective (tope a) := by
  intro i j h
  by_contra hn
  have he := on_chamber a i j
  rw [h, on_chamber, if_pos rfl, if_neg hn] at he
  exact one_ne_zero he

theorem chamber_card (a : Fin 11) : (chamberWords a).card = 22 := by
  rw [chamberWords, Finset.card_image_of_injective _ (tope_injective a)]
  simp

noncomputable def sectionSpace (a : Fin 11) (m : ℕ) : Space where
  carrier := {x | (∀ t, x t = ∑ k, (table a t k : ℝ) * x (tope a k)) ∧
    ∀ t ∈ retained a m, x t = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun t => ?_, fun t ht => by simp [hx' t ht, hy' t ht]⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hx t) (hy t)
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨fun t => ?_, fun t ht => by simp [hx' t ht]⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem mem_section {a : Fin 11} {m : ℕ} {x : Vec} :
    x ∈ sectionSpace a m ↔ (∀ t, x t = ∑ k, (table a t k : ℝ) * x (tope a k)) ∧
    ∀ t ∈ retained a m, x t = 0 := Iff.rfl

theorem section_iff {a : Fin 11} {m : ℕ} {x : Vec} :
    x ∈ sectionSpace a m ↔ (∃ c G, x = form c G) ∧ ∀ t ∈ retained a m, x t = 0 := by
  rw [mem_section]
  constructor
  · rintro ⟨h, hz⟩
    obtain ⟨G, he⟩ := extend_form a (fun k => x (tope a k))
    exact ⟨⟨0, G, (funext h).trans he⟩, hz⟩
  · rintro ⟨⟨c, G, rfl⟩, hz⟩
    exact ⟨fun t => congrFun (form_interpolation a c G) t, hz⟩

theorem chamber_separates (a : Fin 11) (m : ℕ) :
    Separates (sectionSpace a m) (chamberWords a) := by
  intro x hx h
  have hz (k : Fin 22) : x (tope a k) = 0 :=
    h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  funext t
  rw [(mem_section.mp hx).1 t]
  simp [hz]

def col (a : Fin 11) (k : Fin 22) : ZVec := fun t => table a t k

def start (a : Fin 11) (m : ℕ) : Finset ZVec :=
  (Finset.univ.filter fun k : Fin 22 => m.testBit k.val).image (col a)

theorem basis (a : Fin 11) (k j : Fin 22) :
    liftZ (col a k) (tope a j) = if j = k then 1 else 0 :=
  on_chamber a j k

theorem col_ray {a : Fin 11} {m : ℕ} {k : Fin 22} (hk : m.testBit k.val = true) :
    Ray (sectionSpace a m) (chamberWords a) (liftZ (col a k)) := by
  refine ⟨⟨mem_section.mpr ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro t
    simp [basis, mul_ite]
    rfl
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_retained.mp ht
    have hn : j ≠ k := fun h => by rw [h, hk] at hj; contradiction
    rw [basis, if_neg hn]
  · intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    rw [basis]
    split <;> simp
  · intro h
    have he := congrFun h (tope a k)
    simp [basis] at he
  · intro y hy ha
    have hz (j : Fin 22) (hn : j ≠ k) : y (tope a j) = 0 :=
      ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (by rw [basis, if_neg hn])
    refine ⟨y (tope a k), ?_⟩
    funext t
    rw [(mem_section.mp hy).1 t]
    rw [Finset.sum_eq_single k]
    · exact mul_comm _ _
    · exact fun j _ hj => by rw [hz j hj, mul_zero]
    · simp

theorem start_complete (a : Fin 11) (m : ℕ) :
    Complete (sectionSpace a m) (chamberWords a) (start a m) := by
  have hd := chamber_separates a m
  refine ⟨hd, ?_, ?_⟩
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact col_ray (Finset.mem_filter.mp hk).2
  · intro x hx
    obtain ⟨t, ht, hp⟩ := has_pos hd hx.1 hx.2.1
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    have hk : m.testBit k.val = true := by
      cases h : m.testBit k.val with
      | false => exact (hp.ne' ((mem_section.mp hx.1.1).2 _
          (mem_retained.mpr ⟨k, h, rfl⟩))).elim
      | true => rfl
    have hcol := col_ray (a := a) hk
    refine ⟨liftZ (col a k), Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)),
      hx.scale hd hcol.1 hcol.2.1 ?_⟩
    intro j hj hj0
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hj
    rw [basis, if_neg (fun h => by subst l; exact hp.ne' hj0)]

def order (a : Fin 11) : List Word := ((chamberWords a)ᶜ).sort

def rays (a : Fin 11) (m : ℕ) : Finset ZVec := run (chamberWords a) (start a m) (order a)

theorem complete (a : Fin 11) (m : ℕ) :
    Complete (sectionSpace a m) Finset.univ (rays a m) := by
  have h : chamberWords a ∪ (order a).toFinset = Finset.univ := by
    ext t
    simp [order]
  have hc := (start_complete a m).run (order a)
  rw [h] at hc
  exact hc

end QubitSettings.Seven.Census.Cone
