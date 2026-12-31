import QubitMeasurements.Seven.EightEndpoint
import QubitMeasurements.Seven.NineCover
import QubitMeasurements.Seven.NineGroupsCase509
import QubitMeasurements.Seven.NineGroupsCase519
import QubitMeasurements.Seven.NineGroupsCase1006
import QubitMeasurements.Seven.NineScoreCases
import QubitMeasurements.Seven.NineExtraCases

/-!
# Nine deletions and the remaining comparisons

Separate empty geometric fibres, strict comparisons with the optimum,
and the thirteen new strict comparisons with the cube score. The latter use
the original mask in both normalizations. A residual comparison on
thirteen contacts now needs only the literal canonical masks.
-/

namespace QubitSettings.Seven.Census.Deletion.Nine

open ContactRank (Passes contacts exact_contacts)
open Transport (Exact mask)
open Thirteen
open SixContacts (AtMax)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64
variable {x : Fin 7 → V} {S : Finset W}

def done : List ℕ :=
  [281526533206229,
   563164752135507,
   563499726226663,
   598271764952323,
   360289091180298983,
   721561145747439835,
   2305879293645161223,
   2306441220983750679,
   2882875533871415319,
   2891313237104528919,
   5189281526861529111,
   5189343125416181783,
   9800967508780394539]

def pending : List ((ℕ × ℕ) × ℕ) :=
  [((13,59),77544310611),
   ((13,65),82913460293),
   ((13,67),86069218871),
   ((13,219),1391605187047),
   ((13,283),5497565750069),
   ((13,318),18279398445115),
   ((13,570),1688849860751955),
   ((13,611),3940679738733139),
   ((13,1251),6917529029554929735)]

theorem ledger :
    Ledger.pending13.filter (fun q => !done.contains q.2) = pending := by decide +kernel

theorem counts :
    done.length = 13 ∧ done.Nodup ∧
    (∀ k ∈ done, k ∈ Ledger.pending13.map Prod.snd) ∧
    pending.length = 9 ∧ (pending.map Prod.snd).Nodup ∧
    (∀ k ∈ pending.map Prod.snd, (unpack k).card = 13) := by decide +kernel

theorem strict {k : ℕ} (hk : k ∈ done) (σ : Equiv.Perm (Fin 7))
    (d : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ d (unpack k))) : normSum x < benchmark := by
  simp only [done,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact NineExtra.benchmark447 σ d hc he
  · exact NineExtra.benchmark505 σ d hc he
  · exact NineGroups.benchmark509 σ d hc he
  · exact NineGroups.benchmark519 σ d hc he
  · exact NineExtra.benchmark880 σ d hc he
  · exact NineExtra.benchmark946 σ d hc he
  · exact NineGroups.benchmark1006 σ d hc he
  · exact NineScore.benchmark1017 σ d hc he
  · exact NineScore.benchmark1057 σ d hc he
  · exact NineScore.benchmark1064 σ d hc he
  · exact NineScore.benchmark1192 σ d hc he
  · exact NineScore.benchmark1194 σ d hc he
  · exact NineExtra.benchmark1344 σ d hc he

theorem strict_ratio {k : ℕ} (hk : k ∈ done) (σ : Equiv.Perm (Fin 7))
    (d : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (mask σ d (unpack k))) : normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (strict hk σ d hc ht)

theorem split_key {k : ℕ} (h : k ∈ Ledger.pending13.map Prod.snd) :
    k ∈ done ∨ k ∈ pending.map Prod.snd := by
  by_cases hd : k ∈ done
  · exact .inl hd
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  rw [← ledger]
  exact .inr (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simpa using hd⟩,rfl⟩)

/-- The geometric filter alone retains forty-eight keys above the six-setting value. -/
theorem geometry (hc : maxSignedSum x ≤ 1) (hg : R 6 < normSum x)
    (he : Exact x S) (hn : S.card = 13) :
    ∃ k ∈ Ledger.geometry13.map Prod.snd, Orbit k S := by
  obtain ⟨k,hk,σ,d,hs⟩ := membership hc hg he hn
  have ex : Exact x (mask σ d (unpack k)) := by rwa [hs]
  have ho : Orbit k S := ⟨σ,d,hs⟩
  have hm := ((Zeros.exact_pending k σ d hc).mp
    ⟨hk,(orbit_card ho).symm.trans hn,ex⟩).1
  rw [← Zeros.pending_keys,Zeros.retained_keys] at hm
  refine ⟨k,?_,ho⟩
  rw [← Ledger.checked_geometry,List.map_map]
  exact List.mem_toFinset.mp hm

theorem optimizer (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (he : Exact x S) (hn : S.card = 13) :
    ∃ k ∈ pending.map Prod.snd, Orbit k S := by
  obtain ⟨k,hk,σ,d,hs⟩ := membership hc (deletion_gap.trans_eq hl.symm) he hn
  have ho : Orbit k S := ⟨σ,d,hs⟩
  have ex : Exact x (mask σ d (unpack k)) := by rwa [hs]
  rcases split_key (Ledger.optimizer13 hk σ d hc hl ex ((orbit_card ho).symm.trans hn)) with h|h
  · exact ((strict h σ d hc ex).not_ge (benchmark_le_R.trans_eq hl.symm)).elim
  exact ⟨k,h,ho⟩

theorem dichotomy (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 13) :
    normSum x < R 7 ∨ ∃ k ∈ pending.map Prod.snd, Orbit k S := by
  rcases lt_or_eq_of_le ((isGreatest_R 7).2 ⟨x,hc,rfl⟩ : normSum x ≤ R 7) with h|h
  · exact .inl h
  exact .inr (optimizer hc h he hn)

theorem dichotomy_ratio (hx : x ≠ 0) (he : AtMax x S) (hn : S.card = 13) :
    normSum x / maxSignedSum x < R 7 ∨ ∃ k ∈ pending.map Prod.snd, Orbit k S := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  rw [← hl]
  exact dichotomy hc ht hn

/-- Unresolved twelve-contact chamber comparisons. -/
def Twelve (p : ℝ → Prop) : Prop :=
  ∀ (a : Fin 11) (m : ℕ), m < 2^22 → Passes (kept a m) → (kept a m).card = 12 →
    ∀ y : Fin 7 → V, maxSignedSum y = 1 → Exact y (kept a m) → p (normSum y)

/-- A canonical mask suffices, with the entire tied contact set fixed. -/
def Canonical (p : ℝ → Prop) (k : ℕ) : Prop :=
  ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → Exact y (unpack k) → p (normSum y)

def Remaining (p : ℝ → Prop) : Prop :=
  Twelve p ∧ ∀ k ∈ pending.map Prod.snd, Canonical p k

theorem signed {p : ℝ → Prop} {k : ℕ} (h : Canonical p k)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ d (unpack k))) : p (normSum x) := by
  have hr := Transport.switch_related σ d x
  rw [← hr.length]
  exact h _ (hr.cap.trans_le hc) ((Transport.exact_switch_iff _ _ _ _).mpr he)

theorem signed_ratio {p : ℝ → Prop} {k : ℕ} (h : Canonical p k)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (mask σ d (unpack k))) : p (normSum x / maxSignedSum x) := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  rw [← hl]
  exact signed h σ d hc ht

theorem reduce {p : ℝ → Prop} (hp : ∀ r, r < benchmark → p r) (h : Remaining p) :
    Eight.Remaining p := by
  intro a m hl _ ho x hc he
  rcases ho with hn | ⟨hn,hu | ⟨k,hk,σ,d,hs⟩⟩
  · exact h.1 a m hl.1 hl.2.1 hn x hc he
  · exact (hu (listed a m hl.2.1 hn)).elim
  · rw [← hs] at he
    rcases split_key hk with hd|hr
    · exact hp _ (strict hd σ d hc.le he)
    exact signed (h.2 k hr) σ d hc.le he

theorem restrict {p : ℝ → Prop}
    (h : ∀ (y : Fin 7 → V) (T : Finset W), maxSignedSum y ≤ 1 → Exact y T →
      12 ≤ T.card → T.card ≤ 13 → p (normSum y)) : Remaining p := by
  constructor
  · intro a m _ _ hn y hc he
    exact h y _ hc.le he hn.ge (by omega)
  · intro k hk y hc he
    have hn := counts.2.2.2.2.2 k hk
    exact h y _ hc he (by omega) hn.le

theorem value_iff : R 7 = 4 / 3 + 1 / √3 ↔ Remaining (· ≤ benchmark) := by
  refine ⟨fun h => restrict ?_,fun h => Eight.value_iff.mpr (reduce (fun _ hu => hu.le) h)⟩
  intro y _ hc _ _ _
  have ht : normSum y ≤ R 7 := (isGreatest_R 7).2 ⟨y,hc,rfl⟩
  exact ht.trans_eq (h.trans benchmark_eq.symm)

theorem strict_iff : StrictMiddle ↔ Remaining (· < benchmark) := by
  refine ⟨fun h => restrict ?_,fun h => Eight.strict_iff.mpr (reduce (fun _ hu => hu) h)⟩
  intro y T hc he lo hi
  have hb := (classification_iff_strict.mpr h).1.trans benchmark_eq.symm
  have ht : normSum y ≤ R 7 := (isGreatest_R 7).2 ⟨y,hc,rfl⟩
  refine lt_of_le_of_ne (ht.trans_eq hb) fun e => ?_
  have hh : contacts y = T :=
    Finset.ext fun t => (exact_contacts y t).symm.trans (he t)
  have hh' := large_of_twelve h hc (e.trans hb.symm) (by rwa [hh])
  rw [hh] at hh'
  omega

theorem classification_iff :
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → (normSum y = R 7 ↔ Rotated y witness)) ↔
      Remaining (· < benchmark) :=
  classification_iff_strict.trans strict_iff

theorem gamma_iff : Physical.gamma = 3 / (4 + √3) ↔ Remaining (· ≤ benchmark) :=
  Physical.gamma_iff_value.trans value_iff

theorem gamma_and_unique_iff :
    (Physical.gamma = 3 / (4 + √3) ∧
      ∀ E : Physical.Effects, Physical.Valid E →
        (Physical.visibility E = Physical.gamma ↔ Physical.CubeLines E)) ↔
      Remaining (· < benchmark) :=
  Physical.threshold_and_unique_iff.trans strict_iff

end QubitSettings.Seven.Census.Deletion.Nine
