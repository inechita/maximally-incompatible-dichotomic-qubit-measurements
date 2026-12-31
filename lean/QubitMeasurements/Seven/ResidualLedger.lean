import QubitMeasurements.Seven.FifteenEndpoint

/-!
# Reconcile the supplied records with the optimizer proofs

The rank and sign arguments remove empty fibers. The subsequent strict
comparisons exclude maximizers only, and some compare with R 7 itself.
No exhaustion of the lower chambers is used here.
-/

namespace QubitSettings.Seven.Census.Deletion.Ledger

open Thirteen
open Transport (mask Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Address" => ((ℕ × ℕ) × ℕ)

def geometry13 : List Address :=
  [((13,6),15036883175),
   ((13,13),16106430695),
   ((13,19),16240368907),
   ((13,35),27413992263),
   ((13,50),60132840471),
   ((13,59),77544310611),
   ((13,65),82913460293),
   ((13,66),85933830679),
   ((13,67),86069218871),
   ((13,81),120712859669),
   ((13,108),214816396311),
   ((13,121),274912391767),
   ((13,133),335326363911),
   ((13,157),489743847699),
   ((13,219),1391605187047),
   ((13,266),4398050319643),
   ((13,280),5239879106983),
   ((13,283),5497565750069),
   ((13,289),5566281419539),
   ((13,316),17738282963991),
   ((13,318),18279398445115),
   ((13,411),175933671902727),
   ((13,432),246780231221331),
   ((13,447),281526533206229),
   ((13,505),563164752135507),
   ((13,509),563499726226663),
   ((13,519),598271764952323),
   ((13,538),1125927020142647),
   ((13,570),1688849860751955),
   ((13,601),2674055228534835),
   ((13,611),3940679738733139),
   ((13,675),18014422140199655),
   ((13,689),18031990697439771),
   ((13,782),54113564277739847),
   ((13,812),72413840100442343),
   ((13,880),360289091180298983),
   ((13,946),721561145747439835),
   ((13,980),1172061803025076763),
   ((13,1006),2305879293645161223),
   ((13,1017),2306441220983750679),
   ((13,1057),2882875533871415319),
   ((13,1064),2891313237104528919),
   ((13,1192),5189281526861529111),
   ((13,1194),5189343125416181783),
   ((13,1226),5765105601801686281),
   ((13,1251),6917529029554929735),
   ((13,1298),8088464931077292103),
   ((13,1344),9800967508780394539)]

def done13 : List ℕ :=
  [15036883175,
   16106430695,
   16240368907,
   27413992263,
   60132840471,
   85933830679,
   120712859669,
   214816396311,
   274912391767,
   335326363911,
   489743847699,
   4398050319643,
   5239879106983,
   5566281419539,
   17738282963991,
   175933671902727,
   246780231221331,
   1125927020142647,
   2674055228534835,
   18014422140199655,
   18031990697439771,
   54113564277739847,
   72413840100442343,
   1172061803025076763,
   5765105601801686281,
   8088464931077292103]

def pending13 : List Address :=
  [((13,59),77544310611),
   ((13,65),82913460293),
   ((13,67),86069218871),
   ((13,219),1391605187047),
   ((13,283),5497565750069),
   ((13,318),18279398445115),
   ((13,447),281526533206229),
   ((13,505),563164752135507),
   ((13,509),563499726226663),
   ((13,519),598271764952323),
   ((13,570),1688849860751955),
   ((13,611),3940679738733139),
   ((13,880),360289091180298983),
   ((13,946),721561145747439835),
   ((13,1006),2305879293645161223),
   ((13,1017),2306441220983750679),
   ((13,1057),2882875533871415319),
   ((13,1064),2891313237104528919),
   ((13,1192),5189281526861529111),
   ((13,1194),5189343125416181783),
   ((13,1251),6917529029554929735),
   ((13,1344),9800967508780394539)]

def pending14 : List Address :=
  [((14,0),16110624999),
   ((14,4),27682427719),
   ((14,31),360811737623),
   ((14,44),940648829187),
   ((14,52),1391613445095),
   ((14,74),15698108743763),
   ((14,188),1171236074090725899),
   ((14,196),2342471048669036807),
   ((14,206),2884557820483613207),
   ((14,231),5478633404872266775)]

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem checked_geometry :
    Cycles.retained.map (fun q => (q.1,q.2.1)) = geometry13 := by decide +kernel

theorem counts :
    geometry13.length = 48 ∧ (geometry13.map Prod.snd).Nodup ∧
    done13.length = 26 ∧ done13.Nodup ∧
    pending13.length = 22 ∧ (pending13.map Prod.snd).Nodup ∧
    pending14.length = 10 ∧ (pending14.map Prod.snd).Nodup := by decide +kernel

theorem remaining13 :
    geometry13.filter (fun q => !done13.contains q.2) = pending13 := by decide +kernel

theorem remaining14 :
    Fourteen.Perpendicular.remaining.filter
      (fun k => !MarkedPair.higher.contains k) = pending14.map Prod.snd := by decide +kernel

theorem strict13 {k : ℕ} (hk : k ∈ done13) (σ : Equiv.Perm (Fin 7))
    (d : Fin 7 → ℤˣ) {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ d (unpack k))) : normSum x < R 7 := by
  simp only [done13,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A4.Boxes.strict σ d hc he
  · exact SixContacts.strict13 σ d hc he
  · exact SixContacts.strict19 σ d hc he
  · exact Doubled.strict35 σ d hc he
  · exact (Omissions.strict50 σ d hc he).2
  · exact SharedAxis.exclude66 σ d hc he
  · exact AcuteFrame.exclude0081 σ d hc he
  · exact ThirdPole.exclude108 σ d hc he
  · exact Single.strict121 σ d hc he
  · exact SplitFrame.exclude0133 σ d hc he
  · exact CrossPair.exclude157 σ d hc he
  · exact Single.strict266 σ d hc he
  · exact Doubled.strict280 σ d hc he
  · exact SharedPair.exclude0289 σ d hc he
  · exact SplitPair.exclude316 σ d hc he
  · exact (Omissions.Opposite.strict411 σ d hc he).2
  · exact Twin.strict432 σ d hc he
  · exact TriplePair.exclude538 σ d hc he
  · exact SixContacts.strict601 σ d hc he
  · exact TriplePair.exclude675 σ d hc he
  · exact AxialPair.exclude689 σ d hc he
  · exact TiltedPair.exclude782 σ d hc he
  · exact MarkedPair.exclude0812 σ d hc he
  · exact OffsetPair.exclude980 σ d hc he
  · exact BridgePair.exclude1226 σ d hc he
  · exact CornerPair.exclude1298 σ d hc he

theorem optimizer13 {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (hl : normSum x = R 7) (he : Exact x (mask σ d (unpack k))) (hn : (unpack k).card = 13) :
    k ∈ pending13.map Prod.snd := by
  have hm := ((Zeros.exact_pending k σ d hc).mp ⟨hk,hn,he⟩).1
  rw [← Zeros.pending_keys,Zeros.retained_keys] at hm
  have hg : k ∈ geometry13.map Prod.snd := by
    rw [← checked_geometry,List.map_map]
    exact List.mem_toFinset.mp hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
  have hd : q.2 ∉ done13 := fun h => (strict13 h σ d hc he).ne hl
  rw [← remaining13]
  exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simpa using hd⟩,rfl⟩

theorem optimizer14 {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (hl : normSum x = R 7) (he : Exact x (mask σ d (unpack k))) (hn : (unpack k).card = 14) :
    k ∈ pending14.map Prod.snd := by
  have hm := Fourteen.Perpendicular.only_remaining hk σ d hc he hn
  have hd : k ∉ MarkedPair.higher := fun h =>
    ((MarkedPair.strict_higher σ d h hc he).trans_le benchmark_le_R).ne hl
  rw [← remaining14]
  exact List.mem_filter.mpr ⟨hm,by simpa using hd⟩

end QubitSettings.Seven.Census.Deletion.Ledger
