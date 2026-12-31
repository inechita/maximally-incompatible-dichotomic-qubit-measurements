import QubitMeasurements.Seven.TenJoint903Ops06

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector904 : Fin 16 → Fin 99 := ![0,93,1,61,40,82,32,18,7,8,10,11,12,13,14,76]

theorem node904 : Proves ledger selector904 := by
  refine divide (g := {0,9,2,3}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node900 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node901 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node902 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node903 (by decide +kernel)

def selector905 : Fin 16 → Fin 99 := ![22,93,1,82,40,17,32,18,7,8,10,11,12,13,14,76]

def test905 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node905 : Proves ledger selector905 :=
  PaidTree.accepted (P := test905) (by decide +kernel)

def selector906 : Fin 16 → Fin 99 := ![0,93,1,82,40,17,32,18,7,8,22,11,12,13,14,76]

def test906 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node906 : Proves ledger selector906 :=
  PaidTree.accepted (P := test906) (by decide +kernel)

def selector907 : Fin 16 → Fin 99 := ![0,93,1,82,40,17,32,18,7,22,10,11,12,13,14,76]

def test907 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node907 : Proves ledger selector907 :=
  PaidTree.accepted (P := test907) (by decide +kernel)

def selector908 : Fin 16 → Fin 99 := ![0,93,22,82,40,17,32,18,7,8,10,11,12,13,14,76]

def test908 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node908 : Proves ledger selector908 :=
  PaidTree.accepted (P := test908) (by decide +kernel)

def selector909 : Fin 16 → Fin 99 := ![0,93,1,82,40,22,32,18,7,8,10,11,12,13,14,76]

def test909 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node909 : Proves ledger selector909 :=
  PaidTree.accepted (P := test909) (by decide +kernel)

def selector910 : Fin 16 → Fin 99 := ![0,93,1,82,40,17,32,18,7,8,10,11,12,13,14,76]

theorem node910 : Proves ledger selector910 := by
  refine divide (g := {0,10,9,2,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node905 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node906 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node907 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node908 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node909 (by decide +kernel)

def selector911 : Fin 16 → Fin 99 := ![0,93,1,61,82,17,32,18,7,8,10,11,12,13,14,76]

def test911 : PaidTree.Plan ledger 16 :=
  (.endCut face346)

theorem node911 : Proves ledger selector911 :=
  PaidTree.accepted (P := test911) (by decide +kernel)

def selector912 : Fin 16 → Fin 99 := ![0,93,1,61,40,17,32,18,82,8,10,11,12,13,14,76]

def test912 : PaidTree.Plan ledger 16 :=
  (.fork r17 2 13 (.endCut face285) (.endCut face104))

theorem node912 : Proves ledger selector912 :=
  PaidTree.accepted (P := test912) (by decide +kernel)

def selector913 : Fin 16 → Fin 99 := ![0,93,1,61,40,17,32,18,7,8,10,11,12,13,14,76]

theorem node913 : Proves ledger selector913 := by
  refine divide (g := {0,9,2,10,5,3,4,8}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 82) node896 (by decide +kernel)
  · exact take_child (i := 9) (t := 82) node897 (by decide +kernel)
  · exact take_child (i := 2) (t := 82) node898 (by decide +kernel)
  · exact take_child (i := 10) (t := 82) node899 (by decide +kernel)
  · exact take_child (i := 5) (t := 82) node904 (by decide +kernel)
  · exact take_child (i := 3) (t := 82) node910 (by decide +kernel)
  · exact take_child (i := 4) (t := 82) node911 (by decide +kernel)
  · exact take_child (i := 8) (t := 82) node912 (by decide +kernel)

def selector914 : Fin 16 → Fin 99 := ![0,70,22,61,3,17,40,18,7,8,10,11,12,13,14,66]

def test914 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node914 : Proves ledger selector914 :=
  PaidTree.accepted (P := test914) (by decide +kernel)

def selector915 : Fin 16 → Fin 99 := ![87,70,1,61,3,17,40,18,7,8,22,11,12,13,14,66]

def test915 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node915 : Proves ledger selector915 :=
  PaidTree.accepted (P := test915) (by decide +kernel)

def selector916 : Fin 16 → Fin 99 := ![0,70,87,61,3,17,40,18,7,8,22,11,12,13,14,66]

def test916 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node916 : Proves ledger selector916 :=
  PaidTree.accepted (P := test916) (by decide +kernel)

def selector917 : Fin 16 → Fin 99 := ![0,70,1,87,3,17,40,18,7,8,22,11,12,13,14,66]

def test917 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node917 : Proves ledger selector917 :=
  PaidTree.accepted (P := test917) (by decide +kernel)

def selector918 : Fin 16 → Fin 99 := ![0,70,1,61,3,17,40,18,7,87,22,11,12,13,14,66]

def test918 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node918 : Proves ledger selector918 :=
  PaidTree.accepted (P := test918) (by decide +kernel)

def selector919 : Fin 16 → Fin 99 := ![0,70,1,61,87,17,40,18,7,8,22,11,12,13,14,66]

def test919 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node919 : Proves ledger selector919 :=
  PaidTree.accepted (P := test919) (by decide +kernel)

def selector920 : Fin 16 → Fin 99 := ![0,70,1,61,3,17,40,18,87,8,22,11,12,13,14,66]

def test920 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node920 : Proves ledger selector920 :=
  PaidTree.accepted (P := test920) (by decide +kernel)

def selector921 : Fin 16 → Fin 99 := ![0,70,1,61,3,17,40,18,7,8,22,11,12,13,14,66]

theorem node921 : Proves ledger selector921 := by
  refine divide (g := {0,2,3,9,4,8}) (t := 87) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 87) node915 (by decide +kernel)
  · exact take_child (i := 2) (t := 87) node916 (by decide +kernel)
  · exact take_child (i := 3) (t := 87) node917 (by decide +kernel)
  · exact take_child (i := 9) (t := 87) node918 (by decide +kernel)
  · exact take_child (i := 4) (t := 87) node919 (by decide +kernel)
  · exact take_child (i := 8) (t := 87) node920 (by decide +kernel)

def selector922 : Fin 16 → Fin 99 := ![0,70,1,61,3,17,40,18,7,22,10,11,12,13,14,66]

def test922 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node922 : Proves ledger selector922 :=
  PaidTree.accepted (P := test922) (by decide +kernel)

def selector923 : Fin 16 → Fin 99 := ![22,70,1,61,3,17,40,18,7,8,10,11,12,13,14,66]

def test923 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node923 : Proves ledger selector923 :=
  PaidTree.accepted (P := test923) (by decide +kernel)

def selector924 : Fin 16 → Fin 99 := ![86,70,1,61,3,22,40,18,7,8,10,11,12,13,14,66]

def test924 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node924 : Proves ledger selector924 :=
  PaidTree.accepted (P := test924) (by decide +kernel)

def selector925 : Fin 16 → Fin 99 := ![0,70,1,86,3,22,40,18,7,8,10,11,12,13,14,66]

def test925 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node925 : Proves ledger selector925 :=
  PaidTree.accepted (P := test925) (by decide +kernel)

def selector926 : Fin 16 → Fin 99 := ![0,70,86,61,3,22,40,18,7,8,10,11,12,13,14,66]

def test926 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node926 : Proves ledger selector926 :=
  PaidTree.accepted (P := test926) (by decide +kernel)

def selector927 : Fin 16 → Fin 99 := ![0,70,1,61,3,22,40,18,7,86,10,11,12,13,14,66]

def test927 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node927 : Proves ledger selector927 :=
  PaidTree.accepted (P := test927) (by decide +kernel)

def selector928 : Fin 16 → Fin 99 := ![0,70,1,61,3,22,40,18,86,8,10,11,12,13,14,66]

def test928 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node928 : Proves ledger selector928 :=
  PaidTree.accepted (P := test928) (by decide +kernel)

def selector929 : Fin 16 → Fin 99 := ![0,70,1,61,3,22,40,18,7,8,10,11,12,13,14,66]

theorem node929 : Proves ledger selector929 := by
  refine divide (g := {0,3,2,9,8}) (t := 86) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 86) node924 (by decide +kernel)
  · exact take_child (i := 3) (t := 86) node925 (by decide +kernel)
  · exact take_child (i := 2) (t := 86) node926 (by decide +kernel)
  · exact take_child (i := 9) (t := 86) node927 (by decide +kernel)
  · exact take_child (i := 8) (t := 86) node928 (by decide +kernel)

def selector930 : Fin 16 → Fin 99 := ![0,70,1,61,3,17,40,18,7,8,10,11,12,13,14,66]

theorem node930 : Proves ledger selector930 := by
  refine divide (g := {2,10,9,0,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 22) node914 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node921 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node922 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node923 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node929 (by decide +kernel)

def selector931 : Fin 16 → Fin 99 := ![90,51,1,61,40,17,32,18,7,8,10,11,12,13,14,70]

def test931 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node931 : Proves ledger selector931 :=
  PaidTree.accepted (P := test931) (by decide +kernel)

def selector932 : Fin 16 → Fin 99 := ![0,51,1,22,40,17,32,18,7,8,90,11,12,13,14,70]

def test932 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node932 : Proves ledger selector932 :=
  PaidTree.accepted (P := test932) (by decide +kernel)

def selector933 : Fin 16 → Fin 99 := ![22,51,1,61,40,17,32,18,7,8,90,11,12,13,14,70]

def test933 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node933 : Proves ledger selector933 :=
  PaidTree.accepted (P := test933) (by decide +kernel)

def selector934 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,32,18,7,22,90,11,12,13,14,70]

def test934 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node934 : Proves ledger selector934 :=
  PaidTree.accepted (P := test934) (by decide +kernel)

def selector935 : Fin 16 → Fin 99 := ![0,51,22,61,40,17,32,18,7,8,90,11,12,13,14,70]

def test935 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node935 : Proves ledger selector935 :=
  PaidTree.accepted (P := test935) (by decide +kernel)

def selector936 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,32,18,7,8,90,11,12,13,14,70]

theorem node936 : Proves ledger selector936 := by
  refine divide (g := {3,0,9,2}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 22) node932 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node933 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node934 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node935 (by decide +kernel)

def selector937 : Fin 16 → Fin 99 := ![0,51,90,61,40,17,32,18,7,8,10,11,12,13,14,70]

def test937 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node937 : Proves ledger selector937 :=
  PaidTree.accepted (P := test937) (by decide +kernel)

def selector938 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,32,18,7,90,10,11,12,13,14,70]

def test938 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node938 : Proves ledger selector938 :=
  PaidTree.accepted (P := test938) (by decide +kernel)

def selector939 : Fin 16 → Fin 99 := ![22,51,1,61,40,17,90,18,7,8,10,11,12,13,14,70]

def test939 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node939 : Proves ledger selector939 :=
  PaidTree.accepted (P := test939) (by decide +kernel)

def selector940 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,90,18,7,22,10,11,12,13,14,70]

def test940 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node940 : Proves ledger selector940 :=
  PaidTree.accepted (P := test940) (by decide +kernel)

def selector941 : Fin 16 → Fin 99 := ![0,51,22,61,40,17,90,18,7,8,10,11,12,13,14,70]

def test941 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node941 : Proves ledger selector941 :=
  PaidTree.accepted (P := test941) (by decide +kernel)

def selector942 : Fin 16 → Fin 99 := ![0,51,1,89,40,17,90,18,7,8,22,11,12,13,14,70]

def test942 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node942 : Proves ledger selector942 :=
  PaidTree.accepted (P := test942) (by decide +kernel)

def selector943 : Fin 16 → Fin 99 := ![89,51,1,61,40,17,90,18,7,8,22,11,12,13,14,70]

def test943 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node943 : Proves ledger selector943 :=
  PaidTree.accepted (P := test943) (by decide +kernel)

def selector944 : Fin 16 → Fin 99 := ![0,51,89,61,40,17,90,18,7,8,22,11,12,13,14,70]

def test944 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node944 : Proves ledger selector944 :=
  PaidTree.accepted (P := test944) (by decide +kernel)

def selector945 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,90,18,7,89,22,11,12,13,14,70]

def test945 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node945 : Proves ledger selector945 :=
  PaidTree.accepted (P := test945) (by decide +kernel)

def selector946 : Fin 16 → Fin 99 := ![0,51,1,61,89,17,90,18,7,8,22,11,12,13,14,70]

def test946 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node946 : Proves ledger selector946 :=
  PaidTree.accepted (P := test946) (by decide +kernel)

def selector947 : Fin 16 → Fin 99 := ![0,89,1,61,40,17,90,18,7,8,22,11,12,13,14,70]

def test947 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node947 : Proves ledger selector947 :=
  PaidTree.accepted (P := test947) (by decide +kernel)

def selector948 : Fin 16 → Fin 99 := ![83,51,1,61,40,17,90,18,89,8,22,11,12,13,14,70]

def test948 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node948 : Proves ledger selector948 :=
  PaidTree.accepted (P := test948) (by decide +kernel)

def selector949 : Fin 16 → Fin 99 := ![0,51,1,83,40,17,90,18,89,8,22,11,12,13,14,70]

def test949 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node949 : Proves ledger selector949 :=
  PaidTree.accepted (P := test949) (by decide +kernel)

def selector950 : Fin 16 → Fin 99 := ![0,51,83,61,40,17,90,18,89,8,22,11,12,13,14,70]

def test950 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node950 : Proves ledger selector950 :=
  PaidTree.accepted (P := test950) (by decide +kernel)

def selector951 : Fin 16 → Fin 99 := ![0,83,1,61,40,17,90,18,89,8,22,11,12,13,14,70]

def test951 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node951 : Proves ledger selector951 :=
  PaidTree.accepted (P := test951) (by decide +kernel)

def selector952 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,90,18,89,8,22,11,12,13,14,70]

theorem node952 : Proves ledger selector952 := by
  refine divide (g := {0,3,2,1}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 83) node948 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node949 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node950 (by decide +kernel)
  · exact take_child (i := 1) (t := 83) node951 (by decide +kernel)

def selector953 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,90,18,7,8,22,11,12,13,14,70]

theorem node953 : Proves ledger selector953 := by
  refine divide (g := {3,0,2,9,4,1,8}) (t := 89) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 89) node942 (by decide +kernel)
  · exact take_child (i := 0) (t := 89) node943 (by decide +kernel)
  · exact take_child (i := 2) (t := 89) node944 (by decide +kernel)
  · exact take_child (i := 9) (t := 89) node945 (by decide +kernel)
  · exact take_child (i := 4) (t := 89) node946 (by decide +kernel)
  · exact take_child (i := 1) (t := 89) node947 (by decide +kernel)
  · exact take_child (i := 8) (t := 89) node952 (by decide +kernel)

def selector954 : Fin 16 → Fin 99 := ![88,51,1,61,40,22,90,18,7,8,10,11,12,13,14,70]

def test954 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node954 : Proves ledger selector954 :=
  PaidTree.accepted (P := test954) (by decide +kernel)

def selector955 : Fin 16 → Fin 99 := ![0,51,1,88,40,22,90,18,7,8,10,11,12,13,14,70]

def test955 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node955 : Proves ledger selector955 :=
  PaidTree.accepted (P := test955) (by decide +kernel)

def selector956 : Fin 16 → Fin 99 := ![0,51,88,61,40,22,90,18,7,8,10,11,12,13,14,70]

def test956 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node956 : Proves ledger selector956 :=
  PaidTree.accepted (P := test956) (by decide +kernel)

def selector957 : Fin 16 → Fin 99 := ![0,51,1,61,40,22,90,18,7,88,10,11,12,13,14,70]

def test957 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node957 : Proves ledger selector957 :=
  PaidTree.accepted (P := test957) (by decide +kernel)

def selector958 : Fin 16 → Fin 99 := ![0,51,1,61,88,22,90,18,7,8,10,11,12,13,14,70]

def test958 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node958 : Proves ledger selector958 :=
  PaidTree.accepted (P := test958) (by decide +kernel)

def selector959 : Fin 16 → Fin 99 := ![91,88,1,61,40,22,90,18,7,8,10,11,12,13,14,70]

def test959 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node959 : Proves ledger selector959 :=
  PaidTree.accepted (P := test959) (by decide +kernel)

def selector960 : Fin 16 → Fin 99 := ![0,88,91,61,40,22,90,18,7,8,10,11,12,13,14,70]

def test960 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node960 : Proves ledger selector960 :=
  PaidTree.accepted (P := test960) (by decide +kernel)

def selector961 : Fin 16 → Fin 99 := ![0,88,1,61,40,22,90,18,7,91,10,11,12,13,14,70]

def test961 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node961 : Proves ledger selector961 :=
  PaidTree.accepted (P := test961) (by decide +kernel)

def selector962 : Fin 16 → Fin 99 := ![0,88,1,91,40,22,90,18,7,8,10,11,12,13,14,70]

def test962 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node962 : Proves ledger selector962 :=
  PaidTree.accepted (P := test962) (by decide +kernel)

def selector963 : Fin 16 → Fin 99 := ![0,88,1,61,91,22,90,18,7,8,10,11,12,13,14,70]

def test963 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node963 : Proves ledger selector963 :=
  PaidTree.accepted (P := test963) (by decide +kernel)

def selector964 : Fin 16 → Fin 99 := ![0,88,1,61,40,22,90,18,7,8,91,11,12,13,14,70]

def test964 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node964 : Proves ledger selector964 :=
  PaidTree.accepted (P := test964) (by decide +kernel)

def selector965 : Fin 16 → Fin 99 := ![0,88,1,61,40,22,90,18,91,8,10,11,12,13,14,70]

def test965 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node965 : Proves ledger selector965 :=
  PaidTree.accepted (P := test965) (by decide +kernel)

def selector966 : Fin 16 → Fin 99 := ![0,88,1,61,40,22,90,18,7,8,10,11,12,13,14,70]

theorem node966 : Proves ledger selector966 := by
  refine divide (g := {0,2,9,3,4,10,8}) (t := 91) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 91) node959 (by decide +kernel)
  · exact take_child (i := 2) (t := 91) node960 (by decide +kernel)
  · exact take_child (i := 9) (t := 91) node961 (by decide +kernel)
  · exact take_child (i := 3) (t := 91) node962 (by decide +kernel)
  · exact take_child (i := 4) (t := 91) node963 (by decide +kernel)
  · exact take_child (i := 10) (t := 91) node964 (by decide +kernel)
  · exact take_child (i := 8) (t := 91) node965 (by decide +kernel)

def selector967 : Fin 16 → Fin 99 := ![0,51,1,61,40,22,90,18,7,8,10,11,12,13,14,70]

theorem node967 : Proves ledger selector967 := by
  refine divide (g := {0,3,2,9,4,1}) (t := 88) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 88) node954 (by decide +kernel)
  · exact take_child (i := 3) (t := 88) node955 (by decide +kernel)
  · exact take_child (i := 2) (t := 88) node956 (by decide +kernel)
  · exact take_child (i := 9) (t := 88) node957 (by decide +kernel)
  · exact take_child (i := 4) (t := 88) node958 (by decide +kernel)
  · exact take_child (i := 1) (t := 88) node966 (by decide +kernel)

def selector968 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,90,18,7,8,10,11,12,13,14,70]

theorem node968 : Proves ledger selector968 := by
  refine divide (g := {0,9,2,10,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node939 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node940 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node941 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node953 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node967 (by decide +kernel)

def selector969 : Fin 16 → Fin 99 := ![22,51,1,61,40,90,32,18,7,8,10,11,12,13,14,70]

def test969 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node969 : Proves ledger selector969 :=
  PaidTree.accepted (P := test969) (by decide +kernel)

def selector970 : Fin 16 → Fin 99 := ![0,51,22,61,40,90,32,18,7,8,10,11,12,13,14,70]

def test970 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node970 : Proves ledger selector970 :=
  PaidTree.accepted (P := test970) (by decide +kernel)

def selector971 : Fin 16 → Fin 99 := ![0,51,1,61,40,90,32,18,7,22,10,11,12,13,14,70]

def test971 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node971 : Proves ledger selector971 :=
  PaidTree.accepted (P := test971) (by decide +kernel)

def selector972 : Fin 16 → Fin 99 := ![0,51,1,22,40,90,32,18,7,8,10,11,12,13,14,70]

def test972 : PaidTree.Plan ledger 16 :=
  (.fork r17 2 13 (.endCut face285) (.endCut face287))

theorem node972 : Proves ledger selector972 :=
  PaidTree.accepted (P := test972) (by decide +kernel)

def selector973 : Fin 16 → Fin 99 := ![0,51,1,61,40,90,32,18,7,8,10,11,12,13,14,70]

theorem node973 : Proves ledger selector973 := by
  refine divide (g := {0,2,9,3}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node969 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node970 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node971 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node972 (by decide +kernel)

def selector974 : Fin 16 → Fin 99 := ![82,90,1,61,40,17,32,18,7,8,10,11,12,13,14,93]

def test974 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node974 : Proves ledger selector974 :=
  PaidTree.accepted (P := test974) (by decide +kernel)

def selector975 : Fin 16 → Fin 99 := ![0,90,82,61,40,17,32,18,7,8,10,11,12,13,14,93]

def test975 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node975 : Proves ledger selector975 :=
  PaidTree.accepted (P := test975) (by decide +kernel)

def selector976 : Fin 16 → Fin 99 := ![0,90,1,61,40,17,32,18,7,82,10,11,12,13,14,93]

def test976 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node976 : Proves ledger selector976 :=
  PaidTree.accepted (P := test976) (by decide +kernel)

def selector977 : Fin 16 → Fin 99 := ![0,90,1,61,40,17,32,18,7,8,82,11,12,13,14,93]

def test977 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node977 : Proves ledger selector977 :=
  PaidTree.accepted (P := test977) (by decide +kernel)

def selector978 : Fin 16 → Fin 99 := ![22,90,1,61,40,82,32,18,7,8,10,11,12,13,14,93]

def test978 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node978 : Proves ledger selector978 :=
  PaidTree.accepted (P := test978) (by decide +kernel)

def selector979 : Fin 16 → Fin 99 := ![0,90,1,61,40,82,32,18,7,22,10,11,12,13,14,93]

def test979 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node979 : Proves ledger selector979 :=
  PaidTree.accepted (P := test979) (by decide +kernel)

def selector980 : Fin 16 → Fin 99 := ![0,90,22,61,40,82,32,18,7,8,10,11,12,13,14,93]

def test980 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node980 : Proves ledger selector980 :=
  PaidTree.accepted (P := test980) (by decide +kernel)

def selector981 : Fin 16 → Fin 99 := ![0,90,1,22,40,82,32,18,7,8,10,11,12,13,14,93]

def test981 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node981 : Proves ledger selector981 :=
  PaidTree.accepted (P := test981) (by decide +kernel)

def selector982 : Fin 16 → Fin 99 := ![0,90,1,61,40,82,32,18,7,8,10,11,12,13,14,93]

theorem node982 : Proves ledger selector982 := by
  refine divide (g := {0,9,2,3}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node978 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node979 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node980 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node981 (by decide +kernel)

def selector983 : Fin 16 → Fin 99 := ![0,90,1,61,82,17,32,18,7,8,10,11,12,13,14,93]

def test983 : PaidTree.Plan ledger 16 :=
  (.endCut face346)

theorem node983 : Proves ledger selector983 :=
  PaidTree.accepted (P := test983) (by decide +kernel)

def selector984 : Fin 16 → Fin 99 := ![0,90,1,82,40,17,32,18,7,8,22,11,12,13,14,93]

def test984 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node984 : Proves ledger selector984 :=
  PaidTree.accepted (P := test984) (by decide +kernel)

def selector985 : Fin 16 → Fin 99 := ![22,90,1,82,40,17,32,18,7,8,10,11,12,13,14,93]

def test985 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node985 : Proves ledger selector985 :=
  PaidTree.accepted (P := test985) (by decide +kernel)

def selector986 : Fin 16 → Fin 99 := ![0,90,1,82,40,17,32,18,7,22,10,11,12,13,14,93]

def test986 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node986 : Proves ledger selector986 :=
  PaidTree.accepted (P := test986) (by decide +kernel)

def selector987 : Fin 16 → Fin 99 := ![0,90,22,82,40,17,32,18,7,8,10,11,12,13,14,93]

def test987 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node987 : Proves ledger selector987 :=
  PaidTree.accepted (P := test987) (by decide +kernel)

def selector988 : Fin 16 → Fin 99 := ![0,90,1,82,40,22,32,18,7,8,10,11,12,13,14,93]

def test988 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node988 : Proves ledger selector988 :=
  PaidTree.accepted (P := test988) (by decide +kernel)

def selector989 : Fin 16 → Fin 99 := ![0,90,1,82,40,17,32,18,7,8,10,11,12,13,14,93]

theorem node989 : Proves ledger selector989 := by
  refine divide (g := {10,0,9,2,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 22) node984 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node985 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node986 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node987 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node988 (by decide +kernel)

def selector990 : Fin 16 → Fin 99 := ![0,90,1,61,40,17,32,18,82,8,10,11,12,13,14,93]

def test990 : PaidTree.Plan ledger 16 :=
  (.fork r17 2 13 (.endCut face285) (.endCut face104))

theorem node990 : Proves ledger selector990 :=
  PaidTree.accepted (P := test990) (by decide +kernel)

def selector991 : Fin 16 → Fin 99 := ![0,90,1,61,40,17,32,18,7,8,10,11,12,13,14,93]

theorem node991 : Proves ledger selector991 := by
  refine divide (g := {0,2,9,10,5,4,3,8}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 82) node974 (by decide +kernel)
  · exact take_child (i := 2) (t := 82) node975 (by decide +kernel)
  · exact take_child (i := 9) (t := 82) node976 (by decide +kernel)
  · exact take_child (i := 10) (t := 82) node977 (by decide +kernel)
  · exact take_child (i := 5) (t := 82) node982 (by decide +kernel)
  · exact take_child (i := 4) (t := 82) node983 (by decide +kernel)
  · exact take_child (i := 3) (t := 82) node989 (by decide +kernel)
  · exact take_child (i := 8) (t := 82) node990 (by decide +kernel)

def selector992 : Fin 16 → Fin 99 := ![0,90,1,61,40,17,32,18,7,8,10,11,12,13,14,70]

def test992 : PaidTree.Plan ledger 16 :=
  (.fork r48 2 15 (.endCut face285) (.proved selector991 node991))

theorem node992 : Proves ledger selector992 :=
  PaidTree.accepted (P := test992) (by decide +kernel)

def selector993 : Fin 16 → Fin 99 := ![0,51,1,61,40,17,32,18,7,8,10,11,12,13,14,70]

theorem node993 : Proves ledger selector993 := by
  refine divide (g := {0,10,2,9,6,5,1}) (t := 90) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 90) node931 (by decide +kernel)
  · exact take_child (i := 10) (t := 90) node936 (by decide +kernel)
  · exact take_child (i := 2) (t := 90) node937 (by decide +kernel)
  · exact take_child (i := 9) (t := 90) node938 (by decide +kernel)
  · exact take_child (i := 6) (t := 90) node968 (by decide +kernel)
  · exact take_child (i := 5) (t := 90) node973 (by decide +kernel)
  · exact take_child (i := 1) (t := 90) node992 (by decide +kernel)

def selector994 : Fin 16 → Fin 99 := ![22,51,1,61,3,17,40,18,7,8,10,11,12,13,14,70]

def test994 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node994 : Proves ledger selector994 :=
  PaidTree.accepted (P := test994) (by decide +kernel)

def selector995 : Fin 16 → Fin 99 := ![0,51,22,61,3,17,40,18,7,8,10,11,12,13,14,70]

def test995 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node995 : Proves ledger selector995 :=
  PaidTree.accepted (P := test995) (by decide +kernel)

def selector996 : Fin 16 → Fin 99 := ![0,51,1,61,3,17,40,18,7,22,10,11,12,13,14,70]

def test996 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node996 : Proves ledger selector996 :=
  PaidTree.accepted (P := test996) (by decide +kernel)

def selector997 : Fin 16 → Fin 99 := ![54,51,1,61,3,17,40,18,7,8,22,11,12,13,14,70]

def test997 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node997 : Proves ledger selector997 :=
  PaidTree.accepted (P := test997) (by decide +kernel)

def selector998 : Fin 16 → Fin 99 := ![0,51,1,54,3,17,40,18,7,8,22,11,12,13,14,70]

def test998 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node998 : Proves ledger selector998 :=
  PaidTree.accepted (P := test998) (by decide +kernel)

def selector999 : Fin 16 → Fin 99 := ![0,51,54,61,3,17,40,18,7,8,22,11,12,13,14,70]

def test999 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node999 : Proves ledger selector999 :=
  PaidTree.accepted (P := test999) (by decide +kernel)

def selector1000 : Fin 16 → Fin 99 := ![0,51,1,61,3,17,40,18,7,54,22,11,12,13,14,70]

def test1000 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1000 : Proves ledger selector1000 :=
  PaidTree.accepted (P := test1000) (by decide +kernel)

def selector1001 : Fin 16 → Fin 99 := ![87,54,1,61,3,17,40,18,7,8,22,11,12,13,14,70]

def test1001 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1001 : Proves ledger selector1001 :=
  PaidTree.accepted (P := test1001) (by decide +kernel)

def selector1002 : Fin 16 → Fin 99 := ![0,54,87,61,3,17,40,18,7,8,22,11,12,13,14,70]

def test1002 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1002 : Proves ledger selector1002 :=
  PaidTree.accepted (P := test1002) (by decide +kernel)

def selector1003 : Fin 16 → Fin 99 := ![0,54,1,87,3,17,40,18,7,8,22,11,12,13,14,70]

def test1003 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node1003 : Proves ledger selector1003 :=
  PaidTree.accepted (P := test1003) (by decide +kernel)

def selector1004 : Fin 16 → Fin 99 := ![0,54,1,61,3,17,40,18,7,87,22,11,12,13,14,70]

def test1004 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1004 : Proves ledger selector1004 :=
  PaidTree.accepted (P := test1004) (by decide +kernel)

def selector1005 : Fin 16 → Fin 99 := ![0,54,1,61,87,17,40,18,7,8,22,11,12,13,14,70]

def test1005 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node1005 : Proves ledger selector1005 :=
  PaidTree.accepted (P := test1005) (by decide +kernel)

def selector1006 : Fin 16 → Fin 99 := ![0,54,1,61,3,17,40,18,87,8,22,11,12,13,14,70]

def test1006 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node1006 : Proves ledger selector1006 :=
  PaidTree.accepted (P := test1006) (by decide +kernel)

def selector1007 : Fin 16 → Fin 99 := ![0,54,1,61,3,17,40,18,7,8,22,11,12,13,14,70]

theorem node1007 : Proves ledger selector1007 := by
  refine divide (g := {0,2,3,9,4,8}) (t := 87) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 87) node1001 (by decide +kernel)
  · exact take_child (i := 2) (t := 87) node1002 (by decide +kernel)
  · exact take_child (i := 3) (t := 87) node1003 (by decide +kernel)
  · exact take_child (i := 9) (t := 87) node1004 (by decide +kernel)
  · exact take_child (i := 4) (t := 87) node1005 (by decide +kernel)
  · exact take_child (i := 8) (t := 87) node1006 (by decide +kernel)

def selector1008 : Fin 16 → Fin 99 := ![0,51,1,61,3,17,40,18,7,8,22,11,12,13,14,70]

theorem node1008 : Proves ledger selector1008 := by
  refine divide (g := {0,3,2,9,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 54) node997 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node998 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node999 (by decide +kernel)
  · exact take_child (i := 9) (t := 54) node1000 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node1007 (by decide +kernel)

def selector1009 : Fin 16 → Fin 99 := ![95,51,1,61,3,22,40,18,7,8,10,11,12,13,14,70]

def test1009 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1009 : Proves ledger selector1009 :=
  PaidTree.accepted (P := test1009) (by decide +kernel)

def selector1010 : Fin 16 → Fin 99 := ![0,51,95,61,3,22,40,18,7,8,10,11,12,13,14,70]

def test1010 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1010 : Proves ledger selector1010 :=
  PaidTree.accepted (P := test1010) (by decide +kernel)

def selector1011 : Fin 16 → Fin 99 := ![0,51,1,95,3,22,40,18,7,8,10,11,12,13,14,70]

def test1011 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node1011 : Proves ledger selector1011 :=
  PaidTree.accepted (P := test1011) (by decide +kernel)

def selector1012 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,7,95,10,11,12,13,14,70]

def test1012 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1012 : Proves ledger selector1012 :=
  PaidTree.accepted (P := test1012) (by decide +kernel)

def selector1013 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,95,18,7,8,10,11,12,13,14,70]

def test1013 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node1013 : Proves ledger selector1013 :=
  PaidTree.accepted (P := test1013) (by decide +kernel)

def selector1014 : Fin 16 → Fin 99 := ![87,95,1,61,3,22,40,18,7,8,10,11,12,13,14,70]

def test1014 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1014 : Proves ledger selector1014 :=
  PaidTree.accepted (P := test1014) (by decide +kernel)

def selector1015 : Fin 16 → Fin 99 := ![0,95,87,61,3,22,40,18,7,8,10,11,12,13,14,70]

def test1015 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1015 : Proves ledger selector1015 :=
  PaidTree.accepted (P := test1015) (by decide +kernel)

def selector1016 : Fin 16 → Fin 99 := ![0,95,1,87,3,22,40,18,7,8,10,11,12,13,14,70]

def test1016 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node1016 : Proves ledger selector1016 :=
  PaidTree.accepted (P := test1016) (by decide +kernel)

def selector1017 : Fin 16 → Fin 99 := ![0,95,1,61,3,22,40,18,7,87,10,11,12,13,14,70]

def test1017 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1017 : Proves ledger selector1017 :=
  PaidTree.accepted (P := test1017) (by decide +kernel)

def selector1018 : Fin 16 → Fin 99 := ![91,95,1,61,87,22,40,18,7,8,10,11,12,13,14,70]

def test1018 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1018 : Proves ledger selector1018 :=
  PaidTree.accepted (P := test1018) (by decide +kernel)

def selector1019 : Fin 16 → Fin 99 := ![0,95,91,61,87,22,40,18,7,8,10,11,12,13,14,70]

def test1019 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1019 : Proves ledger selector1019 :=
  PaidTree.accepted (P := test1019) (by decide +kernel)

def selector1020 : Fin 16 → Fin 99 := ![0,95,1,61,87,22,40,18,7,91,10,11,12,13,14,70]

def test1020 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1020 : Proves ledger selector1020 :=
  PaidTree.accepted (P := test1020) (by decide +kernel)

def selector1021 : Fin 16 → Fin 99 := ![0,95,1,91,87,22,40,18,7,8,10,11,12,13,14,70]

def test1021 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node1021 : Proves ledger selector1021 :=
  PaidTree.accepted (P := test1021) (by decide +kernel)

def selector1022 : Fin 16 → Fin 99 := ![0,95,1,61,87,22,40,18,7,8,91,11,12,13,14,70]

def test1022 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node1022 : Proves ledger selector1022 :=
  PaidTree.accepted (P := test1022) (by decide +kernel)

def selector1023 : Fin 16 → Fin 99 := ![0,95,1,61,87,22,91,18,7,8,10,11,12,13,14,70]

def test1023 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node1023 : Proves ledger selector1023 :=
  PaidTree.accepted (P := test1023) (by decide +kernel)

def selector1024 : Fin 16 → Fin 99 := ![0,95,1,61,87,22,40,18,91,8,10,11,12,13,14,70]

def test1024 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node1024 : Proves ledger selector1024 :=
  PaidTree.accepted (P := test1024) (by decide +kernel)

def selector1025 : Fin 16 → Fin 99 := ![0,95,1,61,87,22,40,18,7,8,10,11,12,13,14,70]

theorem node1025 : Proves ledger selector1025 := by
  refine divide (g := {0,2,9,3,10,6,8}) (t := 91) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 91) node1018 (by decide +kernel)
  · exact take_child (i := 2) (t := 91) node1019 (by decide +kernel)
  · exact take_child (i := 9) (t := 91) node1020 (by decide +kernel)
  · exact take_child (i := 3) (t := 91) node1021 (by decide +kernel)
  · exact take_child (i := 10) (t := 91) node1022 (by decide +kernel)
  · exact take_child (i := 6) (t := 91) node1023 (by decide +kernel)
  · exact take_child (i := 8) (t := 91) node1024 (by decide +kernel)

def selector1026 : Fin 16 → Fin 99 := ![0,95,1,61,3,22,40,18,87,8,10,11,12,13,14,70]

def test1026 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node1026 : Proves ledger selector1026 :=
  PaidTree.accepted (P := test1026) (by decide +kernel)

def selector1027 : Fin 16 → Fin 99 := ![0,95,1,61,3,22,40,18,7,8,10,11,12,13,14,70]

theorem node1027 : Proves ledger selector1027 := by
  refine divide (g := {0,2,3,9,4,8}) (t := 87) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 87) node1014 (by decide +kernel)
  · exact take_child (i := 2) (t := 87) node1015 (by decide +kernel)
  · exact take_child (i := 3) (t := 87) node1016 (by decide +kernel)
  · exact take_child (i := 9) (t := 87) node1017 (by decide +kernel)
  · exact take_child (i := 4) (t := 87) node1025 (by decide +kernel)
  · exact take_child (i := 8) (t := 87) node1026 (by decide +kernel)

def selector1028 : Fin 16 → Fin 99 := ![54,51,1,61,3,22,40,18,7,8,95,11,12,13,14,70]

def test1028 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1028 : Proves ledger selector1028 :=
  PaidTree.accepted (P := test1028) (by decide +kernel)

def selector1029 : Fin 16 → Fin 99 := ![0,51,1,54,3,22,40,18,7,8,95,11,12,13,14,70]

def test1029 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node1029 : Proves ledger selector1029 :=
  PaidTree.accepted (P := test1029) (by decide +kernel)

def selector1030 : Fin 16 → Fin 99 := ![0,51,54,61,3,22,40,18,7,8,95,11,12,13,14,70]

def test1030 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1030 : Proves ledger selector1030 :=
  PaidTree.accepted (P := test1030) (by decide +kernel)

def selector1031 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,7,54,95,11,12,13,14,70]

def test1031 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1031 : Proves ledger selector1031 :=
  PaidTree.accepted (P := test1031) (by decide +kernel)

def selector1032 : Fin 16 → Fin 99 := ![87,54,1,61,3,22,40,18,7,8,95,11,12,13,14,70]

def test1032 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1032 : Proves ledger selector1032 :=
  PaidTree.accepted (P := test1032) (by decide +kernel)

def selector1033 : Fin 16 → Fin 99 := ![0,54,87,61,3,22,40,18,7,8,95,11,12,13,14,70]

def test1033 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1033 : Proves ledger selector1033 :=
  PaidTree.accepted (P := test1033) (by decide +kernel)

def selector1034 : Fin 16 → Fin 99 := ![0,54,1,87,3,22,40,18,7,8,95,11,12,13,14,70]

def test1034 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node1034 : Proves ledger selector1034 :=
  PaidTree.accepted (P := test1034) (by decide +kernel)

def selector1035 : Fin 16 → Fin 99 := ![0,54,1,61,3,22,40,18,7,87,95,11,12,13,14,70]

def test1035 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1035 : Proves ledger selector1035 :=
  PaidTree.accepted (P := test1035) (by decide +kernel)

def selector1036 : Fin 16 → Fin 99 := ![0,54,1,61,87,22,40,18,7,8,95,11,12,13,14,70]

def test1036 : PaidTree.Plan ledger 16 :=
  (.endCut face369)

theorem node1036 : Proves ledger selector1036 :=
  PaidTree.accepted (P := test1036) (by decide +kernel)

def selector1037 : Fin 16 → Fin 99 := ![0,54,1,61,3,22,40,18,87,8,95,11,12,13,14,70]

def test1037 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node1037 : Proves ledger selector1037 :=
  PaidTree.accepted (P := test1037) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
