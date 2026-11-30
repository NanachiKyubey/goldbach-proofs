import GBLinnikMajorAnalyticCompactMersenneCheck7
import GBLinnikMajorAnalyticCompactMersenneCheck6
import GBLinnikMajorAnalyticCompactMersenneCheck5
import GBLinnikMajorAnalyticCompactMersenneCheck4
import GBLinnikMajorAnalyticCompactMersenneCheck3
import GBLinnikMajorAnalyticCompactMersenneCheck2
import GBLinnikMajorAnalyticCompactMersenneCheck1
import GBLinnikMajorAnalyticCompactMersenneCheck0
open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem all_lag_checks (i : LagItem) (hi : i∈lagItems) : lagCheck i := by
  have he : lagItems.all (fun i => decide (lagCheck i))=true := by
    have hs : lagItems=((lagItems.drop 0).take 6) ++ ((lagItems.drop 6).take 6) ++ ((lagItems.drop 12).take 6) ++ ((lagItems.drop 18).take 6) ++ ((lagItems.drop 24).take 6) ++ ((lagItems.drop 30).take 6) ++ ((lagItems.drop 36).take 6) ++ ((lagItems.drop 42).take 6) ++ ((lagItems.drop 48).take 6) ++ ((lagItems.drop 54).take 6) ++ ((lagItems.drop 60).take 6) ++ ((lagItems.drop 66).take 6) ++ ((lagItems.drop 72).take 6) ++ ((lagItems.drop 78).take 6) ++ ((lagItems.drop 84).take 6) ++ ((lagItems.drop 90).take 6) ++ ((lagItems.drop 96).take 6) ++ ((lagItems.drop 102).take 6) ++ ((lagItems.drop 108).take 6) ++ ((lagItems.drop 114).take 6) ++ ((lagItems.drop 120).take 6) ++ ((lagItems.drop 126).take 6) ++ ((lagItems.drop 132).take 6) := by rfl
    nth_rw 1 [hs]
    simp only [List.all_append, checkedLag0, checkedLag1, checkedLag2, checkedLag3, checkedLag4, checkedLag5, checkedLag6, checkedLag7, checkedLag8, checkedLag9, checkedLag10, checkedLag11, checkedLag12, checkedLag13, checkedLag14, checkedLag15, checkedLag16, checkedLag17, checkedLag18, checkedLag19, checkedLag20, checkedLag21, checkedLag22, Bool.and_true]
  exact of_decide_eq_true (List.all_eq_true.mp he i hi)


theorem lagItem_one (i : LagItem) (hi : i ∈ lagItems) (hs : 0 < i.1)
    (primeProduct2048_eq : (∏ p ∈ Nat.primesLE 2048,p)=primeProduct2048) :
    absLagCap 255 i.1 ≤ (i.2.2.1:ℝ)/10^9 ∧ absLagCap 500 i.1 ≤ (i.2.2.2:ℝ)/10^9 := by
  obtain ⟨hn,hP,hG,h1,h2⟩ := all_lag_checks i hi
  have hp (p : ℕ) (hp : p∈i.2.1) : p.Prime := of_decide_eq_true (List.all_eq_true.mp hP p hp)
  rw [replayCapMemo_eq (by decide : 255≤500)] at h1
  rw [replayCapMemo_eq (by decide : 500≤500)] at h2
  have ha := replayCap_sound (B:=255) (by decide) hs hn hp primeProduct2048_eq hG
  have hb := replayCap_sound (B:=500) (by decide) hs hn hp primeProduct2048_eq hG
  refine ⟨ha.trans ?_,hb.trans ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h1
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h2

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.lagItem_one
