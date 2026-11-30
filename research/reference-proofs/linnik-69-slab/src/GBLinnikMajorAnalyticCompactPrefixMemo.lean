import GBLinnikMajorAnalyticCompactPrefixBlock0
import GBLinnikMajorAnalyticCompactPrefixBlock1
import GBLinnikMajorAnalyticCompactPrefixBlock2
import GBLinnikMajorAnalyticCompactPrefixBlock3
import GBLinnikMajorAnalyticCompactPrefixBlock4

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedPref : (List.range 500).all (fun b => decide (expectPrefix b))=true := by
  have he : List.range 500 = (((List.range 500).drop 0).take 50) ++ (((List.range 500).drop 50).take 50) ++ (((List.range 500).drop 100).take 50) ++ (((List.range 500).drop 150).take 50) ++ (((List.range 500).drop 200).take 50) ++ (((List.range 500).drop 250).take 50) ++ (((List.range 500).drop 300).take 50) ++ (((List.range 500).drop 350).take 50) ++ (((List.range 500).drop 400).take 50) ++ (((List.range 500).drop 450).take 50) := by rfl
  nth_rw 1 [he]
  simp only [List.all_append,prefBlock0, prefBlock1, prefBlock2, prefBlock3, prefBlock4, prefBlock5, prefBlock6, prefBlock7, prefBlock8, prefBlock9,Bool.and_true]

theorem fastPrefixNat {B : ℕ} (hB : B≤500) :
    pref2Nat B=∑ p∈sqOddsFast B, (rsPrec/(phiCache p)^2:ℕ) := by
  induction B with
  | zero => decide +kernel
  | succ b ih =>
    have hb : b<500 := by omega
    have he := of_decide_eq_true (List.all_eq_true.mp checkedPref b (List.mem_range.mpr hb))
    unfold expectPrefix at he
    rw [he,ih (Nat.le_of_lt hb)]
    let S := (phiRows.map Prod.fst).toFinset
    have hEq : sqOddsFast (b+1)= if b+1∈S then insert (b+1) (sqOddsFast b) else sqOddsFast b := by
      unfold sqOddsFast
      change S.filter _ = if _ then insert _ (S.filter _) else _
      ext p
      by_cases h : b+1∈S
      · simp only [mem_filter,if_pos h,mem_insert]
        constructor
        · rintro ⟨hp,hq⟩
          by_cases hh : p=b+1
          · exact Or.inl hh
          · exact Or.inr ⟨hp,by omega⟩
        · rintro (rfl|⟨hp,hq⟩)
          · exact ⟨h,le_rfl⟩
          · exact ⟨hp,by omega⟩
      · simp only [if_neg h,mem_filter]
        constructor
        · rintro ⟨hp,hq⟩
          refine ⟨hp,?_⟩
          have hn : p ≠ b+1 := fun he => h (he ▸ hp)
          omega
        · rintro ⟨hp,hq⟩
          exact ⟨hp,by omega⟩
    have hNot : b+1∉sqOddsFast b := by
      unfold sqOddsFast
      intro hh
      exact Nat.not_succ_le_self _ (mem_filter.mp hh).2
    rw [hEq]
    unfold prefTerm2
    split
    · rw [Finset.sum_insert hNot]
      exact Nat.add_comm _ _
    · rw [Nat.add_zero]

def prefix2Memo (B : ℕ) : ℚ := (pref2Nat B:ℚ)/(rsPrec:ℚ)

theorem prefix2Memo_eq {B : ℕ} (hB : B≤500) : prefix2Memo B=rsPrefix2 B := by
  rw [←fastPrefix2_eq hB]
  unfold prefix2Memo fastPrefix2
  rw [fastPrefixNat hB]

def rsSubtractMemo (B s : ℕ) : ℚ :=
  ∑ d∈(sqOddsFast B).filter (fun d => d∣2^s-1), (1/(phiCache d:ℚ))*prefix2Memo (B/d)

theorem rsSubtractMemo_eq {B : ℕ} (hB : B≤500) (s : ℕ) : rsSubtractMemo B s=rsSubtract B s := by
  unfold rsSubtractMemo rsSubtract
  rw [sqOddsFast_eq hB]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := GBLinnikMajorAnalyticCompactPhiCumulative.sqOdds_mem.mp (mem_filter.mp hd).1
  have hh' : d∈GBLinnikMajorAnalyticCompactPhiCumulative.sqOdds 500 :=
    GBLinnikMajorAnalyticCompactPhiCumulative.sqOdds_mem.mpr ⟨hh.1,hh.2.1.trans hB,hh.2.2⟩
  rw [phiCache_eq hh',prefix2Memo_eq ((Nat.div_le_self _ _).trans hB)]
  rfl

def replayCapMemo (B s : ℕ) (pr : List ℕ) : ℚ :=
  1.416*(pr.map rsFactor).prod*(1+1/(2047:ℚ))^(s/11)-rsSubtractMemo B s

theorem replayCapMemo_eq {B : ℕ} (hB : B≤500) (s : ℕ) (pr : List ℕ) :
    replayCapMemo B s pr=replayCap B s pr := by
  unfold replayCapMemo replayCap
  rw [rsSubtractMemo_eq hB]

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.replayCapMemo_eq
