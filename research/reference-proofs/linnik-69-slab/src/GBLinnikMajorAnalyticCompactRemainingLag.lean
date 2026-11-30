import GBLinnikMajorAnalyticCompactRemainingPerQ
import GBLinnikMajorAnalyticCompactMersenneReplay
import GBLinnikFejerLag

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikFejerLag GBLinnikWeights
open GBLinnikMajorAnalyticCompactPhi GBLinnikMajorAnalyticCompactPhiCumulative
open GBLinnikMajorAnalyticCompactPhiNumeric (cumulative_model_numeric)
noncomputable section
set_option maxHeartbeats 650000

def remainingAngular (N K d B Q : ℕ) : ℝ :=
  ∑ q ∈ (sqOdds Q).filter (fun q => B<q),denominatorMass N K d q

def phiTail (B Q : ℕ) : ℝ := ∑ q ∈ (sqOdds Q).filter (fun q => B<q),invPhi q
def phiPref (B : ℕ) : ℝ := ∑ q∈sqOdds B,invPhi q

lemma phiTail_le {B Q : ℕ} (hQ : 0<Q) (hB : B≤Q) :
    phiTail B Q≤1.298*(1+(1/2)*Real.log (Q:ℝ))-phiPref B := by
  have he : (sqOdds Q).filter (fun q => q≤B)=sqOdds B := by
    ext q
    simp only [mem_filter,sqOdds_mem]
    grind
  have h := sum_filter_add_sum_filter_not (sqOdds Q) (fun q => q≤B) invPhi
  rw [he] at h
  simp only [not_le] at h
  unfold phiTail phiPref
  linarith only [h,cumulative_model_numeric hQ]

def scoreLag (q s : ℕ) : ℝ := if s=0 then invPhi q else |ramScore q (2^s-1)|

lemma packet_eq_scoreLag {K q : ℕ} (hs : Squarefree q) (ho : Odd q) (m n : Fin K) :
    ‖ram q (shFreq m-shFreq n)‖/(q.totient:ℝ)^2 = scoreLag q (lag m n) := by
  unfold scoreLag
  by_cases h : m=n
  · subst n
    rw [sub_self,(lag_zero_iff m m).2 rfl,if_pos rfl,sqfreeRam_norm_zero hs,invPhi_apply]
    have hn : (q.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)).ne'
    field_simp
  · rw [if_neg (fun he => h ((lag_zero_iff m n).1 he)),ram_norm_lag hs ho m n h]
    unfold lag ramScore
    have he : |(q.totient:ℝ)^2|=(q.totient:ℝ)^2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_div,he]

lemma pairCap_lag_tail (K B Q : ℕ) :
    (∑ q ∈ (sqOdds Q).filter (fun q => B<q),pairCap K q) =
      ∑ s ∈ range K, cw K s *
        (if s=0 then phiTail B Q else
          ∑ q ∈ (sqOdds Q).filter (fun q => B<q),|ramScore q (2^s-1)|) := by
  let S := (sqOdds Q).filter (fun q => B<q)
  have he (q : ℕ) (hq : q∈S) :
      pairCap K q = ∑ s∈range K,cw K s*scoreLag q s := by
    obtain ⟨_,_,ho,hs⟩ := sqOdds_mem.mp (mem_filter.mp hq).1
    unfold pairCap
    simp_rw [packet_eq_scoreLag hs ho]
    exact pair_to_lag _
  change (∑ q∈S,pairCap K q)=_
  rw [sum_congr rfl he,Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [←Finset.mul_sum]
  congr 1
  by_cases hs : s=0
  · simp [scoreLag,hs,phiTail,S]
  · simp [scoreLag,hs,S]

/-- Direct positive bound for the remaining major model, using absolute
Ramanujan tails only. It needs no imported mean singular-series constant. -/
theorem remaining_upper {N K d B Q : ℕ} (hN : 2<N) (hK : 4≤K) (hKh : K≤139)
    (hd : d≤10) (hB : B≤Q) :
    remainingAngular N K d B Q ≤ phiTail B Q/((K-2:ℕ):ℝ) +
      ∑ s ∈ Ico 1 K, (2*(K-s:ℕ)/(((K-2:ℕ):ℝ)^2))*absLagCap B s := by
  unfold remainingAngular
  refine (sum_le_sum (fun q hq => angular_remaining_perQ hN hK hd
    (sqOdds_mem.mp (mem_filter.mp hq).1).2.2.2)).trans ?_
  rw [pairCap_lag_tail]
  have hS : range K=insert 0 (Ico 1 K) := by
    ext s
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  rw [hS,sum_insert (by simp),if_pos rfl]
  apply _root_.add_le_add
  · rw [←one_div_mul_eq_div]
    have hn : 0≤phiTail B Q := by unfold phiTail; exact sum_nonneg fun _ _ => invPhi_nonneg _
    exact mul_le_mul_of_nonneg_right (cw_zero hK) hn
  · apply sum_le_sum
    intro s hs
    obtain ⟨hs1,hsu⟩ := mem_Ico.mp hs
    have hS0 : s≠0 := by omega
    rw [if_neg hS0]
    have hA := abs_lag_upper hB (show 0<s by omega) (show s≤138 by omega)
    have hnn : 0≤∑ q ∈ (sqOdds Q).filter (fun q => B<q),|ramScore q (2^s-1)| :=
      sum_nonneg fun _ _ => abs_nonneg _
    exact mul_le_mul (cw_pos_lag hK (show 0<s by omega)) hA hnn (by positivity)

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.remaining_upper
