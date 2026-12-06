import GoldbachBridge.AdverseSingularScale
import GoldbachBridge.RankSevenCrossingSector
import GoldbachBridge.CrossingProductCount

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- A lower bound for the central-third Goldbach scale uniform in the even
target. It retains every local factor of its singular series. -/
theorem target_le_central_scale {Y : ℕ} (hY : 12 ≤ Y) (he : Even Y) :
    (Y : ℝ) ≤ 4 * goldbachCentralScale Y * (Real.log Y)^2 := by
  have hset : Icc ((Y+2)/3) (2*Y/3) ⊆ central Y := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    simp only [central, mem_filter, mem_range]
    omega
  have hcard := card_le_card hset
  rw [Nat.card_Icc] at hcard
  have hc : (Y : ℝ) ≤ 4 * ((central Y).card : ℝ) := by
    exact_mod_cast (show Y ≤ 4 * (central Y).card by omega)
  have hL := Real.log_pos (show (1:ℝ) < Y by exact_mod_cast (show 1 < Y by omega))
  obtain ⟨_,ht,_⟩ := twin_prime_product_bounds
  have hmult : (1:ℝ) ≤ 2*twinPrimeProduct*oddPrimeMultiplier Y := by
    calc (1:ℝ) = 1*1 := by norm_num
         _ ≤ _ := mul_le_mul (by linarith) (one_le_oddPrimeMultiplier _) zero_le_one (by linarith)
  rw [goldbachCentralScale, if_pos he]
  have hc' := mul_le_mul_of_nonneg_right hmult (Nat.cast_nonneg (central Y).card : (0:ℝ) ≤ _)
  field_simp
  linarith

/-- The positive rank-seven mass on a specified set of cofactors, with the
original compact cutoffs, wheel and central prime on the other side. -/
noncomputable def rankSevenMassOn (Y : ℕ) (s : Set ℕ) : ℝ :=
  ∑ m ∈ (central Y).filter (· ∈ s), rankSevenPositiveWeight Y m * primeIndicator (Y-m)

private theorem weight_nonneg (Y m : ℕ) : 0 ≤ rankSevenPositiveWeight Y m := by
  unfold rankSevenPositiveWeight
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem rank_seven_mass_partition (Y : ℕ) (s : Set ℕ) :
    rankSevenMassOn Y s + rankSevenMassOn Y sᶜ = rankSevenPositiveMass Y := by
  rw [rankSevenPositiveMass, reflectedSum_comm]
  change _ = ∑ m ∈ central Y, rankSevenPositiveWeight Y m * primeIndicator (Y-m)
  rw [rankSevenMassOn, rankSevenMassOn, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hm : m ∈ s <;> simp [hm]

/-- The constant reflects the lower cutoff on the seven prime factors in
the actual square-root test. It is independent of the target and width. -/
def rankSevenCrossingConstant : ℝ := 2048 * (10^8)^2 * (2*10^8)^5

/-- At every even target the positive mass in the one-sided crossing region
costs at most C J²/log Y times the full Goldbach scale. The region includes
z ≥ xy as well as the first J dyadic intervals below xy. -/
theorem rank_seven_crossing_mass_bound {Y : ℕ} (hY : 12 ≤ Y) (he : Even Y) (J : ℕ) :
    rankSevenMassOn Y {m | InRankSevenCrossing J m} ≤
      (rankSevenCrossingConstant * (J:ℝ)^2 / Real.log Y) * goldbachCentralScale Y := by
  let L := Real.log Y
  let K : ℝ := 10^8
  let D : ℝ := 8*K^2*(2*K)^5
  have hL : 0 < L :=
    Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hK : 0 < K := by norm_num [K]
  let S := crossingRoughPrimes Y
  have hs (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ L ≤ K*Real.log p :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hr : (∑ p ∈ S, 1/(p:ℝ)) ≤ 2*K := rough_prime_reciprocals_le Y hK.le
  have hrpos : (0:ℝ) ≤ ∑ p ∈ S, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
  let band (j : ℕ) := crossingBandProducts Y S ((2:ℝ)^j)
  have band_bound (j : ℕ) : ((band j).card:ℝ) ≤ D*(Y/L^2) := by
    have h := crossing_band_products_card (S := S) (K := K) hL hK
      (by positivity : (0:ℝ) < 2^j) hs
    calc ((band j).card:ℝ) ≤ _ := h
         _ ≤ 8*K^2*Y/L^2*(2*K)^5 := by
           exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrpos hr _) (by positivity)
         _ = _ := by dsimp [D]; ring
  let P := (central Y).filter (fun m => InRankSevenCrossing J m ∧ 0 < rankSevenPositiveWeight Y m)
  have hsup {m : ℕ} (hm : m ∈ P) :=
    rank_seven_crossing_support hY (mem_filter.mp hm).1
      (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2
  have subset : P ⊆ (range J).biUnion band := by
    intro m hm
    obtain ⟨j,f,y,z,hj,hf,hy,hz,hmul,hl,hu⟩ := (hsup hm).2
    have hmY : m ≤ Y := (central_reflect Y m (mem_filter.mp hm).1).1
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,
      mem_filter.mpr ⟨mem_range.mpr (by omega),f,hf,y,hy,z,hz,hmul,hl,hu⟩⟩
  have count : (P.card:ℝ) ≤ (J:ℝ)*(D*(Y/L^2)) := by
    calc (P.card:ℝ) ≤ ∑ j ∈ range J, ((band j).card:ℝ) := by
           exact_mod_cast ((card_le_card subset).trans card_biUnion_le)
         _ ≤ ∑ _j ∈ range J, D*(Y/L^2) := sum_le_sum (fun j _ => band_bound j)
         _ = _ := by simp
  have mass : rankSevenMassOn Y {m | InRankSevenCrossing J m} ≤
      P.card*(64*(J:ℝ)/L) := by
    calc _ = ∑ m ∈ P, rankSevenPositiveWeight Y m * primeIndicator (Y-m) := by
           simp only [rankSevenMassOn, P, sum_filter, Set.mem_ofPred_eq]
           apply sum_congr rfl
           intro m _
           by_cases hc : InRankSevenCrossing J m
           · by_cases hw : 0 < rankSevenPositiveWeight Y m
             · simp [hc,hw]
             · have hz := le_antisymm (le_of_not_gt hw) (weight_nonneg Y m)
               simp [hc,hz]
           · simp [hc]
         _ ≤ ∑ _m ∈ P, 64*(J:ℝ)/L := by
           apply sum_le_sum
           intro m hm
           have h := (hsup hm).1
           by_cases hp : Nat.Prime (Y-m)
           · simpa [primeIndicator,hp,L] using h
           · simp [primeIndicator,hp]
             positivity
         _ = _ := by simp
  have hscale : (Y:ℝ)/L^2 ≤ 4*goldbachCentralScale Y :=
    (div_le_iff₀ (sq_pos_of_pos hL)).mpr (target_le_central_scale hY he)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc _ ≤ (J:ℝ)*(D*(Y/L^2))*(64*J/L) :=
         mass.trans (mul_le_mul_of_nonneg_right count (by positivity))
       _ = (64*D*(J:ℝ)^2/L)*(Y/L^2) := by ring
       _ ≤ (64*D*(J:ℝ)^2/L)*(4*goldbachCentralScale Y) :=
         mul_le_mul_of_nonneg_left hscale (by positivity)
       _ = _ := by unfold rankSevenCrossingConstant; dsimp [L,D,K]; ring

/-- The upper bound is uniform for every varying integer width whose square
is little-o of log Y. Even targets have their actual singular-series weights. -/
theorem rank_seven_crossing_negligible {J : ℕ → ℕ}
    (hw : Filter.Tendsto (fun Y : ℕ => (J Y:ℝ)^2 / Real.log Y) Filter.atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y → Even Y →
      rankSevenMassOn Y {m | InRankSevenCrossing (J Y) m} ≤ ε * goldbachCentralScale Y := by
  intro ε hε
  have hC : 0 < rankSevenCrossingConstant := by norm_num [rankSevenCrossingConstant]
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (hw.eventually_lt_const (div_pos hε hC))
  refine ⟨max N 12,?_⟩
  intro Y hY he
  have hy := (le_max_right _ _).trans hY
  have hLY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hscale := (div_le_iff₀ (sq_pos_of_pos hLY)).mpr (target_le_central_scale hy he)
  have hH : 0 ≤ goldbachCentralScale Y := by
    linarith [show (0:ℝ) ≤ Y / (Real.log Y)^2 by positivity]
  have hsmall := (lt_div_iff₀ hC).mp (hN Y ((le_max_left _ _).trans hY))
  apply (rank_seven_crossing_mass_bound hy he (J Y)).trans
  apply mul_le_mul_of_nonneg_right _ hH
  calc _ = ((J Y:ℝ)^2 / Real.log Y) * rankSevenCrossingConstant := by ring
       _ ≤ _ := hsmall.le

/-- An explicit unbounded dyadic width on which the uniform positive-mass
estimate is little-o of the complete singular-series scale. -/
theorem rank_seven_crossing_growing_width :
    let J := fun Y : ℕ => ⌊Real.sqrt (Real.sqrt (Real.log Y))⌋₊
    Filter.Tendsto J Filter.atTop Filter.atTop ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y → Even Y →
      rankSevenMassOn Y {m | InRankSevenCrossing (J Y) m} ≤ ε * goldbachCentralScale Y := by
  intro J
  have hL : Filter.Tendsto (fun Y : ℕ => Real.log Y) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hL
  refine ⟨tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp hs),?_⟩
  apply rank_seven_crossing_negligible
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0:ℝ)) (h := fun Y : ℕ => (Real.sqrt (Real.log Y))⁻¹)
    tendsto_const_nhds hs.inv_tendsto_atTop
  · intro Y
    exact div_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)
  · intro Y
    change (J Y:ℝ)^2 / Real.log Y ≤ (Real.sqrt (Real.log Y))⁻¹
    rw [← Real.sqrt_div_self]
    apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg _)
    calc (J Y:ℝ)^2 ≤ (Real.sqrt (Real.sqrt (Real.log Y)))^2 :=
           pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) _
         _ = _ := Real.sq_sqrt (Real.sqrt_nonneg _)

/-- At each sufficiently large scale there is a single target on which all
admissible widths leave a fixed fraction of its own scale outside the region. -/
theorem rank_seven_mass_outside_crossing_every_scale :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ Y : ℕ, X < Y ∧ Y ≤ 49152*X ∧ Even Y ∧
      0 < goldbachCentralScale Y ∧ ∀ J : ℕ,
      rankSevenCrossingConstant*(J:ℝ)^2 ≤ (adverseScaleFraction/2)*Real.log Y →
      (adverseScaleFraction/2)*goldbachCentralScale Y ≤
        rankSevenMassOn Y {m | ¬ InRankSevenCrossing J m} := by
  obtain ⟨_,T,hT⟩ := adverse_mass_at_goldbach_scale
  refine ⟨max T 12,?_⟩
  intro X hX
  obtain ⟨Y,hl,hu,he,hH,hm⟩ := hT X ((le_max_left _ _).trans hX)
  have hy : 12 ≤ Y := ((le_max_right _ _).trans hX).trans hl.le
  have hLY : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  refine ⟨Y,hl,hu,he,hH,?_⟩
  intro J hj
  have small := (rank_seven_crossing_mass_bound hy he J).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hLY).mpr hj) hH.le)
  have part := rank_seven_mass_partition Y {m | InRankSevenCrossing J m}
  change rankSevenMassOn Y {m | InRankSevenCrossing J m} +
      rankSevenMassOn Y {m | ¬ InRankSevenCrossing J m} = _ at part
  linarith only [small,part,hm]

end GoldbachBridge.RoughReflection
