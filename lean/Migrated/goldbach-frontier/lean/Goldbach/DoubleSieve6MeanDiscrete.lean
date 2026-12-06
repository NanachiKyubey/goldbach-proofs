import Goldbach.DoubleSieve6MeanReplacement
import Goldbach.DoubleSieve5MeanAuxDiscrete
import Batteries.Tactic.OpenPrivate

/-! The ordered atomic product integral and the exact physical score. -/

namespace Goldbach.DS6

open Finset MeasureTheory DS5Plan DS5Mean DS5Profile DS5Pieces
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

open private roughPrimes_prime roughPrimes_lower exp_rpow_nat from Goldbach.DoubleSieve5MeanAuxDiscrete

def orderedDegree (g : Layout) (F : RoughType → ℝ) (X k n : ℕ) : ℝ :=
  Real.log (x X) * (∑ p ∈ orderedTuples (roughPrimes X (sr2Z (Y X) g.cutoff)) k n,
    sortedScore F (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ)))

theorem ordered_prime_window_atomic {g : Layout} (F : RoughType → ℝ) {X a b : ℕ} (hX : 3 ≤ X) (ha : 1 ≤ a)
    (hab : a ≤ b) (k : ℕ) :
    (∫ y, windowIntegrand (movingCutoff g X) (primeExponent X a) (primeExponent X b)
      (sortedScore F) (fun s => Real.log (x X) * x X ^ s) y
      ∂Measure.pi (fun _ : Fin k => reciprocalPrimeMeasure X (sr2Z (Y X) g.cutoff))) =
        ∑ n ∈ Ioc a b, orderedDegree g F X k n := by
  let Z := sr2Z (Y X) g.cutoff
  let P := roughPrimes X Z
  let ℓ := Real.log (x X)
  let pval (p : Fin k → P) (i : Fin k) : ℕ := (p i).val
  let prod (p : Fin k → P) := ∏ i, pval p i
  let f (p : Fin k → P) : ℝ :=
    ℓ * sortedScore F (fun i => Real.log (pval p i : ℝ) / Real.log (prod p : ℝ))
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hℓ := Real.log_pos hx
  have hZ₀ : 0 < Z := by
    have h := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by unfold Y; omega : 0 < Y X)) g.cutoff).trans_le
      (Nat.le_ceil (x (Y X) ^ g.cutoff))
    exact Nat.cast_pos.mp h
  have hterm (p : Fin k → P) :
      (∏ i, ((pval p i : ℝ)⁻¹)) *
        windowIntegrand (movingCutoff g X) (primeExponent X a) (primeExponent X b) (sortedScore F)
          (fun s => ℓ * x X ^ s) (fun i => primeExponent X (pval p i)) =
      if prod p ∈ Ioc a b then f p else 0 := by
    have hprime (i : Fin k) : (pval p i).Prime := roughPrimes_prime (p i).property
    have hprod : 0 < prod p := prod_pos fun i _ => (hprime i).pos
    have hCut (i : Fin k) : movingCutoff g X ≤ primeExponent X (pval p i) := by
      change primeExponent X Z ≤ primeExponent X (pval p i)
      exact (le_primeExponent_iff hx (hprime i).pos).mpr
        (by rw [exp_rpow_nat (by omega : 1 < X) hZ₀]; exact Nat.cast_le.mpr (roughPrimes_lower (p i).property))
    have hTot : (∑ i, primeExponent X (pval p i)) = primeExponent X (prod p) := by
      unfold primeExponent prod
      rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hprime i).ne_zero), sum_div]
    have ha₀ : 0 < a := by omega
    have hlow := primeExponent_lt_iff (v := primeExponent X a) hx hprod
    rw [exp_rpow_nat (by omega : 1 < X) ha₀, Nat.cast_lt] at hlow
    have hbds : (∑ i, primeExponent X (pval p i)) ∈ Set.Ioc (primeExponent X a) (primeExponent X b) ↔
        prod p ∈ Ioc a b := by
      rw [hTot, Set.mem_Ioc, mem_Ioc, hlow]
      have hhi := primeExponent_le_iff (v := primeExponent X b) hx hprod
      rw [exp_rpow_nat (by omega : 1 < X) (ha₀.trans_le hab), Nat.cast_le] at hhi
      rw [hhi]
    unfold windowIntegrand
    by_cases hn : prod p ∈ Ioc a b
    · rw [if_pos ⟨hCut, hbds.mpr hn⟩, if_pos hn]
      have hn₁ := lt_of_le_of_lt ha (mem_Ioc.mp hn).1
      have hln := Real.log_pos (show 1 < (prod p : ℝ) from Nat.one_lt_cast.mpr hn₁)
      change (∏ i, (pval p i : ℝ)⁻¹) * ((ℓ * x X ^ (∑ i, primeExponent X (pval p i))) *
        sortedScore F (fun i => primeExponent X (pval p i) / ∑ j, primeExponent X (pval p j))) = f p
      have hrel : (fun i => primeExponent X (pval p i) / ∑ j, primeExponent X (pval p j)) =
          fun i => Real.log (pval p i : ℝ) / Real.log (prod p : ℝ) := by
        funext i
        rw [hTot]
        unfold primeExponent
        field_simp [hℓ.ne', hln.ne']
      rw [hrel, hTot, exp_rpow_nat (by omega : 1 < X) hprod, prod_inv_distrib]
      have hnm : (∏ i, (pval p i : ℝ)) = (prod p : ℝ) := by simp [prod]
      rw [hnm]
      dsimp only [f]
      field_simp [Nat.cast_ne_zero.mpr hprod.ne']
    · rw [if_neg (fun h => hn (hbds.mp h.2)), if_neg hn, mul_zero]
  rw [prime_product_integral]
  change (∑ p : Fin k → P, (∏ i, ((pval p i : ℝ)⁻¹)) *
    windowIntegrand (movingCutoff g X) (primeExponent X a) (primeExponent X b) (sortedScore F)
      (fun s => ℓ * x X ^ s) (fun i => primeExponent X (pval p i))) = _
  simp_rw [hterm]
  rw [← sum_filter, ← sum_fiberwise_eq_sum_filter (s := (univ : Finset (Fin k → P)))
    (t := Ioc a b) prod f]
  refine sum_congr rfl fun n hn => ?_
  unfold orderedDegree
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h : prod p = n := (mem_filter.mp hp).2
  dsimp only [f]
  rw [h]

private theorem sorted_tuple_eq_list {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k n : ℕ}
    {p : Fin k → P} (hp : p ∈ orderedTuples P k n) (hsort : Monotone (fun i => (p i).val)) :
    List.ofFn (fun i => (p i).val) = n.primeFactorsList :=
  (tuple_perm hP hp).eq_of_sortedLE hsort.sortedLE_ofFn (Nat.primeFactorsList_sorted n)

private theorem sorted_tuple_mono_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k n : ℕ}
    (hn : 1 < n) (p : Fin k → P) :
    Monotone (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ)) ↔
      Monotone (fun i => (p i).val) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  constructor <;> intro h a b hab
  · have hl := (div_le_div_iff_of_pos_right hlog).mp (h hab)
    exact Nat.cast_le.mp ((Real.log_le_log_iff
      (Nat.cast_pos.mpr (hP _ (p a).property).pos)
      (Nat.cast_pos.mpr (hP _ (p b).property).pos)).mp hl)
  · exact div_le_div_of_nonneg_right (Real.log_le_log
      (Nat.cast_pos.mpr (hP _ (p a).property).pos) (Nat.cast_le.mpr (h hab))) hlog.le

/-- The monotone gate leaves exactly the canonical labelled factorization.
Repeated primes, if present, still have one sorted tuple. -/
theorem orderedDegree_eq {g : Layout} (F : RoughType → ℝ) {X k n : ℕ}
    (hn : 1 < n) (hY : n ≤ Y X) :
    orderedDegree g F X k n =
      if h : k = n.primeFactorsList.length then
        if srPhi (sr2Z (Y X) g.cutoff) n = 1 then
          Real.log (x X) * F (.composite n.primeFactorsList.length (relativePrimeVector n))
        else 0
      else 0 := by
  let Z := sr2Z (Y X) g.cutoff
  let P := roughPrimes X Z
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime := roughPrimes_prime hq
  let T := (orderedTuples P k n).filter (fun p => Monotone (fun i => (p i).val))
  have he : orderedDegree g F X k n = Real.log (x X) *
      ∑ p ∈ T, F (.composite k (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ))) := by
    simp only [orderedDegree, T, sum_filter, sortedScore, sorted_tuple_mono_iff hP hn, P, Z]
  rw [he]
  have hs (p : Fin k → P) (hp : p ∈ T) : List.ofFn (fun i => (p i).val) = n.primeFactorsList :=
    sorted_tuple_eq_list hP (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hrough (p : Fin k → P) (hp : p ∈ T) : srPhi Z n = 1 := by
    refine phi_eq_one_iff.mpr ⟨by omega, fun q hq => ?_⟩
    have hq' : q ∈ List.ofFn (fun i => (p i).val) :=
      (hs p hp).symm ▸ Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq'
    exact roughPrimes_lower (p i).property
  by_cases hk : k = n.primeFactorsList.length
  · rw [dif_pos hk]
    subst k
    by_cases hr : srPhi Z n = 1
    · rw [if_pos hr]
      have hsub (q : ℕ) (hq : q ∈ n.primeFactorsList) : q ∈ P := by
        have hqP := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq
        have hqTop := (Nat.le_of_mem_primeFactors hqP).trans hY
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(phi_eq_one_iff.mp hr).2 q hqP, hqTop⟩,
          Nat.prime_of_mem_primeFactorsList hq⟩
      let p (i : PrimeLabel n) : P := ⟨labelPrime n i, hsub _ (List.get_mem _ _)⟩
      have hpProd : (∏ i, (p i).val) = n := by
        rw [← List.prod_ofFn]
        change (List.ofFn n.primeFactorsList.get).prod = n
        rw [List.ofFn_get, Nat.prod_primeFactorsList (by omega)]
      have hpMono : Monotone (fun i => (p i).val) := by
        change Monotone n.primeFactorsList.get
        rw [← List.sortedLE_ofFn_iff, List.ofFn_get]
        exact Nat.primeFactorsList_sorted n
      have hp : p ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpProd⟩, hpMono⟩
      have hSingle : T = {p} := by
        ext q
        rw [mem_singleton]
        constructor
        · intro hq
          have hEq := List.ofFn_injective ((hs q hq).trans (hs p hp).symm)
          exact funext fun i => Subtype.ext (congrFun hEq i)
        · rintro rfl
          exact hp
      rw [hSingle, sum_singleton]
      rfl
    · rw [if_neg hr, not_nonempty_iff_eq_empty.mp (fun ⟨p, hp⟩ => hr (hrough p hp))]
      simp
  · rw [dif_neg hk]
    have hT : T = ∅ := not_nonempty_iff_eq_empty.mp (fun ⟨p, hp⟩ => hk (by
      have h := congrArg List.length (hs p hp)
      simpa only [List.length_ofFn] using h))
    simp [hT]

/-- Squarefree deletion in a signed degree contributes only on rough
squareful outputs, each carrying at most one sorted tuple. -/
theorem orderedDegree_squarefree_error {g : Layout} (ht : 0 ≤ g.cutoff) {F : RoughType → ℝ}
    {B : ℝ} (hB : 0 ≤ B) {X k a b : ℕ} (hX : 3 ≤ X) (ha : 1 ≤ a) (hb : b ≤ Y X)
    (hCap : ∀ u : Fin k → ℝ, |F (.composite k u)| ≤ B) :
    |(∑ n ∈ Ioc a b, orderedDegree g F X k n) -
      ∑ n ∈ Ioc a b, if Squarefree n then orderedDegree g F X k n else 0| ≤
      4 * B * L X * x X ^ (1 - g.cutoff) := by
  let R := orderedDegree g F X k
  let T := (Ioc a b).filter fun n => ¬ Squarefree n ∧ R n ≠ 0
  have hsub : T ⊆ (Icc 1 (Y X)).filter (DS5Plan.squareful X g.cutoff) := by
    intro n hn
    obtain ⟨hnI, hnsf, hnR⟩ := mem_filter.mp hn
    have hn1 := ha.trans_lt (mem_Ioc.mp hnI).1
    have hY := (mem_Ioc.mp hnI).2.trans hb
    have hR : srPhi (sr2Z (Y X) g.cutoff) n = 1 := by
      by_contra hr
      exact hnR (by simp [R, orderedDegree_eq F hn1 hY, hr])
    obtain ⟨q, hq, hqd⟩ : ∃ q : ℕ, q.Prime ∧ q * q ∣ n := by
      by_contra! h
      exact hnsf (Nat.squarefree_iff_prime_squarefree.mpr h)
    have hqn : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_trans (dvd_mul_right q q) hqd, by omega⟩
    have hXY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
    have hZ : x X ^ g.cutoff ≤ (q : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg X) hXY ht).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((phi_eq_one_iff.mp hR).2 q hqn)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1.le, hY⟩, q, hqn, hZ, by simpa [pow_two] using hqd⟩
  have hsum : (∑ n ∈ Ioc a b, R n) - (∑ n ∈ Ioc a b, if Squarefree n then R n else 0) =
      ∑ n ∈ T, R n := by
    simp only [← sum_sub_distrib, T, sum_filter]
    exact sum_congr rfl fun n _ => by by_cases h : Squarefree n <;> by_cases hz : R n = 0 <;> simp [h, hz]
  change |(∑ n ∈ Ioc a b, R n) - (∑ n ∈ Ioc a b, if Squarefree n then R n else 0)| ≤ _
  rw [hsum]
  have hAtom (n : ℕ) (hn : n ∈ T) : |R n| ≤ B * L X := by
    have hnI := (mem_filter.mp hn).1
    rw [show R n = orderedDegree g F X k n from rfl,
      orderedDegree_eq F (ha.trans_lt (mem_Ioc.mp hnI).1) ((mem_Ioc.mp hnI).2.trans hb)]
    split_ifs with h hR
    · subst k
      rw [abs_mul, abs_of_nonneg (show 0 ≤ Real.log (x X) from Real.log_natCast_nonneg _)]
      exact (mul_le_mul (SieveRangeGap.log_X_le_L (by omega)) (hCap (relativePrimeVector n))
        (abs_nonneg _) (zero_le_one.trans (PowerSavingGap.one_le_L X))).trans_eq (mul_comm _ _)
    · simpa using mul_nonneg hB (zero_le_one.trans (PowerSavingGap.one_le_L X))
    · simpa using mul_nonneg hB (zero_le_one.trans (PowerSavingGap.one_le_L X))
  calc
    _ ≤ ∑ n ∈ T, |R n| := abs_sum_le_sum_abs _ _
    _ ≤ (T.card : ℝ) * (B * L X) := by simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hAtom
    _ ≤ (4 * x X ^ (1 - g.cutoff)) * (B * L X) :=
      mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card hsub)).trans (DS5Pieces.squareful_card_le hX _))
        (mul_nonneg hB (zero_le_one.trans (PowerSavingGap.one_le_L X)))
    _ = _ := by ring

end

end Goldbach.DS6
