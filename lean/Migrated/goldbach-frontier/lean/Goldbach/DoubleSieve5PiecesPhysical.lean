import Goldbach.DoubleSieve5PiecesColumns

/-! The physical table weights as rough single-cofactor and two-cofactor columns. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

theorem rough_indicator_mul (z u v : ℕ) : srPhi z (u * v) = srPhi z u * srPhi z v := by
  by_cases hu : u = 0
  · simp [hu, srPhi]
  by_cases hv : v = 0
  · simp [hv, srPhi]
  have hU := Nat.pos_of_ne_zero hu
  have hV := Nat.pos_of_ne_zero hv
  have hprod : 0 < u * v := Nat.mul_pos hU hV
  simp only [srPhi, hU, hV, hprod, true_and, Nat.primeFactors_mul hu hv, forall_mem_union]
  split_ifs <;> simp_all

theorem rough_indicator_prime (z : ℕ) {p : ℕ} (hp : p.Prime) :
    srPhi z p = if z ≤ p then 1 else 0 := by
  simp [srPhi, hp.pos, hp.primeFactors]

/-- A relative cell is its exact lower-closed and upper-open power band. -/
theorem relativeCell_iff {g : Layout} (hH : 0 < g.H) {n d b : ℕ} (hn : 1 < n) (hd : 0 < d) :
    relativeCell g n d = b ↔
      exponentBand d n ((b : ℝ) / g.H, ((b : ℝ) + 1) / g.H) := by
  have hHr : 0 < (g.H : ℝ) := Nat.cast_pos.mpr hH
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hnr
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnlog := Real.log_pos hnr
  have h1 : 0 ≤ (g.H : ℝ) * (Real.log (d : ℝ) / Real.log n) := by
    exact mul_nonneg hHr.le (div_nonneg (Real.log_natCast_nonneg _) hnlog.le)
  unfold relativeCell Layout.floor exponentBand
  rw [Nat.floor_eq_iff h1, Real.rpow_le_iff_le_log hn0 hd0, Real.lt_rpow_iff_log_lt hd0 hn0]
  rw [mul_comm (g.H : ℝ)]
  exact and_congr ((div_le_iff₀ hHr).symm.trans (le_div_iff₀ hnlog))
    ((lt_div_iff₀ hHr).symm.trans (div_lt_iff₀ hnlog))

def singleColumn (g : Layout) (τ : Table) (n d : ℕ) : ℝ :=
  (((if d = 1 then τ.constant else 0) +
    (if 1 < d ∧ d < n then ordinaryMark g τ n d else 0) : ℤ) : ℝ)

def pairedColumn (g : Layout) (τ : Table) (n p u v : ℕ) : ℝ :=
  ((τ.coeff (.D (relativeCell g n p)) + bandMark g τ n p u : ℤ) : ℝ) +
    (jointMark g τ n p u v : ℝ) / 2

/-- The all-integer extension uses the same roughness cut on every original factor. -/
def undeletedWeight (g : Layout) (τ : Table) (I : ℕ → Finset ℕ) : DSWeight := fun X n =>
  if n ∈ I X ∧ 1 < n then
    let z := sr2Z (Y X) g.cutoff
    (Real.log (x X) / 10 ^ 8) *
      ((∑ d ∈ n.divisors, singleColumn g τ n d * (srPhi z d * srPhi z (n / d))) +
       ∑ p ∈ markedPrimes g n, ∑ u ∈ (n / p).divisors,
          pairedColumn g τ n p u (n / p / u) *
            (srPhi z p * (srPhi z u * srPhi z (n / p / u))))
  else 0

private theorem singleColumn_sum {n : ℕ} (hn : 0 < n) (g : Layout) (τ : Table) :
    (∑ d ∈ n.divisors, singleColumn g τ n d) =
    ((τ.constant + ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), ordinaryMark g τ n d : ℤ) : ℝ) := by
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  simp only [singleColumn, Int.cast_add, ← Int.cast_sum, sum_add_distrib,
    sum_ite_eq', h1, if_true, ← sum_filter]

theorem undeletedWeight_eq {X n : ℕ} (g : Layout) (τ : Table) (I : ℕ → Finset ℕ) :
    undeletedWeight g τ I X n =
      if n ∈ I X ∧ 1 < n then
        Real.log (x X) * srPhi (sr2Z (Y X) g.cutoff) n * scoreByDivisors g τ n else 0 := by
  unfold undeletedWeight
  split_ifs with hn <;> try rfl
  let z := sr2Z (Y X) g.cutoff
  have hn0 : 0 < n := Nat.zero_lt_one.trans hn.2
  have hS : (∑ d ∈ n.divisors, singleColumn g τ n d * (srPhi z d * srPhi z (n / d))) =
      (∑ d ∈ n.divisors, singleColumn g τ n d) * srPhi z n := by
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [← rough_indicator_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have hT :
      (∑ p ∈ markedPrimes g n, ∑ u ∈ (n / p).divisors,
        pairedColumn g τ n p u (n / p / u) * (srPhi z p * (srPhi z u * srPhi z (n / p / u)))) =
      (∑ p ∈ markedPrimes g n, ∑ u ∈ (n / p).divisors, pairedColumn g τ n p u (n / p / u)) *
        srPhi z n := by
    simp only [sum_mul]
    refine sum_congr rfl fun p hp => sum_congr rfl fun u hu => ?_
    have hdp := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
    rw [← rough_indicator_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
      ← rough_indicator_mul, Nat.mul_div_cancel' hdp]
  dsimp only [z] at hS hT ⊢
  rw [hS, hT, singleColumn_sum hn0]
  unfold scoreByDivisors
  dsimp only [z]
  simp only [pairedColumn, Int.cast_add, sum_add_distrib, sum_div, Int.cast_sum]
  ring

theorem weight_eq_undeleted {g : Layout} (hg : 0 < g.H / 4) (τ : Table) (I : ℕ → Finset ℕ)
    (X n : ℕ) :
    weight g τ I X n = if Squarefree n then undeletedWeight g τ I X n else 0 := by
  rw [undeletedWeight_eq]
  by_cases hs : Squarefree n
  · rw [if_pos hs]
    unfold weight supportedScore
    by_cases hi : n ∈ I X
    · by_cases hn : 1 < n
      · simp only [hi, hn, hs, true_and, if_true]
        rw [score_eq_scoreByDivisors hs g τ hg]
        by_cases hp : 0 < n ∧ ∀ q ∈ n.primeFactors, sr2Z (Y X) g.cutoff ≤ q
        · have hφ : srPhi (sr2Z (Y X) g.cutoff) n = 1 := if_pos hp
          simp [hφ]
        · have hφ : srPhi (sr2Z (Y X) g.cutoff) n = 0 := if_neg hp
          simp [hφ]
      · simp [hi, hn]
    · simp [hi]
  · simp [weight, supportedScore, hs]

/-- The roughness of the all-integer extension means the repeated-prime deletion
uses the same threshold as the frozen square-norm contract. -/
theorem weight_eq_undeleted_sub_squareful {g : Layout} (hg : 0 < g.H / 4)
    (ht : 0 ≤ g.cutoff) (τ : Table) (I : ℕ → Finset ℕ) (X n : ℕ) :
    weight g τ I X n = undeletedWeight g τ I X n -
      (if squareful X g.cutoff n then undeletedWeight g τ I X n else 0) := by
  rw [weight_eq_undeleted hg]
  by_cases hs : Squarefree n
  · have hns : ¬ squareful X g.cutoff n := by
      rintro ⟨q, hq, _, hqd⟩
      exact Nat.squarefree_iff_prime_squarefree.mp hs q (Nat.prime_of_mem_primeFactors hq)
        (by simpa [pow_two] using hqd)
    simp [hs, hns]
  · by_cases hz : undeletedWeight g τ I X n = 0
    · simp [hz]
    have hrough : srPhi (sr2Z (Y X) g.cutoff) n = 1 := by
      have hnonzero : srPhi (sr2Z (Y X) g.cutoff) n ≠ 0 := by
        intro hz'
        exact hz (by simp [undeletedWeight_eq, hz'])
      rw [srPhi] at *
      split_ifs at hnonzero ⊢ <;> simp_all
    obtain ⟨hn, hZ⟩ : 0 < n ∧ ∀ q ∈ n.primeFactors, sr2Z (Y X) g.cutoff ≤ q := by
      unfold srPhi at hrough
      split_ifs at hrough with h <;> simp_all
    obtain ⟨q, hq, hqd⟩ : ∃ q, q.Prime ∧ q * q ∣ n := by
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      exact hs
    have hqF : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, (dvd_mul_right _ _).trans hqd, hn.ne'⟩
    have hXY : x X ≤ x (Y X) := by unfold x Y; exact_mod_cast (show X ≤ 2 * X by omega)
    have hmin : x X ^ g.cutoff ≤ q :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hXY ht).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hZ q hqF)))
    have hsf : squareful X g.cutoff n := ⟨q, hqF, hmin, by simpa [pow_two] using hqd⟩
    simp [hs, hsf]

/-- The cover has a single marked divisor and the exact closed strips of its definition. -/
def coverMark (n d : ℕ) : ℝ :=
  if 1 < d ∧ d < n ∧ d ^ 2 ≤ n ∧
      ∃ b ∈ Icc 0 leftLayout.H,
        |Real.log d / Real.log n - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36
  then 10 ^ 5 else 0

def undeletedCover : DSWeight := fun X n =>
  if n ∈ leftExtended X ∧ 1 < n then
    let z := sr2Z (Y X) leftLayout.cutoff
    Real.log (x X) * ∑ d ∈ n.divisors, coverMark n d * (srPhi z d * srPhi z (n / d))
  else 0

theorem properCover_eq_undeleted (X n : ℕ) :
    properCover X n = if Squarefree n then undeletedCover X n else 0 := by
  by_cases hs : Squarefree n
  · rw [if_pos hs]
    unfold properCover undeletedCover
    by_cases h₀ : n ∈ leftExtended X ∧ 1 < n
    · obtain ⟨hi, hn⟩ := h₀
      simp only [hi, hn, hs, true_and, if_true]
      let z := sr2Z (Y X) leftLayout.cutoff
      let test := fun d : ℕ => 1 < d ∧ d < n ∧ d ^ 2 ≤ n ∧
        ∃ b ∈ Icc 0 leftLayout.H,
          |Real.log d / Real.log n - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36
      change (if srPhi z n = 1 then (10 : ℝ) ^ 5 * Real.log (x X) *
        ((n.divisors.filter test).card : ℝ) else 0) =
        Real.log (x X) * ∑ d ∈ n.divisors, coverMark n d * (srPhi z d * srPhi z (n / d))
      have he : (∑ d ∈ n.divisors, coverMark n d * (srPhi z d * srPhi z (n / d))) =
          (∑ d ∈ n.divisors, coverMark n d) * srPhi z n := by
        rw [sum_mul]
        refine sum_congr rfl fun d hd => ?_
        rw [← rough_indicator_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      have hsum : (∑ d ∈ n.divisors, coverMark n d) =
          ((n.divisors.filter test).card : ℝ) * (10 : ℝ) ^ 5 := by
        change (∑ d ∈ n.divisors, if test d then (10 : ℝ) ^ 5 else 0) = _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [he, hsum]
      by_cases h : 0 < n ∧ ∀ q ∈ n.primeFactors, z ≤ q
      · have hφ : srPhi z n = 1 := if_pos h
        simp only [hφ, eq_self, if_true, mul_one]
        ring
      · have hφ : srPhi z n = 0 := if_neg h
        simp [hφ]
    · have hno : ¬ (n ∈ leftExtended X ∧ 1 < n ∧ Squarefree n ∧
          srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1) :=
        fun h => h₀ ⟨h.1, h.2.1⟩
      simp only [hno, h₀, if_false]
  · simp [properCover, hs]

theorem augmented_eq_undeleted (τ : Table) (X n : ℕ) :
    augmented τ X n =
      if Squarefree n then undeletedWeight leftLayout τ leftExtended X n + undeletedCover X n else 0 := by
  rw [augmented, weight_eq_undeleted (show 0 < leftLayout.H / 4 by decide),
    properCover_eq_undeleted]
  split_ifs <;> simp

end
end Goldbach.DS5Pieces
