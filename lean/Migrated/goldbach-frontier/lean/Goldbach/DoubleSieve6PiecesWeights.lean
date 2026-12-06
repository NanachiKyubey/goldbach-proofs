import Goldbach.DoubleSieve6PiecesIntervals
import Goldbach.DoubleSieve5PiecesPhysical
import Goldbach.DoubleSieve5PiecesNorm
import Batteries.Tactic.OpenPrivate

/-! The physical score, its all-integer extension, and exact rectangle
coefficients before applying the two prefixes. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open scoped Classical

noncomputable section

open private norm_of_log_bound from Goldbach.DoubleSieve5PiecesNorm

def singleColumn (g : Grid) (D : Table) (n d : ℕ) : ℝ :=
  ((if d = 1 then D.coeff .constant else
    if 1 < d ∧ d < n then typeIMark g D n d else 0 : ℤ) : ℝ)

def pairedColumn (g : Grid) (D : Table) (base : ℝ) (p u v : ℕ) : ℝ :=
  if below g g.shortLimit base p ∧ 1 < u ∧ 1 < v then
    (D.coeff (.full (g.primeCell (relative base p))) : ℝ) + (splitMark g D base p u v : ℝ) / 2
  else 0

def rectangleKeys (g : Grid) : Finset (ℕ × ℕ × ℕ) :=
  range (g.primeKnots.length + 1) ×ˢ range (g.sideKnots.length + 1) ×ˢ
    range (g.sideKnots.length + 1)

def rectangleCoeff (D : Table) (key : ℕ × ℕ × ℕ) : ℝ :=
  (D.coeff (.full key.1) : ℝ) + (splitCoeff D key.1 key.2.1 key.2.2 : ℝ) / 2

theorem pairedColumn_eq_rectangles (g : Grid) (D : Table) (n : ℝ) (p u v : ℕ) :
    pairedColumn g D n p u v =
      ∑ key ∈ rectangleKeys g,
        if primeTest g key.1 n p ∧ sideTest g key.2.1 n u ∧ sideTest g key.2.2 n v then
          rectangleCoeff D key else 0 := by
  let key := (g.primeCell (relative n p), g.bin g.sideKnots (relative n u),
    g.bin g.sideKnots (relative n v))
  have hkey : key ∈ rectangleKeys g := by
    simp only [rectangleKeys, key, mem_product, mem_range, Nat.lt_succ_iff]
    exact ⟨(Nat.sub_le _ _).trans (bin_le_length _ _ _), bin_le_length _ _ _, bin_le_length _ _ _⟩
  by_cases h : below g g.shortLimit n p ∧ 1 < u ∧ 1 < v
  · have he (i : ℕ × ℕ × ℕ) :
        (primeTest g i.1 n p ∧ sideTest g i.2.1 n u ∧ sideTest g i.2.2 n v) ↔ i = key := by
      simp only [primeTest, sideTest, h.1, h.2.1, h.2.2, true_and, key, Prod.ext_iff]
      simp only [eq_comm]
    simp only [pairedColumn, if_pos h, he, sum_ite_eq', hkey, if_true, rectangleCoeff, key, splitMark]
  · rw [pairedColumn, if_neg h]
    symm
    exact sum_eq_zero fun key _ => if_neg (fun hk => h ⟨hk.1.1, hk.2.1.1, hk.2.2.1⟩)

theorem splitCoeff_swap (D : Table) (c i j : ℕ) : splitCoeff D c i j = splitCoeff D c j i := by
  simp only [splitCoeff, min_comm, max_comm]

private theorem singleColumn_sum {n : ℕ} (hn : 0 < n) (g : Grid) (D : Table) :
    (∑ d ∈ n.divisors, singleColumn g D n d) =
      ((D.coeff .constant + ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
        typeIMark g D n d : ℤ) : ℝ) := by
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  have he (d : ℕ) :
      singleColumn g D n d = ((if d = 1 then D.coeff .constant else 0 : ℤ) : ℝ) +
        ((if 1 < d ∧ d < n then typeIMark g D n d else 0 : ℤ) : ℝ) := by
    by_cases hd : d = 1
    · simp [hd, singleColumn]
    · simp [hd, singleColumn]
  simp only [he, sum_add_distrib, ← Int.cast_sum, sum_ite_eq', h1, if_true, ← sum_filter,
    Int.cast_add]

def undeletedSingle (g : Grid) (D : Table) (t : ℝ) (I : ℕ → ℝ × ℝ) : DSWeight :=
  fun X n =>
    if outputTest (I X) n then
      let z := sr2Z (Y X) t
      (Real.log (x X) / D.scale) *
        ∑ d ∈ n.divisors, singleColumn g D n d * (srPhi z d * srPhi z (n / d))
    else 0

def undeletedPair (g : Grid) (D : Table) (t : ℝ) (I : ℕ → ℝ × ℝ) : DSWeight :=
  fun X n =>
    if outputTest (I X) n then
      let z := sr2Z (Y X) t
      (Real.log (x X) / D.scale) *
        ∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors,
          pairedColumn g D n p u (n / p / u) * (srPhi z p * (srPhi z u * srPhi z (n / p / u)))
    else 0

def undeleted (g : Grid) (D : Table) (t : ℝ) (I : ℕ → ℝ × ℝ) : DSWeight :=
  fun X n => undeletedSingle g D t I X n + undeletedPair g D t I X n

def sharpWeight (g : Grid) (D : Table) (t : ℝ) (I : ℕ → ℝ × ℝ) : DSWeight :=
  fun X n => if outputTest (I X) n ∧ Squarefree n then
    Real.log (x X) * srPhi (sr2Z (Y X) t) n * D.score g (arithmeticType n) else 0

theorem undeleted_eq (g : Grid) (D : Table) (t : ℝ) (I : ℕ → ℝ × ℝ) (X n : ℕ) :
    undeleted g D t I X n = if outputTest (I X) n then
      Real.log (x X) * srPhi (sr2Z (Y X) t) n * scoreByDivisors g D n else 0 := by
  unfold undeleted undeletedSingle undeletedPair
  split_ifs with hn
  · let z := sr2Z (Y X) t
    have hn0 : 0 < n := by exact_mod_cast (zero_lt_one.trans hn.1)
    have hsingle :
        (∑ d ∈ n.divisors, singleColumn g D n d * (srPhi z d * srPhi z (n / d))) =
        (∑ d ∈ n.divisors, singleColumn g D n d) * srPhi z n := by
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      rw [← rough_indicator_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    have hpair :
        (∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors,
          pairedColumn g D n p u (n / p / u) * (srPhi z p * (srPhi z u * srPhi z (n / p / u)))) =
        (∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors, pairedColumn g D n p u (n / p / u)) *
          srPhi z n := by
      simp only [sum_mul]
      refine sum_congr rfl fun p hp => sum_congr rfl fun u hu => ?_
      rw [← rough_indicator_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
        ← rough_indicator_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    have hcut :
        (∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors, pairedColumn g D n p u (n / p / u)) =
        ∑ p ∈ markedPrimes g n, ∑ u ∈ orderedSides (n / p),
          ((D.coeff (.full (g.primeCell (relative n p))) : ℝ) + (splitMark g D n p u (n / p / u) : ℝ) / 2) := by
      rw [markedPrimes, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : below g g.shortLimit n p
      · simp only [pairedColumn, h, true_and, if_true, orderedSides, sum_filter]
      · simp [pairedColumn, h]
    dsimp only [z] at hsingle hpair
    dsimp only
    rw [hsingle, hpair, singleColumn_sum hn0, hcut]
    simp only [scoreByDivisors, Int.cast_add, Int.cast_sum, sum_add_distrib, sum_div]
    ring
  · simp

theorem sharp_eq_undeleted (g : Grid) (D : Table) (t : ℝ) (I : ℕ → ℝ × ℝ) (X n : ℕ) :
    sharpWeight g D t I X n = if Squarefree n then undeleted g D t I X n else 0 := by
  rw [undeleted_eq]
  by_cases h : Squarefree n
  · simp [sharpWeight, h, score_arithmetic_eq h]
  · simp [sharpWeight, h]

theorem sharp_eq_undeleted_sub_squareful (g : Grid) (D : Table) {t : ℝ} (ht : 0 ≤ t)
    (I : ℕ → ℝ × ℝ) (X n : ℕ) :
    sharpWeight g D t I X n = undeleted g D t I X n -
      (if DS5Plan.squareful X t n then undeleted g D t I X n else 0) := by
  rw [sharp_eq_undeleted]
  by_cases hs : Squarefree n
  · have hns : ¬ DS5Plan.squareful X t n := by
      rintro ⟨q, hq, _, hd⟩
      exact Nat.squarefree_iff_prime_squarefree.mp hs q
        (Nat.prime_of_mem_primeFactors hq) (by simpa [pow_two] using hd)
    simp [hs, hns]
  · by_cases hz : undeleted g D t I X n = 0
    · simp [hs, hz]
    have hnonzero : srPhi (sr2Z (Y X) t) n ≠ 0 :=
      fun hp => hz (by simp [undeleted_eq, hp])
    have hrough : 0 < n ∧ ∀ q ∈ n.primeFactors, sr2Z (Y X) t ≤ q := by
      by_contra h
      exact hnonzero (if_neg h)
    obtain ⟨q, hq, hd⟩ : ∃ q, q.Prime ∧ q * q ∣ n := by
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      exact hs
    have hqF := Nat.mem_primeFactors.mpr ⟨hq, (dvd_mul_right _ _).trans hd, hrough.1.ne'⟩
    have hXY : x X ≤ x (Y X) := by unfold x Y; exact_mod_cast (show X ≤ 2 * X by omega)
    have hmin : x X ^ t ≤ (q : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hXY ht).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hrough.2 q hqF)))
    simp [hs, show DS5Plan.squareful X t n from ⟨q, hqF, hmin, by simpa [pow_two] using hd⟩]

def coefficientBudget (D : Table) : ℝ := 1 + (D.entries.map fun entry => |(entry.2 : ℝ)|).sum

theorem coefficientBudget_pos (D : Table) : 0 < coefficientBudget D := by
  unfold coefficientBudget
  have hn : 0 ≤ (D.entries.map fun entry => |(entry.2 : ℝ)|).sum := by
    apply List.sum_nonneg
    simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using
      (fun entry : Key × ℤ => fun _ : entry ∈ D.entries => abs_nonneg (entry.2 : ℝ))
  linarith

theorem coeff_abs_le (D : Table) (key : Key) :
    |(D.coeff key : ℝ)| ≤ coefficientBudget D := by
  have hlist (entries : List (Key × ℤ)) :
      |(((entries.map fun entry => if entry.1 = key then entry.2 else 0).sum : ℤ) : ℝ)| ≤
        (entries.map fun entry => |(entry.2 : ℝ)|).sum := by
    induction entries with
    | nil => simp
    | cons a entries ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      apply (abs_add_le _ _).trans
      apply add_le_add _ ih
      split_ifs <;> simp
  exact (hlist D.entries).trans (le_add_of_nonneg_left zero_le_one)

theorem paired_abs_le (g : Grid) (D : Table) (base : ℝ) (p u v : ℕ) :
    |pairedColumn g D base p u v| ≤ 2 * coefficientBudget D := by
  unfold pairedColumn
  split_ifs
  · refine (abs_add_le _ _).trans ?_
    rw [splitMark, splitCoeff, Int.cast_add, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := abs_add_le
      (D.coeff (.split (g.primeCell (relative base p))
        (min (g.bin g.sideKnots (relative base u)) (g.bin g.sideKnots (relative base v))) none) : ℝ)
      (D.coeff (.split (g.primeCell (relative base p))
        (min (g.bin g.sideKnots (relative base u)) (g.bin g.sideKnots (relative base v)))
        (some (max (g.bin g.sideKnots (relative base u)) (g.bin g.sideKnots (relative base v))))) : ℝ)
    have hsum := h.trans (add_le_add (coeff_abs_le D _) (coeff_abs_le D _))
    linarith only [coeff_abs_le D (.full (g.primeCell (relative base p))), hsum]
  · simp [(coefficientBudget_pos D).le]

theorem single_abs_le (g : Grid) (D : Table) (n d : ℕ) :
    |singleColumn g D n d| ≤ coefficientBudget D := by
  unfold singleColumn typeIMark
  split_ifs <;> first | exact coeff_abs_le D _ | simpa using (coefficientBudget_pos D).le

theorem phi_abs_le (z n : ℕ) : |srPhi z n| ≤ 1 := by
  unfold srPhi
  split_ifs <;> norm_num

theorem abs_divisor_sum_le (n : ℕ) (f : ℕ → ℝ) {B : ℝ}
    (h : ∀ d ∈ n.divisors, |f d| ≤ B) :
    |∑ d ∈ n.divisors, f d| ≤ (n.divisors.card : ℝ) * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]

theorem abs_prime_divisor_sum_le {n : ℕ} (hn : 0 < n)
    (f : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p ∈ n.primeFactors, ∀ u ∈ (n / p).divisors, |f p u| ≤ B) :
    |∑ p ∈ n.primeFactors, ∑ u ∈ (n / p).divisors, f p u| ≤
      (n.divisors.card : ℝ) ^ 2 * B := by
  have hp : n.primeFactors ⊆ n.divisors := fun p hp =>
    Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hn.ne'⟩
  have hinner (p : ℕ) (hp : p ∈ n.primeFactors) :
      |∑ u ∈ (n / p).divisors, f p u| ≤ (n.divisors.card : ℝ) * B :=
    (abs_divisor_sum_le _ _ (h p hp)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne'
        (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))))) hB)
  calc
    _ ≤ ∑ p ∈ n.primeFactors, |∑ u ∈ (n / p).divisors, f p u| := abs_sum_le_sum_abs _ _
    _ ≤ (n.primeFactors.card : ℝ) * ((n.divisors.card : ℝ) * B) := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hinner
    _ ≤ (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) * B) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hp)) (by positivity)
    _ = _ := by ring

theorem undeleted_abs_le (g : Grid) (D : Table) (hD : D.Valid) (t : ℝ)
    (I : ℕ → ℝ × ℝ) {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) :
    |undeleted g D t I X n| ≤ 3 * coefficientBudget D * Real.log (x X) * (n.divisors.card : ℝ) ^ 2 := by
  have hscale : (1 : ℝ) ≤ D.scale := by exact_mod_cast (show 1 ≤ D.scale from hD)
  have hl : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX).le
  have hB := (coefficientBudget_pos D).le
  have hdiv : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩)
  have hdiv' : (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := by nlinarith
  have hs : Real.log (x X) / D.scale ≤ Real.log (x X) := div_le_self hl hscale
  unfold undeleted undeletedSingle undeletedPair
  split_ifs
  · dsimp only
    rw [← mul_add, abs_mul, abs_of_nonneg (div_nonneg hl (Nat.cast_nonneg _))]
    refine (mul_le_mul hs (abs_add_le _ _) (abs_nonneg _) hl).trans ?_
    rw [show 3 * coefficientBudget D * Real.log (x X) * (n.divisors.card : ℝ) ^ 2 =
      Real.log (x X) * (3 * coefficientBudget D * (n.divisors.card : ℝ) ^ 2) by ring]
    apply mul_le_mul_of_nonneg_left _ hl
    let z := sr2Z (Y X) t
    have hsingle := abs_divisor_sum_le n
      (fun d => singleColumn g D n d * (srPhi z d * srPhi z (n / d)))
      (fun d _ => by
        simp only [abs_mul]
        exact (mul_le_mul (single_abs_le _ _ _ _) (mul_le_mul (phi_abs_le _ _) (phi_abs_le _ _)
          (abs_nonneg _) zero_le_one) (by positivity) hB).trans_eq (by ring))
    have hpair := abs_prime_divisor_sum_le hn
      (fun p u => pairedColumn g D n p u (n / p / u) * (srPhi z p * (srPhi z u * srPhi z (n / p / u))))
      (show 0 ≤ 2 * coefficientBudget D by positivity)
      (fun p _ u _ => by
        simp only [abs_mul]
        apply (mul_le_mul (paired_abs_le _ _ _ _ _ _) (mul_le_mul (phi_abs_le _ _)
          (mul_le_mul (phi_abs_le _ _) (phi_abs_le _ _) (abs_nonneg _) zero_le_one)
          (by positivity) zero_le_one) (by positivity) (by positivity)).trans_eq
        ring)
    dsimp only [z] at hsingle hpair
    have hsingle' := hsingle.trans (mul_le_mul_of_nonneg_right hdiv' hB)
    nlinarith only [hsingle', hpair]
  · rw [zero_add, abs_zero]
    positivity

theorem sharpWeight_norm (g : Grid) (D : Table) (hD : D.Valid) {t : ℝ} (ht : 1 / 8 < t)
    (I : ℕ → ℝ × ℝ) : dsNorm (sharpWeight g D t I) := by
  let B := 3 * coefficientBudget D * 128 ^ 2
  have hB : 0 < B := by positivity [coefficientBudget_pos D]
  apply norm_of_log_bound _ hB
  intro X n hX hnY
  have hl : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX).le
  rw [sharp_eq_undeleted]
  by_cases hsq : Squarefree n
  · rw [if_pos hsq]
    let z := sr2Z (Y X) t
    by_cases hr : srPhi z n = 1
    · have hdeg := rough_length_le_seven hX (Nat.pos_of_ne_zero hsq.ne_zero) hnY ht hr
      have hcard : n.divisors.card = 2 ^ n.primeFactorsList.length := by
        simpa only [labelProduct_univ hsq, card_univ, Fintype.card_fin] using
          (labelProduct_card_divisors hsq (univ : Finset (PrimeLabel n)))
      have hcap : (n.divisors.card : ℝ) ≤ 128 := by
        rw [hcard, Nat.cast_pow]
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdeg).trans_eq (by norm_num)
      exact (undeleted_abs_le g D hD t I hX (Nat.pos_of_ne_zero hsq.ne_zero)).trans (by
        have hcoef : 0 ≤ 3 * coefficientBudget D * Real.log (x X) :=
          mul_nonneg (mul_nonneg (by norm_num) (coefficientBudget_pos D).le) hl
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 2) hcoef
        dsimp only [B]
        nlinarith only [h])
    · have hz : srPhi z n = 0 := by unfold srPhi at *; split_ifs at hr ⊢ <;> simp_all
      rw [undeleted_eq]
      dsimp only [z] at hz
      simp [hz, mul_nonneg hB.le hl]
  · simp [hsq, mul_nonneg hB.le hl]

end

end Goldbach.DS6.Pieces
