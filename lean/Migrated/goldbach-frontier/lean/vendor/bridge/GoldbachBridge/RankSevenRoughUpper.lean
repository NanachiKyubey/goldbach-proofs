import GoldbachBridge.DoubleRoughGoldbach
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

private theorem positive_rank_seven_data {Y m : ℕ} (hpos : 0 < rankSevenPositiveWeight Y m) :
    m.primeFactors.card = 7 ∧ Squarefree m ∧
    rankSevenPositiveWeight Y m = divisorFunctional m (fun t => rootWeight 2 (t / Real.log m)) ∧
    ∀ p ∈ m.primeFactors, (2 : ℝ)/10^8 * Real.log m ≤ Real.log p := by
  have hr : m.primeFactors.card = 7 := by
    by_contra hr
    simp [rankSevenPositiveWeight, hr] at hpos
  refine ⟨hr, ?_⟩
  simp only [rankSevenPositiveWeight, if_pos hr] at hpos ⊢
  unfold squareRootCompositeTest at hpos ⊢
  dsimp only at hpos ⊢
  split at hpos
  · rename_i hg
    rw [if_pos hg]
    have hc := hg.2.2.resolve_left (by rintro ⟨hbad,_⟩; omega)
    exact ⟨hg.1, max_eq_left ((lt_max_iff.mp hpos).resolve_right (lt_irrefl _)).le,
      fun p hp => (hc.2 p hp).1⟩
  · simp at hpos

theorem squarefree_divisors_card {m : ℕ} (hs : Squarefree m) :
    m.divisors.card = 2^m.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero]
  calc
    (∏ p ∈ m.primeFactors, (m.factorization p + 1)) = ∏ _p ∈ m.primeFactors, 2 := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by simp

/-- A positive seventh-rank weight has exactly 128 divisor summands. Each
Möbius coefficient is at most one, as is the nonnegative quadratic weight. -/
theorem rank_seven_positive_weight_le (Y m : ℕ) : rankSevenPositiveWeight Y m ≤ 128 := by
  by_cases hpos : 0 < rankSevenPositiveWeight Y m
  · obtain ⟨hr,hs,hweight,_⟩ := positive_rank_seven_data hpos
    have hcard : m.divisors.card = 128 := by rw [squarefree_divisors_card hs, hr]; rfl
    rw [hweight, divisorFunctional]
    calc
      _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
        apply sum_le_sum
        intro d _
        have hratio : 0 ≤ Real.log d / Real.log m := by positivity
        have hclip : max (1-2*(Real.log d / Real.log m)) 0 ≤ 1 :=
          max_le (by linarith) zero_le_one
        have hw : rootWeight 2 (Real.log d / Real.log m) ≤ 1 := by
          simpa [rootWeight] using pow_le_pow_left₀ (le_max_right _ 0) hclip 2
        have hmu : |muReal d| ≤ 1 := by
          unfold muReal
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        calc muReal d * rootWeight 2 (Real.log d / Real.log m)
              ≤ 1 * rootWeight 2 (Real.log d / Real.log m) :=
                mul_le_mul_of_nonneg_right ((le_abs_self _).trans hmu) (sq_nonneg _)
             _ ≤ _ := by simpa using hw
      _ = _ := by simp [hcard]
  · linarith

/-- Every central row contributing positive mass, including its reflected
prime, obeys the same factor cutoff relative to the target. -/
theorem positive_rank_seven_mem_double_rough {Y m : ℕ} (hY : 12 ≤ Y) (hm : m ∈ central Y)
    (hp : (Y-m).Prime) (hpos : 0 < rankSevenPositiveWeight Y m) :
    m ∈ centralDoubleRoughRows Y (10^8) := by
  obtain ⟨_,_,_,hcompact⟩ := positive_rank_seven_data hpos
  refine mem_filter.mpr ⟨hm, ?_, central_prime_rough hY (by norm_num)
    (central_reflect Y m hm).2 hp⟩
  intro p hpf
  linarith only [central_log_le_twice hY hm, hcompact p hpf]

private theorem weight_nonnegative (Y m : ℕ) : 0 ≤ rankSevenPositiveWeight Y m := by
  unfold rankSevenPositiveWeight
  split
  · exact le_max_right _ _
  · exact le_rfl

/-- Any pointwise upper bound on the contributing rows bounds their total
weight by that bound times the number of central doubly rough rows. -/
theorem rank_seven_mass_le_rough_card {Y : ℕ} {s : Set ℕ} {B : ℝ}
    (hY : 12 ≤ Y) (hB : 0 ≤ B)
    (hbound : ∀ m ∈ central Y, m ∈ s → (Y-m).Prime → 0 < rankSevenPositiveWeight Y m →
      rankSevenPositiveWeight Y m ≤ B) :
    rankSevenMassOn Y s ≤ B * ((centralDoubleRoughRows Y (10^8)).card : ℝ) := by
  let A := (central Y).filter (fun m => m ∈ s ∧ (Y-m).Prime ∧ 0 < rankSevenPositiveWeight Y m)
  have hsub : A ⊆ centralDoubleRoughRows Y (10^8) := by
    intro m hm
    obtain ⟨hc,_,hp,hw⟩ := mem_filter.mp hm
    exact positive_rank_seven_mem_double_rough hY hc hp hw
  calc
    rankSevenMassOn Y s = ∑ m ∈ A, rankSevenPositiveWeight Y m := by
      simp only [rankSevenMassOn, A, sum_filter]
      apply sum_congr rfl
      intro m _
      by_cases hs : m ∈ s
      · by_cases hp : (Y-m).Prime
        · by_cases hw : 0 < rankSevenPositiveWeight Y m
          · simp [hs,hp,primeIndicator,hw]
          · have hz := le_antisymm (le_of_not_gt hw) (weight_nonnegative Y m)
            simp [hs,hp,primeIndicator,hz]
        · simp [hs,hp,primeIndicator]
      · simp [hs]
    _ ≤ ∑ _m ∈ A, B := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hc,hs,hp,hw⟩ := mem_filter.mp hm
      exact hbound m hc hs hp hw
    _ = B * A.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) hB

/-- A pointwise bound passes to the full Goldbach scale on every sufficiently
large even target, with the singular series evaluated at that target. -/
theorem rank_seven_rough_envelope {Y : ℕ} {s : Set ℕ} {B : ℝ}
    (hL : 4*(10^8 : ℝ) ≤ Real.log Y) (he : Even Y) (hB : 0 ≤ B)
    (hbound : ∀ m ∈ central Y, m ∈ s → (Y-m).Prime → 0 < rankSevenPositiveWeight Y m →
      rankSevenPositiveWeight Y m ≤ B) :
    rankSevenMassOn Y s ≤ B * doubleRoughConstant (10^8) * goldbachCentralScale Y := by
  have hK : (32 : ℝ) ≤ 10^8 := by norm_num
  calc
    _ ≤ B * ((centralDoubleRoughRows Y (10^8)).card : ℝ) :=
      rank_seven_mass_le_rough_card (twelve_le_of_log_large hK hL) hB hbound
    _ ≤ B * (doubleRoughConstant (10^8) * goldbachCentralScale Y) :=
      mul_le_mul_of_nonneg_left (central_double_rough_rows_bound hK hL he) hB
    _ = _ := (mul_assoc ..).symm

/-- The entire positive seventh-rank mass is uniformly bounded by a constant
times the central Goldbach scale on every even target above the log threshold. -/
theorem rank_seven_positive_mass_upper {Y : ℕ} (hL : 4*(10^8 : ℝ) ≤ Real.log Y) (he : Even Y) :
    rankSevenPositiveMass Y ≤ 128 * doubleRoughConstant (10^8) * goldbachCentralScale Y := by
  have hzero : rankSevenMassOn Y (∅ : Set ℕ) = 0 := by simp [rankSevenMassOn]
  rw [← rank_seven_mass_partition Y Set.univ, Set.compl_univ, hzero, add_zero]
  exact rank_seven_rough_envelope hL he (by norm_num) (fun m _ _ _ _ => rank_seven_positive_weight_le Y m)

/-- The one-sided dyadic crossing interval costs at most a constant times
`J / log Y` of the central Goldbach scale, for every natural width `J`. -/
theorem rank_seven_crossing_mass_linear {Y : ℕ} (hL : 4*(10^8 : ℝ) ≤ Real.log Y)
    (he : Even Y) (J : ℕ) :
    rankSevenMassOn Y {m | InRankSevenCrossing J m} ≤
      (64 * doubleRoughConstant (10^8) * (J : ℝ) / Real.log Y) * goldbachCentralScale Y := by
  have hY := twelve_le_of_log_large (by norm_num : (32 : ℝ) ≤ 10^8) hL
  have hlog : 0 < Real.log Y := lt_of_lt_of_le (by norm_num) hL
  calc
    _ ≤ (64*(J : ℝ)/Real.log Y) * doubleRoughConstant (10^8) * goldbachCentralScale Y :=
      rank_seven_rough_envelope hL he (by positivity) (fun _ hm hc _ hw =>
        (rank_seven_crossing_support hY hm hc hw).1)
    _ = _ := by ring

end GoldbachBridge.RoughReflection
