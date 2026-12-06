import Goldbach.SieveRange3MeanAuxMass

/-! Replacing the cells relative to `n` by the cells relative to `X`: a changed numerator
forces a prime of `n` into a moving cell boundary window. -/

namespace Goldbach.SieveRange3Mean

open Finset Filter
open SieveRange2Mean (primeExponent)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Topology

noncomputable section

/-- A prime in the window of a cell boundary `c / 960`, `139 ≤ c ≤ 549`. -/
def badPrime (X q : ℕ) : Prop := ∃ c : ℕ, c ∈ Icc 139 549 ∧ q ∈ windowSet X ((c : ℝ) / 960)

lemma cell_le_of_le {m n q : ℕ} (hn : 1 < n) (hnm : n ≤ m) (hq : 0 < q) :
    sr3Cell m q ≤ sr3Cell n q := by
  unfold sr3Cell
  apply Nat.floor_le_floor
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlognm : Real.log n ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast (zero_lt_one.trans hn)) (by exact_mod_cast hnm)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  exact div_le_div_of_nonneg_left (by positivity) hlogn hlognm

lemma cell_ge_self {X q : ℕ} (hX : 1 < X) (hq : sr2Z X sr3Theta ≤ q) : 138 ≤ sr3Cell X q := by
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hx1
  have hpz : (X : ℝ) ^ sr3Theta ≤ (q : ℝ) := (z_ge X).trans (by exact_mod_cast hq)
  have hlogp : sr3Theta * Real.log (X : ℝ) ≤ Real.log q := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpz
  unfold sr3Cell
  apply Nat.le_floor
  rw [le_div_iff₀ hlogX]
  have ht : sr3Theta = 23 / 160 := rfl
  rw [ht] at hlogp
  push_cast
  nlinarith

lemma omega_le_six {X n : ℕ} (hX : 1 < X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr3Theta) n = 1) : n.primeFactors.card ≤ 6 := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp hn).1
    omega
  refine le_trans ?_ (factor_count_le hX hn hrough)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun p hp => ?_
  exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
    (Nat.dvd_of_mem_primeFactors hp)

lemma card_squarefree_divisors_le {X n : ℕ} (hX : 1 < X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr3Theta) n = 1) :
    ((n.divisors.filter Squarefree).card : ℝ) ≤ 64 := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp hn).1
    omega
  have h := sum_squarefree_divisors hn0 (M := ℕ) (fun _ => 1)
  rw [← card_eq_sum_ones] at h
  have hlen : ((primeList n).sublists.map (fun _ => (1 : ℕ))).sum = 2 ^ (primeList n).length := by
    rw [← List.length_sublists]
    simp
  rw [h, hlen, primeList_length]
  have h6 := omega_le_six hX hn hrough
  have : 2 ^ n.primeFactors.card ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) h6
  have : (2 ^ n.primeFactors.card : ℕ) ≤ 64 := by simpa using this
  exact_mod_cast this

lemma bad_of_ne {X n d : ℕ} (hX : 16 ≤ X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr3Theta) n = 1) (hd : d ∈ n.divisors)
    (hne : sr3Num (d.primeFactorsList.map (sr3Cell n)) ≠
      sr3Num (d.primeFactorsList.map (sr3Cell X))) :
    ∃ q ∈ n.primeFactors, badPrime X q := by
  have hn1 : 1 < n := by
    have := (mem_Ioc.mp hn).1
    omega
  have hn0 : n ≠ 0 := by omega
  have hnX : n ≤ X := (mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _)
  have hX1 : 1 < X := by omega
  have hcne : d.primeFactorsList.map (sr3Cell n) ≠ d.primeFactorsList.map (sr3Cell X) :=
    fun h => hne (by rw [h])
  obtain ⟨q, hq, hqne⟩ : ∃ q ∈ d.primeFactorsList, sr3Cell n q ≠ sr3Cell X q := by
    by_contra! hall
    exact hcne (List.map_congr_left hall)
  have hdn := Nat.dvd_of_mem_divisors hd
  have hqp := Nat.prime_of_mem_primeFactorsList hq
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, (Nat.dvd_of_mem_primeFactorsList hq).trans hdn, hn0⟩
  have hZ := rough_prime_ge hrough hqn
  have hle := cell_le_of_le hn1 hnX hqp.pos
  have hlt : sr3Cell X q < sr3Cell n q := lt_of_le_of_ne hle (Ne.symm hqne)
  have h138 := cell_ge_self hX1 hZ
  have h548 : sr3Cell X q ≤ 548 := by
    by_cases h0 : sr3Num (d.primeFactorsList.map (sr3Cell X)) = 0
    · have hn' : sr3Num (d.primeFactorsList.map (sr3Cell n)) ≠ 0 := by rwa [h0] at hne
      have := (eligible_entry_le (cells_sorted hn1 d) hn' (sr3Cell n q)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
      omega
    · exact (eligible_entry_le (cells_sorted hX1 d) h0 (sr3Cell X q)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
  refine ⟨q, hqn, sr3Cell X q + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  set c := sr3Cell X q + 1 with hc
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have hn1r : (1 : ℝ) < n := by exact_mod_cast hn1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1r
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hx1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
  have hqle : q ≤ X / 2 := (Nat.le_of_dvd (by omega)
    ((Nat.dvd_of_mem_primeFactorsList hq).trans hdn)).trans (mem_Ioc.mp hn).2
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.pos, by unfold Y; omega⟩, hqp, ?_, ?_⟩
  · -- lower end
    have hcn : c ≤ sr3Cell n q := hlt
    have hval : (c : ℝ) ≤ 960 * Real.log q / Real.log n :=
      (Nat.le_floor_iff (by positivity)).mp hcn
    have hlog : (c : ℝ) / 960 * Real.log n ≤ Real.log q := by
      rw [le_div_iff₀ hlogn] at hval
      linarith
    have hn4 : x X / 4 ≤ (n : ℝ) := (real_gt_of_mem_I hn).le
    have hx4 : 0 < x X / 4 := by unfold x; positivity
    calc (x X / 4) ^ ((c : ℝ) / 960) ≤ (n : ℝ) ^ ((c : ℝ) / 960) :=
          Real.rpow_le_rpow hx4.le hn4 (by positivity)
      _ ≤ q := by
          rw [← Real.exp_log (Real.rpow_pos_of_pos (by linarith) _), ← Real.exp_log hq0,
            Real.log_rpow (by linarith)]
          exact Real.exp_le_exp.mpr hlog
  · -- upper end
    have hcX : sr3Cell X q < c := by omega
    have hval : 960 * Real.log q / Real.log X < (c : ℝ) :=
      (Nat.floor_lt (by positivity)).mp hcX
    have hlog : Real.log q < (c : ℝ) / 960 * Real.log X := by
      rw [div_lt_iff₀ hlogX] at hval
      linarith
    have : (q : ℝ) < x X ^ ((c : ℝ) / 960) := by
      unfold x
      rw [← Real.exp_log (Real.rpow_pos_of_pos hx0 _), ← Real.exp_log hq0, Real.log_rpow hx0]
      exact Real.exp_lt_exp.mpr hlog
    exact this.le

/-- The number of boundary primes of `n`. -/
def badCount (X n : ℕ) : ℝ := ((n.divisors.filter fun q => q.Prime ∧ badPrime X q).card : ℝ)

lemma numSum_diff_le {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr3Theta) n = 1) :
    |numSum n n - numSum X n| ≤ 2 ^ 31 * badCount X n := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp hn).1
    omega
  have hbad0 : 0 ≤ badCount X n := Nat.cast_nonneg _
  have hterm : ∀ d ∈ n.divisors.filter Squarefree,
      |(sr3Num (d.primeFactorsList.map (sr3Cell n)) : ℝ) -
        (sr3Num (d.primeFactorsList.map (sr3Cell X)) : ℝ)| ≤ 2 ^ 25 * badCount X n := by
    intro d hd
    by_cases heq : sr3Num (d.primeFactorsList.map (sr3Cell n)) =
        sr3Num (d.primeFactorsList.map (sr3Cell X))
    · rw [heq, sub_self, abs_zero]
      positivity
    · obtain ⟨q, hq, hbad⟩ := bad_of_ne hX hn hrough (mem_filter.mp hd).1 heq
      have h1 : (1 : ℝ) ≤ badCount X n := by
        unfold badCount
        have : 0 < (n.divisors.filter fun q => q.Prime ∧ badPrime X q).card :=
          card_pos.mpr ⟨q, mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨Nat.dvd_of_mem_primeFactors hq, hn0⟩, Nat.prime_of_mem_primeFactors hq, hbad⟩⟩
        exact_mod_cast this
      calc _ ≤ |(sr3Num (d.primeFactorsList.map (sr3Cell n)) : ℝ)| +
              |(sr3Num (d.primeFactorsList.map (sr3Cell X)) : ℝ)| := abs_sub _ _
        _ ≤ 2 ^ 24 + 2 ^ 24 := add_le_add (sr3Num_abs_le _) (sr3Num_abs_le _)
        _ ≤ 2 ^ 25 * badCount X n := by nlinarith
  unfold numSum
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ d ∈ n.divisors.filter Squarefree,
        |(sr3Num (d.primeFactorsList.map (sr3Cell n)) : ℝ) -
          (sr3Num (d.primeFactorsList.map (sr3Cell X)) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors.filter Squarefree, 2 ^ 25 * badCount X n := sum_le_sum hterm
    _ = ((n.divisors.filter Squarefree).card : ℝ) * (2 ^ 25 * badCount X n) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 64 * (2 ^ 25 * badCount X n) :=
        mul_le_mul_of_nonneg_right (card_squarefree_divisors_le (by omega) hn hrough)
          (by positivity)
    _ = 2 ^ 31 * badCount X n := by ring

end
end Goldbach.SieveRange3Mean
