import Goldbach.SieveRange4MeanAuxMass

/-! Replacing the cells relative to `n` by the cells relative to `X`: a changed numerator
forces a prime of `n` into a moving cell boundary window. The eligibility `d ^ 1001 ≤ n ^ 572`
of the marks refers to `n` on both sides, so it plays no role here. (The stage-3 facts
`cell_le_of_le`, `omega_le_six` and `card_squarefree_divisors_le` of this file now live in
`SieveRange4MeanAuxSigns`.) -/

namespace Goldbach.SieveRange4Mean

open Finset Filter
open SieveRange2Mean (primeExponent)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Topology

noncomputable section

/-- A prime in the window of a cell boundary `c / 1001`, `144 ≤ c ≤ 572`: the eligible marks have
cells in `[143, 571]`. -/
def badPrime (X q : ℕ) : Prop := ∃ c : ℕ, c ∈ Icc 144 572 ∧ q ∈ windowSet X ((c : ℝ) / 1001)

lemma cell_ge_self {X q : ℕ} (hX : 1 < X) (hq : sr2Z X sr4Theta ≤ q) : 143 ≤ sr4Cell X q := by
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hx1
  have hpz : (X : ℝ) ^ sr4Theta ≤ (q : ℝ) := (z_ge X).trans (by exact_mod_cast hq)
  have hlogp : sr4Theta * Real.log (X : ℝ) ≤ Real.log q := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hpz
  unfold sr4Cell
  apply Nat.le_floor
  rw [le_div_iff₀ hlogX]
  have ht : sr4Theta = 1 / 7 := rfl
  rw [ht] at hlogp
  push_cast
  nlinarith

lemma bad_of_ne {X n d : ℕ} (hX : 16 ≤ X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr4Theta) n = 1) (hd : d ∈ n.divisors)
    (hne : sr4Num (d.primeFactorsList.map (sr4Cell n)) ≠
      sr4Num (d.primeFactorsList.map (sr4Cell X))) :
    ∃ q ∈ n.primeFactors, badPrime X q := by
  have hn1 : 1 < n := by
    have := (mem_Ioc.mp hn).1
    omega
  have hn0 : n ≠ 0 := by omega
  have hnX : n ≤ X := (mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _)
  have hX1 : 1 < X := by omega
  have hcne : d.primeFactorsList.map (sr4Cell n) ≠ d.primeFactorsList.map (sr4Cell X) :=
    fun h => hne (by rw [h])
  obtain ⟨q, hq, hqne⟩ : ∃ q ∈ d.primeFactorsList, sr4Cell n q ≠ sr4Cell X q := by
    by_contra! hall
    exact hcne (List.map_congr_left hall)
  have hdn := Nat.dvd_of_mem_divisors hd
  have hqp := Nat.prime_of_mem_primeFactorsList hq
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, (Nat.dvd_of_mem_primeFactorsList hq).trans hdn, hn0⟩
  have hZ := rough_prime_ge hrough hqn
  have hle := cell_le_of_le hn1 hnX hqp.pos
  have hlt : sr4Cell X q < sr4Cell n q := lt_of_le_of_ne hle (Ne.symm hqne)
  have h143 := cell_ge_self hX1 hZ
  have h571 : sr4Cell X q ≤ 571 := by
    by_cases h0 : sr4Num (d.primeFactorsList.map (sr4Cell X)) = 0
    · have hn' : sr4Num (d.primeFactorsList.map (sr4Cell n)) ≠ 0 := by rwa [h0] at hne
      have := (eligible_entry_le (cells_sorted hn1 d) hn' (sr4Cell n q)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
      omega
    · exact (eligible_entry_le (cells_sorted hX1 d) h0 (sr4Cell X q)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)).2
  refine ⟨q, hqn, sr4Cell X q + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  set c := sr4Cell X q + 1 with hc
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
    have hcn : c ≤ sr4Cell n q := hlt
    have hval : (c : ℝ) ≤ 1001 * Real.log q / Real.log n :=
      (Nat.le_floor_iff (by positivity)).mp hcn
    have hlog : (c : ℝ) / 1001 * Real.log n ≤ Real.log q := by
      rw [le_div_iff₀ hlogn] at hval
      linarith
    have hn4 : x X / 4 ≤ (n : ℝ) := (real_gt_of_mem_I hn).le
    have hx4 : 0 < x X / 4 := by unfold x; positivity
    calc (x X / 4) ^ ((c : ℝ) / 1001) ≤ (n : ℝ) ^ ((c : ℝ) / 1001) :=
          Real.rpow_le_rpow hx4.le hn4 (by positivity)
      _ ≤ q := by
          rw [← Real.exp_log (Real.rpow_pos_of_pos (by linarith) _), ← Real.exp_log hq0,
            Real.log_rpow (by linarith)]
          exact Real.exp_le_exp.mpr hlog
  · -- upper end
    have hcX : sr4Cell X q < c := by omega
    have hval : 1001 * Real.log q / Real.log X < (c : ℝ) :=
      (Nat.floor_lt (by positivity)).mp hcX
    have hlog : Real.log q < (c : ℝ) / 1001 * Real.log X := by
      rw [div_lt_iff₀ hlogX] at hval
      linarith
    have : (q : ℝ) < x X ^ ((c : ℝ) / 1001) := by
      unfold x
      rw [← Real.exp_log (Real.rpow_pos_of_pos hx0 _), ← Real.exp_log hq0, Real.log_rpow hx0]
      exact Real.exp_lt_exp.mpr hlog
    exact this.le

/-- The number of boundary primes of `n`. -/
def badCount (X n : ℕ) : ℝ := ((n.divisors.filter fun q => q.Prime ∧ badPrime X q).card : ℝ)

lemma numSum_diff_le {X n : ℕ} (hX : 16 ≤ X) (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X sr4Theta) n = 1) :
    |numSum n n - numSum X n| ≤ 2 ^ 31 * badCount X n := by
  have hn0 : n ≠ 0 := by
    have := (mem_Ioc.mp hn).1
    omega
  have hbad0 : 0 ≤ badCount X n := Nat.cast_nonneg _
  have hterm : ∀ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572),
      |(sr4Num (d.primeFactorsList.map (sr4Cell n)) : ℝ) -
        (sr4Num (d.primeFactorsList.map (sr4Cell X)) : ℝ)| ≤ 2 ^ 25 * badCount X n := by
    intro d hd
    by_cases heq : sr4Num (d.primeFactorsList.map (sr4Cell n)) =
        sr4Num (d.primeFactorsList.map (sr4Cell X))
    · rw [heq, sub_self, abs_zero]
      positivity
    · obtain ⟨q, hq, hbad⟩ := bad_of_ne hX hn hrough (mem_filter.mp hd).1 heq
      have h1 : (1 : ℝ) ≤ badCount X n := by
        unfold badCount
        have : 0 < (n.divisors.filter fun q => q.Prime ∧ badPrime X q).card :=
          card_pos.mpr ⟨q, mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨Nat.dvd_of_mem_primeFactors hq, hn0⟩, Nat.prime_of_mem_primeFactors hq, hbad⟩⟩
        exact_mod_cast this
      calc _ ≤ |(sr4Num (d.primeFactorsList.map (sr4Cell n)) : ℝ)| +
              |(sr4Num (d.primeFactorsList.map (sr4Cell X)) : ℝ)| := abs_sub _ _
        _ ≤ 2 ^ 24 + 2 ^ 24 := add_le_add (sr4Num_abs_le _) (sr4Num_abs_le _)
        _ ≤ 2 ^ 25 * badCount X n := by nlinarith
  have hcard : ((n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572)).card : ℝ) ≤ 64 := by
    have hsub : n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572) ⊆
        n.divisors.filter Squarefree := by
      intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
    exact le_trans (by exact_mod_cast card_le_card hsub)
      (card_squarefree_divisors_le (by omega) hn hrough)
  unfold numSum
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572),
        |(sr4Num (d.primeFactorsList.map (sr4Cell n)) : ℝ) -
          (sr4Num (d.primeFactorsList.map (sr4Cell X)) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572),
        2 ^ 25 * badCount X n := sum_le_sum hterm
    _ = ((n.divisors.filter (fun d => Squarefree d ∧ d ^ 1001 ≤ n ^ 572)).card : ℝ) *
        (2 ^ 25 * badCount X n) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 64 * (2 ^ 25 * badCount X n) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 ^ 31 * badCount X n := by ring

end
end Goldbach.SieveRange4Mean
