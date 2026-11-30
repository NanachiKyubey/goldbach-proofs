import Mathlib
import Conjectures.TwinPrimes.PositiveProduct

open Filter
open scoped Topology

namespace OddShiftAux

theorem prime_eq_two (p h : ℕ) (hp : Nat.Prime p) (hph : Nat.Prime (p + h))
    (hh : 0 < h) (hne : ¬ Even h) : p = 2 := by
  rcases hp.eq_two_or_odd' with heq | hodd
  · exact heq
  · have hhodd : Odd h := (Nat.even_or_odd h).resolve_left hne
    have hev : Even (p + h) := hodd.add_odd hhodd
    rcases hph.eq_two_or_odd' with heq | hsumodd
    · have := hp.two_le
      omega
    · exact ((Nat.not_even_iff_odd.mpr hsumodd) hev).elim

theorem card_le_one (n h : ℕ) (hh : 0 < h) (hne : ¬ Even h) :
    ({p ∈ Finset.range (n + 1) | Nat.Prime p ∧ p + h ≤ n ∧ Nat.Prime (p + h)}.card : ℝ) ≤ 1 := by
  have hs : {p ∈ Finset.range (n + 1) | Nat.Prime p ∧ p + h ≤ n ∧ Nat.Prime (p + h)} ⊆ {2} := by
    intro p hp
    obtain ⟨_, hp, _, hph⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_singleton.mpr (prime_eq_two p h hp hph hh hne)
  have hc := Finset.card_le_card hs
  norm_num only [Finset.card_singleton] at hc
  exact_mod_cast hc

theorem local_factor_ge_one (h : ℕ) :
    1 ≤ ∏ p ∈ h.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  apply Finset.one_le_prod₀
  intro p hp
  have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  apply (one_le_div (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr
  linarith

end OddShiftAux

theorem Conjectures.Cuts.Task644c14e9b4903b43acafeb7f : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x5 ≤ x4.sqrt → ¬Even x5 → ↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / (↑x10 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ↑x4 * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, (↑x10 - (1 : ℝ)) / (↑x10 - (2 : ℝ))) / Real.log ↑x4 ^ (2 : ℕ)) := by
  intro ε hε
  let c0 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hc0 : 0 < c0 := Conjectures.TwinPrimes.PositiveProduct
  let C : ℝ := ((283 / 50 : ℝ) + ε) * c0
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (C * (n : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop C 0 2 hC.ne').comp hnat
  have he : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 2 / (C * (n : ℝ)) < 1 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨max N 2, ?_⟩
  intro n h hn hh _hsqrt hodd
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog2 : 0 < Real.log (n : ℝ) ^ 2 := sq_pos_of_pos hlog
  have hCn : 0 < C * (n : ℝ) := mul_pos hC hnpos
  have hbudget : Real.log (n : ℝ) ^ 2 ≤ C * (n : ℝ) := by
    exact ((div_lt_one hCn).mp (hN n ((le_max_left N 2).trans hn))).le
  have hmain : (1 : ℝ) ≤ C * (n : ℝ) / Real.log (n : ℝ) ^ 2 := by
    exact (le_div_iff₀ hlog2).mpr (by simpa using hbudget)
  have hfactor := OddShiftAux.local_factor_ge_one h
  have hmul := mul_le_mul_of_nonneg_left hfactor hCn.le
  have hcompare : C * (n : ℝ) / Real.log (n : ℝ) ^ 2 ≤
      (C * (n : ℝ) * ∏ p ∈ h.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2)) /
        Real.log (n : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [mul_one] using hmul
  exact (OddShiftAux.card_le_one n h hh hodd).trans (hmain.trans hcompare)
