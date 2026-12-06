import Goldbach.LinnikSeries
import Goldbach.Linnik5SeriesAuxMod105

/-!
# Module 5T · the signed singular series for k = 5 and k = 3

The two deliverables of module 5T:

* `lk5_mod105_of` — the modulus-105 certificate for `joint5`, checked by kernel reduction of the
  K = 4 convolution tables `LkG.jointW` at `k = 5, 3` (no hypotheses);
* `lk5_signed_series_of` — the signed lower bound `mainFloor5 - ε ≤ signedMean5 N` for all
  sufficiently large even `N`, from `lk_cutoff`, `lk_arithmetic` and `lk_order_sum`.

The proved K = 4 theorems `lk_orbit_of`, `lk_series_tail_of` and the order mass `16/9` (third
component of `lk_mod105_of`) are reused unchanged. Helper lemmas live in `Goldbach.Lk5T`.
-/

namespace Goldbach

open Finset Filter Goldbach.Linnik Goldbach.Linnik5 Goldbach.LkG

/-- The modulus-105 certificate for `k = 5, 3`, by kernel reduction of convolution tables. -/
theorem lk5_mod105_of : lk5_mod105 := Lk5T.mod105_5

/-- The signed lower bound for `k = 5, 3` for all sufficiently large even targets: the positive
`k = 5` tail is dropped and the subtracted `k = 3` tail costs `coeff3 * (sigma - 16/9)`. -/
theorem lk5_signed_series_of (hc : lk_cutoff) (ha : lk_arithmetic) (hs : lk_order_sum) :
    lk5_signed_series := by
  intro ε hε
  have ht := lk_series_tail_of hc ha hs
  have hD : ∀ d ∈ Nat.divisors 105, eligible d := fun d hd => eligible_of_dvd_105 hd
  have hm := lk5_mod105_of
  have hsum : (∑ d ∈ Nat.divisors 105, orderTerm d) = 16 / 9 := lk_mod105_of.2.2
  have hc0 : (0 : ℝ) ≤ coeff3 := by unfold coeff3; norm_num
  have hc1 : coeff3 ≤ 1 := by unfold coeff3; norm_num
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E =
      ∑ d ∈ Nat.divisors 105, hWeight d * ((5 + 3 * coeff3) * ord d) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    refine sum_nonneg fun d _ => mul_nonneg (hW_nonneg d) ?_
    have : (0 : ℝ) ≤ ord d := by positivity
    positivity
  have hell : ∀ᶠ N : ℕ in atTop, 2 * E / ε + 1 ≤ ell N := by
    filter_upwards [hc.1.eventually_ge_atTop ⌈2 * E / ε + 1⌉₊] with N hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  filter_upwards [ht _ hD 5 (by norm_num) (ε / 2) (by positivity),
    ht _ hD 3 (by norm_num) (ε / 2) (by positivity), hell] with N h5 h3 hl hEven
  have h5 := h5 hEven
  have h3 := h3 hEven
  dsimp only at h5 h3
  rw [hsum] at h5 h3
  set l := ell N with hldef
  have h2E : 0 ≤ 2 * E / ε := by positivity
  have hlR : (0 : ℝ) < l := by linarith
  have hl0 : 0 < l := by exact_mod_cast hlR
  -- per-divisor comparison with the orbit law
  have hper : ∀ d ∈ Nat.divisors 105,
      hWeight d * (orbitProb 5 d N - coeff3 * orbitProb 3 d N) -
        hWeight d * ((5 + 3 * coeff3) * ord d) / l ≤
      hWeight d * (residueProb l 5 d N - coeff3 * residueProb l 3 d N) := by
    intro d hd
    have e5 := abs_le.mp (lk_orbit_of l 5 d N hl0 (hD d hd))
    have e3 := abs_le.mp (lk_orbit_of l 3 d N hl0 (hD d hd))
    push_cast at e5 e3
    have hW := hW_nonneg d
    have key : orbitProb 5 d N - coeff3 * orbitProb 3 d N - (5 + 3 * coeff3) * ord d / l ≤
        residueProb l 5 d N - coeff3 * residueProb l 3 d N := by
      have e : (5 + 3 * coeff3) * (ord d : ℝ) / l =
          5 * ord d / l + coeff3 * (3 * ord d / l) := by ring
      rw [e]
      have m3 := mul_le_mul_of_nonneg_left e3.2 hc0
      nlinarith
    calc hWeight d * (orbitProb 5 d N - coeff3 * orbitProb 3 d N) -
          hWeight d * ((5 + 3 * coeff3) * ord d) / l =
          hWeight d * (orbitProb 5 d N - coeff3 * orbitProb 3 d N -
            (5 + 3 * coeff3) * ord d / l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key hW
  have hsumper := sum_le_sum hper
  rw [sum_sub_distrib, ← sum_div, ← hE] at hsumper
  have hjoint : jointMin5 ≤ joint5 N := hm.1 N
  have hjoint' : joint5 N = ∑ d ∈ Nat.divisors 105,
      hWeight d * (orbitProb 5 d N - coeff3 * orbitProb 3 d N) := rfl
  have hsplitR : ∑ d ∈ Nat.divisors 105, hWeight d * (residueProb l 5 d N -
      coeff3 * residueProb l 3 d N) =
      ∑ d ∈ Nat.divisors 105, hWeight d * residueProb l 5 d N -
      coeff3 * ∑ d ∈ Nat.divisors 105, hWeight d * residueProb l 3 d N := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  have hEl : E / l ≤ ε / 2 := by
    rw [div_le_iff₀ hlR]
    have : 2 * E / ε ≤ l := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hcε : coeff3 * (ε / 2) ≤ ε / 2 := mul_le_of_le_one_left (by positivity) hc1
  unfold signedMean5 mainFloor5
  obtain ⟨h5a, h5b⟩ := h5
  obtain ⟨h3a, h3b⟩ := h3
  have m3 := mul_le_mul_of_nonneg_left h3b hc0
  linarith

end Goldbach
