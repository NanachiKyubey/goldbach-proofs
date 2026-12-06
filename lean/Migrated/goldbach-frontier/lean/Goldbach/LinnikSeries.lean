import Goldbach.LinnikSeriesAuxMod105
import Goldbach.LinnikSeriesAuxTailMain

/-!
# Module G · the signed singular series (12)–(13)

The four deliverables of module G:

* `lk_orbit_of` — the actual exponent law against the joint cyclic orbit law (no hypotheses);
* `lk_series_tail_of` — the tail (12) for the actual varying targets, from `lk_cutoff`,
  `lk_arithmetic` and `lk_order_sum`;
* `lk_mod105_of` — the modulus-105 certificate, checked by kernel reduction (no hypotheses);
* `lk_signed_series_of` — the signed lower bound (13) with the floor `mainFloor`.

Helper lemmas live in `Goldbach.LkG` (files `LinnikSeriesAux*.lean`).
-/

namespace Goldbach.LkG

open Goldbach.Linnik

lemma eligible_of_dvd_105 {d : ℕ} (hd : d ∈ Nat.divisors 105) : eligible d := by
  have hdvd : d ∣ 105 := Nat.dvd_of_mem_divisors hd
  have hsq : Squarefree 105 := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]
  exact ⟨Odd.of_dvd_nat (by decide) hdvd, Squarefree.squarefree_of_dvd hdvd hsq⟩

end Goldbach.LkG

namespace Goldbach

open Finset Filter Goldbach.Linnik Goldbach.LkG

/-- The actual exponent law is within `k o_d / l` of the joint uniform cyclic law. -/
theorem lk_orbit_of : lk_orbit := orbit_main

/-- The series tail (12) for fixed retained divisors and the actual varying targets. -/
theorem lk_series_tail_of (hc : lk_cutoff) (ha : lk_arithmetic) (hs : lk_order_sum) :
    lk_series_tail :=
  series_tail_main hc ha hs

/-- The modulus-105 certificate, by kernel reduction of structural convolution tables. -/
theorem lk_mod105_of : lk_mod105 := mod105_main

/-- The signed lower bound (13) for all sufficiently large even targets. -/
theorem lk_signed_series_of (hc : lk_cutoff) (ha : lk_arithmetic) (hs : lk_order_sum) :
    lk_signed_series := by
  intro ε hε
  have ht := lk_series_tail_of hc ha hs
  have hD : ∀ d ∈ Nat.divisors 105, eligible d := fun d hd => eligible_of_dvd_105 hd
  have hm := lk_mod105_of
  have hsum : (∑ d ∈ Nat.divisors 105, orderTerm d) = 16 / 9 := hm.2.2
  have hlin : (0 : ℝ) ≤ linear := by unfold linear; norm_num
  have hbias : (0 : ℝ) ≤ bias := by unfold bias; norm_num
  have hlb : linear + bias ≤ 1 := by unfold linear bias; norm_num
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E =
      ∑ d ∈ Nat.divisors 105, hWeight d * ((4 + 3 * linear + 2 * bias) * ord d) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    refine sum_nonneg fun d _ => mul_nonneg (hW_nonneg d) ?_
    have : (0 : ℝ) ≤ ord d := by positivity
    positivity
  have hell : ∀ᶠ N : ℕ in atTop, 2 * E / ε + 1 ≤ ell N := by
    filter_upwards [hc.1.eventually_ge_atTop ⌈2 * E / ε + 1⌉₊] with N hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  filter_upwards [ht _ hD 4 (by norm_num) (ε / 2) (by positivity),
    ht _ hD 3 (by norm_num) (ε / 2) (by positivity),
    ht _ hD 2 (by norm_num) (ε / 2) (by positivity), hell] with N h4 h3 h2 hl hEven
  have h4 := h4 hEven
  have h3 := h3 hEven
  have h2 := h2 hEven
  dsimp only at h4 h3 h2
  rw [hsum] at h4 h3 h2
  set l := ell N with hldef
  have h2E : 0 ≤ 2 * E / ε := by positivity
  have hlR : (0 : ℝ) < l := by linarith
  have hl0 : 0 < l := by exact_mod_cast hlR
  -- per-divisor comparison with the orbit law
  have hper : ∀ d ∈ Nat.divisors 105,
      hWeight d * (orbitProb 4 d N - linear * orbitProb 3 d N - bias * orbitProb 2 d N) -
        hWeight d * ((4 + 3 * linear + 2 * bias) * ord d) / l ≤
      hWeight d * (residueProb l 4 d N - linear * residueProb l 3 d N -
        bias * residueProb l 2 d N) := by
    intro d hd
    have e4 := abs_le.mp (lk_orbit_of l 4 d N hl0 (hD d hd))
    have e3 := abs_le.mp (lk_orbit_of l 3 d N hl0 (hD d hd))
    have e2 := abs_le.mp (lk_orbit_of l 2 d N hl0 (hD d hd))
    push_cast at e4 e3 e2
    have hW := hW_nonneg d
    have key : orbitProb 4 d N - linear * orbitProb 3 d N - bias * orbitProb 2 d N -
        (4 + 3 * linear + 2 * bias) * ord d / l ≤
        residueProb l 4 d N - linear * residueProb l 3 d N - bias * residueProb l 2 d N := by
      have e : (4 + 3 * linear + 2 * bias) * (ord d : ℝ) / l =
          4 * ord d / l + linear * (3 * ord d / l) + bias * (2 * ord d / l) := by ring
      rw [e]
      have m3 := mul_le_mul_of_nonneg_left e3.2 hlin
      have m2 := mul_le_mul_of_nonneg_left e2.2 hbias
      nlinarith
    calc hWeight d * (orbitProb 4 d N - linear * orbitProb 3 d N - bias * orbitProb 2 d N) -
          hWeight d * ((4 + 3 * linear + 2 * bias) * ord d) / l =
          hWeight d * (orbitProb 4 d N - linear * orbitProb 3 d N - bias * orbitProb 2 d N -
            (4 + 3 * linear + 2 * bias) * ord d / l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key hW
  have hsumper := sum_le_sum hper
  rw [sum_sub_distrib, ← sum_div, ← hE] at hsumper
  have hjoint : jointMin ≤ joint N := hm.1 N
  have hjoint' : joint N = ∑ d ∈ Nat.divisors 105,
      hWeight d * (orbitProb 4 d N - linear * orbitProb 3 d N - bias * orbitProb 2 d N) := rfl
  have hsplitR : ∑ d ∈ Nat.divisors 105, hWeight d * (residueProb l 4 d N -
      linear * residueProb l 3 d N - bias * residueProb l 2 d N) =
      ∑ d ∈ Nat.divisors 105, hWeight d * residueProb l 4 d N -
      linear * ∑ d ∈ Nat.divisors 105, hWeight d * residueProb l 3 d N -
      bias * ∑ d ∈ Nat.divisors 105, hWeight d * residueProb l 2 d N := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  have hEl : E / l ≤ ε / 2 := by
    rw [div_le_iff₀ hlR]
    have : 2 * E / ε ≤ l := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  unfold signedMean mainFloor
  obtain ⟨h4a, h4b⟩ := h4
  obtain ⟨h3a, h3b⟩ := h3
  obtain ⟨h2a, h2b⟩ := h2
  have m3 := mul_le_mul_of_nonneg_left h3b hlin
  have m2 := mul_le_mul_of_nonneg_left h2b hbias
  have hsig : 0 ≤ (linear + bias) * (ε / 2) := by positivity
  nlinarith

end Goldbach
