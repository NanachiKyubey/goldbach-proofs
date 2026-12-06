import Goldbach.DoubleSieveDefs
import Goldbach.DoubleSieveTwistSides
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.LogDerivSeriesOfExplicit

/-!
# Double sieve, module T: twisted prime sums (`ds_twisted_prefix`)

`Goldbach.ds_twisted_prefix_of : ds_twisted_prefix`: under GRH, for every Dirichlet character `χ` mod
`q`, real `τ` and `u ≥ 2`,
`|Σ_{n ≤ u} Λ(n) χ(n) n^{-iτ} - [χ = 1] u^{1 - iτ} / (1 - iτ)| ≤ K √u log² (2 q u (|τ| + 2))`.

The proof (PLAN §2.6, Lemma T) is in the stage files:
`DoubleSieveTwistPerron` (truncated Perron formula for the twisted coefficients),
`DoubleSieveTwistLocal` (`L'/L` on `Re w = 1/4` and on two good horizontal lines),
`DoubleSieveTwistResidue` (residue identity on `1/4 ≤ Re w ≤ c`, `|Im w - τ| ≤ T'`),
`DoubleSieveTwistZeros` (the sum over the zeros), `DoubleSieveTwistSides` (primitive characters).
Here: an arbitrary character is compared with its primitive character.

Residue bookkeeping: for the trivial character the pole `w = 1` lies inside the rectangle only when
`|τ| < T'`; for `|τ| > T' ≥ u` the main term of the statement is itself `O(1)`.
-/

open Finset ArithmeticFunction

namespace Goldbach

namespace DSTwist

/-- A character and its primitive character have the same twisted von Mangoldt sums up to the
prime powers dividing the modulus. -/
theorem tw_sub_primitive_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, tw χ τ n - ∑ n ∈ Icc 1 M, tw χ.primitiveCharacter τ n‖ ≤
      Nat.log 2 M * Real.log q := by
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not (Icc 1 M) (fun n => ¬ n.Coprime q)]
  rw [Finset.sum_eq_zero (s := (Icc 1 M).filter (fun n => ¬¬ n.Coprime q)) ?_, add_zero]
  · calc _ ≤ ∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q),
          ‖tw χ τ n - tw χ.primitiveCharacter τ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Icc 1 M).filter (fun n => ¬ n.Coprime q), Λ n := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter] at hn
          have hχ0 : χ (n : ZMod q) = 0 := by
            apply MulChar.map_nonunit
            rw [ZMod.isUnit_iff_coprime]
            exact hn.2
          have hn0 : 0 < n := (Finset.mem_Icc.mp hn.1).1
          have hre : (-((τ : ℂ) * Complex.I)).re = 0 := by simp
          rw [tw, tw, hχ0, mul_zero, zero_mul, zero_sub, norm_neg, norm_mul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos hn0, hre, Real.rpow_zero, mul_one]
          calc Λ n * ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ Λ n * 1 :=
                mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
                  ArithmeticFunction.vonMangoldt_nonneg
            _ = Λ n := mul_one _
      _ ≤ _ := GlobalTheory.MangoldtSeries.sum_not_coprime_le q M (NeZero.ne q)
  · intro n hn
    rw [Finset.mem_filter, not_not] at hn
    have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
      (Nat.isCoprime_iff_coprime.2 hn.2)
    push_cast at h
    rw [tw, tw, h, sub_self]

theorem primitiveCharacter_eq_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem natLog_mul_log_le {q : ℕ} [NeZero q] (τ : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log q ≤ 2 * Real.log (2 * q * u * (|τ| + 2)) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hτ0 := abs_nonneg τ
  have hu0 : (0 : ℝ) < u := by linarith
  have hn2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hn0 : (0 : ℝ) < ⌊u⌋₊ := by exact_mod_cast (show 0 < ⌊u⌋₊ by omega)
  have hk : (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log 2 ≤ Real.log u := by
    have h := Nat.pow_log_le_self 2 (by omega : ⌊u⌋₊ ≠ 0)
    have h' : ((2 : ℝ) ^ Nat.log 2 ⌊u⌋₊) ≤ ⌊u⌋₊ := by exact_mod_cast h
    have h3 := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at h3
    exact h3.trans (Real.log_le_log hn0 (Nat.floor_le hu0.le))
  have hbig := four_mul_le_big (N := q) τ hu
  have h4 : (4 : ℝ) ≤ u * (|τ| + 2) := by nlinarith
  have hqbig : (q : ℝ) ≤ 2 * q * u * (|τ| + 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 2 * q)]
  have hlu : Real.log u ≤ Real.log (2 * q * u * (|τ| + 2)) :=
    Real.log_le_log hu0 (by linarith)
  have hlq : Real.log q ≤ Real.log (2 * q * u * (|τ| + 2)) :=
    Real.log_le_log (by linarith) hqbig
  have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnl0 : (0 : ℝ) ≤ Nat.log 2 ⌊u⌋₊ := Nat.cast_nonneg _
  have h1 : (Nat.log 2 ⌊u⌋₊ : ℝ) ≤ 3 / 2 * Real.log u := by
    nlinarith [mul_nonneg hnl0 (by linarith : (0 : ℝ) ≤ Real.log 2 - 2 / 3)]
  calc (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log q ≤ (3 / 2 * Real.log u) * Real.log q :=
        mul_le_mul_of_nonneg_right h1 hlq0
    _ ≤ (3 / 2 * Real.log (2 * q * u * (|τ| + 2))) * Real.log (2 * q * u * (|τ| + 2)) :=
        mul_le_mul (by linarith) hlq hlq0 (by linarith)
    _ ≤ 2 * Real.log (2 * q * u * (|τ| + 2)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (2 * q * u * (|τ| + 2)))]

theorem final_combine {S S' m : ℂ} {K s L L' e : ℝ} (h1 : ‖S' - m‖ ≤ K * s * L' ^ 2)
    (h2 : ‖S - S'‖ ≤ e) (he : e ≤ 2 * L ^ 2) (hs : 1 ≤ s) (hK : 0 < K) (hL' : 0 ≤ L')
    (hLL : L' ≤ L) : ‖S - m‖ ≤ (K + 2) * s * L ^ 2 := by
  have e1 : S - m = (S - S') + (S' - m) := by ring
  have t := norm_add_le (S - S') (S' - m)
  rw [← e1] at t
  have hsq : L' ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hL' hLL 2
  have h3 : K * s * L' ^ 2 ≤ K * s * L ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hK.le (by linarith))
  have h4 : 2 * L ^ 2 ≤ 2 * s * L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg L)]
  have h5 : (K + 2) * s * L ^ 2 = K * s * L ^ 2 + 2 * s * L ^ 2 := by ring
  linarith

end DSTwist

open DSTwist in
/-- **Lemma T** (`ds_twisted_prefix`): prime sums twisted by `n^{-iτ}`, uniformly in the twist. -/
theorem ds_twisted_prefix_of : ds_twisted_prefix := by
  intro hGRH
  obtain ⟨K, hK, hprim⟩ := twisted_prefix_primitive hGRH
  refine ⟨K + 2, by positivity, ?_⟩
  intro q _ χ τ u hu
  have hcond : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hc : (1 : ℝ) ≤ χ.conductor := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  have hτ0 := abs_nonneg τ
  have hone := primitiveCharacter_eq_one_iff χ
  have h' := hprim χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive τ u hu
  have herr := tw_sub_primitive_le χ τ ⌊u⌋₊
  have he := natLog_mul_log_le (q := q) τ hu
  have hs : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
  have hL'0 : 0 ≤ Real.log (2 * χ.conductor * u * (|τ| + 2)) := by
    have := two_le_bigLog (N := χ.conductor) (τ := τ) hu
    linarith
  have hLL : Real.log (2 * χ.conductor * u * (|τ| + 2)) ≤ Real.log (2 * q * u * (|τ| + 2)) := by
    have hpos : (0 : ℝ) < 2 * χ.conductor * u * (|τ| + 2) := by positivity
    apply Real.log_le_log hpos
    have h1 : (0 : ℝ) ≤ 2 * u * (|τ| + 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcq h1]
  change ‖(∑ n ∈ Icc 1 ⌊u⌋₊, tw χ τ n) -
      (if χ = 1 then (u : ℂ) ^ (1 - τ * Complex.I) / (1 - τ * Complex.I) else 0)‖ ≤
    (K + 2) * Real.sqrt u * Real.log (2 * q * u * (|τ| + 2)) ^ 2
  by_cases h1 : χ = 1
  · rw [if_pos h1]
    rw [if_pos (hone.mpr h1)] at h'
    exact final_combine h' herr he hs hK hL'0 hLL
  · rw [if_neg h1]
    rw [if_neg (fun h => h1 (hone.mp h))] at h'
    exact final_combine h' herr he hs hK hL'0 hLL

end Goldbach
