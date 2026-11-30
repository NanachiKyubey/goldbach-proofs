import Mathlib

/-!
# Square-modulus prime correlation minus the reciprocal linear-modulus average

The correlation sum `x2 x1 N d` counts prime pairs `p < q < N` with `d ∣ q - p`, weighted by
`log p * log q`.  The statement asks for
`x2 x1 x14 (x8 ^ 2) - x2 x1 x14 x8 / x8 ≤ x7 ^ (1 + x3)`
for every prime `x8`, every `x7` past a threshold and every `x14 ≤ x7`.

Since the hypothesis is `1 < x3`, the exponent `1 + x3` is *strictly larger than 2*, so no
cancellation between the two main terms is needed at all: the subtracted term
`x2 x1 x14 x8 / x8` is nonnegative (every weight is a product of logarithms of primes), and the
first term is at most `(x14 / 4) * x14 * (log x7) ^ 2 ≤ x7 ^ 2 (log x7) ^ 2 / 4`, because
`x8 ^ 2 ≥ 4` bounds the number of admissible shifts and each weight is at most `(log x7) ^ 2`.
The remaining factor `(log x7) ^ 2 ≤ 4 * x7 ^ (x3 - 1)` holds eventually, absorbing the logarithms
into the positive slack `x3 - 1`.  Elementary and unconditional; Mathlib only.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Task02ad1e153bfc3dcd95fd7a25_aux

/-- Eventual bound `(log n) ^ 2 ≤ 4 * n ^ ε` for `0 < ε`. -/
lemma log_sq_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ ε := by
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ)) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hmem : ∀ᶠ n : ℕ in Filter.atTop, 4 / ε ^ 2 ≤ ((n : ℝ)) ^ (ε / 2) :=
    htend.eventually_ge_atTop (4 / ε ^ 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmem
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : (2 : ℕ) ≤ n := le_of_max_le_right hn
  have hge : 4 / ε ^ 2 ≤ ((n : ℝ)) ^ (ε / 2) := hN n hnN
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.log (n : ℝ) ≤ ((n : ℝ)) ^ (ε / 4) / (ε / 4) :=
    Real.log_le_rpow_div hpos.le (by linarith)
  have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (((n : ℝ)) ^ (ε / 4) / (ε / 4)) ^ 2 := by
    nlinarith
  have hpow : (((n : ℝ)) ^ (ε / 4)) ^ (2 : ℕ) = ((n : ℝ)) ^ (ε / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hpos.le]
    congr 1
    ring
  have hrw : (((n : ℝ)) ^ (ε / 4) / (ε / 4)) ^ 2 = 16 * ((n : ℝ)) ^ (ε / 2) / ε ^ 2 := by
    rw [div_pow, hpow]
    field_simp [hε.ne']
    ring
  have hp : 0 ≤ ((n : ℝ)) ^ (ε / 2) := Real.rpow_nonneg hpos.le _
  have hmul : 4 / ε ^ 2 * ((n : ℝ)) ^ (ε / 2) ≤ ((n : ℝ)) ^ (ε / 2) * ((n : ℝ)) ^ (ε / 2) :=
    mul_le_mul_of_nonneg_right hge hp
  have hadd : ((n : ℝ)) ^ (ε / 2) * ((n : ℝ)) ^ (ε / 2) = ((n : ℝ)) ^ ε := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hfin : 16 * ((n : ℝ)) ^ (ε / 2) / ε ^ 2 ≤ 4 * ((n : ℝ)) ^ ε := by
    calc 16 * ((n : ℝ)) ^ (ε / 2) / ε ^ 2
        = 4 * (4 / ε ^ 2 * ((n : ℝ)) ^ (ε / 2)) := by ring
      _ ≤ 4 * (((n : ℝ)) ^ (ε / 2) * ((n : ℝ)) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 4 * ((n : ℝ)) ^ ε := by rw [hadd]
  linarith

end Conjectures.Cuts.Task02ad1e153bfc3dcd95fd7a25_aux

theorem Conjectures.Cuts.Task02ad1e153bfc3dcd95fd7a25 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → (1 : ℝ) < x3 → ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → (2 : ℕ) ≤ x7 → Nat.Prime x8 → (x8 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x7 → x7 ≤ (4 : ℕ) * (x8 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x14 ≤ x7, x2 x1 x14 (x8 ^ (2 : ℕ)) - x2 x1 x14 x8 / ↑x8 ≤ ↑x7 ^ ((1 : ℝ) + x3) := by
  intro x1 x2 x3 hx3 hx3'
  obtain ⟨N, hN⟩ :=
    Conjectures.Cuts.Task02ad1e153bfc3dcd95fd7a25_aux.log_sq_le_rpow (x3 - 1) (by linarith)
  refine ⟨max N 2, ?_⟩
  intro x7 x8 hx7 hx7two hp _ _ x14 hx14
  have hN7 : (Real.log (x7 : ℝ)) ^ 2 ≤ 4 * (x7 : ℝ) ^ (x3 - 1) :=
    hN x7 (le_trans (le_max_left _ _) hx7)
  have hx7pos : (0 : ℝ) < (x7 : ℝ) := by exact_mod_cast (by omega : 0 < x7)
  have hx7one : (1 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x7)
  have hx8r : (2 : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast hp.two_le
  have hL : 0 ≤ Real.log (x7 : ℝ) := Real.log_nonneg hx7one
  have hx1nn : ∀ n : ℕ, 0 ≤ x1 n := by
    intro n
    dsimp only [x1]
    split_ifs with h
    · exact Real.log_nonneg (le_of_lt (by exact_mod_cast h.one_lt))
    · exact le_rfl
  have hx1le : ∀ n : ℕ, n ≤ x7 → x1 n ≤ Real.log (x7 : ℝ) := by
    intro n hn
    dsimp only [x1]
    split_ifs with h
    · exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hn)
    · exact hL
  have hx14r : (x14 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast hx14
  have hsum : x2 x1 x14 (x8 ^ 2) ≤ (x14 : ℝ) / 4 * (x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2 := by
    dsimp only [x2]
    have hinner : ∀ m ∈ Finset.Icc (1 : ℕ) ((x14 - 1) / x8 ^ 2),
        (∑ k ∈ Finset.range (x14 - x8 ^ 2 * m), x1 k * x1 (k + x8 ^ 2 * m)) ≤
          (x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2 := by
      intro m hm
      calc (∑ k ∈ Finset.range (x14 - x8 ^ 2 * m), x1 k * x1 (k + x8 ^ 2 * m))
          ≤ ∑ _k ∈ Finset.range (x14 - x8 ^ 2 * m), (Real.log (x7 : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' : k < x14 - x8 ^ 2 * m := Finset.mem_range.mp hk
            have hkle : k ≤ x7 := by omega
            have hkl : k + x8 ^ 2 * m ≤ x7 := by omega
            calc x1 k * x1 (k + x8 ^ 2 * m)
                ≤ Real.log (x7 : ℝ) * x1 (k + x8 ^ 2 * m) :=
                  mul_le_mul_of_nonneg_right (hx1le k hkle) (hx1nn _)
              _ ≤ Real.log (x7 : ℝ) * Real.log (x7 : ℝ) :=
                  mul_le_mul_of_nonneg_left (hx1le (k + x8 ^ 2 * m) hkl) hL
              _ = (Real.log (x7 : ℝ)) ^ 2 := by ring
        _ = ((x14 - x8 ^ 2 * m : ℕ) : ℝ) * (Real.log (x7 : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2 := by
            have hsub : x14 - x8 ^ 2 * m ≤ x14 := Nat.sub_le _ _
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) (sq_nonneg _)
    have hMc : ∀ M : ℕ, (Finset.Icc (1 : ℕ) M).card = M := fun M => by
      rw [Nat.card_Icc]
      omega
    have hM : (Finset.Icc (1 : ℕ) ((x14 - 1) / x8 ^ 2)).card = (x14 - 1) / x8 ^ 2 := hMc _
    have hdiv : ((x14 - 1) / x8 ^ 2) * x8 ^ 2 ≤ x14 - 1 := Nat.div_mul_le_self _ _
    have hdiv' : ((x14 - 1) / x8 ^ 2) * x8 ^ 2 ≤ x14 := le_trans hdiv (Nat.sub_le _ _)
    have hcast : (((x14 - 1) / x8 ^ 2 : ℕ) : ℝ) * ((x8 : ℝ) ^ 2) ≤ (x14 : ℝ) := by
      exact_mod_cast hdiv'
    have hsq4 : (4 : ℝ) ≤ (x8 : ℝ) ^ 2 := by nlinarith
    have hMle : (((x14 - 1) / x8 ^ 2 : ℕ) : ℝ) ≤ (x14 : ℝ) / 4 := by
      have hnn : (0 : ℝ) ≤ (((x14 - 1) / x8 ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc (∑ m ∈ Finset.Icc (1 : ℕ) ((x14 - 1) / x8 ^ 2),
            ∑ k ∈ Finset.range (x14 - x8 ^ 2 * m), x1 k * x1 (k + x8 ^ 2 * m))
        ≤ ∑ _m ∈ Finset.Icc (1 : ℕ) ((x14 - 1) / x8 ^ 2),
            (x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2 := Finset.sum_le_sum hinner
      _ = (((Finset.Icc (1 : ℕ) ((x14 - 1) / x8 ^ 2)).card : ℝ)) *
            ((x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (x14 : ℝ) / 4 * ((x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2) := by
          rw [hM]
          exact mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = (x14 : ℝ) / 4 * (x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2 := by ring
  have hnonneg : 0 ≤ x2 x1 x14 x8 := by
    dsimp only [x2]
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (hx1nn _) (hx1nn _)
  have hpos8 : (0 : ℝ) < (x8 : ℝ) := by linarith
  have hsub : x2 x1 x14 (x8 ^ 2) - x2 x1 x14 x8 / (x8 : ℝ) ≤ x2 x1 x14 (x8 ^ 2) := by
    linarith [div_nonneg hnonneg hpos8.le]
  refine le_trans hsub ?_
  have hx14nn : (0 : ℝ) ≤ (x14 : ℝ) := Nat.cast_nonneg _
  have hstep1 : (x14 : ℝ) / 4 * (x14 : ℝ) ≤ (x7 : ℝ) / 4 * (x7 : ℝ) := by
    have h1 : (x14 : ℝ) / 4 ≤ (x7 : ℝ) / 4 := by linarith
    exact mul_le_mul h1 hx14r hx14nn (by positivity)
  have hstep2 : (x14 : ℝ) / 4 * (x14 : ℝ) * (Real.log (x7 : ℝ)) ^ 2 ≤
      (x7 : ℝ) / 4 * (x7 : ℝ) * (4 * (x7 : ℝ) ^ (x3 - 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 (sq_nonneg (Real.log (x7 : ℝ)))
    have hmul2 := mul_le_mul_of_nonneg_left hN7
      (by positivity : (0 : ℝ) ≤ (x7 : ℝ) / 4 * (x7 : ℝ))
    linarith
  refine le_trans (le_trans hsum hstep2) ?_
  have hrpow : (x7 : ℝ) / 4 * (x7 : ℝ) * (4 * (x7 : ℝ) ^ (x3 - 1)) =
      (x7 : ℝ) ^ ((1 : ℝ) + x3) := by
    have hsplit : (x7 : ℝ) / 4 * (x7 : ℝ) * (4 * (x7 : ℝ) ^ (x3 - 1)) =
        (x7 : ℝ) ^ (2 : ℝ) * (x7 : ℝ) ^ (x3 - 1) := by
      rw [Real.rpow_two]
      ring
    rw [hsplit, ← Real.rpow_add hx7pos]
    congr 1
    ring
  linarith
