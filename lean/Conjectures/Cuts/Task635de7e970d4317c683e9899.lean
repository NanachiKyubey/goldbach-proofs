import Mathlib
import Conjectures.Goldbach.MixedB13ShortEvenMean

/-!
Premise 1/2 of the cut L-goldbach-cut-6e19167a14dd121b82e53b0f.

The assertion is `∀ ε > 0, ∃ N, ∀ n ≥ N, Even n →
√n + 1 < 2 · #{h ∈ range (√n + 1) | ‖I(n + 2h) - Ī(n)‖ ≤ ε / 2}`,
where `I(m) = x8 m` is the normalised minor-arc (complement of the major-arc
set `x6 m`) correlation integral of the dyadic-matrix Type-II coefficient
family with blocks `(m^{1/16}, m^{1/4})` and `(m^{1/3}, m^{2/3})`, and
`Ī(n) = x10 n` is the mean of `I` over the even window `n + 2h`, `h ≤ √n`.

Method.  The accepted short-window mean-square estimate
`Conjectures.Goldbach.MixedB13ShortEvenMean` gives, uniformly for even `n ≥ T`
and `√n ≤ H ≤ n`,
`(1/(H+1)) ∑_{h ≤ H} ‖I(n+2h)‖² ≤ C n^{-13/512}`.
Taking `H = √n + 1` (so that `n ≤ H²` and `H ≤ n`), the window mean square
tends to `0`.  Hence
* the window mean `Ī(n)` satisfies `‖Ī(n)‖ ≤ ε/4` for `n` large (Cauchy-Schwarz
  free: `(ε/2)‖z‖ ≤ ‖z‖² + ε²/16` summed over the window), and
* by Chebyshev, fewer than half of the `h ≤ √n` have `‖I(n+2h)‖ > ε/4`.
For the remaining `h` the triangle inequality gives
`‖I(n+2h) - Ī(n)‖ ≤ ε/2`, which is more than half of the window.

Quantifiers: proved exactly as written; `ε > 0` is arbitrary and the threshold
`N` is produced from `T`, the decay `n^{-13/512}` and `ε`.
Adapted from the fleet proof of `Conjectures.Cuts.Task01a5498e16be030cca87dede`
(same route, same definitions, small-norm variant) and the accepted module
`Conjectures.Goldbach.MixedB13ShortEvenMean`.
-/

theorem Conjectures.Cuts.Task635de7e970d4317c683e9899 :
    have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); have x10 : ℕ → ℂ := fun (x10 : ℕ) => (↑(x10.sqrt + (1 : ℕ)) : ℂ)⁻¹ * ∑ x11 ∈ x9 x10, x8 (x10 + (2 : ℕ) * x11); ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → x14.sqrt + (1 : ℕ) < (2 : ℕ) * {x17 ∈ x9 x14 | ‖x8 (x14 + (2 : ℕ) * x17) - x10 x14‖ ≤ x11 / (2 : ℝ)}.card := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ε hε
  obtain ⟨C, hC, T, hmean⟩ := Conjectures.Goldbach.MixedB13ShortEvenMean
  have hpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (13 / 512 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 512)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hpow.eventually_ge_atTop (4 * C / (ε / 4) ^ (2 : ℕ) + 1))
  refine ⟨max T (max N₀ 2), fun n hn heven => ?_⟩
  have hnT : T ≤ n := le_trans (le_max_left _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn0 : 0 < n := by omega
  have hleH : n ≤ (n.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
  have hHn : n.sqrt + 1 ≤ n := by
    have hsq : n.sqrt ^ 2 ≤ n := Nat.sqrt_le' n
    have hle : n.sqrt ≤ n := Nat.sqrt_le_self n
    by_contra! h
    have heq : n.sqrt = n := by omega
    rw [heq] at hsq
    nlinarith
  have hmean_n := hmean n (n.sqrt + 1) hnT heven hleH hHn
  change (∑ j ∈ Finset.range (n.sqrt + 1 + 1),
      (‖x7 (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ (2 : ℕ)) /
      ((n.sqrt + 1 + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (-(13 / 512 : ℝ)) at hmean_n
  have hnorm_sq (k : ℕ) : ‖x8 k‖ ^ (2 : ℕ) = (‖x7 k‖ / (k : ℝ)) ^ (2 : ℕ) := by
    dsimp only [x8]
    rw [norm_div, Complex.norm_natCast]
  let S : Finset ℕ := x9 n
  let small : Finset ℕ := S.filter (fun j => ‖x8 (n + 2 * j)‖ ≤ ε / 4)
  let big : Finset ℕ := S.filter (fun j => ¬ ‖x8 (n + 2 * j)‖ ≤ ε / 4)
  let good : Finset ℕ := S.filter (fun j => ‖x8 (n + 2 * j) - x10 n‖ ≤ ε / 2)
  have hpart : small.card + big.card = n.sqrt + 1 := by
    simp only [small, big, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      ∑ j ∈ S, ((if ‖x8 (n + 2 * j)‖ ≤ ε / 4 then 1 else 0) +
          if ¬‖x8 (n + 2 * j)‖ ≤ ε / 4 then 1 else 0)
          = ∑ _j ∈ S, (1 : ℕ) := Finset.sum_congr rfl fun j _ => by
            by_cases h : ‖x8 (n + 2 * j)‖ ≤ ε / 4 <;> simp [h]
      _ = n.sqrt + 1 := by simp [S, x9]
  have hτ2 : (0 : ℝ) < (ε / 4) ^ (2 : ℕ) := by positivity
  have hbad_sum : (big.card : ℝ) * (ε / 4) ^ (2 : ℕ) ≤
      ∑ j ∈ big, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) := by
    calc
      (big.card : ℝ) * (ε / 4) ^ (2 : ℕ) = ∑ _j ∈ big, (ε / 4) ^ (2 : ℕ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ big, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : ε / 4 < ‖x8 (n + 2 * j)‖ := lt_of_not_ge (Finset.mem_filter.mp hj).2
        exact pow_le_pow_left₀ (by positivity) hj'.le 2
  have hsum_le : ∑ j ∈ big, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) ≤
      ∑ j ∈ Finset.range (n.sqrt + 1 + 1),
        (‖x7 (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ (2 : ℕ) := by
    calc
      ∑ j ∈ big, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ)
          ≤ ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n.sqrt + 1 + 1), ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by dsimp only [S, x9]; exact Finset.range_mono (by omega))
          (fun _ _ _ => sq_nonneg _)
      _ = ∑ j ∈ Finset.range (n.sqrt + 1 + 1),
          (‖x7 (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => hnorm_sq (n + 2 * j)
  have hAS : ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) ≤
      ∑ j ∈ Finset.range (n.sqrt + 1 + 1),
        (‖x7 (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ (2 : ℕ) := by
    calc
      ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ)
          ≤ ∑ j ∈ Finset.range (n.sqrt + 1 + 1), ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by dsimp only [S, x9]; exact Finset.range_mono (by omega))
          (fun _ _ _ => sq_nonneg _)
      _ = ∑ j ∈ Finset.range (n.sqrt + 1 + 1),
          (‖x7 (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ (2 : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => hnorm_sq (n + 2 * j)
  have hHpos : (0 : ℝ) < ((n.sqrt + 1 + 1 : ℕ) : ℝ) := by positivity
  have htot := (div_le_iff₀ hHpos).mp hmean_n
  have hge := hN₀ n hnN₀
  have hrpos : (0 : ℝ) < (n : ℝ) ^ (13 / 512 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have hcr : C * (n : ℝ) ^ (-(13 / 512 : ℝ)) < (ε / 4) ^ (2 : ℕ) / 4 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, div_lt_div_iff₀ hrpos (by norm_num)]
    have h4C : 4 * C / (ε / 4) ^ (2 : ℕ) < (n : ℝ) ^ (13 / 512 : ℝ) := by linarith
    have h4C' := (div_lt_iff₀ hτ2).mp h4C
    linarith
  have hstrict :
      ((n.sqrt + 1 + 1 : ℕ) : ℝ) * (C * (n : ℝ) ^ (-(13 / 512 : ℝ))) <
        ((n.sqrt + 1 + 1 : ℕ) : ℝ) * ((ε / 4) ^ (2 : ℕ) / 4) :=
    mul_lt_mul_of_pos_left hcr hHpos
  have hbad_real : (big.card : ℝ) * (ε / 4) ^ (2 : ℕ) <
      ((n.sqrt + 1 + 1 : ℕ) : ℝ) * ((ε / 4) ^ (2 : ℕ) / 4) :=
    lt_of_le_of_lt (hbad_sum.trans (hsum_le.trans (by simpa [mul_comm] using htot))) hstrict
  have hbad_div : (big.card : ℝ) < ((n.sqrt + 1 + 1 : ℕ) : ℝ) / 4 := by nlinarith
  have hbad_nat : 4 * big.card < n.sqrt + 2 := by
    exact_mod_cast (show ((4 * big.card : ℕ) : ℝ) < ((n.sqrt + 2 : ℕ) : ℝ) by
      push_cast at hbad_div ⊢
      linarith)
  have hs1 : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr hn0
  -- the window mean is small
  have hKpos : (0 : ℝ) < ((n.sqrt + 1 : ℕ) : ℝ) := by positivity
  have hK2 : ((n.sqrt + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n.sqrt + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hA_bound : ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) <
      ((n.sqrt + 1 : ℕ) : ℝ) * (ε ^ (2 : ℕ) / 32) := by
    have h1 : ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) <
        ((n.sqrt + 1 + 1 : ℕ) : ℝ) * ((ε / 4) ^ (2 : ℕ) / 4) :=
      lt_of_le_of_lt (hAS.trans (by simpa [mul_comm] using htot)) hstrict
    have h2 : ((n.sqrt + 1 + 1 : ℕ) : ℝ) * ((ε / 4) ^ (2 : ℕ) / 4) ≤
        ((n.sqrt + 1 : ℕ) : ℝ) * (ε ^ (2 : ℕ) / 32) := by
      have : (ε / 4) ^ (2 : ℕ) / 4 = ε ^ (2 : ℕ) / 64 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hK2 (by positivity : (0 : ℝ) ≤ ε ^ (2 : ℕ) / 64)
      linarith
    linarith
  have hpt : ∀ j ∈ S, (ε / 2) * ‖x8 (n + 2 * j)‖ ≤
      ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) + ε ^ (2 : ℕ) / 16 := by
    intro j _
    nlinarith [sq_nonneg (‖x8 (n + 2 * j)‖ - ε / 4)]
  have hsumS : (ε / 2) * ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ≤
      (∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ)) + ((n.sqrt + 1 : ℕ) : ℝ) * (ε ^ (2 : ℕ) / 16) := by
    have hScard : S.card = n.sqrt + 1 := by simp [S, x9]
    calc
      (ε / 2) * ∑ j ∈ S, ‖x8 (n + 2 * j)‖ = ∑ j ∈ S, (ε / 2) * ‖x8 (n + 2 * j)‖ := by
        rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ S, (‖x8 (n + 2 * j)‖ ^ (2 : ℕ) + ε ^ (2 : ℕ) / 16) :=
        Finset.sum_le_sum hpt
      _ = (∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ)) + (S.card : ℝ) * (ε ^ (2 : ℕ) / 16) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ)) +
          ((n.sqrt + 1 : ℕ) : ℝ) * (ε ^ (2 : ℕ) / 16) := by rw [hScard]
  have hcomb : (ε / 2) * ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ≤
      ((n.sqrt + 1 : ℕ) : ℝ) * (3 * ε ^ (2 : ℕ) / 32) := by
    linarith [hsumS, hA_bound]
  have hQ : ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ≤ ((n.sqrt + 1 : ℕ) : ℝ) * (ε / 4) := by
    by_contra! hlt
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < ε / 2)
    nlinarith
  have hmean_norm : ‖x10 n‖ ≤ ((n.sqrt + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ S, ‖x8 (n + 2 * j)‖ := by
    have hx : x10 n = ((n.sqrt + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ S, x8 (n + 2 * j) := rfl
    rw [hx]
    calc
      ‖((n.sqrt + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ S, x8 (n + 2 * j)‖
          ≤ ‖((n.sqrt + 1 : ℕ) : ℂ)⁻¹‖ * ‖∑ j ∈ S, x8 (n + 2 * j)‖ := norm_mul_le _ _
      _ ≤ ‖((n.sqrt + 1 : ℕ) : ℂ)⁻¹‖ * ∑ j ∈ S, ‖x8 (n + 2 * j)‖ := by
        gcongr
        exact norm_sum_le _ _
      _ = ((n.sqrt + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ S, ‖x8 (n + 2 * j)‖ := by
        rw [norm_inv, Complex.norm_natCast]
  have hmean_small : ‖x10 n‖ ≤ ε / 4 := by
    calc
      ‖x10 n‖ ≤ ((n.sqrt + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ S, ‖x8 (n + 2 * j)‖ := hmean_norm
      _ ≤ ((n.sqrt + 1 : ℕ) : ℝ)⁻¹ * (((n.sqrt + 1 : ℕ) : ℝ) * (ε / 4)) := by
        gcongr
      _ = ε / 4 := by
        have hKne : ((n.sqrt + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, inv_mul_cancel₀ hKne, one_mul]
  have hsmall_sub : small ⊆ good := by
    intro j hj
    have hj' : ‖x8 (n + 2 * j)‖ ≤ ε / 4 := (Finset.mem_filter.mp hj).2
    have hmem : j ∈ S := (Finset.mem_filter.mp hj).1
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    calc
      ‖x8 (n + 2 * j) - x10 n‖ ≤ ‖x8 (n + 2 * j)‖ + ‖x10 n‖ := norm_sub_le _ _
      _ ≤ ε / 2 := by linarith
  have hgood_card : small.card ≤ good.card := Finset.card_le_card hsmall_sub
  change n.sqrt + 1 < 2 * good.card
  omega
