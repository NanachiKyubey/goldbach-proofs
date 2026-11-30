import Mathlib
import Conjectures.Goldbach.MixedB13ShortEvenMean

theorem Conjectures.Cuts.Task01a5498e16be030cca87dede : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ); have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I); have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8); have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8); have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8; have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ); have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ)); ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → x13.sqrt + (1 : ℕ) < (2 : ℕ) * {x16 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x16)‖ ≤ x10}.card) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 ε hε
  obtain ⟨C, hC, T, hmean⟩ := Conjectures.Goldbach.MixedB13ShortEvenMean
  have hpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (13 / 512 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 512)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hpow.eventually_ge_atTop (4 * C / ε ^ (2 : ℕ) + 1))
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
  let good : Finset ℕ := S.filter (fun j => ‖x8 (n + 2 * j)‖ ≤ ε)
  let bad : Finset ℕ := S.filter (fun j => ¬ ‖x8 (n + 2 * j)‖ ≤ ε)
  have hpart : good.card + bad.card = n.sqrt + 1 := by
    simp only [good, bad, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      ∑ j ∈ S, ((if ‖x8 (n + 2 * j)‖ ≤ ε then 1 else 0) +
          if ¬‖x8 (n + 2 * j)‖ ≤ ε then 1 else 0)
          = ∑ _j ∈ S, (1 : ℕ) := Finset.sum_congr rfl fun j _ => by
            by_cases h : ‖x8 (n + 2 * j)‖ ≤ ε <;> simp [h]
      _ = n.sqrt + 1 := by simp [S, x9]
  have hbad_sum : (bad.card : ℝ) * ε ^ (2 : ℕ) ≤ ∑ j ∈ bad, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) := by
    calc
      (bad.card : ℝ) * ε ^ (2 : ℕ) = ∑ _j ∈ bad, ε ^ (2 : ℕ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ bad, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : ε < ‖x8 (n + 2 * j)‖ := lt_of_not_ge (Finset.mem_filter.mp hj).2
        exact pow_le_pow_left₀ hε.le hj'.le 2
  have hsum_le : ∑ j ∈ bad, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) ≤
      ∑ j ∈ Finset.range (n.sqrt + 1 + 1),
        (‖x7 (n + 2 * j)‖ / ((n + 2 * j : ℕ) : ℝ)) ^ (2 : ℕ) := by
    calc
      ∑ j ∈ bad, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ)
          ≤ ∑ j ∈ S, ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n.sqrt + 1 + 1), ‖x8 (n + 2 * j)‖ ^ (2 : ℕ) :=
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
  have hε2 : (0 : ℝ) < ε ^ (2 : ℕ) := sq_pos_of_pos hε
  have hcr : C * (n : ℝ) ^ (-(13 / 512 : ℝ)) < ε ^ (2 : ℕ) / 4 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, div_lt_div_iff₀ hrpos (by norm_num)]
    have h4C : 4 * C / ε ^ (2 : ℕ) < (n : ℝ) ^ (13 / 512 : ℝ) := by linarith
    have h4C' := (div_lt_iff₀ hε2).mp h4C
    linarith
  have hstrict :
      ((n.sqrt + 1 + 1 : ℕ) : ℝ) * (C * (n : ℝ) ^ (-(13 / 512 : ℝ))) <
        ((n.sqrt + 1 + 1 : ℕ) : ℝ) * (ε ^ (2 : ℕ) / 4) :=
    mul_lt_mul_of_pos_left hcr hHpos
  have hbad_real : (bad.card : ℝ) * ε ^ (2 : ℕ) < ((n.sqrt + 1 + 1 : ℕ) : ℝ) * (ε ^ (2 : ℕ) / 4) :=
    lt_of_le_of_lt (hbad_sum.trans (hsum_le.trans (by simpa [mul_comm] using htot))) hstrict
  have hbad_div : (bad.card : ℝ) < ((n.sqrt + 1 + 1 : ℕ) : ℝ) / 4 := by
    nlinarith
  have hbad_nat : 4 * bad.card < n.sqrt + 2 := by
    exact_mod_cast (show ((4 * bad.card : ℕ) : ℝ) < ((n.sqrt + 2 : ℕ) : ℝ) by
      push_cast at hbad_div ⊢
      linarith)
  have hs1 : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr hn0
  change n.sqrt + 1 < 2 * good.card
  omega
