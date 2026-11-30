import Mathlib

namespace Refute3a69680d

private abbrev X1 : ℕ → Prop := fun (x1 : ℕ) =>
    {x2 ∈ x1.primeFactors | x2 % (4 : ℕ) = (3 : ℕ) ∧ ¬Even (padicValNat x2 x1)}.card = (0 : ℕ)

private abbrev X2 : ℕ → Prop := fun (x2 : ℕ) =>
    Nat.Prime x2 ∧ if (3 : ℕ) ∣ x2 - (1 : ℕ) then (9 : ℕ) ∣ x2 - (1 : ℕ) ∧ X1 ((x2 - (1 : ℕ)) / (9 : ℕ))
      else X1 (x2 - (1 : ℕ))

private abbrev X3 : ℕ → ℕ := fun (x3 : ℕ) =>
    {x4 ∈ Finset.range (x3 + (1 : ℕ)) | X2 x4 ∧ X2 (x3 - x4)}.card

private abbrev X4 : ℕ → Finset ℕ := fun (x4 : ℕ) =>
    {x5 ∈ Finset.Icc (2 : ℕ) x4 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ)}

private noncomputable abbrev S (x6 : ℕ) : ℝ :=
    ∑ x9 ∈ X4 x6, Max.max (0 : ℝ) (√↑x6 - ↑(X3 x9)) ^ (2 : ℕ)

private noncomputable abbrev R (x6 : ℕ) : ℝ :=
    (↑x6 : ℝ) ^ ((1 : ℝ) - (1 / 2 : ℝ)) * ↑x6

private lemma X2_prime {p : ℕ} (h : X2 p) : Nat.Prime p := h.1

private lemma X3_le_pi (m : ℕ) : X3 m ≤ Nat.primeCounting m := by
  have hself : X3 m = ({p ∈ Finset.range (m + 1) | X2 p ∧ X2 (m - p)} : Finset ℕ).card := rfl
  have hsub : ({p ∈ Finset.range (m + 1) | X2 p ∧ X2 (m - p)} : Finset ℕ) ⊆
      Finset.filter Nat.Prime (Finset.range (m + 1)) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, X2_prime hp.2.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 : Nat.primeCounting m = (Finset.filter Nat.Prime (Finset.range (m + 1))).card := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_eq_card_filter_range]
  rw [hself]
  omega

private lemma mem_X4 (m x6 : ℕ) :
    m ∈ X4 x6 ↔ (2 ≤ m ∧ m ≤ x6 ∧ Even m ∧ m % 9 ≠ 5 ∧ m % 9 ≠ 8) := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

private lemma R_pow (n : ℕ) : R (2 ^ (2 * n)) = (2 : ℝ) ^ (3 * n) := by
  have hcast : ((2 ^ (2 * n) : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  have hexp : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have h3 : (2 : ℝ) ^ (3 * n) = ((2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
  unfold R
  rw [hexp, ← Real.sqrt_eq_rpow, hcast, Real.sqrt_sq (by positivity), h3]
  ring

private lemma sum_gt (n N : ℕ) (hn : 1000 ≤ n) (hA : N ≤ 100 * 2 ^ n)
    (hcheb : ∀ x : ℝ, (N : ℝ) ≤ x →
      ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x) :
    (2 : ℝ) ^ (3 * n) < S (2 ^ (2 * n)) := by
  set A : ℕ := 100 * 2 ^ n
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpi : ∀ m ≤ A, (X3 m : ℝ) ≤ (2 : ℝ) ^ n / 2 := by
    intro m hmA
    have h1 : X3 m ≤ Nat.primeCounting A := by
      have := X3_le_pi m
      have hmono := Nat.monotone_primeCounting hmA
      omega
    have h2 : ((Nat.primeCounting A : ℕ) : ℝ) ≤ (Real.log 4 + 1) * (A : ℝ) / Real.log (A : ℝ) := by
      have := hcheb (A : ℝ) (by exact_mod_cast hA)
      rwa [Nat.floor_natCast] at this
    have hAeq : (A : ℝ) = 100 * (2 : ℝ) ^ n := by
      simp [A, Nat.cast_mul, Nat.cast_pow]
    have hAlog : (690 : ℝ) ≤ Real.log (A : ℝ) := by
      have hle : (2 : ℝ) ^ n ≤ (A : ℝ) := by
        rw [hAeq]
        have : (1 : ℝ) ≤ 100 := by norm_num
        nlinarith
      have h2' : Real.log ((2 : ℝ) ^ n) ≤ Real.log (A : ℝ) := Real.log_le_log (by positivity) hle
      have h3' : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
      have h4 : (690 : ℝ) ≤ (n : ℝ) * Real.log 2 := by
        have := Real.log_two_gt_d9
        nlinarith
      linarith
    have hlog4 : Real.log 4 ≤ 1.3864 := by
      have h : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [this, Real.log_pow]
        norm_num
      have := Real.log_two_lt_d9
      linarith
    have hkey : (Real.log 4 + 1) * (A : ℝ) / Real.log (A : ℝ) ≤ (2 : ℝ) ^ n / 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (A : ℝ))]
      have e1 : (Real.log 4 + 1) * (A : ℝ) ≤ 239 * (2 : ℝ) ^ n := by
        rw [hAeq]
        have : Real.log 4 + 1 ≤ 2.39 := by linarith
        nlinarith
      have e2 : 345 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n / 2 * Real.log (A : ℝ) := by
        have : (2 : ℝ) ^ n / 2 * 690 ≤ (2 : ℝ) ^ n / 2 * Real.log (A : ℝ) :=
          mul_le_mul_of_nonneg_left hAlog (by positivity)
        linarith
      linarith
    have hfin : (X3 m : ℝ) ≤ (Real.log 4 + 1) * (A : ℝ) / Real.log (A : ℝ) := by
      have : (X3 m : ℝ) ≤ ((Nat.primeCounting A : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    linarith

  set T : Finset ℕ := (Finset.range (5 * 2 ^ n)).image (fun k => 18 * k + 2)
  have hTmem : ∀ k ∈ Finset.range (5 * 2 ^ n), 18 * k + 2 ∈ X4 (2 ^ (2 * n)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [mem_X4]
    have hle : 18 * k + 2 ≤ 90 * 2 ^ n := by omega
    have h2n : 90 * 2 ^ n ≤ 2 ^ (2 * n) := by
      have hge : 90 ≤ 2 ^ n := by
        have : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc 90 * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hge
        _ = 2 ^ (2 * n) := by rw [← pow_add, show n + n = 2 * n by omega]
    refine ⟨by omega, by omega, ⟨9 * k + 1, by ring⟩, ?_, ?_⟩
    · omega
    · omega
  have hTsub : T ⊆ X4 (2 ^ (2 * n)) := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨k, hk, rfl⟩
    exact hTmem k hk
  have hTcard : T.card = 5 * 2 ^ n := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      dsimp only at hab
      omega
  have hsqrt : Real.sqrt ((2 ^ (2 * n) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    have hcast : ((2 ^ (2 * n) : ℕ) : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
      push_cast
      rw [← pow_mul, Nat.mul_comm]
    rw [hcast, Real.sqrt_sq (by positivity)]
  have hterm : ∀ m ∈ T, ((2 : ℝ) ^ n / 2) ^ 2 ≤
      Max.max (0 : ℝ) (√((2 ^ (2 * n) : ℕ) : ℝ) - (X3 m : ℝ)) ^ (2 : ℕ) := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hmA : 18 * k + 2 ≤ A := by
      have : 18 * k + 2 ≤ 90 * 2 ^ n := by omega
      omega
    have hcm : (X3 (18 * k + 2) : ℝ) ≤ (2 : ℝ) ^ n / 2 := hpi _ hmA
    have hnonneg : (0 : ℝ) ≤ √((2 ^ (2 * n) : ℕ) : ℝ) - (X3 (18 * k + 2) : ℝ) := by
      rw [hsqrt]; linarith
    rw [max_eq_right hnonneg]
    have hge : (2 : ℝ) ^ n / 2 ≤ √((2 ^ (2 * n) : ℕ) : ℝ) - (X3 (18 * k + 2) : ℝ) := by
      rw [hsqrt]; linarith
    nlinarith
  have hsum1 : ∑ m ∈ T, ((2 : ℝ) ^ n / 2) ^ 2 ≤
      ∑ m ∈ T, Max.max (0 : ℝ) (√((2 ^ (2 * n) : ℕ) : ℝ) - (X3 m : ℝ)) ^ (2 : ℕ) :=
    Finset.sum_le_sum hterm
  have hsum2 : ∑ m ∈ T, ((2 : ℝ) ^ n / 2) ^ 2 = (T.card : ℝ) * ((2 : ℝ) ^ n / 2) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum3 : ∑ m ∈ T, Max.max (0 : ℝ) (√((2 ^ (2 * n) : ℕ) : ℝ) - (X3 m : ℝ)) ^ (2 : ℕ) ≤
      S (2 ^ (2 * n)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)
  have hcardR : (T.card : ℝ) = 5 * (2 : ℝ) ^ n := by
    rw [hTcard]
    simp [Nat.cast_mul, Nat.cast_pow]
  have hfinal : (2 : ℝ) ^ (3 * n) < 5 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 2) ^ 2 := by
    have h3 : (2 : ℝ) ^ (3 * n) = ((2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
    have h4 : 5 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 2) ^ 2 = (5 / 4 : ℝ) * ((2 : ℝ) ^ n) ^ 3 := by ring
    rw [h3, h4]
    have h5 : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 3 := by positivity
    linarith
  have hsum2' : ∑ m ∈ T, ((2 : ℝ) ^ n / 2) ^ 2 = 5 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 2) ^ 2 := by
    rw [hsum2, hcardR]
  have hA1 : 5 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n / 2) ^ 2 ≤
      ∑ m ∈ T, Max.max (0 : ℝ) (√((2 ^ (2 * n) : ℕ) : ℝ) - (X3 m : ℝ)) ^ (2 : ℕ) := by
    rw [← hsum2']
    exact hsum1
  exact lt_of_lt_of_le hfinal (le_trans hA1 hsum3)

theorem not_task :
    ¬ (let x1 : ℕ → Prop := fun (x1 : ℕ) => {x2 ∈ x1.primeFactors | x2 % (4 : ℕ) = (3 : ℕ) ∧ ¬Even (padicValNat x2 x1)}.card = (0 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ if (3 : ℕ) ∣ x2 - (1 : ℕ) then (9 : ℕ) ∣ x2 - (1 : ℕ) ∧ x1 ((x2 - (1 : ℕ)) / (9 : ℕ)) else x1 (x2 - (1 : ℕ)); have x3 : ℕ → ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.range (x3 + (1 : ℕ)) | x2 x4 ∧ x2 (x3 - x4)}.card; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Icc (2 : ℕ) x4 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ)}; ∃ (x5 : ℕ), ∀ x6 ≥ x5, ¬x6 ≤ (1000000 : ℕ) → ∑ x9 ∈ x4 x6, Max.max (0 : ℝ) (√↑x6 - ↑(x3 x9)) ^ (2 : ℕ) ≤ ↑x6 ^ ((1 : ℝ) - (1 / 2 : ℝ)) * ↑x6) := by
  intro h
  have h' : ∃ x5 : ℕ, ∀ x6 ≥ x5, ¬x6 ≤ (1000000 : ℕ) → S x6 ≤ R x6 := h
  rcases h' with ⟨x5, hx5⟩
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  rw [Filter.eventually_atTop] at hcheb
  rcases hcheb with ⟨N0, hN0⟩
  set N : ℕ := ⌈N0⌉₊
  have hN : ∀ x : ℝ, (N : ℝ) ≤ x →
      ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := by
    intro x hx
    exact hN0 x (le_trans (Nat.le_ceil N0) hx)
  set n : ℕ := x5 + 1000 + N
  have hn : 1000 ≤ n := by omega
  have hA : N ≤ 100 * 2 ^ n := by
    have h1 : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ n ≤ 100 * 2 ^ n := Nat.le_mul_of_pos_left (2 ^ n) (by norm_num)
    omega
  have hgt : (2 : ℝ) ^ (3 * n) < S (2 ^ (2 * n)) := sum_gt n N hn hA hN
  have hle : x5 ≤ 2 ^ (2 * n) := by
    have h1 : x5 ≤ n := by omega
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    have h3 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbig : ¬ (2 ^ (2 * n) ≤ 1000000) := by
    have h1 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have h2 : 2 ^ 20 ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnot : ¬ (S (2 ^ (2 * n)) ≤ R (2 ^ (2 * n))) := by
    rw [R_pow]
    linarith
  exact hnot (hx5 _ hle hbig)

end Refute3a69680d

open Refute3a69680d in
theorem Conjectures.Cuts.Refute6f48a1ff923c26fb6240eeb1 : ¬ (let x1 : ℕ → Prop := fun (x1 : ℕ) => {x2 ∈ x1.primeFactors | x2 % (4 : ℕ) = (3 : ℕ) ∧ ¬Even (padicValNat x2 x1)}.card = (0 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ if (3 : ℕ) ∣ x2 - (1 : ℕ) then (9 : ℕ) ∣ x2 - (1 : ℕ) ∧ x1 ((x2 - (1 : ℕ)) / (9 : ℕ)) else x1 (x2 - (1 : ℕ)); have x3 : ℕ → ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.range (x3 + (1 : ℕ)) | x2 x4 ∧ x2 (x3 - x4)}.card; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Icc (2 : ℕ) x4 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ)}; ∃ (x5 : ℕ), ∀ x6 ≥ x5, ¬x6 ≤ (1000000 : ℕ) → ∑ x9 ∈ x4 x6, Max.max (0 : ℝ) (√↑x6 - ↑(x3 x9)) ^ (2 : ℕ) ≤ ↑x6 ^ ((1 : ℝ) - (1 / 2 : ℝ)) * ↑x6) := by
  first
  | exact Refute3a69680d.not_task
  | exact Refute3a69680d.sum_gt
  | exact Refute3a69680d.R_pow
  | exact Refute3a69680d.mem_X4
  | exact Refute3a69680d.X3_le_pi
  | exact Refute3a69680d.X2_prime
