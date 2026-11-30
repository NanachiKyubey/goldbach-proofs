import Mathlib

theorem Conjectures.Cuts.Task6fcdaaefd46e497c5c2e0b80 :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → (1 / 10 : ℝ) ≤ x8 + x9 → ∃ (x14 : ℕ), ∀ (x15 : ℕ), x14 ≤ x15 → Even x15 → (↑{x18 ∈ x7 x15 x8 x9 | x6 x15 < (x15 - x18).minFac}.card : ℝ) ≤ (159 / 2000 : ℝ) * x4 x15) := by
  change (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → (1 / 10 : ℝ) ≤ x8 + x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac}.card : ℝ) ≤ (159 / 2000 : ℝ) * x4 x14)
  classical
  dsimp only
  intro δ η hδ_pos hδ_lt hη_pos hsum
  refine ⟨2, fun n hn heven => ?_⟩
  have hn_pos : (0 : ℝ) < (↑n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (↑n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hempty :
      {m ∈ {x10 ∈ {x4 ∈ Finset.Icc ((n + 2) / 3) (2 * n / 3) |
          (⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧
            ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (n - x4).minFac ∧ Nat.Prime (n - x4).minFac ∧ Nat.Prime ((n - x4) / (n - x4).minFac)} |
        x10.minFac ≤ ⌊(↑n : ℝ) ^ ((1 / 2 : ℝ) - δ)⌋₊ ∧
          (n - x10).minFac ≤ ⌊(↑n : ℝ) ^ ((1 / 2 : ℝ) - δ)⌋₊ ∧
            ⌊(↑n : ℝ) ^ (2 / 5 : ℝ)⌋₊ < x10.minFac ∧
              (↑(n - x10).minFac : ℝ) * (↑n : ℝ) ^ η < (↑x10.minFac : ℝ)} |
        ⌊(↑n : ℝ) ^ (2 / 5 : ℝ)⌋₊ < (n - m).minFac} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    obtain ⟨hm7, hmin2⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hle1, _, _, hsep⟩ := Finset.mem_filter.mp hm7
    have hlow2 : (↑n : ℝ) ^ (2 / 5 : ℝ) < (↑(n - m).minFac : ℝ) := by
      have h1 : ⌊(↑n : ℝ) ^ (2 / 5 : ℝ)⌋₊ + 1 ≤ (n - m).minFac := Nat.succ_le_of_lt hmin2
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h1)
    have hpow_pos : (0 : ℝ) < (↑n : ℝ) ^ η := Real.rpow_pos_of_pos hn_pos η
    have hmul_lt : (↑n : ℝ) ^ (2 / 5 : ℝ) * (↑n : ℝ) ^ η < (↑(n - m).minFac : ℝ) * (↑n : ℝ) ^ η :=
      mul_lt_mul_of_pos_right hlow2 hpow_pos
    rw [← Real.rpow_add hn_pos] at hmul_lt
    have hlt_min1 : (↑n : ℝ) ^ ((2 / 5 : ℝ) + η) < (↑m.minFac : ℝ) := lt_trans hmul_lt hsep
    have hup1 : (↑m.minFac : ℝ) ≤ (↑n : ℝ) ^ ((1 / 2 : ℝ) - δ) := by
      have hnonneg : (0 : ℝ) ≤ (↑n : ℝ) ^ ((1 / 2 : ℝ) - δ) := Real.rpow_nonneg hn_pos.le _
      exact le_trans (by exact_mod_cast hle1) (Nat.floor_le hnonneg)
    have hexp_le : (1 / 2 : ℝ) - δ ≤ (2 / 5 : ℝ) + η := by linarith
    have hrpow_le : (↑n : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ (↑n : ℝ) ^ ((2 / 5 : ℝ) + η) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
    linarith
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  refine mul_nonneg (by norm_num) ?_
  refine mul_nonneg (by positivity) ?_
  refine Finset.prod_nonneg fun p hp => ?_
  obtain ⟨hp_pr_mem, hndvd⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hp_prime⟩ := Finset.mem_filter.mp hp_pr_mem
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    subst hp2
    exact hndvd (even_iff_two_dvd.mp heven)
  have hp_ge3 : 3 ≤ p := by
    have hp2 := hp_prime.two_le
    omega
  have hp_r : (3 : ℝ) ≤ (↑p : ℝ) := by exact_mod_cast hp_ge3
  have hdiv_le : (2 : ℝ) / (↑p : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith
