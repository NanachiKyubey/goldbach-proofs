import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.RoughFifthSquareError

open scoped BigOperators

/-! `L-goldbach-cut-81a8faed4b2dea7624301e5d`.

Among the rough-fifth candidates, those whose complement has three prime factors
with multiplicity and is not squarefree are a vanishing fraction: the verified
square-error bound caps them by `N / z` for any `z` with `z ^ 5 ≤ N`, while the
verified rough-fifth mass lower bound gives `c * N ≤ |C N| * (log N) ^ 2`. -/

private def cand (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter
    (fun p => Nat.Prime p ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)

private lemma log_sq_le_rpow (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log (N:ℝ))^2 ≤ (c/200) * (N:ℝ)^(1/6 : ℝ) := by
  have htend := Real.tendsto_pow_log_div_mul_add_atTop 1 0 12 one_ne_zero
  have hpos : (0:ℝ) < (c/200)^6 := by positivity
  have hev : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x)^12 / (1 * x + 0) < (c/200)^6 := by
    filter_upwards [htend.eventually (Iio_mem_nhds hpos)] with x hx
    exact hx
  have hevN : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (N:ℝ))^12 / (N:ℝ) < (c/200)^6 := by
    have h := tendsto_natCast_atTop_atTop.eventually hev
    simpa using h
  have hevN' : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ N ∧ (Real.log (N:ℝ))^12 / (N:ℝ) < (c/200)^6 := by
    filter_upwards [hevN, Filter.eventually_ge_atTop 1] with N h1 h2
    exact ⟨h2, h1⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hevN'
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN1, hlt⟩ := hN₀ N hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h12 : (Real.log (N:ℝ))^12 < (c/200)^6 * (N:ℝ) := by
    have h := (div_lt_iff₀ hNpos).mp hlt
    linarith
  have hpow : ((Real.log (N:ℝ))^2)^6 < ((c/200) * (N:ℝ)^(1/6 : ℝ))^6 := by
    have h1 : ((Real.log (N:ℝ))^2)^6 = (Real.log (N:ℝ))^12 := by ring
    have hNpow : ((N:ℝ)^(1/6 : ℝ))^6 = (N:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num [Nat.cast_ofNat]
    have h2 : ((c/200) * (N:ℝ)^(1/6 : ℝ))^6 = (c/200)^6 * (N:ℝ) := by
      rw [mul_pow, hNpow]
    rw [h1, h2]
    exact h12
  have hb : 0 ≤ (c/200) * (N:ℝ)^(1/6 : ℝ) := by positivity
  by_contra h
  push Not at h
  have hle : ((c/200) * (N:ℝ)^(1/6 : ℝ))^6 ≤ ((Real.log (N:ℝ))^2)^6 :=
    pow_le_pow_left₀ hb h.le 6
  linarith

theorem Conjectures.Cuts.Task81a8faed4b2dea7624301e5d : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x5) = (3 : ℕ) ∧ ¬Squarefree (x2 - x5)}.card ≤ (1 / 100 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card) := by
  change ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (((cand N).filter
      (fun p => ArithmeticFunction.cardFactors (N - p) = 3 ∧ ¬ Squarefree (N - p))).card : ℝ)
      ≤ (1 / 100 : ℝ) * ((cand N).card : ℝ)
  have hM := Conjectures.Goldbach.RoughFifthMass
  dsimp only at hM
  have hmass : ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N →
      c * (N:ℝ) ≤ ((cand N).card : ℝ) * (Real.log (N:ℝ))^2 := by
    simpa only [cand] using hM
  have hS := Conjectures.Goldbach.RoughFifthSquareError
  dsimp only at hS
  have hsq : ∀ N z : ℕ, 1 ≤ z → z^5 ≤ N →
      z * ((cand N).filter (fun p => ¬ Squarefree (N - p))).card ≤ N := by
    simpa only [cand] using hS
  obtain ⟨c, hc, N₁, hmass⟩ := hmass
  obtain ⟨N₂, hN₂⟩ := log_sq_le_rpow c hc
  refine ⟨max (max N₁ N₂) 64, ?_⟩
  intro N hN hEven
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN64 : 64 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogpos : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2 : (Real.log (N:ℝ))^2 ≤ (c/200) * (N:ℝ)^(1/6 : ℝ) := hN₂ N hN2
  set z : ℕ := ⌊(N:ℝ)^(1/6 : ℝ)⌋₊
  have hzle : (z:ℝ) ≤ (N:ℝ)^(1/6 : ℝ) := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hz1 : 1 ≤ z := Nat.le_floor (Real.one_le_rpow hN1r (by norm_num))
  have hz5 : z^5 ≤ N := by
    have hchain : (z:ℝ)^5 ≤ (N:ℝ) := by
      calc (z:ℝ)^5 ≤ ((N:ℝ)^(1/6 : ℝ))^5 := pow_le_pow_left₀ (Nat.cast_nonneg z) hzle 5
        _ = (N:ℝ)^((1/6 : ℝ) * 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          norm_num [Nat.cast_ofNat]
        _ = (N:ℝ)^(5/6 : ℝ) := by norm_num
        _ ≤ (N:ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
        _ = (N:ℝ) := Real.rpow_one _
    exact_mod_cast hchain
  have hbound := hsq N z hz1 hz5
  set S : Finset ℕ := (cand N).filter (fun p => ¬ Squarefree (N - p))
  set B : Finset ℕ :=
    (cand N).filter (fun p => ArithmeticFunction.cardFactors (N - p) = 3 ∧ ¬ Squarefree (N - p))
  have hsub : B ⊆ S := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  have hBcard : (B.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hScard : (S.card : ℝ) ≤ (N:ℝ) / (z:ℝ) := by
    have h1 : (z:ℝ) * (S.card : ℝ) ≤ (N:ℝ) := by exact_mod_cast hbound
    have hzpos : (0:ℝ) < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
    rw [le_div_iff₀ hzpos]
    linarith
  have hrpow2 : (2:ℝ) ≤ (N:ℝ)^(1/6 : ℝ) := by
    have h64 : (64:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN64
    have h64eq : (64:ℝ)^(1/6 : ℝ) = 2 := by
      have h64' : (64:ℝ) = (2:ℝ)^(6 : ℕ) := by norm_num
      rw [h64', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (2:ℝ) = (64:ℝ)^(1/6 : ℝ) := h64eq.symm
      _ ≤ (N:ℝ)^(1/6 : ℝ) := Real.rpow_le_rpow (by norm_num) h64 (by norm_num)
  have hzgt : (N:ℝ)^(1/6 : ℝ) - 1 < (z:ℝ) := by
    have h := Nat.lt_floor_add_one ((N:ℝ)^(1/6 : ℝ))
    linarith
  have hdiv : (N:ℝ) / (z:ℝ) ≤ 2 * (N:ℝ)^(5/6 : ℝ) := by
    have hpos1 : 0 < (N:ℝ)^(1/6 : ℝ) - 1 := by linarith
    have hstep1 : (N:ℝ) / (z:ℝ) ≤ (N:ℝ) / ((N:ℝ)^(1/6 : ℝ) - 1) :=
      div_le_div_of_nonneg_left hNpos.le hpos1 (by linarith)
    have hstep2 : (N:ℝ) / ((N:ℝ)^(1/6 : ℝ) - 1) ≤ (N:ℝ) / ((N:ℝ)^(1/6 : ℝ) / 2) := by
      apply div_le_div_of_nonneg_left hNpos.le (by positivity)
      linarith
    have hx : (N:ℝ) / (N:ℝ)^(1/6 : ℝ) = (N:ℝ)^(5/6 : ℝ) := by
      calc (N:ℝ) / (N:ℝ)^(1/6 : ℝ) = (N:ℝ)^(1 : ℝ) / (N:ℝ)^(1/6 : ℝ) := by
            rw [Real.rpow_one]
        _ = (N:ℝ)^((1 : ℝ) - 1/6) := (Real.rpow_sub hNpos 1 (1/6)).symm
        _ = (N:ℝ)^(5/6 : ℝ) := by norm_num
    have hstep3 : (N:ℝ) / ((N:ℝ)^(1/6 : ℝ) / 2) = 2 * (N:ℝ)^(5/6 : ℝ) := by
      have hxpos : (0:ℝ) < (N:ℝ)^(1/6 : ℝ) := Real.rpow_pos_of_pos hNpos _
      have h1 : (N:ℝ) / ((N:ℝ)^(1/6 : ℝ) / 2) = ((N:ℝ) / (N:ℝ)^(1/6 : ℝ)) * 2 := by
        field_simp [ne_of_gt hxpos]
      rw [h1, hx]
      ring
    linarith
  have hsqpos : (0:ℝ) < (Real.log (N:ℝ))^2 := sq_pos_of_pos hlogpos
  have hmid : 2 * (N:ℝ)^(5/6 : ℝ) ≤ (c/100) * (N:ℝ) / (Real.log (N:ℝ))^2 := by
    have hmul : 2 * (N:ℝ)^(5/6 : ℝ) * (Real.log (N:ℝ))^2 ≤
        2 * (N:ℝ)^(5/6 : ℝ) * ((c/200) * (N:ℝ)^(1/6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have hrw : (N:ℝ)^(5/6 : ℝ) * (N:ℝ)^(1/6 : ℝ) = (N:ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hkey : 2 * (N:ℝ)^(5/6 : ℝ) * (Real.log (N:ℝ))^2 ≤ (c/100) * (N:ℝ) := by
      have h2 : 2 * (N:ℝ)^(5/6 : ℝ) * ((c/200) * (N:ℝ)^(1/6 : ℝ)) = (c/100) * (N:ℝ) := by
        have h3 : (N:ℝ)^(5/6 : ℝ) * (N:ℝ)^(1/6 : ℝ) = (N:ℝ) := hrw
        calc 2 * (N:ℝ)^(5/6 : ℝ) * ((c/200) * (N:ℝ)^(1/6 : ℝ))
            = (c/100) * ((N:ℝ)^(5/6 : ℝ) * (N:ℝ)^(1/6 : ℝ)) := by ring
          _ = (c/100) * (N:ℝ) := by rw [h3]
      linarith
    rw [le_div_iff₀ hsqpos]
    linarith
  have hC : (c/100) * (N:ℝ) / (Real.log (N:ℝ))^2 ≤ (1 / 100 : ℝ) * ((cand N).card : ℝ) := by
    have hm := hmass N hN1 hEven
    rw [div_le_iff₀ hsqpos]
    linarith
  calc ((B.card : ℝ)) ≤ ((S.card : ℝ)) := hBcard
    _ ≤ (N:ℝ) / (z:ℝ) := hScard
    _ ≤ 2 * (N:ℝ)^(5/6 : ℝ) := hdiv
    _ ≤ (c/100) * (N:ℝ) / (Real.log (N:ℝ))^2 := hmid
    _ ≤ (1 / 100 : ℝ) * ((cand N).card : ℝ) := hC
