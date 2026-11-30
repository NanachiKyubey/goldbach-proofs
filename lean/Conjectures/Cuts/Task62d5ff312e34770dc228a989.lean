import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b

open Finset

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Task62d5ff312e34770dc228a989 : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => ∑ x4 ∈ Finset.range x3, if x4.Coprime x3 ∧ ↑x2 ^ (3 / 4 : ℝ) < ‖x1 x2 (↑x4 / ↑x3)‖ then (1 : ℝ) else (0 : ℝ); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → ∀ (x9 : ℕ → ℕ), (∀ (x10 : ℕ), Nat.Prime x10 → x9 x10 < x10 ∧ (x9 x10).Coprime x10) → ∑ x11 ∈ {x11 ∈ Finset.Icc (2 : ℕ) x6.sqrt | Nat.Prime x11 ∧ x6 ≤ (4 : ℕ) * x11 ^ (2 : ℕ)} with ↑x6 ^ (11 / 60 : ℝ) ≤ x2 x6 x11, ‖x1 x6 (↑(x9 x11) / ↑x11)‖ ^ (2 : ℕ) ≤ ↑x6 ^ ((23 / 12 : ℝ) + x3) / (2 : ℝ) := by
  intro S B δ hδ
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨K₁, hK₁⟩ := Conjectures.Cuts.Task4251c7d2ab587801b0b6fa1b (δ / 4) hδ4
  let C₀ : ℝ := (Real.pi + 1) * (Real.log 4 + 4) ^ 2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hδ2 : 0 < δ / 2 := by positivity
  have habs : ∀ᶠ N : ℕ in Filter.atTop, C₀ * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2 : ℝ) / 2 := by
    have hlit := (isLittleO_log_rpow_atTop hδ2).bound (show (0 : ℝ) < 1 / (2 * C₀) by positivity)
    have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually hlit, Filter.eventually_ge_atTop (1 : ℕ)] with N hN hN1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hN1)),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
    have hmul := mul_le_mul_of_nonneg_left hN (le_of_lt hC₀)
    calc C₀ * Real.log (N : ℝ) ≤ C₀ * ((1 / (2 * C₀)) * (N : ℝ) ^ (δ / 2 : ℝ)) := hmul
      _ = (N : ℝ) ^ (δ / 2 : ℝ) / 2 := by field_simp
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.1 habs
  refine ⟨max (max K₁ K₂) 2, ?_⟩
  intro N hN hN2 a ha
  have hK₁N : K₁ ≤ N := le_trans (le_trans (le_max_left K₁ K₂) (le_max_left (max K₁ K₂) 2)) hN
  have hK₂N : K₂ ≤ N := le_trans (le_trans (le_max_right K₁ K₂) (le_max_left (max K₁ K₂) 2)) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega)
  let Q : Finset ℕ := (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)
  let F : ℕ → ℝ := fun q => ‖S N ((a q : ℝ) / (q : ℝ))‖
  let T : ℝ := (N : ℝ) ^ (11 / 60 : ℝ)
  let hi : Finset ℕ := Q.filter (fun q => T ≤ B N q)
  let bad : ℕ → Finset ℕ := fun q => (Finset.range q).filter (fun r => Nat.Coprime r q ∧ (N : ℝ) ^ (3 / 4 : ℝ) < ‖S N ((r : ℝ) / (q : ℝ))‖)
  let cop : ℕ → Finset ℕ := fun q => (Finset.range q).filter (fun r => Nat.Coprime r q)
  have hFnonneg : ∀ q, 0 ≤ F q := fun q => norm_nonneg _
  have hQmem : ∀ q ∈ Q, Nat.Prime q ∧ q ^ 2 ≤ N ∧ N ≤ 4 * q ^ 2 := by
    intro q hq
    obtain ⟨hI, hprime, hsize⟩ := Finset.mem_filter.mp hq
    obtain ⟨h2q, hqsqrt⟩ := Finset.mem_Icc.mp hI
    exact ⟨hprime, by simpa [pow_two] using Nat.le_sqrt.mp hqsqrt, hsize⟩
  have hcard : ∀ q, B N q = (bad q).card := by
    intro q
    dsimp only [B, bad]
    rw [Finset.sum_boole]
  have hinner : ∀ q ∈ hi, T * (N : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ r ∈ cop q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
    intro q hq
    have hBq : T ≤ B N q := (Finset.mem_filter.mp hq).2
    have hterm : ∀ r ∈ bad q, (N : ℝ) ^ (3 / 2 : ℝ) ≤ ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
      intro r hr
      obtain ⟨_, _, hgt⟩ := Finset.mem_filter.mp hr
      have hsq : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤ ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
        have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hNpos) _
        exact pow_le_pow_left₀ hnn (le_of_lt hgt) 2
      have heq : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hNpos)]
        norm_num
      rwa [heq] at hsq
    have hbad_lower : (bad q).card * (N : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ r ∈ bad q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
      calc (bad q).card * (N : ℝ) ^ (3 / 2 : ℝ) = ∑ r ∈ bad q, (N : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    have hbad_le : (∑ r ∈ bad q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2) ≤ ∑ r ∈ cop q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨hrange, hcop, _⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hrange, hcop⟩
      · intro r _ _; positivity
    calc T * (N : ℝ) ^ (3 / 2 : ℝ) ≤ B N q * (N : ℝ) ^ (3 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right hBq (Real.rpow_nonneg (le_of_lt hNpos) _)
      _ = (bad q).card * (N : ℝ) ^ (3 / 2 : ℝ) := by rw [hcard q]
      _ ≤ _ := hbad_lower
      _ ≤ _ := hbad_le
  have hsum_hi : (hi.card : ℝ) * (T * (N : ℝ) ^ (3 / 2 : ℝ)) ≤ ∑ q ∈ hi, ∑ r ∈ cop q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
    calc (hi.card : ℝ) * (T * (N : ℝ) ^ (3 / 2 : ℝ)) = ∑ q ∈ hi, (T * (N : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ hi, ∑ r ∈ cop q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := Finset.sum_le_sum (fun q hq => hinner q hq)
  have hhi_sub : hi ⊆ Finset.Icc 1 N.sqrt := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    obtain ⟨hI, _, _⟩ := Finset.mem_filter.mp hqQ
    obtain ⟨h2q, hqsqrt⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_Icc.mpr ⟨by omega, hqsqrt⟩
  have hLS : (∑ q ∈ Finset.Icc 1 N.sqrt, ∑ r ∈ cop q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2)
      ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ k ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ ^ 2 := by
    have h := Conjectures.Goldbach.AnalyticLargeSieve (M := 0) (N := N) (Q := N.sqrt)
      (c := fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ))
    simpa only [S, cop, zero_add, ← Finset.range_eq_Ico, mul_assoc] using h
  have hLSsum : (∑ q ∈ hi, ∑ r ∈ cop q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2)
      ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ k ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hhi_sub (fun q _ _ => ?_)).trans hLS
    exact Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hpsi : (∑ k ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ ^ 2)
      ≤ (Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ) := by
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hterm : ∀ k ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ ^ 2 ≤ Real.log (N : ℝ) * (ArithmeticFunction.vonMangoldt k : ℝ) := by
      intro k hk
      have hklt : k < N := Finset.mem_range.mp hk
      have hΛnn : 0 ≤ (ArithmeticFunction.vonMangoldt k : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
      have hle : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log (N : ℝ) := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simpa [ArithmeticFunction.vonMangoldt_apply, not_isPrimePow_zero] using hlogN
        · refine (ArithmeticFunction.vonMangoldt_le_log).trans ?_
          exact Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hklt.le)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛnn, sq]
      exact mul_le_mul_of_nonneg_right hle hΛnn
    calc (∑ k ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ ^ 2)
        ≤ ∑ k ∈ Finset.range N, Real.log (N : ℝ) * (ArithmeticFunction.vonMangoldt k : ℝ) := Finset.sum_le_sum hterm
      _ = Real.log (N : ℝ) * ∑ k ∈ Finset.range N, (ArithmeticFunction.vonMangoldt k : ℝ) := by rw [Finset.mul_sum]
      _ ≤ Real.log (N : ℝ) * ((Real.log 4 + 4) * (N : ℝ)) := by
          gcongr
          exact Chebyshev.sum_range_vonMangoldt_le N
      _ = (Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ) := by ring
  have hsqrt : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by
    have h : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
    nlinarith [Real.sq_sqrt (le_of_lt hNpos), Real.sqrt_nonneg (N : ℝ)]
  have hbase : (hi.card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)
      ≤ C₀ * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by
    have hX : T * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (101 / 60 : ℝ) := by
      dsimp only [T]
      rw [← Real.rpow_add hNpos]
      norm_num
    have hstep1 : (hi.card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)
        ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ((Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ)) := by
      calc (hi.card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)
          = (hi.card : ℝ) * (T * (N : ℝ) ^ (3 / 2 : ℝ)) := by rw [hX]
        _ ≤ ∑ q ∈ hi, ∑ r ∈ cop q, ‖S N ((r : ℝ) / (q : ℝ))‖ ^ 2 := hsum_hi
        _ ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ∑ k ∈ Finset.range N, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ ^ 2 := hLSsum
        _ ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ((Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ)) := by
            gcongr
    have hfactor : (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * (Real.log 4 + 4)
        ≤ C₀ * (N : ℝ) := by
      have hpi : (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) ≤ (Real.pi + 1) * (N : ℝ) := by nlinarith
      have hlog4le : Real.log 4 + 4 ≤ (Real.log 4 + 4) ^ 2 := by nlinarith
      calc (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * (Real.log 4 + 4)
          ≤ ((Real.pi + 1) * (N : ℝ)) * (Real.log 4 + 4) := by
            exact mul_le_mul_of_nonneg_right hpi (by positivity)
        _ ≤ ((Real.pi + 1) * (N : ℝ)) * ((Real.log 4 + 4) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hlog4le (by positivity)
        _ = C₀ * (N : ℝ) := by dsimp [C₀]; ring
    calc (hi.card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)
        ≤ (Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * ((Real.log 4 + 4) * (N : ℝ) * Real.log (N : ℝ)) := hstep1
      _ = ((Real.pi * (N : ℝ) + (N.sqrt : ℝ) ^ 2) * (Real.log 4 + 4)) * (N : ℝ) * Real.log (N : ℝ) := by ring
      _ ≤ (C₀ * (N : ℝ)) * (N : ℝ) * Real.log (N : ℝ) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (by positivity)) (Real.log_nonneg (by exact_mod_cast hN1))
      _ = C₀ * (N : ℝ) ^ 2 * Real.log (N : ℝ) := by ring
  have hcount : (hi.card : ℝ) ≤ C₀ * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ) := by
    have hcancel : (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hpos101 : 0 < (N : ℝ) ^ (101 / 60 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hmain : (hi.card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)
        ≤ (C₀ * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ)) * (N : ℝ) ^ (101 / 60 : ℝ) := by
      calc (hi.card : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ) ≤ C₀ * (N : ℝ) ^ 2 * Real.log (N : ℝ) := hbase
        _ = (C₀ * Real.log (N : ℝ)) * (N : ℝ) ^ 2 := by ring
        _ = (C₀ * Real.log (N : ℝ)) * ((N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (101 / 60 : ℝ)) := by
            rw [hcancel]
        _ = (C₀ * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ)) * (N : ℝ) ^ (101 / 60 : ℝ) := by ring
    exact le_of_mul_le_mul_right hmain hpos101
  have hcapF : ∀ q ∈ hi, F q ≤ (N : ℝ) ^ (4 / 5 + δ / 4 : ℝ) := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    obtain ⟨hprime, hsq, hsize⟩ := hQmem q hqQ
    obtain ⟨hlt, hcop⟩ := ha q hprime
    have h := hK₁ N q (a q) hK₁N hN2 hprime hsq hsize hlt hcop ((a q : ℝ) / (q : ℝ)) (by
      rw [sub_self, abs_zero]
      positivity)
    simpa only [S, F] using h
  have hfinal : (∑ q ∈ hi, (F q) ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) / 2 := by
    have hF2 : (∑ q ∈ hi, (F q) ^ 2) ≤ (hi.card : ℝ) * ((N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) ^ 2 := by
      calc (∑ q ∈ hi, (F q) ^ 2) ≤ ∑ q ∈ hi, ((N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro q hq
            exact pow_le_pow_left₀ (hFnonneg q) (hcapF q hq) 2
        _ = (hi.card : ℝ) * ((N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpow : ((N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hNpos)]
      congr 1; ring
    have hcombine : (hi.card : ℝ) * ((N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) ^ 2
        ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) / 2 := by
      rw [hpow]
      have habsN := hK₂ N hK₂N
      have h23 : (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2 : ℝ) = (N : ℝ) ^ ((23 : ℝ) / 12 : ℝ) * (N : ℝ) ^ (δ / 2 : ℝ) := by
        rw [← Real.rpow_add hNpos]
      have h85 : (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ) = (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (δ / 2 : ℝ) := by
        rw [← Real.rpow_add hNpos]
      have hsum_exp : (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) = (N : ℝ) ^ ((23 : ℝ) / 12 : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      calc (hi.card : ℝ) * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ)
          ≤ (C₀ * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ)) * (N : ℝ) ^ (8 / 5 + δ / 2 : ℝ) := by
              gcongr
          _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2 : ℝ) * (C₀ * Real.log (N : ℝ)) := by
              rw [h85]
              calc C₀ * (N : ℝ) ^ (19 / 60 : ℝ) * Real.log (N : ℝ)
                    * ((N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (δ / 2 : ℝ))
                  = (N : ℝ) ^ (19 / 60 : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (δ / 2 : ℝ)
                      * (C₀ * Real.log (N : ℝ)) := by ring
                _ = (N : ℝ) ^ ((23 : ℝ) / 12 : ℝ) * (N : ℝ) ^ (δ / 2 : ℝ) * (C₀ * Real.log (N : ℝ)) := by
                    rw [hsum_exp]
                _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2 : ℝ) * (C₀ * Real.log (N : ℝ)) := by
                    rw [← h23]
          _ ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2 : ℝ) * ((N : ℝ) ^ (δ / 2 : ℝ) / 2) := by
              gcongr
          _ = (N : ℝ) ^ ((23 : ℝ) / 12 + δ) / 2 := by
              rw [show (N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2 : ℝ) * ((N : ℝ) ^ (δ / 2 : ℝ) / 2)
                  = ((N : ℝ) ^ ((23 : ℝ) / 12 + δ / 2 : ℝ) * (N : ℝ) ^ (δ / 2 : ℝ)) / 2 by ring,
                ← Real.rpow_add hNpos]
              congr 1
              ring
    calc (∑ q ∈ hi, (F q) ^ 2) ≤ (hi.card : ℝ) * ((N : ℝ) ^ (4 / 5 + δ / 4 : ℝ)) ^ 2 := hF2
      _ ≤ _ := hcombine
  change (∑ q ∈ hi, (F q) ^ 2) ≤ (N : ℝ) ^ ((23 : ℝ) / 12 + δ) / 2
  exact hfinal
