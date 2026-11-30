import Mathlib

open Finset

theorem Conjectures.Cuts.Task1025ae84c93b727285c49420 :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℕ → ℕ → ℝ := fun (x2 : ℝ) (x3 x4 : ℕ) => (2 : ℝ) * x2 * (↑x3 - (1 : ℝ)) / (↑x3 - (2 : ℝ)) * if Even x4 then ∏ x5 ∈ (x4.primeFactors.erase (2 : ℕ)).erase x3, ((1 : ℝ) + (1 : ℝ) / (↑x5 - (2 : ℝ))) else (0 : ℝ); ∀ (x3 : ℝ), (0 : ℝ) ≤ x3 → x3 ≤ (1 : ℝ) → ∀ (x6 x7 x8 x9 : ℕ), Nat.Prime x7 → x7 ≠ (2 : ℕ) → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x8 ≤ x7 ^ (3 : ℕ) → ∑ x14 ∈ Finset.Icc x7 ((x8 - (1 : ℕ)) / x7), (∑ x15 ∈ Finset.range (x8 - x7 * x14), x1 x15 * x1 (x15 + x7 * x14) - ↑(x8 - x7 * x14) * x2 x3 x7 x14) * Real.cos ((2 : ℝ) * Real.pi * (↑x9 * ↑x14 / ↑x7)) ≤ (Real.log (4 : ℝ) + (8 : ℝ)) * ↑x6 ^ (5 / 4 : ℝ) * Real.log ↑x6) := by
  dsimp only
  intro c hc0 hc1 N p X r hp hp2 hpN hX
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp3_le4 : p ^ 3 ≤ (p ^ 2) ^ 2 := by
    have : p ^ 3 * 1 ≤ p ^ 3 * p := Nat.mul_le_mul_left (p ^ 3) (by omega)
    simpa [pow_succ, pow_two, mul_assoc] using this
  have hXN : X ≤ N := le_trans hX (le_trans hp3_le4 hpN)
  have hN81 : 81 ≤ N := by
    have h1 : 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    have h2 : (3 ^ 2) ^ 2 ≤ (p ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have : (81 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN81
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
  have hlogN_nonneg : (0 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hp5_le : ((p : ℝ) ^ (5 : ℕ)) ≤ (N : ℝ) ^ (5 / 4 : ℝ) := by
    have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hN_lo : ((p : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by
      have : p ^ 4 = (p ^ 2) ^ 2 := by ring
      exact_mod_cast (this ▸ hpN)
    have h1 : (((p : ℝ) ^ (4 : ℕ)) ^ (5 / 4 : ℝ)) ≤ (N : ℝ) ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hN_lo (by norm_num)
    have h2 : (((p : ℝ) ^ (4 : ℕ)) ^ (5 / 4 : ℝ)) = (p : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul hp_pos]
      norm_num
    linarith
  have hw_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ if Nat.Prime k then Real.log (k : ℝ) else 0 := by
    intro k
    split_ifs with hk
    · exact Real.log_nonneg (by exact_mod_cast hk.one_lt.le)
    · exact le_rfl
  -- Part 1: prime correlation sum bound <= log 4 * p^5 * log N
  have hsum_w_le : (∑ j ∈ Finset.range X, (if Nat.Prime j then Real.log (j : ℝ) else 0)) ≤
      Real.log 4 * ((p : ℝ) ^ (3 : ℕ)) := by
    have hsub : Finset.range X ⊆ insert 0 (Finset.Ioc 0 X) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hle1 : (∑ j ∈ Finset.range X, (if Nat.Prime j then Real.log (j : ℝ) else 0)) ≤
        ∑ j ∈ insert 0 (Finset.Ioc 0 X), (if Nat.Prime j then Real.log (j : ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hw_nonneg j)
    have h0 : (∑ j ∈ insert 0 (Finset.Ioc 0 X), (if Nat.Prime j then Real.log (j : ℝ) else 0)) =
        Chebyshev.theta (X : ℝ) := by
      rw [Finset.sum_insert (by simp), ite_eq_right (fun h => absurd h Nat.not_prime_zero), zero_add,
        Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
    have hth : Chebyshev.theta (X : ℝ) ≤ Real.log 4 * (X : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)
    have hXp3 : (X : ℝ) ≤ (p : ℝ) ^ (3 : ℕ) := by exact_mod_cast hX
    calc (∑ j ∈ Finset.range X, (if Nat.Prime j then Real.log (j : ℝ) else 0))
        ≤ Chebyshev.theta (X : ℝ) := h0 ▸ hle1
      _ ≤ Real.log 4 * (X : ℝ) := hth
      _ ≤ Real.log 4 * (p : ℝ) ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hXp3 (Real.log_nonneg (by norm_num))
  have hCw_bound : ∀ k ∈ Finset.Icc p ((X - 1) / p),
      (∑ j ∈ Finset.range (X - p * k),
        (if Nat.Prime j then Real.log (j : ℝ) else 0) *
          (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0)) ≤
      Real.log 4 * (p : ℝ) ^ (3 : ℕ) * Real.log (N : ℝ) := by
    intro k _
    have hterm : ∀ j ∈ Finset.range (X - p * k),
        (if Nat.Prime j then Real.log (j : ℝ) else 0) *
          (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0) ≤
        (if Nat.Prime j then Real.log (j : ℝ) else 0) * Real.log (N : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      apply mul_le_mul_of_nonneg_left _ (hw_nonneg j)
      split_ifs with hjp
      · apply Real.log_le_log (by exact_mod_cast hjp.pos)
        exact_mod_cast (by omega : j + p * k ≤ N)
      · exact hlogN_nonneg
    calc (∑ j ∈ Finset.range (X - p * k),
            (if Nat.Prime j then Real.log (j : ℝ) else 0) *
              (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0))
        ≤ ∑ j ∈ Finset.range (X - p * k),
            (if Nat.Prime j then Real.log (j : ℝ) else 0) * Real.log (N : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (X - p * k),
            (if Nat.Prime j then Real.log (j : ℝ) else 0)) * Real.log (N : ℝ) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.range X,
            (if Nat.Prime j then Real.log (j : ℝ) else 0)) * Real.log (N : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hlogN_nonneg
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le X _))
            (fun j _ _ => hw_nonneg j)
      _ ≤ Real.log 4 * (p : ℝ) ^ (3 : ℕ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_w_le hlogN_nonneg
  have hdiv_le : (X - 1) / p ≤ p ^ 2 := by
    have h1 : X - 1 ≤ p ^ 3 := le_trans (Nat.sub_le X 1) hX
    have hp_pos : 0 < p := by omega
    exact (Nat.div_le_iff_le_mul_add_pred hp_pos).mpr (by nlinarith)
  have hIcc_sub : Finset.Icc p ((X - 1) / p) ⊆ Finset.Icc 1 (p ^ 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hcard_le : ((Finset.Icc p ((X - 1) / p)).card : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
    have h1 : (Finset.Icc p ((X - 1) / p)).card ≤ (Finset.Icc 1 (p ^ 2)).card :=
      Finset.card_le_card hIcc_sub
    have h2 : (Finset.Icc 1 (p ^ 2)).card = p ^ 2 := by
      rw [Nat.card_Icc]
      exact Nat.add_sub_cancel (p ^ 2) 1
    exact_mod_cast (h2 ▸ h1)
  have hPart1 :
      (∑ k ∈ Finset.Icc p ((X - 1) / p),
        ∑ j ∈ Finset.range (X - p * k),
          (if Nat.Prime j then Real.log (j : ℝ) else 0) *
            (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0)) ≤
      Real.log 4 * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) := by
    calc (∑ k ∈ Finset.Icc p ((X - 1) / p),
            ∑ j ∈ Finset.range (X - p * k),
              (if Nat.Prime j then Real.log (j : ℝ) else 0) *
                (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0))
        ≤ ∑ _k ∈ Finset.Icc p ((X - 1) / p), (Real.log 4 * (p : ℝ) ^ (3 : ℕ) * Real.log (N : ℝ)) :=
          Finset.sum_le_sum hCw_bound
      _ = ((Finset.Icc p ((X - 1) / p)).card : ℝ) * (Real.log 4 * (p : ℝ) ^ (3 : ℕ) * Real.log (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ (2 : ℕ) * (Real.log 4 * (p : ℝ) ^ (3 : ℕ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = Real.log 4 * ((p : ℝ) ^ (5 : ℕ)) * Real.log (N : ℝ) := by ring
      _ ≤ Real.log 4 * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hp5_le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
          exact mul_le_mul_of_nonneg_right h1 hlogN_nonneg
  -- Part 2: Euler-product average bound sum_{k=1..M} prod_{q|k, q>=3} (1 + 1/(q-2)) <= 2 * M
  have heuler_avg : ∀ M : ℕ,
      (∑ k ∈ Finset.Icc 1 M, ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2))) ≤
      (2 : ℝ) * (M : ℝ) := by
    intro M
    let P : Finset ℕ := (Finset.Icc 1 M).filter (fun q => Nat.Prime q ∧ q ≠ 2)
    let f : ℕ → ℝ := fun q => (1 : ℝ) / ((q : ℝ) - 2)
    have hf_nonneg : ∀ q ∈ P, 0 ≤ f q := by
      intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hq
      have hq3 : 3 ≤ q := by have := hq.2.1.two_le; omega
      have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hqm2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
      dsimp only [f]
      positivity
    have hk_expand : ∀ k ∈ Finset.Icc 1 M,
        (∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + f q)) =
        ∑ T ∈ P.powerset.filter (fun T => (∏ q ∈ T, q) ∣ k), ∏ q ∈ T, f q := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      rw [Finset.prod_one_add]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hT
        refine ⟨fun q hq => ?_, ?_⟩
        · have hqm := hT hq
          rw [Finset.mem_erase, Nat.mem_primeFactors] at hqm
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hqm.2.1.pos, le_trans (Nat.le_of_dvd (by omega) hqm.2.2.1) hk.2⟩, hqm.2.1, hqm.1⟩
        · exact Finset.prod_primes_dvd k
            (fun q hq => Nat.prime_iff.mp (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (hT hq)).2).1)
            (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (hT hq)).2).2.1)
      · rintro ⟨hTP, hdvd⟩ q hq
        have hqP := hTP hq
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hqP
        rw [Finset.mem_erase, Nat.mem_primeFactors]
        exact ⟨hqP.2.2, hqP.2.1, dvd_trans (Finset.dvd_prod_of_mem _ hq) hdvd, hk0⟩
    have hdiv_card : ∀ d : ℕ, 0 < d →
        (((Finset.Icc 1 M).filter (fun k => d ∣ k)).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
      intro d hd
      have hsub : (Finset.Icc 1 M).filter (fun k => d ∣ k) ⊆ (Finset.Icc 1 (M / d)).image (fun m => d * m) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        rcases hk.2 with ⟨m, rfl⟩
        rw [Finset.mem_image]
        refine ⟨m, ?_, rfl⟩
        rw [Finset.mem_Icc]
        refine ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩
        by_contra hm0
        have hm : m = 0 := by omega
        subst hm
        omega
      have hcard : ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card ≤ M / d := by
        calc ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card
            ≤ ((Finset.Icc 1 (M / d)).image (fun m => d * m)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (M / d)).card := Finset.card_image_le
          _ = M / d := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (M / d) 1
      have hle_mul : (((Finset.Icc 1 M).filter (fun k => d ∣ k)).card : ℝ) * (d : ℝ) ≤ (M : ℝ) := by
        have hnat : ((Finset.Icc 1 M).filter (fun k => d ∣ k)).card * d ≤ M :=
          le_trans (Nat.mul_le_mul_right d hcard) (Nat.div_mul_le_self M d)
        exact_mod_cast hnat
      exact (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))).mpr hle_mul
    have hsum_swap :
        (∑ k ∈ Finset.Icc 1 M, ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + f q)) ≤
        (M : ℝ) * ∏ q ∈ P, ((1 : ℝ) + f q / (q : ℝ)) := by
      have h1 : (∑ k ∈ Finset.Icc 1 M, ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + f q)) =
          ∑ T ∈ P.powerset, (((Finset.Icc 1 M).filter (fun k => (∏ q ∈ T, q) ∣ k)).card : ℝ) *
            ∏ q ∈ T, f q := by
        calc (∑ k ∈ Finset.Icc 1 M, ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + f q))
            = ∑ k ∈ Finset.Icc 1 M, ∑ T ∈ P.powerset.filter (fun T => (∏ q ∈ T, q) ∣ k), ∏ q ∈ T, f q :=
              Finset.sum_congr rfl hk_expand
          _ = ∑ k ∈ Finset.Icc 1 M, ∑ T ∈ P.powerset,
                if (∏ q ∈ T, q) ∣ k then ∏ q ∈ T, f q else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_filter]
          _ = ∑ T ∈ P.powerset, ∑ k ∈ Finset.Icc 1 M,
                if (∏ q ∈ T, q) ∣ k then ∏ q ∈ T, f q else 0 := Finset.sum_comm
          _ = ∑ T ∈ P.powerset, (((Finset.Icc 1 M).filter (fun k => (∏ q ∈ T, q) ∣ k)).card : ℝ) *
                ∏ q ∈ T, f q := by
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [h1, Finset.prod_one_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      have hd_pos : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq => by
        have hqP := hT hq
        simp only [P, Finset.mem_filter] at hqP
        exact hqP.2.1.pos
      have hfT_nonneg : 0 ≤ ∏ q ∈ T, f q := Finset.prod_nonneg fun q hq => hf_nonneg q (hT hq)
      have hc := hdiv_card (∏ q ∈ T, q) hd_pos
      have hcast : ((∏ q ∈ T, q : ℕ) : ℝ) = ∏ q ∈ T, (q : ℝ) := by push_cast; rfl
      calc (((Finset.Icc 1 M).filter (fun k => (∏ q ∈ T, q) ∣ k)).card : ℝ) * ∏ q ∈ T, f q
          ≤ ((M : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) * ∏ q ∈ T, f q :=
            mul_le_mul_of_nonneg_right hc hfT_nonneg
        _ = (M : ℝ) * ((∏ q ∈ T, f q) / (∏ q ∈ T, (q : ℝ))) := by rw [hcast]; ring
        _ = (M : ℝ) * ∏ q ∈ T, (f q / (q : ℝ)) := by rw [← Finset.prod_div_distrib]
    have htele : ∀ n : ℕ,
        (∑ j ∈ Finset.range n, (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3))) =
        (1 / 2 : ℝ) * (1 - 1 / (2 * (n : ℝ) + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (2 * ((k : ℝ) + 1) + 1) ≠ 0 := by positivity
        have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        field_simp
        ring
    have hsum_P_le : (∑ q ∈ P, f q / (q : ℝ)) ≤ (1 / 2 : ℝ) := by
      have hsub : P ⊆ (Finset.range M).image (fun j => 2 * j + 3) := by
        intro q hq
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hq
        have hq_odd : Odd q := hq.2.1.odd_of_ne_two hq.2.2
        rcases hq_odd with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by have := hq.2.1.two_le; omega
        rw [Finset.mem_image]
        refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      have hinj : Set.InjOn (fun j : ℕ => 2 * j + 3) (Finset.range M : Set ℕ) := by
        intro x _ y _ hxy
        dsimp only at hxy
        omega
      have ha_nonneg : ∀ q ∈ (Finset.range M).image (fun j => 2 * j + 3), 0 ≤ f q / (q : ℝ) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        dsimp only [f]
        have hq3 : (3 : ℝ) ≤ ((2 * j + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 3)
        have hqm2 : (0 : ℝ) < ((2 * j + 3 : ℕ) : ℝ) - 2 := by linarith
        positivity
      calc (∑ q ∈ P, f q / (q : ℝ))
          ≤ ∑ q ∈ (Finset.range M).image (fun j => 2 * j + 3), f q / (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => ha_nonneg q hq)
        _ = ∑ j ∈ Finset.range M, f (2 * j + 3) / ((2 * j + 3 : ℕ) : ℝ) :=
            Finset.sum_image (fun x hx y hy h => hinj hx hy h)
        _ = ∑ j ∈ Finset.range M, (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [f]
            push_cast
            have h1 : (2 * (j : ℝ) + 3 - 2) = 2 * (j : ℝ) + 1 := by ring
            rw [h1, div_div]
        _ = (1 / 2 : ℝ) * (1 - 1 / (2 * (M : ℝ) + 1)) := htele M
        _ ≤ 1 / 2 := by
            have : (0 : ℝ) ≤ 1 / (2 * (M : ℝ) + 1) := by positivity
            linarith
    have hprod_le : (∏ q ∈ P, ((1 : ℝ) + f q / (q : ℝ))) ≤ (2 : ℝ) := by
      have h1 : (∏ q ∈ P, ((1 : ℝ) + f q / (q : ℝ))) ≤ ∏ q ∈ P, Real.exp (f q / (q : ℝ)) := by
        have hstep : ∀ S : Finset ℕ, S ⊆ P →
            (∏ q ∈ S, ((1 : ℝ) + f q / (q : ℝ))) ≤ ∏ q ∈ S, Real.exp (f q / (q : ℝ)) := by
          intro S
          refine Finset.induction_on S ?_ ?_
          · intro _; simp
          · intro a s ha ih hsub
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have haP : a ∈ P := hsub (Finset.mem_insert_self a s)
            have hsP : s ⊆ P := fun x hx => hsub (Finset.mem_insert_of_mem hx)
            have ha0 : (0 : ℝ) ≤ 1 + f a / (a : ℝ) := by have := hf_nonneg a haP; positivity
            have hs0 : (0 : ℝ) ≤ ∏ q ∈ s, ((1 : ℝ) + f q / (q : ℝ)) :=
              Finset.prod_nonneg fun q hq => by have := hf_nonneg q (hsP hq); positivity
            exact mul_le_mul (by linarith [Real.add_one_le_exp (f a / (a : ℝ))]) (ih hsP) hs0 (Real.exp_pos _).le
        exact hstep P Subset.rfl
      have h2 : (∏ q ∈ P, Real.exp (f q / (q : ℝ))) = Real.exp (∑ q ∈ P, f q / (q : ℝ)) :=
        (Real.exp_sum P _).symm
      have h3 : Real.exp (1 / 2 : ℝ) ≤ (2 : ℝ) := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ (2 : ℝ) * 2 := by
          rw [← Real.exp_add]
          norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (∏ q ∈ P, ((1 : ℝ) + f q / (q : ℝ)))
          ≤ Real.exp (∑ q ∈ P, f q / (q : ℝ)) := h2 ▸ h1
        _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hsum_P_le
        _ ≤ 2 := h3
    calc (∑ k ∈ Finset.Icc 1 M, ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)))
        ≤ (M : ℝ) * ∏ q ∈ P, ((1 : ℝ) + f q / (q : ℝ)) := hsum_swap
      _ ≤ (M : ℝ) * 2 := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg M)
      _ = 2 * (M : ℝ) := by ring
  -- Part 3: bound S c p k term <= 8 * N^(5/4) * log N
  have hS_nonneg : ∀ k : ℕ, 0 ≤
      (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
        if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0 := by
    intro k
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpm1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hpm2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · refine Finset.prod_nonneg fun q hq => ?_
      rw [Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors] at hq
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by have := hq.2.2.1.two_le; omega)
      have : (0 : ℝ) < (q : ℝ) - 2 := by linarith
      positivity
    · exact le_rfl
  have hS_le : ∀ k : ℕ,
      (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
        (if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0) ≤
      (4 : ℝ) * ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := by
    intro k
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpm1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hpm2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hcoeff : (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (4 : ℝ) := by
      rw [div_le_iff₀ hpm2]
      nlinarith
    have hprod_ge1 : ∀ q ∈ k.primeFactors.erase 2, (1 : ℝ) ≤ (1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2) := by
      intro q hq
      rw [Finset.mem_erase, Nat.mem_primeFactors] at hq
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by have := hq.2.1.two_le; omega)
      have : (0 : ℝ) < (q : ℝ) - 2 := by linarith
      have : (0 : ℝ) ≤ (1 : ℝ) / ((q : ℝ) - 2) := by positivity
      linarith
    have hprod_nonneg : (0 : ℝ) ≤ ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) :=
      Finset.prod_nonneg fun q hq => by linarith [hprod_ge1 q hq]
    have hite_le :
        (if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0) ≤
        ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := by
      split_ifs
      · by_cases hpin : p ∈ k.primeFactors.erase 2
        · rw [← Finset.mul_prod_erase (k.primeFactors.erase 2) (fun q => (1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) hpin]
          have herase_nn : (0 : ℝ) ≤ ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) :=
            Finset.prod_nonneg fun q hq => by linarith [hprod_ge1 q (Finset.mem_of_mem_erase hq)]
          exact le_mul_of_one_le_left herase_nn (hprod_ge1 p hpin)
        · rw [Finset.erase_eq_of_notMem hpin]
      · exact hprod_nonneg
    have hcoeff_nonneg : (0 : ℝ) ≤ (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) := by positivity
    calc (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
          (if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)
        ≤ (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
          (∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2))) :=
          mul_le_mul_of_nonneg_left hite_le hcoeff_nonneg
      _ ≤ 4 * ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_right hcoeff hprod_nonneg
  have hPart2 :
      (∑ k ∈ Finset.Icc p ((X - 1) / p),
        ((X - p * k : ℕ) : ℝ) *
          ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
            if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)) ≤
      (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) := by
    have hstep1 :
        (∑ k ∈ Finset.Icc p ((X - 1) / p),
          ((X - p * k : ℕ) : ℝ) *
            ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
              if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)) ≤
        (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) *
          ∑ k ∈ Finset.Icc 1 (p ^ 2), ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := by
      have hterm : ∀ k ∈ Finset.Icc p ((X - 1) / p),
          ((X - p * k : ℕ) : ℝ) *
            ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
              if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0) ≤
          (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) * ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := by
        intro k _
        have hXpk : ((X - p * k : ℕ) : ℝ) ≤ (p : ℝ) ^ (3 : ℕ) := by
          exact_mod_cast le_trans (Nat.sub_le X (p * k)) hX
        calc ((X - p * k : ℕ) : ℝ) *
              ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
                if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)
            ≤ (p : ℝ) ^ (3 : ℕ) *
              ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
                if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0) :=
              mul_le_mul_of_nonneg_right hXpk (hS_nonneg k)
          _ ≤ (p : ℝ) ^ (3 : ℕ) * (4 * ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2))) :=
              mul_le_mul_of_nonneg_left (hS_le k) (by positivity)
          _ = 4 * (p : ℝ) ^ (3 : ℕ) * ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := by ring
      calc (∑ k ∈ Finset.Icc p ((X - 1) / p),
              ((X - p * k : ℕ) : ℝ) *
                ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
                  if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0))
          ≤ ∑ k ∈ Finset.Icc p ((X - 1) / p),
              (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) * ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) :=
            Finset.sum_le_sum hterm
        _ = (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) *
              ∑ k ∈ Finset.Icc p ((X - 1) / p), ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) *
              ∑ k ∈ Finset.Icc 1 (p ^ 2), ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun k _ _ => ?_)
            refine Finset.prod_nonneg fun q hq => ?_
            rw [Finset.mem_erase, Nat.mem_primeFactors] at hq
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by have := hq.2.1.two_le; omega)
            have : (0 : ℝ) < (q : ℝ) - 2 := by linarith
            positivity
    have havg := heuler_avg (p ^ 2)
    have hstep2 : (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) * ((2 : ℝ) * ((p ^ 2 : ℕ) : ℝ)) = (8 : ℝ) * (p : ℝ) ^ (5 : ℕ) := by
      push_cast; ring
    have hstep3 : (8 : ℝ) * (p : ℝ) ^ (5 : ℕ) ≤ (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) := by linarith
    have hstep4 : (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) ≤ (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) := by
      have hpos : (0 : ℝ) ≤ (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) := by positivity
      calc (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ)
          = (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) * 1 := by ring
        _ ≤ (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hlogN_ge1 hpos
    calc _ ≤ (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) *
              ∑ k ∈ Finset.Icc 1 (p ^ 2), ∏ q ∈ k.primeFactors.erase 2, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) := hstep1
      _ ≤ (4 : ℝ) * (p : ℝ) ^ (3 : ℕ) * ((2 : ℝ) * ((p ^ 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = (8 : ℝ) * (p : ℝ) ^ (5 : ℕ) := hstep2
      _ ≤ (8 : ℝ) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) := le_trans hstep3 hstep4
  -- Combine Part 1 + Part 2 using |cos| <= 1
  have hcos_term : ∀ k ∈ Finset.Icc p ((X - 1) / p),
      (∑ j ∈ Finset.range (X - p * k),
          (if Nat.Prime j then Real.log (j : ℝ) else 0) *
            (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0) -
        ((X - p * k : ℕ) : ℝ) *
          ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
            if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)) *
        Real.cos ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ))) ≤
      (∑ j ∈ Finset.range (X - p * k),
          (if Nat.Prime j then Real.log (j : ℝ) else 0) *
            (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0)) +
      ((X - p * k : ℕ) : ℝ) *
        ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
          if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0) := by
    intro k _
    set A : ℝ := ∑ j ∈ Finset.range (X - p * k),
      (if Nat.Prime j then Real.log (j : ℝ) else 0) *
        (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0)
    set B : ℝ := ((X - p * k : ℕ) : ℝ) *
      ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
        if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)
    have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => mul_nonneg (hw_nonneg j) (hw_nonneg _)
    have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (hS_nonneg k)
    have hcos := abs_le.mp (Real.abs_cos_le_one ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ))))
    have hdiff : |A - B| ≤ A + B := by
      rw [abs_le]
      constructor <;> linarith
    have hmul : (A - B) * Real.cos ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ))) ≤ |A - B| * 1 := by
      have h1 : (A - B) * Real.cos ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ))) ≤
          |(A - B) * Real.cos ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ)))| := le_abs_self _
      rw [abs_mul] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
    linarith
  calc (∑ k ∈ Finset.Icc p ((X - 1) / p),
          (∑ j ∈ Finset.range (X - p * k),
              (if Nat.Prime j then Real.log (j : ℝ) else 0) *
                (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0) -
            ((X - p * k : ℕ) : ℝ) *
              ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
                if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)) *
            Real.cos ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ))))
      ≤ ∑ k ∈ Finset.Icc p ((X - 1) / p),
          ((∑ j ∈ Finset.range (X - p * k),
              (if Nat.Prime j then Real.log (j : ℝ) else 0) *
                (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0)) +
           ((X - p * k : ℕ) : ℝ) *
              ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
                if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)) :=
        Finset.sum_le_sum hcos_term
    _ = (∑ k ∈ Finset.Icc p ((X - 1) / p),
            ∑ j ∈ Finset.range (X - p * k),
              (if Nat.Prime j then Real.log (j : ℝ) else 0) *
                (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0)) +
        (∑ k ∈ Finset.Icc p ((X - 1) / p),
            ((X - p * k : ℕ) : ℝ) *
              ((2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
                if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0)) :=
        Finset.sum_add_distrib
    _ ≤ (Real.log 4 + 8) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) := by linarith
