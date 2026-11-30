import Mathlib
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2

section
open scoped BigOperators Asymptotics
open Classical
open Filter
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open GoldbachRoughFifth

/-! ### Section 1: Half-exponent Convolution Bombieri-Vinogradov -/

set_option maxHeartbeats 800000 in
theorem pan_prime_interval_sw :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ x : ℕ in atTop,
      ∀ L U s r : ℕ,
        (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (L : ℝ) →
        (U : ℝ) ≤ (L : ℝ) * (1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ))) →
        (U : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ))) →
        1 < r → (r : ℝ) ≤ (Real.log (x : ℝ)) ^ B → (s : ℝ) ≤ (x : ℝ) →
        ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
          ‖Taske724d7d203de1af512de02c5_coprimeSum (Taske724d7d203de1af512de02c5_primeInd L U) U s r χ‖ ≤
            C' * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
  intro A B hA hB
  obtain ⟨M, hM, x0, hx0, hSW⟩ :=
    OAI.LargePrimeGaps.siegelWalfisz (A + 2) (B + 1) (by linarith) (by linarith)
  refine ⟨2 * M * 9 ^ (A + 3) + 2, by positivity, ?_⟩
  have hfact0 : ∀ᶠ x : ℕ in atTop, 3 ≤ x := eventually_ge_atTop 3
  have hfact1 : ∀ᶠ x : ℕ in atTop,
      max (max (72 * Real.log 3) (9 ^ (B + 1))) 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hfact2 := Taske724d7d203de1af512de02c5_prime_interval_sw_aux_rpow (1 / 8 : ℝ) (by norm_num)
    (max (3 * x0) 6) (by positivity)
  have hfact3 := Taske724d7d203de1af512de02c5_prime_interval_sw_aux_rpow (1 / 32 : ℝ) (by norm_num) 100
    (by norm_num)
  have hfact4 : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ (A + 2) ≤ (x : ℝ) ^ (1 / 32 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 2) (by norm_num))
  filter_upwards [hfact0, hfact1, hfact2, hfact3, hfact4] with x hx3 hl hr8 hr32 hlp
  intro L U s r hL hU1 hU2 hr1 hr2 hs χ hχ
  have hx3' : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
  have hx0' : 0 < (x : ℝ) := by linarith
  have hl1 : 1 ≤ Real.log (x : ℝ) := le_trans (le_max_right _ _) hl
  have hlpos : 0 < Real.log (x : ℝ) := by linarith
  have hl3 : 72 * Real.log 3 ≤ Real.log (x : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hl)
  have hlB : 9 ^ (B + 1) ≤ Real.log (x : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hl)
  have hr8' : 6 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := le_trans (le_max_right _ _) hr8
  have hr8x0 : 3 * x0 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := le_trans (le_max_left _ _) hr8
  have hrp8 : 0 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hx0'.le _
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by linarith [hL, hr8']
  have hL2 : 2 ≤ L := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (L : ℝ))
  have hL1 : 1 ≤ L := by omega
  have hLsub : (x : ℝ) ^ (1 / 8 : ℝ) / 3 ≤ ((L - 1 : ℕ) : ℝ) := by
    have h3 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1, Nat.cast_one]
    linarith [hL, hr8']
  have hLsub2 : (2 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
    have h3 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1, Nat.cast_one]
    linarith
  have hlogL : Real.log (x : ℝ) / 9 ≤ Real.log (L : ℝ) := by
    have h1 : Real.log ((x : ℝ) ^ (1 / 8 : ℝ) / 2) ≤ Real.log (L : ℝ) :=
      Real.log_le_log (by positivity) hL
    have h2 : Real.log ((x : ℝ) ^ (1 / 8 : ℝ) / 2) = Real.log (x : ℝ) / 8 - Real.log 2 := by
      rw [Real.log_div (ne_of_gt (by positivity)) (by norm_num), Real.log_rpow hx0']
      ring
    have h3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hlogL1 : Real.log (x : ℝ) / 9 ≤ Real.log ((L - 1 : ℕ) : ℝ) := by
    have h1 : Real.log ((x : ℝ) ^ (1 / 8 : ℝ) / 3) ≤ Real.log ((L - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hLsub
    have h2 : Real.log ((x : ℝ) ^ (1 / 8 : ℝ) / 3) = Real.log (x : ℝ) / 8 - Real.log 3 := by
      rw [Real.log_div (ne_of_gt (by positivity)) (by norm_num), Real.log_rpow hx0']
      ring
    linarith
  have hχ1 : χ ≠ 1 := by
    intro h1
    have hne : NeZero r := ⟨by omega⟩
    have hcond : χ.conductor = r := (DirichletCharacter.isPrimitive_def χ).mp hχ
    rw [h1, DirichletCharacter.conductor_one] at hcond
    omega
  have hIoc : ∀ t : ℕ, (Finset.Ioc 0 t : Finset ℕ) = Finset.Icc 1 t := by
    intro t; ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hC'pos : 0 ≤ (2 * M * 9 ^ (A + 3) + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
    have : 0 ≤ (U : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (Real.log (x : ℝ)) ^ (-A) := Real.rpow_nonneg hlpos.le _
    have : 0 ≤ 2 * M * 9 ^ (A + 3) + 2 := by positivity
    positivity
  by_cases hLU : L ≤ U
  · rcases eq_or_ne s 0 with rfl | hs0
    · have hz0 : Taske724d7d203de1af512de02c5_coprimeSum
          (Taske724d7d203de1af512de02c5_primeInd L U) U 0 r χ = 0 := by
        unfold Taske724d7d203de1af512de02c5_coprimeSum
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : m = 1
        · subst h1
          have hpi : Taske724d7d203de1af512de02c5_primeInd L U 1 = 0 := by
            unfold Taske724d7d203de1af512de02c5_primeInd
            rw [if_neg]
            rintro ⟨-, -, h⟩; exact Nat.not_prime_one h
          simp [hpi]
        · have h2 : ¬ Nat.Coprime m 0 := by rw [Nat.coprime_zero_right]; exact h1
          simp [h2]
      rw [hz0, norm_zero]
      exact hC'pos
    · have hcop : Taske724d7d203de1af512de02c5_coprimeSum
            (Taske724d7d203de1af512de02c5_primeInd L U) U s r χ =
          (∑ m ∈ Finset.Icc L U, (if m.Prime then (χ (m : ZMod r) : ℂ) else 0)) -
          (∑ m ∈ Finset.Icc L U,
            (if m.Prime ∧ ¬ Nat.Coprime m s then (χ (m : ZMod r) : ℂ) else 0)) := by
        have hsub : (∑ m ∈ Finset.Icc L U,
              (Taske724d7d203de1af512de02c5_primeInd L U m : ℂ) *
                (if Nat.Coprime m s then (1 : ℂ) else 0) * χ (m : ZMod r)) =
            ∑ m ∈ Finset.Icc 1 U,
              (Taske724d7d203de1af512de02c5_primeInd L U m : ℂ) *
                (if Nat.Coprime m s then (1 : ℂ) else 0) * χ (m : ZMod r) :=
          Finset.sum_subset (Finset.Icc_subset_Icc_left (a₁ := 1) (a₂ := L) hL1) (by
            intro m hm hmn
            have hmL : ¬ L ≤ m := fun h => hmn (Finset.mem_Icc.mpr ⟨h, (Finset.mem_Icc.mp hm).2⟩)
            have hpi : Taske724d7d203de1af512de02c5_primeInd L U m = 0 := by
              unfold Taske724d7d203de1af512de02c5_primeInd
              rw [if_neg]
              rintro ⟨h1, -, -⟩; exact hmL h1
            simp [hpi])
        unfold Taske724d7d203de1af512de02c5_coprimeSum
        rw [← hsub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmL : L ≤ m := (Finset.mem_Icc.mp hm).1
        have hmU : m ≤ U := (Finset.mem_Icc.mp hm).2
        have hp : Taske724d7d203de1af512de02c5_primeInd L U m = if m.Prime then 1 else 0 := by
          unfold Taske724d7d203de1af512de02c5_primeInd
          by_cases h : m.Prime <;> simp [hmL, hmU, h]
        rw [hp]
        by_cases hpm : m.Prime <;> by_cases hc : Nat.Coprime m s <;> simp [hpm, hc]
      have hR : ‖∑ m ∈ Finset.Icc L U,
            (if m.Prime ∧ ¬ Nat.Coprime m s then (χ (m : ZMod r) : ℂ) else 0)‖ ≤
          Real.log (x : ℝ) / Real.log 2 := by
        have hE1 : (∑ m ∈ Finset.Icc L U,
              (if m.Prime ∧ ¬ Nat.Coprime m s then (χ (m : ZMod r) : ℂ) else 0)) =
            ∑ m ∈ (Finset.Icc L U).filter (fun m => m.Prime ∧ ¬ Nat.Coprime m s),
              (χ (m : ZMod r) : ℂ) := by
          rw [Finset.sum_filter]
        rw [hE1]
        have hsub : (Finset.Icc L U).filter (fun m => m.Prime ∧ ¬ Nat.Coprime m s) ⊆
            s.primeFactors := by
          intro m hm
          rw [Finset.mem_filter] at hm
          have hpm : m.Prime := hm.2.1
          have hnc : ¬ Nat.Coprime m s := hm.2.2
          have hdvd : m ∣ s := by
            by_contra hd
            exact hnc ((Nat.Prime.coprime_iff_not_dvd hpm).mpr hd)
          exact (Nat.mem_primeFactors.mpr ⟨hpm, hdvd, hs0⟩)
        have hcard : (((Finset.Icc L U).filter
              (fun m => m.Prime ∧ ¬ Nat.Coprime m s)).card : ℝ) ≤ (s.primeFactors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hlogcard : (s.primeFactors.card : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
          have h2 : 2 ^ s.primeFactors.card ≤ ∏ p ∈ s.primeFactors, p := by
            calc 2 ^ s.primeFactors.card = ∏ _p ∈ s.primeFactors, 2 := by rw [Finset.prod_const]
              _ ≤ ∏ p ∈ s.primeFactors, p :=
                  Finset.prod_le_prod
                    (fun p hp => Nat.Prime.two_le ((Nat.mem_primeFactors.mp hp).1))
          have h3 : ∏ p ∈ s.primeFactors, p ∣ s := Nat.prod_primeFactors_dvd s
          have h4 : 2 ^ s.primeFactors.card ≤ s := by
            have : ∏ p ∈ s.primeFactors, p ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) h3
            omega
          have h5 : (2 : ℝ) ^ s.primeFactors.card ≤ (x : ℝ) := by
            have : (2 : ℝ) ^ s.primeFactors.card ≤ (s : ℝ) := by exact_mod_cast h4
            linarith
          have h6 : Real.log ((2 : ℝ) ^ s.primeFactors.card) ≤ Real.log (x : ℝ) :=
            Real.log_le_log (by positivity) h5
          rw [Real.log_pow] at h6
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          exact (le_div_iff₀ hlog2).mpr (by linarith)
        calc ‖∑ m ∈ (Finset.Icc L U).filter (fun m => m.Prime ∧ ¬ Nat.Coprime m s),
              (χ (m : ZMod r) : ℂ)‖
          _ ≤ ∑ m ∈ (Finset.Icc L U).filter (fun m => m.Prime ∧ ¬ Nat.Coprime m s),
              ‖(χ (m : ZMod r) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ (Finset.Icc L U).filter (fun m => m.Prime ∧ ¬ Nat.Coprime m s), (1 : ℝ) :=
              Finset.sum_le_sum (fun m _ =>
                (DirichletCharacter.norm_le_one χ (m : ZMod r) : ‖(χ (m : ZMod r) : ℂ)‖ ≤ 1))
          _ = (((Finset.Icc L U).filter
                (fun m => m.Prime ∧ ¬ Nat.Coprime m s)).card : ℝ) := by simp
          _ ≤ Real.log (x : ℝ) / Real.log 2 := le_trans hcard hlogcard
      have h20 : (Real.log (x : ℝ)) ^ (-(20 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hlpos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hl1 (by norm_num))
      have hUub : (U : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by
        calc (U : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ))) := hU2
          _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) * 2 := by
              have h1 : 1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ)) ≤ 2 := by linarith
              exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0'.le _)
          _ = 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by ring
      have hU2' : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (le_trans hL2 hLU)
      have hlogU : Real.log (U : ℝ) ≤ Real.log (x : ℝ) := by
        have hUpos : 0 < (U : ℝ) := by linarith
        have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (x : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.log_le_log hUpos hUub
        have h2 : Real.log (2 * (x : ℝ) ^ (1 / 2 : ℝ)) = Real.log 2 + Real.log (x : ℝ) / 2 := by
          rw [Real.log_mul (by norm_num) (ne_of_gt (by positivity)), Real.log_rpow hx0']
          ring
        have h3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
        linarith
      have hz16 : (x : ℝ) ^ (1 / 16 : ℝ) = ((x : ℝ) ^ (1 / 32 : ℝ)) ^ (2 : ℝ) := by
        rw [← Real.rpow_mul hx0'.le]; norm_num
      have hsqU : (x : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ Real.sqrt (U : ℝ) := by
        have h1 : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (U : ℝ) := le_trans hL (by exact_mod_cast hLU)
        have h2 := Real.sqrt_le_sqrt h1
        have h3 : Real.sqrt ((x : ℝ) ^ (1 / 8 : ℝ) / 2) =
            (x : ℝ) ^ (1 / 16 : ℝ) / Real.sqrt 2 := by
          rw [Real.sqrt_div hrp8 2, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0'.le]
          norm_num
        have h4 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h5 : (x : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ (x : ℝ) ^ (1 / 16 : ℝ) / Real.sqrt 2 :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx0'.le _) (Real.sqrt_pos.mpr (by norm_num)) h4
        linarith [h2, h3]
      have hlA1 : (Real.log (x : ℝ)) ^ (A + 1) ≤ (x : ℝ) ^ (1 / 32 : ℝ) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)) hlp
      have htail : 36 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) + Real.log (x : ℝ) / Real.log 2 ≤
          2 * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
        have hsqU1 : (1 : ℝ) ≤ Real.sqrt (U : ℝ) := by
          have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (le_trans hL1 hLU)
          have := Real.sqrt_le_sqrt hU1
          rwa [Real.sqrt_one] at this
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h1 : Real.log (x : ℝ) / Real.log 2 ≤ 2 * Real.log (x : ℝ) := by
          rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
          have h2' : 1 ≤ 2 * Real.log 2 := by linarith [hlog2]
          calc Real.log (x : ℝ) = 1 * Real.log (x : ℝ) := by ring
            _ ≤ (2 * Real.log 2) * Real.log (x : ℝ) :=
                mul_le_mul_of_nonneg_right h2' hlpos.le
            _ = 2 * Real.log (x : ℝ) * Real.log 2 := by ring
        have h2 : 36 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) + Real.log (x : ℝ) / Real.log 2 ≤
            38 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) := by
          have hsq2 : (2 : ℝ) ≤ 2 * Real.sqrt (U : ℝ) := by linarith [hsqU1]
          have hmul2 : 2 * Real.log (x : ℝ) ≤ 2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) :=
            mul_le_mul_of_nonneg_right hsq2 hlpos.le
          linarith [h1, hmul2]
        have h3 : 19 * (Real.log (x : ℝ)) ^ (A + 1) ≤ Real.sqrt (U : ℝ) := by
          have h4 : 38 * (x : ℝ) ^ (1 / 32 : ℝ) ≤ (x : ℝ) ^ (1 / 16 : ℝ) := by
            rw [hz16, Real.rpow_two]
            have hz0 : 0 ≤ (x : ℝ) ^ (1 / 32 : ℝ) := Real.rpow_nonneg hx0'.le _
            have h5 : 100 * (x : ℝ) ^ (1 / 32 : ℝ) ≤
                (x : ℝ) ^ (1 / 32 : ℝ) * (x : ℝ) ^ (1 / 32 : ℝ) :=
              mul_le_mul_of_nonneg_right hr32 hz0
            linarith
          have h6 : 19 * (Real.log (x : ℝ)) ^ (A + 1) ≤
              19 * (x : ℝ) ^ (1 / 32 : ℝ) :=
            mul_le_mul_of_nonneg_left hlA1 (by norm_num)
          linarith [h6, h4, hsqU]
        have hpos : 0 < (Real.log (x : ℝ)) ^ A := Real.rpow_pos_of_pos hlpos _
        have hstep : 38 * Real.sqrt (U : ℝ) * (Real.log (x : ℝ)) ^ (A + 1) ≤ 2 * (U : ℝ) := by
          calc 38 * Real.sqrt (U : ℝ) * (Real.log (x : ℝ)) ^ (A + 1)
            _ = (38 * (Real.log (x : ℝ)) ^ (A + 1)) * Real.sqrt (U : ℝ) := by ring
            _ ≤ (2 * Real.sqrt (U : ℝ)) * Real.sqrt (U : ℝ) := by
                have : 38 * (Real.log (x : ℝ)) ^ (A + 1) ≤ 2 * Real.sqrt (U : ℝ) := by linarith
                exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
            _ = 2 * (U : ℝ) := by
                rw [show (2 : ℝ) * Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) =
                    2 * (Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ)) by ring,
                  Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (U : ℝ))]
        have hkey : 38 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A ≤
            2 * (U : ℝ) := by
          have h7 : Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A = (Real.log (x : ℝ)) ^ (A + 1) := by
            rw [Real.rpow_add_one hlpos.ne']; ring
          calc 38 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A
            _ = 38 * Real.sqrt (U : ℝ) * (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A) := by ring
            _ = 38 * Real.sqrt (U : ℝ) * (Real.log (x : ℝ)) ^ (A + 1) := by rw [h7]
            _ ≤ 2 * (U : ℝ) := hstep
        have hmul : 38 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A ≤
            2 * (U : ℝ) * ((Real.log (x : ℝ)) ^ A)⁻¹ * (Real.log (x : ℝ)) ^ A := by
          have hinv : ((Real.log (x : ℝ)) ^ A)⁻¹ * (Real.log (x : ℝ)) ^ A = 1 :=
            inv_mul_cancel₀ (ne_of_gt hpos)
          calc 38 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A
            _ ≤ 2 * (U : ℝ) := hkey
            _ = (2 * (U : ℝ)) * ((Real.log (x : ℝ)) ^ A)⁻¹ * (Real.log (x : ℝ)) ^ A := by
                rw [mul_assoc, hinv, mul_one]
        have hfin : 38 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) ≤
            2 * (U : ℝ) * ((Real.log (x : ℝ)) ^ A)⁻¹ := le_of_mul_le_mul_right hmul hpos
        rw [← Real.rpow_neg hlpos.le] at hfin
        linarith
      have hterm1 : 18 * M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) ≤
          2 * M * 9 ^ (A + 3) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
        have h9 : (18 : ℝ) * 9 ^ (A + 2) = 2 * 9 ^ (A + 3) := by
          have h93 : (9 : ℝ) ^ (A + 3) = 9 ^ (A + 2) * 9 := by
            rw [show (A + 3 : ℝ) = (A + 2) + 1 by ring, Real.rpow_add (by norm_num),
              Real.rpow_one]
          linarith
        have hlA : (Real.log (x : ℝ)) ^ (-(A + 2)) ≤ (Real.log (x : ℝ)) ^ (-A) := by
          rw [Real.rpow_neg hlpos.le, Real.rpow_neg hlpos.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith))
        calc 18 * M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2))
          _ = M * (18 * 9 ^ (A + 2)) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by ring
          _ = M * (2 * 9 ^ (A + 3)) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by rw [h9]
          _ = 2 * M * 9 ^ (A + 3) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by ring
          _ ≤ 2 * M * 9 ^ (A + 3) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
              have : 0 ≤ 2 * M * 9 ^ (A + 3) * (U : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left hlA this
      have hSWχ : ∀ t : ℕ, L - 1 ≤ t → t ≤ U →
          ‖OAI.LargePrimeGaps.primeCharacterPrefix (t : ℝ) χ‖ ≤
            M * (t : ℝ) * (Real.log (t : ℝ)) ^ (-(A + 2)) := by
        intro t ht1 ht2
        have ht : x0 ≤ (t : ℝ) := by
          have : (x : ℝ) ^ (1 / 8 : ℝ) / 3 ≤ (t : ℝ) := le_trans hLsub (by exact_mod_cast ht1)
          linarith [hr8x0]
        have hlogt : Real.log (x : ℝ) / 9 ≤ Real.log (t : ℝ) :=
          le_trans hlogL1 (Real.log_le_log (by linarith) (by exact_mod_cast ht1))
        have hdiv : (Real.log (x : ℝ)) ^ B ≤ (Real.log (x : ℝ) / 9) ^ (B + 1) := by
          rw [Real.div_rpow hlpos.le (by norm_num), Real.rpow_add_one hlpos.ne',
            le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hlB (Real.rpow_nonneg hlpos.le _)
        have hrt : (r : ℝ) ≤ (Real.log (t : ℝ)) ^ (B + 1) :=
          le_trans hr2 (le_trans hdiv (Real.rpow_le_rpow (by positivity) hlogt (by linarith)))
        have hsw := hSW (t : ℝ) ht r (by omega) hrt χ hχ
        unfold OAI.LargePrimeGaps.primeCharacterError at hsw
        simp only [hχ1, ↓reduceIte, sub_zero] at hsw
        exact hsw
      set a : ℕ → ℂ := fun n => if n.Prime then χ (n : ZMod r) * (Real.log (n : ℝ) : ℂ) else 0
      set f : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
      have hTheta : ∀ t : ℕ, L - 1 ≤ t → t ≤ U →
          ‖∑ n ∈ Finset.Icc 1 t, a n‖ ≤
            M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
              2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) := by
        intro t ht1 ht2
        have h2t : (2 : ℝ) ≤ (t : ℝ) := le_trans hLsub2 (by exact_mod_cast ht1)
        have h1t : (1 : ℝ) ≤ (t : ℝ) := by linarith
        have ha : ∀ n : ℕ, a n = χ (n : ZMod r) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            (if IsPrimePow n ∧ ¬ n.Prime then
              χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ) else 0) := by
          intro n
          by_cases hp : n.Prime
          · have hΛ : ArithmeticFunction.vonMangoldt n = Real.log (n : ℝ) :=
              ArithmeticFunction.vonMangoldt_apply_prime hp
            simp [a, hp, hΛ]
          · have hΛ : ArithmeticFunction.vonMangoldt n =
                if IsPrimePow n then Real.log (n.minFac : ℝ) else 0 :=
              ArithmeticFunction.vonMangoldt_apply
            by_cases hq : IsPrimePow n
            · simp [a, hp, hΛ, hq]
            · simp [a, hp, hΛ, hq]
        have hsplit : (∑ n ∈ Finset.Icc 1 t, a n) =
            (∑ n ∈ Finset.Icc 1 t, χ (n : ZMod r) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (∑ n ∈ Finset.Icc 1 t, (if IsPrimePow n ∧ ¬ n.Prime then
              χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun n _ => ha n
        have hpre : (∑ n ∈ Finset.Icc 1 t,
              χ (n : ZMod r) * (ArithmeticFunction.vonMangoldt n : ℂ)) =
            OAI.LargePrimeGaps.primeCharacterPrefix (t : ℝ) χ := by
          unfold OAI.LargePrimeGaps.primeCharacterPrefix
          rw [Nat.floor_natCast, hIoc t]
        have hcheb : (∑ n ∈ Finset.Icc 1 t,
              (if IsPrimePow n ∧ ¬ n.Prime then Real.log (n.minFac : ℝ) else 0)) =
            Chebyshev.psi (t : ℝ) - Chebyshev.theta (t : ℝ) := by
          have hpsi : Chebyshev.psi (t : ℝ) =
              ∑ n ∈ Finset.Icc 1 t, ArithmeticFunction.vonMangoldt n := by
            unfold Chebyshev.psi
            rw [Nat.floor_natCast, hIoc t]
          have htheta : Chebyshev.theta (t : ℝ) =
              ∑ n ∈ Finset.Icc 1 t, (if n.Prime then Real.log (n : ℝ) else 0) := by
            unfold Chebyshev.theta
            rw [Nat.floor_natCast, hIoc t, Finset.sum_filter]
          rw [hpsi, htheta, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hp : n.Prime
          · have hΛ : ArithmeticFunction.vonMangoldt n = Real.log (n : ℝ) :=
              ArithmeticFunction.vonMangoldt_apply_prime hp
            simp [hp, hΛ]
          · rw [ArithmeticFunction.vonMangoldt_apply]
            by_cases hq : IsPrimePow n <;> simp [hp, hq]
        have hE : ‖∑ n ∈ Finset.Icc 1 t, (if IsPrimePow n ∧ ¬ n.Prime then
              χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ) else 0)‖ ≤
            2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) := by
          have hE1 : (∑ n ∈ Finset.Icc 1 t, (if IsPrimePow n ∧ ¬ n.Prime then
                χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ) else 0)) =
              ∑ n ∈ (Finset.Icc 1 t).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
                χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ) := by
            rw [Finset.sum_filter]
          rw [hE1]
          have hE2 : (∑ n ∈ Finset.Icc 1 t,
                (if IsPrimePow n ∧ ¬ n.Prime then Real.log (n.minFac : ℝ) else 0)) =
              ∑ n ∈ (Finset.Icc 1 t).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
                Real.log (n.minFac : ℝ) := by
            rw [Finset.sum_filter]
          calc ‖∑ n ∈ (Finset.Icc 1 t).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
                χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ)‖
            _ ≤ ∑ n ∈ (Finset.Icc 1 t).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
                ‖χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ (Finset.Icc 1 t).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
                Real.log (n.minFac : ℝ) := by
                refine Finset.sum_le_sum fun n _ => ?_
                have hlogm : 0 ≤ Real.log (n.minFac : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast Nat.minFac_pos n)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogm]
                have hχle := DirichletCharacter.norm_le_one χ (n : ZMod r)
                nlinarith
            _ = ∑ n ∈ Finset.Icc 1 t,
                (if IsPrimePow n ∧ ¬ n.Prime then Real.log (n.minFac : ℝ) else 0) := hE2.symm
            _ = Chebyshev.psi (t : ℝ) - Chebyshev.theta (t : ℝ) := hcheb
            _ ≤ |Chebyshev.psi (t : ℝ) - Chebyshev.theta (t : ℝ)| := le_abs_self _
            _ ≤ 2 * Real.sqrt (t : ℝ) * Real.log (t : ℝ) :=
                Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h1t
            _ ≤ 2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) := by
                have hs1 : Real.sqrt (t : ℝ) ≤ Real.sqrt (U : ℝ) :=
                  Real.sqrt_le_sqrt (by exact_mod_cast ht2)
                have hl2 : Real.log (t : ℝ) ≤ Real.log (x : ℝ) := by
                  have : Real.log (t : ℝ) ≤ Real.log (U : ℝ) :=
                    Real.log_le_log (by linarith) (by exact_mod_cast ht2)
                  linarith [hlogU]
                have hc : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith)
                have hd : 0 ≤ 2 * Real.sqrt (U : ℝ) := by positivity
                exact mul_le_mul (by linarith) hl2 hc hd
        rw [hsplit]
        calc ‖(∑ n ∈ Finset.Icc 1 t, χ (n : ZMod r) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (∑ n ∈ Finset.Icc 1 t, (if IsPrimePow n ∧ ¬ n.Prime then
              χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ) else 0))‖
          _ ≤ ‖∑ n ∈ Finset.Icc 1 t,
                χ (n : ZMod r) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ +
              ‖∑ n ∈ Finset.Icc 1 t, (if IsPrimePow n ∧ ¬ n.Prime then
                χ (n : ZMod r) * (Real.log (n.minFac : ℝ) : ℂ) else 0)‖ := norm_sub_le _ _
          _ ≤ M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
              2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) := by
              refine add_le_add ?_ hE
              rw [hpre]
              have hsw := hSWχ t ht1 ht2
              have hlogt : Real.log (x : ℝ) / 9 ≤ Real.log (t : ℝ) :=
                le_trans hlogL1 (Real.log_le_log (by linarith) (by exact_mod_cast ht1))
              have hrp : (Real.log (t : ℝ)) ^ (-(A + 2)) ≤
                  9 ^ (A + 2) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by
                have h1 : (Real.log (t : ℝ)) ^ (-(A + 2)) ≤
                    (Real.log (x : ℝ) / 9) ^ (-(A + 2)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hlogt (by linarith)
                have h2 : (Real.log (x : ℝ) / 9) ^ (-(A + 2)) =
                    9 ^ (A + 2) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by
                  rw [Real.div_rpow hlpos.le (by norm_num),
                    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9), div_eq_mul_inv, inv_inv, mul_comm]
                linarith
              have htU : (t : ℝ) ≤ (U : ℝ) := by exact_mod_cast ht2
              calc ‖OAI.LargePrimeGaps.primeCharacterPrefix (t : ℝ) χ‖
                _ ≤ M * (t : ℝ) * (Real.log (t : ℝ)) ^ (-(A + 2)) := hsw
                _ ≤ M * (U : ℝ) * (9 ^ (A + 2) * (Real.log (x : ℝ)) ^ (-(A + 2))) := by
                    have hM0 : 0 ≤ M := hM.le
                    exact mul_le_mul (mul_le_mul_of_nonneg_left htU hM0) hrp
                      (Real.rpow_nonneg (by linarith) _) (by positivity)
                _ = M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by ring
      have hB : ∀ t : ℕ, L ≤ t → t ≤ U → ‖∑ n ∈ Finset.Icc L t, a n‖ ≤
          2 * (M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
            2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ)) := by
        intro t ht1 ht2
        have hsp : (∑ n ∈ Finset.Icc L t, a n) =
            (∑ n ∈ Finset.Icc 1 t, a n) - ∑ n ∈ Finset.Icc 1 (L - 1), a n := by
          have hsub : Finset.Icc 1 (L - 1) ⊆ Finset.Icc 1 t := Finset.Icc_subset_Icc_right (by omega)
          have hsd : Finset.Icc 1 t \ Finset.Icc 1 (L - 1) = Finset.Icc L t := by
            ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
          have h := Finset.sum_sdiff (f := a) hsub
          rw [hsd] at h
          linear_combination h
        rw [hsp]
        have h1 := hTheta t (by omega) ht2
        have h2 := hTheta (L - 1) (by omega) (by omega)
        calc ‖(∑ n ∈ Finset.Icc 1 t, a n) - ∑ n ∈ Finset.Icc 1 (L - 1), a n‖
          _ ≤ ‖∑ n ∈ Finset.Icc 1 t, a n‖ + ‖∑ n ∈ Finset.Icc 1 (L - 1), a n‖ := norm_sub_le _ _
          _ ≤ 2 * (M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
              2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ)) := by linarith
      have hanti : ∀ n : ℕ, L ≤ n → n < U → f (n + 1) ≤ f n := by
        intro n hn1 _
        have hn2 : 2 ≤ n := le_trans hL2 hn1
        have hlog1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
        simp only [f]
        exact one_div_le_one_div_of_le hlog1 hle
      have hfU : 0 ≤ f U := by
        have : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
        simp only [f]
        positivity
      have hAbel := Taske724d7d203de1af512de02c5_prime_interval_sw_aux_abel a f L U hLU
        (2 * (M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
          2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ))) (by positivity) hB hanti hfU
      have hS : (∑ m ∈ Finset.Icc L U, (if m.Prime then (χ (m : ZMod r) : ℂ) else 0)) =
          ∑ m ∈ Finset.Icc L U, a m * (f m : ℂ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm2 : 2 ≤ m := le_trans hL2 (Finset.mem_Icc.mp hm).1
        have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        by_cases hp : m.Prime
        · simp only [a, f, hp, ↓reduceIte]
          have h1 : (Real.log (m : ℝ) : ℂ) * ((1 / Real.log (m : ℝ) : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, one_div, mul_inv_cancel₀ (ne_of_gt hlogm), Complex.ofReal_one]
          rw [mul_assoc, h1, mul_one]
        · simp only [a, hp, ↓reduceIte, zero_mul]
      rw [← hS] at hAbel
      have hfl : f L ≤ 9 := by
        have hlogLpos : 0 < Real.log (L : ℝ) := by linarith [hlogL, hlpos]
        have h1 : (1 : ℝ) / Real.log (L : ℝ) ≤ 9 / Real.log (x : ℝ) := by
          rw [div_le_div_iff₀ hlogLpos hlpos]
          linarith [hlogL]
        have h2 : 9 / Real.log (x : ℝ) ≤ 9 := div_le_self (by norm_num) hl1
        simpa only [f] using le_trans h1 h2
      have hSbound : ‖∑ m ∈ Finset.Icc L U, (if m.Prime then (χ (m : ZMod r) : ℂ) else 0)‖ ≤
          18 * M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
            36 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) := by
        have h0 : 0 ≤ 2 * (M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
            2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ)) := by positivity
        calc ‖∑ m ∈ Finset.Icc L U, (if m.Prime then (χ (m : ZMod r) : ℂ) else 0)‖
          _ ≤ (2 * (M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
              2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ))) * f L := hAbel
          _ ≤ (2 * (M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
              2 * Real.sqrt (U : ℝ) * Real.log (x : ℝ))) * 9 := mul_le_mul_of_nonneg_left hfl h0
          _ = 18 * M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
              36 * Real.sqrt (U : ℝ) * Real.log (x : ℝ) := by ring
      rw [hcop]
      calc ‖(∑ m ∈ Finset.Icc L U, (if m.Prime then (χ (m : ZMod r) : ℂ) else 0)) -
            (∑ m ∈ Finset.Icc L U,
              (if m.Prime ∧ ¬ Nat.Coprime m s then (χ (m : ZMod r) : ℂ) else 0))‖
        _ ≤ ‖∑ m ∈ Finset.Icc L U, (if m.Prime then (χ (m : ZMod r) : ℂ) else 0)‖ +
            ‖∑ m ∈ Finset.Icc L U,
              (if m.Prime ∧ ¬ Nat.Coprime m s then (χ (m : ZMod r) : ℂ) else 0)‖ := norm_sub_le _ _
        _ ≤ (18 * M * 9 ^ (A + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) +
            36 * Real.sqrt (U : ℝ) * Real.log (x : ℝ)) + Real.log (x : ℝ) / Real.log 2 := add_le_add hSbound hR
        _ ≤ 2 * M * 9 ^ (A + 3) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) +
            2 * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by linarith [hterm1, htail]
        _ = (2 * M * 9 ^ (A + 3) + 2) * (U : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by ring
  · have hz0 : Taske724d7d203de1af512de02c5_coprimeSum
        (Taske724d7d203de1af512de02c5_primeInd L U) U s r χ = 0 := by
      unfold Taske724d7d203de1af512de02c5_coprimeSum
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmU : m ≤ U := (Finset.mem_Icc.mp hm).2
      have hmL : ¬ L ≤ m := by omega
      have hpi : Taske724d7d203de1af512de02c5_primeInd L U m = 0 := by
        unfold Taske724d7d203de1af512de02c5_primeInd
        rw [if_neg]
        rintro ⟨h1, -, -⟩; exact hmL h1
      simp [hpi]
    rw [hz0, norm_zero]
    exact hC'pos

lemma pan_conv_bv_aux_small_block (ℓ x M U Rr A CSW : ℝ) (hx : 0 < x)
    (hℓ : 1 ≤ ℓ) (hM0 : 0 ≤ M) (hU0 : 0 ≤ U) (hRr0 : 0 ≤ Rr) (hCSW : 0 ≤ CSW)
    (hMU : M * U ≤ x) (hUsM : U * Real.sqrt M ≤ 2 * x ^ (3 / 4 : ℝ))
    (hRr : Rr ≤ ℓ ^ (A + 10)) (hA4 : 100 * ℓ ^ (A + 4) ≤ x ^ (1 / 4 : ℝ)) :
    (2 * M + 5 * Rr * Real.sqrt M * ℓ) * (CSW * U * ℓ ^ (-(A + 10))) ≤
      3 * CSW * x * ℓ ^ (-(A + 3)) := by
  have hℓpos : 0 < ℓ := by linarith
  have h1 : 5 * Rr * Real.sqrt M * ℓ * U ≤ 10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11) := by
    have h1a : Rr * (5 * ℓ * (U * Real.sqrt M)) ≤ ℓ ^ (A + 10) * (5 * ℓ * (U * Real.sqrt M)) :=
      mul_le_mul_of_nonneg_right hRr (by positivity)
    have h1b : ℓ ^ (A + 10) * (5 * ℓ * (U * Real.sqrt M)) ≤
        ℓ ^ (A + 10) * (5 * ℓ * (2 * x ^ (3 / 4 : ℝ))) := by
      have h1c : 5 * ℓ * (U * Real.sqrt M) ≤ 5 * ℓ * (2 * x ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hUsM (by positivity)
      exact mul_le_mul_of_nonneg_left h1c (Real.rpow_nonneg hℓpos.le _)
    calc 5 * Rr * Real.sqrt M * ℓ * U = Rr * (5 * ℓ * (U * Real.sqrt M)) := by ring
      _ ≤ ℓ ^ (A + 10) * (5 * ℓ * (U * Real.sqrt M)) := h1a
      _ ≤ ℓ ^ (A + 10) * (5 * ℓ * (2 * x ^ (3 / 4 : ℝ))) := h1b
      _ = 10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11) := by
          have h1d : ℓ ^ (A + 11) = ℓ ^ (A + 10) * ℓ := by
            rw [show A + 11 = (A + 10) + 1 by ring, Real.rpow_add hℓpos, Real.rpow_one]
          rw [h1d]; ring
  have h2 : ℓ ^ (A + 11) * ℓ ^ (-(A + 10)) = ℓ := by
    rw [← Real.rpow_add hℓpos, show (A + 11) + -(A + 10) = 1 by ring, Real.rpow_one]
  have h3 : 10 * x ^ (3 / 4 : ℝ) * ℓ ≤ x * ℓ ^ (-(A + 3)) := by
    have h3a' : 10 * ℓ ^ (A + 4) ≤ x ^ (1 / 4 : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ) ≤ 100)
        (Real.rpow_nonneg hℓpos.le _)) hA4
    have h3a : 10 * ℓ ^ (A + 4) * x ^ (3 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h3a' (by positivity)
    have h3b : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by rw [← Real.rpow_add hx]; norm_num
    have h3c : ℓ ^ (A + 4) * ℓ ^ (-(A + 3)) = ℓ := by
      rw [← Real.rpow_add hℓpos, show (A + 4) + -(A + 3) = 1 by ring, Real.rpow_one]
    have h3e : 10 * ℓ ^ (A + 4) * x ^ (3 / 4 : ℝ) ≤ x := by
      calc 10 * ℓ ^ (A + 4) * x ^ (3 / 4 : ℝ)
          ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := h3a
        _ = x := h3b
    have h3d : 10 * x ^ (3 / 4 : ℝ) * ℓ =
        10 * x ^ (3 / 4 : ℝ) * (ℓ ^ (A + 4) * ℓ ^ (-(A + 3))) := by rw [h3c]
    calc 10 * x ^ (3 / 4 : ℝ) * ℓ = 10 * x ^ (3 / 4 : ℝ) * (ℓ ^ (A + 4) * ℓ ^ (-(A + 3))) := h3d
      _ = (10 * ℓ ^ (A + 4) * x ^ (3 / 4 : ℝ)) * ℓ ^ (-(A + 3)) := by ring
      _ ≤ x * ℓ ^ (-(A + 3)) :=
          mul_le_mul_of_nonneg_right h3e (Real.rpow_nonneg hℓpos.le _)
  have hℓA : ℓ ^ (-(A + 10)) ≤ ℓ ^ (-(A + 3)) :=
    Real.rpow_le_rpow_of_exponent_le hℓ (by linarith)
  calc (2 * M + 5 * Rr * Real.sqrt M * ℓ) * (CSW * U * ℓ ^ (-(A + 10)))
      = CSW * (2 * (M * U) + 5 * Rr * Real.sqrt M * ℓ * U) * ℓ ^ (-(A + 10)) := by ring
    _ ≤ CSW * (2 * x + 10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11)) * ℓ ^ (-(A + 10)) := by
        have h4 : 2 * (M * U) + 5 * Rr * Real.sqrt M * ℓ * U ≤
            2 * x + 10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11) := by linarith [h1, hMU]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4 hCSW) (Real.rpow_nonneg hℓpos.le _)
    _ = CSW * (2 * x * ℓ ^ (-(A + 10))) + CSW * (10 * x ^ (3 / 4 : ℝ) * ℓ) := by
        have h5 : 10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11) * ℓ ^ (-(A + 10)) =
            10 * x ^ (3 / 4 : ℝ) * ℓ := by
          calc 10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11) * ℓ ^ (-(A + 10))
              = 10 * x ^ (3 / 4 : ℝ) * (ℓ ^ (A + 11) * ℓ ^ (-(A + 10))) := by ring
            _ = 10 * x ^ (3 / 4 : ℝ) * ℓ := by rw [h2]
        calc CSW * (2 * x + 10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11)) * ℓ ^ (-(A + 10))
            = CSW * (2 * x * ℓ ^ (-(A + 10))) +
                CSW * (10 * x ^ (3 / 4 : ℝ) * ℓ ^ (A + 11) * ℓ ^ (-(A + 10))) := by ring
          _ = CSW * (2 * x * ℓ ^ (-(A + 10))) + CSW * (10 * x ^ (3 / 4 : ℝ) * ℓ) := by rw [h5]
    _ ≤ CSW * (2 * x * ℓ ^ (-(A + 3))) + CSW * (x * ℓ ^ (-(A + 3))) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hℓA (by positivity)) hCSW
        · exact mul_le_mul_of_nonneg_left h3 hCSW
    _ = 3 * CSW * x * ℓ ^ (-(A + 3)) := by ring

lemma pan_conv_bv_aux_large_block (ℓ x M U Rr H A : ℝ) (hx : 0 < x)
    (hy1 : 1 ≤ x) (hℓ : 2 ≤ ℓ) (hM1 : 1 ≤ M) (hU1 : 1 ≤ U) (hRr1 : 1 ≤ Rr) (hH0 : 0 ≤ H)
    (hH : H ≤ 3 * ℓ) (hMU : M * U ≤ x)
    (hMsU : M * Real.sqrt U ≤ 2 * x ^ (15 / 16 : ℝ))
    (hUsM : U * Real.sqrt M ≤ 2 * x ^ (3 / 4 : ℝ))
    (hbig : ℓ ^ (A + 10) < Rr) (hRrQ : Rr ≤ x ^ (1 / 2 : ℝ) / ℓ ^ (100 : ℕ))
    (hA6 : 100 * ℓ ^ (A - 6) ≤ x ^ (1 / 16 : ℝ)) (hA100 : A ≤ 100) :
    Real.sqrt 2 * ℓ ^ (-(10 : ℝ)) *
      ((1 / Rr) * ((Real.sqrt (M + 1 + (2 * Rr) ^ 2 * H) *
        Real.sqrt (U + 1 + (2 * Rr) ^ 2 * H)) * Real.sqrt (M * U))) ≤
      4 * x * ℓ ^ (-(A + 3)) := by
  have hℓpos : 0 < ℓ := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hRr0 : 0 < Rr := by linarith
  have hblock := Taske724d7d203de1af512de02c5_conv_bv_aux_block M U Rr H hM1 hU1 hRr1 hH0
  have hfac : Real.sqrt 2 * ℓ ^ (-(10 : ℝ)) * (2 + H) ≤ 15 / 2 * ℓ ^ (-(9 : ℝ)) := by
    have h1 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have h2 : ℓ ^ (-(10 : ℝ)) * ℓ = ℓ ^ (-(9 : ℝ)) := by
      have h2b : ℓ ^ (-(10 : ℝ)) * ℓ ^ (1 : ℝ) = ℓ ^ (-(9 : ℝ)) := by
        rw [← Real.rpow_add hℓpos]; norm_num
      rwa [Real.rpow_one] at h2b
    have ha : Real.sqrt 2 * ℓ ^ (-(10 : ℝ)) ≤ 3 / 2 * ℓ ^ (-(10 : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hℓpos.le _)
    calc Real.sqrt 2 * ℓ ^ (-(10 : ℝ)) * (2 + H)
        ≤ (3 / 2 * ℓ ^ (-(10 : ℝ))) * (5 * ℓ) :=
          mul_le_mul ha (by linarith) (by linarith) (by positivity)
      _ = 15 / 2 * (ℓ ^ (-(10 : ℝ)) * ℓ) := by ring
      _ = 15 / 2 * ℓ ^ (-(9 : ℝ)) := by rw [h2]
  have hT1a : M * U / Rr ≤ x / ℓ ^ (A + 10) := by
    have hpos : 0 < ℓ ^ (A + 10) := Real.rpow_pos_of_pos hℓpos _
    rw [div_le_div_iff₀ hRr0 hpos]
    calc M * U * ℓ ^ (A + 10) ≤ x * ℓ ^ (A + 10) := mul_le_mul_of_nonneg_right hMU hpos.le
      _ ≤ x * Rr := mul_le_mul_of_nonneg_left hbig.le hx.le
  have hT1 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (M * U / Rr) ≤ x * ℓ ^ (-(A + 3)) := by
    have h1 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (M * U / Rr) ≤
        15 / 2 * ℓ ^ (-(9 : ℝ)) * (x / ℓ ^ (A + 10)) :=
      mul_le_mul_of_nonneg_left hT1a (by positivity)
    have hkey : ℓ ^ (-(9 : ℝ)) * ℓ ^ (-(A + 10)) = ℓ ^ (-(16 : ℝ)) * ℓ ^ (-(A + 3)) := by
      rw [← Real.rpow_add hℓpos, ← Real.rpow_add hℓpos]; congr 1; ring
    have h2 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (x / ℓ ^ (A + 10)) =
        (15 / 2 * ℓ ^ (-(16 : ℝ))) * (x * ℓ ^ (-(A + 3))) := by
      have h4 : x / ℓ ^ (A + 10) = x * ℓ ^ (-(A + 10)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hℓpos.le]
      rw [h4]
      calc 15 / 2 * ℓ ^ (-(9 : ℝ)) * (x * ℓ ^ (-(A + 10)))
          = 15 / 2 * (x * (ℓ ^ (-(9 : ℝ)) * ℓ ^ (-(A + 10)))) := by ring
        _ = 15 / 2 * (x * (ℓ ^ (-(16 : ℝ)) * ℓ ^ (-(A + 3)))) := by rw [hkey]
        _ = (15 / 2 * ℓ ^ (-(16 : ℝ))) * (x * ℓ ^ (-(A + 3))) := by ring
    have h3 : 15 / 2 * ℓ ^ (-(16 : ℝ)) ≤ 1 :=
      Taske724d7d203de1af512de02c5_conv_bv_aux_smallfac ℓ (15 / 2) 16 hℓ (by norm_num)
        (by norm_num) (by norm_num)
    have h5 : (15 / 2 * ℓ ^ (-(16 : ℝ))) * (x * ℓ ^ (-(A + 3))) ≤
        1 * (x * ℓ ^ (-(A + 3))) := mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have hT2 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (2 * M * Real.sqrt U) ≤ x * ℓ ^ (-(A + 3)) := by
    have h1 : 2 * M * Real.sqrt U ≤ 4 * x ^ (15 / 16 : ℝ) := by linarith [hMsU]
    have h2 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (2 * M * Real.sqrt U) ≤
        15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x ^ (15 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : ℓ ^ (A - 6) * ℓ ^ (-(A + 3)) = ℓ ^ (-(9 : ℝ)) := by
      rw [← Real.rpow_add hℓpos, show (A - 6) + -(A + 3) = -(9 : ℝ) by ring]
    have h3 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x ^ (15 / 16 : ℝ)) =
        (30 * x ^ (15 / 16 : ℝ) * ℓ ^ (A - 6)) * ℓ ^ (-(A + 3)) := by
      calc 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x ^ (15 / 16 : ℝ))
          = 30 * x ^ (15 / 16 : ℝ) * (ℓ ^ (A - 6) * ℓ ^ (-(A + 3))) := by rw [h4]; ring
        _ = (30 * x ^ (15 / 16 : ℝ) * ℓ ^ (A - 6)) * ℓ ^ (-(A + 3)) := by ring
    have h5 : 30 * x ^ (15 / 16 : ℝ) * ℓ ^ (A - 6) ≤ x :=
      (Taske724d7d203de1af512de02c5_conv_bv_aux_absorb ℓ x 30 (A - 6) hx hy1 (by linarith)
        (by norm_num) (by norm_num) hA6).1
    have h6 : (30 * x ^ (15 / 16 : ℝ) * ℓ ^ (A - 6)) * ℓ ^ (-(A + 3)) ≤
        x * ℓ ^ (-(A + 3)) := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hℓpos.le _)
    linarith
  have hT3 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (2 * U * Real.sqrt M) ≤ x * ℓ ^ (-(A + 3)) := by
    have h1 : 2 * U * Real.sqrt M ≤ 4 * x ^ (3 / 4 : ℝ) := by linarith [hUsM]
    have h2 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (2 * U * Real.sqrt M) ≤
        15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : ℓ ^ (A - 6) * ℓ ^ (-(A + 3)) = ℓ ^ (-(9 : ℝ)) := by
      rw [← Real.rpow_add hℓpos, show (A - 6) + -(A + 3) = -(9 : ℝ) by ring]
    have h3 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x ^ (3 / 4 : ℝ)) =
        (30 * x ^ (3 / 4 : ℝ) * ℓ ^ (A - 6)) * ℓ ^ (-(A + 3)) := by
      calc 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x ^ (3 / 4 : ℝ))
          = 30 * x ^ (3 / 4 : ℝ) * (ℓ ^ (A - 6) * ℓ ^ (-(A + 3))) := by rw [h4]; ring
        _ = (30 * x ^ (3 / 4 : ℝ) * ℓ ^ (A - 6)) * ℓ ^ (-(A + 3)) := by ring
    have h5 : 30 * x ^ (3 / 4 : ℝ) * ℓ ^ (A - 6) ≤ x := by
      have ha1 : 30 * ℓ ^ (A - 6) ≤ x ^ (1 / 16 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (by norm_num : (30 : ℝ) ≤ 100)
          (Real.rpow_nonneg hℓpos.le _)) hA6
      have ha2 : x ^ (1 / 16 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
      calc 30 * x ^ (3 / 4 : ℝ) * ℓ ^ (A - 6)
          = (30 * ℓ ^ (A - 6)) * x ^ (3 / 4 : ℝ) := by ring
        _ ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans ha1 ha2) (by positivity)
        _ = x := by rw [← Real.rpow_add hx]; norm_num
    have h6 : (30 * x ^ (3 / 4 : ℝ) * ℓ ^ (A - 6)) * ℓ ^ (-(A + 3)) ≤
        x * ℓ ^ (-(A + 3)) := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hℓpos.le _)
    linarith
  have hT4a : 4 * Rr * Real.sqrt (M * U) ≤ 4 * x * ℓ ^ (-(100 : ℝ)) := by
    have h1 : Real.sqrt (M * U) ≤ x ^ (1 / 2 : ℝ) := by
      have h2 : Real.sqrt (M * U) ≤ Real.sqrt x := Real.sqrt_le_sqrt hMU
      have h3 : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      linarith
    have h5 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx]; norm_num
    have h6 : (ℓ ^ (100 : ℕ) : ℝ)⁻¹ = ℓ ^ (-(100 : ℝ)) := by
      rw [← Real.rpow_natCast ℓ (100 : ℕ), ← Real.rpow_neg hℓpos.le]
      norm_num
    calc 4 * Rr * Real.sqrt (M * U)
        ≤ 4 * (x ^ (1 / 2 : ℝ) / (ℓ ^ (100 : ℕ) : ℝ)) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRrQ (by norm_num)) h1 (Real.sqrt_nonneg _)
            (by positivity)
      _ = 4 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * ((ℓ ^ (100 : ℕ) : ℝ))⁻¹ := by ring
      _ = 4 * x * ((ℓ ^ (100 : ℕ) : ℝ))⁻¹ := by rw [h5]
      _ = 4 * x * ℓ ^ (-(100 : ℝ)) := by rw [h6]
  have hT4 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * Rr * Real.sqrt (M * U)) ≤ x * ℓ ^ (-(A + 3)) := by
    have h1 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * Rr * Real.sqrt (M * U)) ≤
        15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x * ℓ ^ (-(100 : ℝ))) :=
      mul_le_mul_of_nonneg_left hT4a (by positivity)
    have h3a : ℓ ^ (-(106 - A)) * ℓ ^ (-(A + 3)) = ℓ ^ (-(9 : ℝ)) * ℓ ^ (-(100 : ℝ)) := by
      rw [← Real.rpow_add hℓpos, ← Real.rpow_add hℓpos]; congr 1; ring
    have h3 : 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x * ℓ ^ (-(100 : ℝ))) =
        (30 * ℓ ^ (-(106 - A))) * (x * ℓ ^ (-(A + 3))) := by
      calc 15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * x * ℓ ^ (-(100 : ℝ)))
          = 30 * (x * (ℓ ^ (-(9 : ℝ)) * ℓ ^ (-(100 : ℝ)))) := by ring
        _ = 30 * (x * (ℓ ^ (-(106 - A)) * ℓ ^ (-(A + 3)))) := by rw [← h3a]
        _ = (30 * ℓ ^ (-(106 - A))) * (x * ℓ ^ (-(A + 3))) := by ring
    have h5 : 30 * ℓ ^ (-(106 - A)) ≤ 1 :=
      Taske724d7d203de1af512de02c5_conv_bv_aux_smallfac ℓ 30 (106 - A) hℓ (by norm_num)
        (by norm_num) (by linarith [hA100])
    have h6 : (30 * ℓ ^ (-(106 - A))) * (x * ℓ ^ (-(A + 3))) ≤
        1 * (x * ℓ ^ (-(A + 3))) := mul_le_mul_of_nonneg_right h5 (by positivity)
    linarith
  calc Real.sqrt 2 * ℓ ^ (-(10 : ℝ)) *
        ((1 / Rr) * ((Real.sqrt (M + 1 + (2 * Rr) ^ 2 * H) *
          Real.sqrt (U + 1 + (2 * Rr) ^ 2 * H)) * Real.sqrt (M * U)))
      ≤ Real.sqrt 2 * ℓ ^ (-(10 : ℝ)) * ((2 + H) * (M * U / Rr + 2 * M * Real.sqrt U +
            2 * U * Real.sqrt M + 4 * Rr * Real.sqrt (M * U))) :=
        mul_le_mul_of_nonneg_left hblock (by positivity)
    _ = (Real.sqrt 2 * ℓ ^ (-(10 : ℝ)) * (2 + H)) * (M * U / Rr + 2 * M * Real.sqrt U +
          2 * U * Real.sqrt M + 4 * Rr * Real.sqrt (M * U)) := by ring
    _ ≤ (15 / 2 * ℓ ^ (-(9 : ℝ))) * (M * U / Rr + 2 * M * Real.sqrt U +
          2 * U * Real.sqrt M + 4 * Rr * Real.sqrt (M * U)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = 15 / 2 * ℓ ^ (-(9 : ℝ)) * (M * U / Rr) +
          15 / 2 * ℓ ^ (-(9 : ℝ)) * (2 * M * Real.sqrt U) +
          15 / 2 * ℓ ^ (-(9 : ℝ)) * (2 * U * Real.sqrt M) +
          15 / 2 * ℓ ^ (-(9 : ℝ)) * (4 * Rr * Real.sqrt (M * U)) := by ring
    _ ≤ 4 * x * ℓ ^ (-(A + 3)) := by linarith

set_option maxHeartbeats 800000 in
theorem pan_conv_bv :
    ∀ A : ℝ, 0 < A → A ≤ 100 → ∃ C' : ℝ,
      0 < C' ∧ ∀ᶠ x : ℕ in atTop, ∀ M L U : ℕ, ∀ α : ℕ → ℝ,
        (∀ m, M < m → α m = 0) → (∀ m, |α m| ≤ 1) →
        (M : ℝ) * (U : ℝ) ≤ (x : ℝ) →
        (Real.log (x : ℝ)) ^ (40 : ℕ) ≤ (M : ℝ) →
        (Real.log (x : ℝ)) ^ (40 : ℕ) ≤ (U : ℝ) →
        (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (L : ℝ) →
        (U : ℝ) ≤ (L : ℝ) * (1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ))) →
        (U : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ))) →
        (∑ q ∈ Finset.Icc 1 (Taske724d7d203de1af512de02c5_level x), (1 / (q.totient : ℝ)) *
            ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
              ‖∑ n ∈ Finset.Icc 1 (M * U),
                (Taske724d7d203de1af512de02c5_convSeq α
                  (Taske724d7d203de1af512de02c5_primeInd L U) M U n : ℂ) * χ (n : ZMod q)‖) ≤
          C' * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
  intro A hA hA100
  obtain ⟨CSW, hCSW, hSW⟩ :=
    pan_prime_interval_sw (A + 10) (A + 11) (by linarith) (by linarith)
  refine ⟨400 * (CSW + 1), by positivity, ?_⟩
  have hlogt : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE1 : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ Real.log (x : ℝ) :=
    hlogt.eventually (eventually_ge_atTop 2)
  have hE2 : ∀ᶠ x : ℕ in atTop, (8 : ℕ) ≤ x := eventually_ge_atTop 8
  have hE3 : ∀ᶠ x : ℕ in atTop,
      (Real.log (x : ℝ)) ^ (A + 12) ≤ (x : ℝ) ^ (1 / 32 : ℝ) :=
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 32) (A + 12) (by norm_num)
  have hE4 : ∀ᶠ x : ℕ in atTop, (100 : ℝ) ≤ (x : ℝ) ^ (1 / 32 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 100)
  have hE5 : ∀ᶠ x : ℕ in atTop,
      (Real.log (x : ℝ)) ^ (100 : ℕ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 2) 100 (by norm_num)
    filter_upwards [h] with x hx
    rwa [← Real.rpow_natCast]
  filter_upwards [hE1, hE2, hE3, hE4, hE5, hSW] with x hℓ hx h32 h100 hℓ100 hSWx
  intro M L U α hα0 hα1 hMU hM40 hU40 hL hUL hUx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hy1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hℓpos : 0 < Real.log (x : ℝ) := by linarith
  have hℓ1 : 1 ≤ Real.log (x : ℝ) := by linarith
  have hℓ100' : 1 ≤ (Real.log (x : ℝ)) ^ (100 : ℕ) := one_le_pow₀ hℓ1
  have hkey : 100 * (Real.log (x : ℝ)) ^ (A + 12) ≤ (x : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 : 100 * (Real.log (x : ℝ)) ^ (A + 12) ≤
        (x : ℝ) ^ (1 / 32 : ℝ) * (x : ℝ) ^ (1 / 32 : ℝ) :=
      mul_le_mul h100 h32 (by positivity) (by positivity)
    have h2 : (x : ℝ) ^ (1 / 32 : ℝ) * (x : ℝ) ^ (1 / 32 : ℝ) = (x : ℝ) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    linarith
  have hpow : ∀ t : ℝ, t ≤ A + 12 →
      100 * (Real.log (x : ℝ)) ^ t ≤ (x : ℝ) ^ (1 / 16 : ℝ) := by
    intro t ht
    have h1 : (Real.log (x : ℝ)) ^ t ≤ (Real.log (x : ℝ)) ^ (A + 12) :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 ht
    have h3 : 100 * (Real.log (x : ℝ)) ^ t ≤ 100 * (Real.log (x : ℝ)) ^ (A + 12) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith [hkey]
  have hy116 : (x : ℝ) ^ (1 / 16 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hQle : ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) ≤
      (x : ℝ) ^ (1 / 2 : ℝ) / (Real.log (x : ℝ)) ^ (100 : ℕ) :=
    Nat.floor_le (div_nonneg (Real.rpow_nonneg hxpos.le _)
      (pow_nonneg hℓpos.le _))
  have hQ1 : 1 ≤ Taske724d7d203de1af512de02c5_level x := by
    have hpos : 0 < ⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log (x : ℝ)) ^ (100 : ℕ)⌋₊ :=
      (Nat.floor_pos).mpr ((one_le_div (by positivity)).mpr hℓ100)
    have hpos' : 0 < Taske724d7d203de1af512de02c5_level x := hpos
    omega
  have hQsqrt : ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
    le_trans hQle (div_le_self (Real.rpow_nonneg hxpos.le _) hℓ100')
  have hQy : ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) ≤ (x : ℝ) := by
    refine le_trans hQsqrt ?_
    have h1 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    rwa [Real.rpow_one] at h1
  have hK : ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1 : ℕ) : ℝ) ≤
      3 * Real.log (x : ℝ) := by
    have h1 : 2 ^ Nat.log 2 (Taske724d7d203de1af512de02c5_level x) ≤
        Taske724d7d203de1af512de02c5_level x :=
      Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ Nat.log 2 (Taske724d7d203de1af512de02c5_level x) : ℕ) : ℝ) ≤
        ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) : ℕ) : ℝ) * Real.log 2 ≤
        Real.log (x : ℝ) := by
      calc ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) : ℕ) : ℝ) * Real.log 2
          = Real.log (((2 ^ Nat.log 2 (Taske724d7d203de1af512de02c5_level x) : ℕ) : ℝ)) := by
            rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
        _ ≤ Real.log ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) h2
        _ ≤ Real.log (x : ℝ) := Real.log_le_log (by positivity) hQy
    have h5 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h7 : ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) : ℕ) : ℝ) * (1 / 2) ≤
        ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    have h6 : ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1 : ℕ) : ℝ) =
        ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h6]
    linarith
  have hA4 : 100 * (Real.log (x : ℝ)) ^ (A + 4) ≤ (x : ℝ) ^ (1 / 4 : ℝ) :=
    le_trans (hpow (A + 4) (by linarith)) hy116
  have hA6 : 100 * (Real.log (x : ℝ)) ^ (A - 6) ≤ (x : ℝ) ^ (1 / 16 : ℝ) :=
    hpow (A - 6) (by linarith)
  by_cases hLU : L ≤ U
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := le_trans (one_le_pow₀ hℓ1) hM40
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := le_trans (one_le_pow₀ hℓ1) hU40
    have hL1n : 1 ≤ L := by
      have hle1 : (Real.log (x : ℝ)) ^ (-(20 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num)
      have hle : (U : ℝ) ≤ 2 * (L : ℝ) := by
        calc (U : ℝ) ≤ (L : ℝ) * (1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ))) := hUL
          _ ≤ (L : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ = 2 * (L : ℝ) := by ring
      have hL0 : L ≠ 0 := by
        intro h0
        have hL0' : (L : ℝ) = 0 := by exact_mod_cast h0
        linarith
      exact Nat.one_le_iff_ne_zero.mpr hL0
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := by linarith
    have hU0 : (0 : ℝ) ≤ (U : ℝ) := by linarith
    have hU8 : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (U : ℝ) := le_trans hL (by exact_mod_cast hLU)
    have hU12 : (U : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (Real.log (x : ℝ)) ^ (-(20 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num)
      have h2 : 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
      calc (U : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (x : ℝ)) ^ (-(20 : ℝ))) := hUx
        _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) h2
        _ = 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hαsum : (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) ≤ (M : ℝ) := by
      have h1 : ∀ m, (α m) ^ 2 ≤ 1 := by
        intro m
        calc (α m) ^ 2 = |α m| ^ 2 := (sq_abs (α m)).symm
          _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hα1 m) 2
          _ = 1 := one_pow 2
      calc (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) :=
            Finset.sum_le_sum (fun m _ => h1 m)
        _ = ((Finset.Icc 1 M).card : ℝ) := by simp
        _ = (M : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hαsum0 : 0 ≤ ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2 :=
      Finset.sum_nonneg (fun m _ => sq_nonneg _)
    have hβsum : (∑ k ∈ Finset.Icc 1 U,
        (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2) ≤
        2 * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) := by
      have h2 : (∑ k ∈ Finset.Icc L U,
          (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2) =
          ∑ k ∈ Finset.Icc 1 U, (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2 :=
        Finset.sum_subset (Finset.Icc_subset_Icc hL1n le_rfl) (by
          intro k hk hk'
          unfold Taske724d7d203de1af512de02c5_primeInd
          have hne : ¬ (L ≤ k ∧ k ≤ U ∧ k.Prime) := by
            rintro ⟨h1, _, _⟩
            exact hk' (Finset.mem_Icc.mpr ⟨h1, (Finset.mem_Icc.mp hk).2⟩)
          simp [hne])
      have h4 : ∀ k, (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2 ≤ 1 := by
        intro k
        unfold Taske724d7d203de1af512de02c5_primeInd
        split_ifs <;> norm_num
      have h3 : (∑ k ∈ Finset.Icc L U,
            (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2) ≤
          ((Finset.Icc L U).card : ℝ) := by
        calc (∑ k ∈ Finset.Icc L U,
              (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2) ≤
              ∑ k ∈ Finset.Icc L U, (1 : ℝ) := Finset.sum_le_sum (fun k _ => h4 k)
          _ = ((Finset.Icc L U).card : ℝ) := by simp
      have h5 : ((Finset.Icc L U).card : ℝ) = (U : ℝ) - (L : ℝ) + 1 := by
        rw [Nat.card_Icc]
        have h5a : U + 1 - L = U - L + 1 := by omega
        rw [h5a, Nat.cast_add, Nat.cast_sub (by omega)]
        push_cast; ring
      have h6 : (U : ℝ) - (L : ℝ) ≤ (U : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) := by
        have hpos : 0 ≤ (Real.log (x : ℝ)) ^ (-(20 : ℝ)) := Real.rpow_nonneg hℓpos.le _
        have h6a : (U : ℝ) - (L : ℝ) ≤ (L : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) := by
          linarith [hUL]
        have h6b : (L : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) ≤
            (U : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hLU) hpos
        linarith
      have h7 : 1 ≤ (U : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) := by
        have h8b : ((20 : ℕ) : ℝ) + -(20 : ℝ) = 0 := by norm_num
        have h8 : (Real.log (x : ℝ)) ^ (20 : ℕ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hℓpos, h8b, Real.rpow_zero]
        have h9 : (Real.log (x : ℝ)) ^ (20 : ℕ) ≤ (Real.log (x : ℝ)) ^ (40 : ℕ) :=
          pow_le_pow_right₀ hℓ1 (by norm_num)
        have h10 : (Real.log (x : ℝ)) ^ (20 : ℕ) ≤ (U : ℝ) := le_trans h9 hU40
        have h11 : (Real.log (x : ℝ)) ^ (20 : ℕ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) ≤
            (U : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) :=
          mul_le_mul_of_nonneg_right h10 (Real.rpow_nonneg hℓpos.le _)
        linarith
      calc (∑ k ∈ Finset.Icc 1 U, (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2)
          = ∑ k ∈ Finset.Icc L U, (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2 := h2.symm
        _ ≤ (U : ℝ) - (L : ℝ) + 1 := by linarith [h3, h5]
        _ ≤ 2 * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(20 : ℝ)) := by linarith [h6, h7]
    have hU16 : (x : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ Real.sqrt (U : ℝ) := by
      have h1 : (x : ℝ) ^ (1 / 8 : ℝ) / 4 ≤ (U : ℝ) := by linarith [hU8]
      have h2 : Real.sqrt ((x : ℝ) ^ (1 / 8 : ℝ) / 4) ≤ Real.sqrt (U : ℝ) := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt ((x : ℝ) ^ (1 / 8 : ℝ) / 4) = (x : ℝ) ^ (1 / 16 : ℝ) / 2 := by
        have h4 : (x : ℝ) ^ (1 / 8 : ℝ) / 4 = ((x : ℝ) ^ (1 / 16 : ℝ) / 2) ^ 2 := by
          have h5 : ((x : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (x : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hxpos)]
            norm_num
          calc (x : ℝ) ^ (1 / 8 : ℝ) / 4 = ((x : ℝ) ^ (1 / 16 : ℝ)) ^ 2 / 4 := by rw [h5]
            _ = ((x : ℝ) ^ (1 / 16 : ℝ) / 2) ^ 2 := by ring
        rw [h4, Real.sqrt_sq (by positivity)]
      linarith
    have hMsU : (M : ℝ) * Real.sqrt (U : ℝ) ≤ 2 * (x : ℝ) ^ (15 / 16 : ℝ) := by
      have h1 : (M : ℝ) * Real.sqrt (U : ℝ) * ((x : ℝ) ^ (1 / 16 : ℝ) / 2) ≤
          (M : ℝ) * Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
        mul_le_mul_of_nonneg_left hU16 (by positivity)
      have h2 : (M : ℝ) * Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) = (M : ℝ) * (U : ℝ) := by
        calc (M : ℝ) * Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ)
            = (M : ℝ) * (Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ)) := by ring
          _ = (M : ℝ) * (U : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]
      have h3 : (x : ℝ) ^ (1 / 16 : ℝ) * (x : ℝ) ^ (15 / 16 : ℝ) = (x : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have h4 : (M : ℝ) * Real.sqrt (U : ℝ) * ((x : ℝ) ^ (1 / 16 : ℝ) / 2) ≤
          (x : ℝ) ^ (1 / 16 : ℝ) * (x : ℝ) ^ (15 / 16 : ℝ) := by
        rw [h3]; linarith [hMU]
      have h5 : (M : ℝ) * Real.sqrt (U : ℝ) * (x : ℝ) ^ (1 / 16 : ℝ) ≤
          (2 * (x : ℝ) ^ (15 / 16 : ℝ)) * (x : ℝ) ^ (1 / 16 : ℝ) := by linarith
      exact le_of_mul_le_mul_right h5 (Real.rpow_pos_of_pos hxpos _)
    have hUsM : (U : ℝ) * Real.sqrt (M : ℝ) ≤ 2 * (x : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : ((U : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤ 2 * (x : ℝ) ^ (3 / 2 : ℝ) := by
        have h2 : ((U : ℝ) * Real.sqrt (M : ℝ)) ^ 2 = (U : ℝ) * ((M : ℝ) * (U : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        rw [h2]
        have h3 : (U : ℝ) * ((M : ℝ) * (U : ℝ)) ≤ (U : ℝ) * (x : ℝ) :=
          mul_le_mul_of_nonneg_left hMU (by positivity)
        have h4 : (U : ℝ) * (x : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) :=
          mul_le_mul_of_nonneg_right hU12 (by positivity)
        have h5 : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) = (x : ℝ) ^ (3 / 2 : ℝ) := by
          calc (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = (x : ℝ) ^ (1 / 2 + 1 : ℝ) := by rw [← Real.rpow_add hxpos]
            _ = (x : ℝ) ^ (3 / 2 : ℝ) := by norm_num
        linarith
      have h2 : (U : ℝ) * Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * (x : ℝ) ^ (3 / 2 : ℝ)) :=
        Real.le_sqrt_of_sq_le h1
      have h3 : Real.sqrt (2 * (x : ℝ) ^ (3 / 2 : ℝ)) ≤
          Real.sqrt (4 * (x : ℝ) ^ (3 / 2 : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith [Real.rpow_nonneg hxpos.le (3 / 2 : ℝ)])
      have h4 : (x : ℝ) ^ (3 / 2 : ℝ) = ((x : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
        have h4a : (3 / 2 : ℝ) = (3 / 4 : ℝ) * 2 := by norm_num
        rw [h4a, Real.rpow_mul (le_of_lt hxpos), Real.rpow_two]
      have h5 : Real.sqrt (4 * (x : ℝ) ^ (3 / 2 : ℝ)) = 2 * (x : ℝ) ^ (3 / 4 : ℝ) := by
        rw [h4]
        have h5a : (4 : ℝ) * ((x : ℝ) ^ (3 / 4 : ℝ)) ^ 2 =
            (2 * (x : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by ring
        rw [h5a, Real.sqrt_sq (by positivity)]
      linarith
    have hRle : ∀ j ∈ Finset.range (Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1),
        (2 ^ j : ℕ) ≤ Taske724d7d203de1af512de02c5_level x := by
      intro j hj
      have hj' : j ≤ Nat.log 2 (Taske724d7d203de1af512de02c5_level x) := by
        have := Finset.mem_range.mp hj; omega
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hj')
        (Nat.pow_log_le_self 2 (by omega))
    have hharm : ∀ j ∈ Finset.range (Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1),
        (harmonic ((2 * 2 ^ j) ^ 2) : ℝ) ≤ 3 * Real.log (x : ℝ) := by
      intro j hj
      have hR := hRle j hj
      have hRs : ((2 ^ j : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
        le_trans (by exact_mod_cast hR) hQsqrt
      have h2 : ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) := by
        calc ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hRs 2
          _ = (x : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hxpos)]; norm_num
      have h1 : (((2 * 2 ^ j : ℕ) ^ 2 : ℕ) : ℝ) ≤ 4 * (x : ℝ) := by
        have h1a : (((2 * 2 ^ j : ℕ) ^ 2 : ℕ) : ℝ) = 4 * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
          push_cast; ring
        linarith
      have h5 : (harmonic ((2 * 2 ^ j) ^ 2) : ℝ) ≤
          1 + Real.log (((2 * 2 ^ j) ^ 2 : ℕ) : ℝ) := harmonic_le_one_add_log _
      have h6 : Real.log (((2 * 2 ^ j) ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have h7 : Real.log (((2 * 2 ^ j) ^ 2 : ℕ) : ℝ) ≤ Real.log (4 * (x : ℝ)) :=
          Real.log_le_log (by positivity) h1
        have h8 : Real.log (4 * (x : ℝ)) = Real.log 4 + Real.log (x : ℝ) :=
          Real.log_mul (by norm_num) (by positivity)
        have h9 : Real.log 4 ≤ 2 := by
          have h10 : Real.log 4 = 2 * Real.log 2 := by
            have h10a : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
            rw [h10a, Real.log_pow]; ring
          have h11 : Real.log 2 ≤ 1 := by
            have h11a := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          linarith
        linarith
      linarith
    have hblock : ∀ s : ℕ, 1 ≤ s → s ≤ Taske724d7d203de1af512de02c5_level x →
        ∀ j ∈ Finset.range (Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1),
        (∑ r ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), (1 / (r.totient : ℝ)) *
          Taske724d7d203de1af512de02c5_primMass α
            (Taske724d7d203de1af512de02c5_primeInd L U) M U s r) ≤
        (3 * CSW + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) := by
      intro s hs1 hsQ j hj
      have hR1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hRQ := hRle j hj
      have hH := hharm j hj
      have hH0 : 0 ≤ (harmonic ((2 * 2 ^ j) ^ 2) : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; positivity
      have hcastM : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      have hcastU : ((U + 1 : ℕ) : ℝ) = (U : ℝ) + 1 := by push_cast; ring
      have hcastR : ((2 * 2 ^ j : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
      rw [show 2 ^ (j + 1) = 2 * 2 ^ j by ring]
      by_cases hsmall : ((2 ^ j : ℕ) : ℝ) ≤ (Real.log (x : ℝ)) ^ (A + 10)
      · have hE0 : 0 ≤ CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10)) := by positivity
        have hSW' : ∀ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j),
            ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
            ‖Taske724d7d203de1af512de02c5_coprimeSum
              (Taske724d7d203de1af512de02c5_primeInd L U) U s r χ‖ ≤
              CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10)) := by
          intro r hr χ hχ
          have hr1 : 1 < r := by have := Finset.mem_Ioc.mp hr; omega
          have hr2 : (r : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
            have := Finset.mem_Ioc.mp hr; exact_mod_cast this.2
          have hrlog : (r : ℝ) ≤ (Real.log (x : ℝ)) ^ (A + 11) := by
            have h3a : (Real.log (x : ℝ)) ^ (A + 11) =
                (Real.log (x : ℝ)) ^ (A + 10) * Real.log (x : ℝ) := by
              rw [show A + 11 = (A + 10) + 1 by ring, Real.rpow_add hℓpos, Real.rpow_one]
            have h3 : 2 * (Real.log (x : ℝ)) ^ (A + 10) ≤ (Real.log (x : ℝ)) ^ (A + 11) := by
              rw [h3a]
              calc 2 * (Real.log (x : ℝ)) ^ (A + 10)
                  = (Real.log (x : ℝ)) ^ (A + 10) * 2 := by ring
                _ ≤ (Real.log (x : ℝ)) ^ (A + 10) * Real.log (x : ℝ) :=
                    mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ Real.log (x : ℝ))
                      (Real.rpow_nonneg hℓpos.le _)
            linarith
          have hsy : (s : ℝ) ≤ (x : ℝ) := le_trans (by exact_mod_cast hsQ) hQy
          exact hSWx L U s r hL hUL hUx hr1 hrlog hsy χ hχ
        have hb := Taske724d7d203de1af512de02c5_conv_block_small α
          (Taske724d7d203de1af512de02c5_primeInd L U) M U (2 ^ j) s hR1
          (CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10))) hE0 hSW'
        have hsm : Real.sqrt ((((M + 1 : ℕ) : ℝ) + ((2 * 2 ^ j : ℕ) : ℝ) ^ 2 *
              (harmonic ((2 * 2 ^ j) ^ 2) : ℝ)) *
            (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) / ((2 ^ j : ℕ) : ℝ)) *
            Real.sqrt ((2 * (2 ^ j : ℕ) : ℝ) *
              (CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10))) ^ 2) ≤
            (2 * (M : ℝ) + 5 * ((2 ^ j : ℕ) : ℝ) * Real.sqrt (M : ℝ) * Real.log (x : ℝ)) *
              (CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10))) := by
          rw [hcastM, hcastR]
          exact Taske724d7d203de1af512de02c5_conv_bv_aux_small_inner
            (Real.log (x : ℝ)) (M : ℝ) ((2 ^ j : ℕ) : ℝ) (harmonic ((2 * 2 ^ j) ^ 2) : ℝ)
            (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) (CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10)))
            hℓ hM1 (by exact_mod_cast hR1) hH0 hH hαsum0 hαsum hE0
        calc (∑ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (1 / (r.totient : ℝ)) *
              Taske724d7d203de1af512de02c5_primMass α
                (Taske724d7d203de1af512de02c5_primeInd L U) M U s r)
            ≤ Real.sqrt ((((M + 1 : ℕ) : ℝ) + ((2 * 2 ^ j : ℕ) : ℝ) ^ 2 *
                (harmonic ((2 * 2 ^ j) ^ 2) : ℝ)) *
              (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) / ((2 ^ j : ℕ) : ℝ)) *
              Real.sqrt ((2 * (2 ^ j : ℕ) : ℝ) *
                (CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10))) ^ 2) := hb
          _ ≤ (2 * (M : ℝ) + 5 * ((2 ^ j : ℕ) : ℝ) * Real.sqrt (M : ℝ) * Real.log (x : ℝ)) *
                (CSW * (U : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 10))) := hsm
          _ ≤ 3 * CSW * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) :=
              pan_conv_bv_aux_small_block
                (Real.log (x : ℝ)) (x : ℝ) (M : ℝ) (U : ℝ) ((2 ^ j : ℕ) : ℝ) A CSW
                hxpos hℓ1 hM0 hU0 (by positivity) hCSW.le hMU hUsM hsmall hA4
          _ ≤ (3 * CSW + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) := by
              have h9 : 0 ≤ (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) := by positivity
              calc 3 * CSW * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3))
                  = 3 * CSW * ((x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3))) := by ring
                _ ≤ (3 * CSW + 4) * ((x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3))) :=
                    mul_le_mul_of_nonneg_right (by linarith) h9
                _ = (3 * CSW + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) := by ring
      · have hb := Taske724d7d203de1af512de02c5_conv_block_bilinear α
          (Taske724d7d203de1af512de02c5_primeInd L U) M U (2 ^ j) s hR1
        have hbl : (∑ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (1 / (r.totient : ℝ)) *
              Taske724d7d203de1af512de02c5_primMass α
                (Taske724d7d203de1af512de02c5_primeInd L U) M U s r) ≤
            Real.sqrt 2 * (Real.log (x : ℝ)) ^ (-(10 : ℝ)) *
              ((1 / ((2 ^ j : ℕ) : ℝ)) *
                ((Real.sqrt ((M : ℝ) + 1 + (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 *
                    (harmonic ((2 * 2 ^ j) ^ 2) : ℝ)) *
                  Real.sqrt ((U : ℝ) + 1 + (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 *
                    (harmonic ((2 * 2 ^ j) ^ 2) : ℝ))) *
                  Real.sqrt ((M : ℝ) * (U : ℝ)))) := by
          calc (∑ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (1 / (r.totient : ℝ)) *
                Taske724d7d203de1af512de02c5_primMass α
                  (Taske724d7d203de1af512de02c5_primeInd L U) M U s r)
              ≤ (1 / ((2 ^ j : ℕ) : ℝ)) *
                  OAI.LargePrimeGaps.sieveBilinearConstant (2 * 2 ^ j) (M + 1) (U + 1) *
                  Real.sqrt (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) *
                  Real.sqrt (∑ k ∈ Finset.Icc 1 U,
                    (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2) := hb
            _ = ((1 / ((2 ^ j : ℕ) : ℝ)) *
                  OAI.LargePrimeGaps.sieveBilinearConstant (2 * 2 ^ j) (M + 1) (U + 1)) *
                  (Real.sqrt (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) *
                    Real.sqrt (∑ k ∈ Finset.Icc 1 U,
                      (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2)) := by ring
            _ ≤ ((1 / ((2 ^ j : ℕ) : ℝ)) *
                  OAI.LargePrimeGaps.sieveBilinearConstant (2 * 2 ^ j) (M + 1) (U + 1)) *
                  (Real.sqrt 2 * (Real.log (x : ℝ)) ^ (-(10 : ℝ)) *
                    Real.sqrt ((M : ℝ) * (U : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (by positivity)
                    (OAI.LargePrimeGaps.sieveBilinearConstant_nonneg _ _ _))
                exact Taske724d7d203de1af512de02c5_conv_bv_aux_alpha_beta
                  (Real.log (x : ℝ)) (M : ℝ) (U : ℝ)
                  (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2)
                  (∑ k ∈ Finset.Icc 1 U,
                    (Taske724d7d203de1af512de02c5_primeInd L U k) ^ 2)
                  hℓ1 hM0 hU0 hαsum hβsum
            _ = Real.sqrt 2 * (Real.log (x : ℝ)) ^ (-(10 : ℝ)) *
                  ((1 / ((2 ^ j : ℕ) : ℝ)) *
                    ((Real.sqrt ((M : ℝ) + 1 + (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 *
                        (harmonic ((2 * 2 ^ j) ^ 2) : ℝ)) *
                      Real.sqrt ((U : ℝ) + 1 + (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 *
                        (harmonic ((2 * 2 ^ j) ^ 2) : ℝ))) *
                      Real.sqrt ((M : ℝ) * (U : ℝ)))) := by
                unfold OAI.LargePrimeGaps.sieveBilinearConstant
                rw [hcastM, hcastU, hcastR]
                ring
        have hRrQ : ((2 ^ j : ℕ) : ℝ) ≤
            (x : ℝ) ^ (1 / 2 : ℝ) / (Real.log (x : ℝ)) ^ (100 : ℕ) :=
          le_trans (by exact_mod_cast hRQ) hQle
        calc (∑ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (1 / (r.totient : ℝ)) *
              Taske724d7d203de1af512de02c5_primMass α
                (Taske724d7d203de1af512de02c5_primeInd L U) M U s r)
            ≤ Real.sqrt 2 * (Real.log (x : ℝ)) ^ (-(10 : ℝ)) *
                ((1 / ((2 ^ j : ℕ) : ℝ)) *
                  ((Real.sqrt ((M : ℝ) + 1 + (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 *
                      (harmonic ((2 * 2 ^ j) ^ 2) : ℝ)) *
                    Real.sqrt ((U : ℝ) + 1 + (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 *
                      (harmonic ((2 * 2 ^ j) ^ 2) : ℝ))) *
                    Real.sqrt ((M : ℝ) * (U : ℝ)))) := hbl
          _ ≤ 4 * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) :=
              pan_conv_bv_aux_large_block
                (Real.log (x : ℝ)) (x : ℝ) (M : ℝ) (U : ℝ) ((2 ^ j : ℕ) : ℝ)
                (harmonic ((2 * 2 ^ j) ^ 2) : ℝ) A hxpos hy1 hℓ hM1 hU1
                (by exact_mod_cast hR1) hH0 hH hMU hMsU hUsM (lt_of_not_ge hsmall) hRrQ hA6 hA100
          _ ≤ (3 * CSW + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) := by
              have h9 : 0 ≤ (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) := by positivity
              calc 4 * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3))
                  = 4 * ((x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3))) := by ring
                _ ≤ (3 * CSW + 4) * ((x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3))) :=
                    mul_le_mul_of_nonneg_right (by linarith [hCSW.le]) h9
                _ = (3 * CSW + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) := by ring
    have hG : ∀ s : ℕ, 1 ≤ s → s ≤ Taske724d7d203de1af512de02c5_level x →
        (∑ r ∈ Finset.Ioc 1 (Taske724d7d203de1af512de02c5_level x), (1 / (r.totient : ℝ)) *
          Taske724d7d203de1af512de02c5_primMass α
            (Taske724d7d203de1af512de02c5_primeInd L U) M U s r) ≤
        (9 * CSW + 12) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by
      intro s hs1 hsQ
      calc (∑ r ∈ Finset.Ioc 1 (Taske724d7d203de1af512de02c5_level x), (1 / (r.totient : ℝ)) *
            Taske724d7d203de1af512de02c5_primMass α
              (Taske724d7d203de1af512de02c5_primeInd L U) M U s r)
          ≤ ∑ j ∈ Finset.range (Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1),
              ∑ r ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), (1 / (r.totient : ℝ)) *
                Taske724d7d203de1af512de02c5_primMass α
                  (Taske724d7d203de1af512de02c5_primeInd L U) M U s r :=
            Taske724d7d203de1af512de02c5_conv_bv_aux_dyadic
              (fun r => (1 / (r.totient : ℝ)) *
                Taske724d7d203de1af512de02c5_primMass α
                  (Taske724d7d203de1af512de02c5_primeInd L U) M U s r)
              (fun r => by
                unfold Taske724d7d203de1af512de02c5_primMass
                positivity)
              (Taske724d7d203de1af512de02c5_level x)
        _ ≤ ∑ j ∈ Finset.range (Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1),
              (3 * CSW + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3)) :=
            Finset.sum_le_sum (fun j hj => hblock s hs1 hsQ j hj)
        _ = ((Nat.log 2 (Taske724d7d203de1af512de02c5_level x) + 1 : ℕ) : ℝ) *
              ((3 * CSW + 4) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 3))) := by
            rw [Finset.sum_const, Finset.card_range]; push_cast; ring
        _ ≤ 3 * Real.log (x : ℝ) * ((3 * CSW + 4) * (x : ℝ) *
              (Real.log (x : ℝ)) ^ (-(A + 3))) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ = (9 * CSW + 12) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2)) := by
            rw [show -(A + 2) = -(A + 3) + 1 by ring, Real.rpow_add hℓpos, Real.rpow_one]
            ring
    have hmain := Taske724d7d203de1af512de02c5_conv_char_reduce α
      (Taske724d7d203de1af512de02c5_primeInd L U) M U
      (Taske724d7d203de1af512de02c5_level x) hQ1
      ((9 * CSW + 12) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2))) hG
    have hlogQ : 1 + Real.log ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) ≤
        2 * Real.log (x : ℝ) := by
      have h1 : Real.log ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ1) hQy
      linarith
    have hlogQsq : (1 + Real.log ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ)) ^ 2 ≤
        4 * (Real.log (x : ℝ)) ^ 2 := by
      have h0 : 0 ≤ 1 + Real.log ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) := by
        have : 0 ≤ Real.log ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hQ1)
        linarith
      have hsq := pow_le_pow_left₀ h0 hlogQ 2
      linarith [show (2 * Real.log (x : ℝ)) ^ 2 = 4 * (Real.log (x : ℝ)) ^ 2 by ring]
    calc (∑ q ∈ Finset.Icc 1 (Taske724d7d203de1af512de02c5_level x), (1 / (q.totient : ℝ)) *
            ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
              ‖∑ n ∈ Finset.Icc 1 (M * U),
                (Taske724d7d203de1af512de02c5_convSeq α
                  (Taske724d7d203de1af512de02c5_primeInd L U) M U n : ℂ) * χ (n : ZMod q)‖)
        ≤ (1 + Real.log ((Taske724d7d203de1af512de02c5_level x : ℕ) : ℝ)) ^ 2 *
            ((9 * CSW + 12) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2))) := hmain
      _ ≤ (4 * (Real.log (x : ℝ)) ^ 2) *
            ((9 * CSW + 12) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(A + 2))) :=
          mul_le_mul_of_nonneg_right hlogQsq (by positivity)
      _ = (36 * CSW + 48) * (x : ℝ) *
            ((Real.log (x : ℝ)) ^ (2 : ℕ) * (Real.log (x : ℝ)) ^ (-(A + 2))) := by ring
      _ = (36 * CSW + 48) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
          rw [← Real.rpow_natCast (Real.log (x : ℝ)) 2, ← Real.rpow_add hℓpos,
            show ((2 : ℕ) : ℝ) + -(A + 2) = -A by ring]
      _ ≤ 400 * (CSW + 1) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by
          have h0 : 0 ≤ (x : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by positivity
          have hc : 36 * CSW + 48 ≤ 400 * (CSW + 1) := by linarith
          calc (36 * CSW + 48) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A)
              = (36 * CSW + 48) * ((x : ℝ) * (Real.log (x : ℝ)) ^ (-A)) := by ring
            _ ≤ (400 * (CSW + 1)) * ((x : ℝ) * (Real.log (x : ℝ)) ^ (-A)) :=
                mul_le_mul_of_nonneg_right hc h0
            _ = 400 * (CSW + 1) * (x : ℝ) * (Real.log (x : ℝ)) ^ (-A) := by ring
  · have hz : ∀ n ∈ Finset.Icc 1 (M * U),
        Taske724d7d203de1af512de02c5_convSeq α
          (Taske724d7d203de1af512de02c5_primeInd L U) M U n = 0 := by
      intro n _
      unfold Taske724d7d203de1af512de02c5_convSeq
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k hk => ?_
      have hkU : k ≤ U := (Finset.mem_Icc.mp hk).2
      have hkL : ¬ L ≤ k := by omega
      have hpi : Taske724d7d203de1af512de02c5_primeInd L U k = 0 := by
        unfold Taske724d7d203de1af512de02c5_primeInd
        rw [if_neg]
        rintro ⟨h1, -, -⟩; exact hkL h1
      simp [hpi]
    have hsum0 : (∑ q ∈ Finset.Icc 1 (Taske724d7d203de1af512de02c5_level x),
          (1 / (q.totient : ℝ)) *
            ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
              ‖∑ n ∈ Finset.Icc 1 (M * U),
                (Taske724d7d203de1af512de02c5_convSeq α
                  (Taske724d7d203de1af512de02c5_primeInd L U) M U n : ℂ) * χ (n : ZMod q)‖) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hinner : (∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
            ‖∑ n ∈ Finset.Icc 1 (M * U),
              (Taske724d7d203de1af512de02c5_convSeq α
                (Taske724d7d203de1af512de02c5_primeInd L U) M U n : ℂ) * χ (n : ZMod q)‖) = 0 := by
        refine Finset.sum_eq_zero fun χ _ => ?_
        have hs : (∑ n ∈ Finset.Icc 1 (M * U),
              (Taske724d7d203de1af512de02c5_convSeq α
                (Taske724d7d203de1af512de02c5_primeInd L U) M U n : ℂ) * χ (n : ZMod q)) = 0 :=
          Finset.sum_eq_zero fun n hn => by simp [hz n hn]
        simp [hs]
      simp [hinner]
    rw [hsum0]
    positivity

/-! ### Section 2: Disjoint Geometric Boxes and Sifting Injection -/

lemma pan_tau_bounds {a ε : ℝ} (ha1 : 3 / 2 < a) (ha2 : a < 2)
    (hε1 : 0 < ε) (hε2 : ε < min (1 / 10) ((a - 1) / (3 * a))) :
    let τ := (a - 1) / a - ε
    2 / 9 < τ ∧ τ < 1 / 2 := by
  intro τ
  have ha0 : 0 < a := by linarith
  have hεa : ε < (a - 1) / (3 * a) := lt_of_lt_of_le hε2 (min_le_right _ _)
  have h1 : (a - 1) / a < 1 / 2 := by
    rw [div_lt_div_iff₀ ha0 (by norm_num)]
    linarith
  have h2 : 1 / 3 < (a - 1) / a := by
    rw [div_lt_div_iff₀ (by norm_num) ha0]
    linarith
  have h3 : (2 / 3 : ℝ) * ((a - 1) / a) ≤ τ := by
    have h4 : (a - 1) / (3 * a) = (1 / 3 : ℝ) * ((a - 1) / a) := by ring
    dsimp [τ]
    linarith
  constructor <;> linarith

noncomputable def pan_D (N : ℕ) : ℕ := Taske724d7d203de1af512de02c5_level N

noncomputable def pan_z (N : ℕ) : ℕ := ⌈(pan_D N : ℝ) ^ (1 / 2 : ℝ)⌉₊

noncomputable def pan_delta (N : ℕ) : ℝ := (Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 2

noncomputable def pan_Rlo (N : ℕ) (τ : ℝ) : ℝ := (N : ℝ) ^ τ

noncomputable def pan_Rhi (N : ℕ) (ε : ℝ) : ℝ := Real.sqrt (ε * (N : ℝ))

noncomputable def pan_J (N : ℕ) (ε τ : ℝ) : ℕ :=
  ⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ + 1

noncomputable def pan_L (N : ℕ) (ε τ : ℝ) (j : ℕ) : ℕ :=
  ⌈pan_Rlo N τ * (1 + pan_delta N) ^ j⌉₊ - 1

noncomputable def pan_U (N : ℕ) (ε τ : ℝ) (j : ℕ) : ℕ :=
  pan_L N ε τ (j + 1)

noncomputable def pan_M (N : ℕ) (ε τ : ℝ) (j : ℕ) : ℕ :=
  ⌊ε * (N : ℝ) / ((pan_L N ε τ j : ℝ) + 1)⌋₊

noncomputable def pan_oddPrimes (N z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (z - 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)

noncomputable def pan_oddProd (N z : ℕ) : ℕ :=
  ∏ p ∈ pan_oddPrimes N z, p

lemma pan_mem_oddPrimes {N z p : ℕ} (hp : p ∈ pan_oddPrimes N z) :
    p.Prime ∧ 3 ≤ p ∧ p < z ∧ ¬ p ∣ N := by
  have h := Finset.mem_filter.mp hp
  have hI := Finset.mem_Icc.mp h.1
  exact ⟨h.2.1, hI.1, by omega, h.2.2⟩

lemma pan_oddProd_squarefree (N z : ℕ) : Squarefree (pan_oddProd N z) := by
  unfold pan_oddProd
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (pan_mem_oddPrimes hp).1 (pan_mem_oddPrimes hq).1).mpr hpq)
  · intro p hp
    exact (pan_mem_oddPrimes hp).1.squarefree

lemma pan_oddProd_factors (N z : ℕ) :
    (pan_oddProd N z).primeFactors = pan_oddPrimes N z := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hd, _⟩
    obtain ⟨p, hmem, hdiv⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq (pan_mem_oddPrimes hmem).1).mp hdiv
    simpa [heq] using hmem
  · intro hq
    exact ⟨(pan_mem_oddPrimes hq).1, Finset.dvd_prod_of_mem _ hq,
      (pan_oddProd_squarefree N z).ne_zero⟩

lemma pan_oddProd_odd (N z : ℕ) : Odd (pan_oddProd N z) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2dvd : 2 ∣ pan_oddProd N z := Nat.dvd_of_mod_eq_zero (by omega)
  have hmem : 2 ∈ (pan_oddProd N z).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, (pan_oddProd_squarefree N z).ne_zero⟩
  rw [pan_oddProd_factors] at hmem
  have := (pan_mem_oddPrimes hmem).2.1
  omega

lemma pan_oddProd_coprime_N (N z : ℕ) : Nat.Coprime N (pan_oddProd N z) := by
  unfold pan_oddProd
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  have h := pan_mem_oddPrimes hp
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd h.1]
  exact h.2.2.2

noncomputable def pan_alpha (N : ℕ) (ε τ : ℝ) (j m : ℕ) : ℝ :=
  if m ≤ pan_M N ε τ j ∧ m.Prime ∧ pan_L N ε τ j < m then 1 else 0

noncomputable def pan_beta (N : ℕ) (ε τ : ℝ) (j : ℕ) : ℕ → ℝ :=
  Taske724d7d203de1af512de02c5_primeInd (pan_L N ε τ j + 1) (pan_U N ε τ j)

lemma pan_alpha_nonneg (N : ℕ) (ε τ : ℝ) (j m : ℕ) : 0 ≤ pan_alpha N ε τ j m := by
  unfold pan_alpha; split_ifs <;> norm_num

lemma pan_alpha_le_one (N : ℕ) (ε τ : ℝ) (j m : ℕ) : pan_alpha N ε τ j m ≤ 1 := by
  unfold pan_alpha; split_ifs <;> norm_num

lemma pan_beta_nonneg (N : ℕ) (ε τ : ℝ) (j k : ℕ) : 0 ≤ pan_beta N ε τ j k := by
  unfold pan_beta Taske724d7d203de1af512de02c5_primeInd; split_ifs <;> norm_num

noncomputable def pan_seq (N : ℕ) (ε τ : ℝ) (j n : ℕ) : ℝ :=
  Taske724d7d203de1af512de02c5_convSeq (pan_alpha N ε τ j) (pan_beta N ε τ j)
    (pan_M N ε τ j) (pan_U N ε τ j) n

lemma pan_seq_nonneg (N : ℕ) (ε τ : ℝ) (j n : ℕ) : 0 ≤ pan_seq N ε τ j n := by
  unfold pan_seq Taske724d7d203de1af512de02c5_convSeq
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact mul_nonneg (pan_alpha_nonneg _ _ _ _ _) (pan_beta_nonneg _ _ _ _ _)
  · norm_num

noncomputable def pan_pairs (N : ℕ) (ε τ : ℝ) (j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)).filter
    (fun mk => pan_alpha N ε τ j mk.1 = 1 ∧ pan_beta N ε τ j mk.2 = 1)

noncomputable def pan_sieve (N : ℕ) (ε τ : ℝ) (j : ℕ) : BoundingSieve where
  support := (Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j)).image (fun n => N - n)
  prodPrimes := pan_oddProd N (pan_z N)
  prodPrimes_squarefree := pan_oddProd_squarefree N (pan_z N)
  weights := fun m => if m < N then pan_seq N ε τ j (N - m) else 0
  weights_nonneg := fun m => by
    split_ifs
    · exact pan_seq_nonneg _ _ _ _ _
    · norm_num
  totalMass := ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime := by
    intro p hp _
    rw [progressionDensity_prime hp]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact div_pos one_pos (by linarith)
  nu_lt_one_of_prime := by
    intro p hp hdiv
    have hmem : p ∈ pan_oddPrimes N (pan_z N) := by
      rw [← pan_oddProd_factors]
      exact Nat.mem_primeFactors.mpr
        ⟨hp, hdiv, (pan_oddProd_squarefree N (pan_z N)).ne_zero⟩
    have h3 : 3 ≤ p := (pan_mem_oddPrimes hmem).2.1
    rw [progressionDensity_prime hp]
    have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
    exact (div_lt_one (by linarith)).mpr (by linarith)

lemma pan_sum_seq_eq (N : ℕ) (ε τ : ℝ) (j : ℕ) :
    ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n =
      ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
        pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 := by
  calc ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n
      = ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
          ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
            if p.1 * p.2 = n then pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold pan_seq Taske724d7d203de1af512de02c5_convSeq
        rw [Finset.sum_product]
    _ = ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
          ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
            if p.1 * p.2 = n then pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
          pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hm := (Finset.mem_product.mp hp).1
        have hk := (Finset.mem_product.mp hp).2
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hmem : p.1 * p.2 ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j) :=
          Finset.mem_Icc.mpr ⟨by calc 1 = 1 * 1 := rfl
              _ ≤ p.1 * p.2 := Nat.mul_le_mul hm1 hk1,
            Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
        rw [Finset.sum_eq_single (p.1 * p.2)]
        · rw [if_pos rfl]
        · intro n _ hn
          rw [if_neg (fun h => hn h.symm)]
        · intro h
          exact absurd hmem h

lemma pan_pairs_eq_sum (N : ℕ) (ε τ : ℝ) (j : ℕ) :
    ((pan_pairs N ε τ j).card : ℝ) =
      ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
        pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 := by
  unfold pan_pairs
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold pan_alpha pan_beta Taske724d7d203de1af512de02c5_primeInd
  by_cases ha : p.1 ≤ pan_M N ε τ j ∧ p.1.Prime ∧ pan_L N ε τ j < p.1 <;>
  by_cases hb : pan_L N ε τ j + 1 ≤ p.2 ∧ p.2 ≤ pan_U N ε τ j ∧ p.2.Prime <;>
  simp [ha, hb]

lemma pan_ceil_sub_one_le {y : ℝ} (hy : 0 ≤ y) : ((⌈y⌉₊ - 1 : ℕ) : ℝ) ≤ y := by
  by_cases h0 : ⌈y⌉₊ = 0
  · simp [h0, hy]
  · have h1 : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.mpr h0
    rw [Nat.cast_sub h1, Nat.cast_one]
    have hlt := Nat.ceil_lt_add_one hy
    linarith

lemma pan_ceil_sub_one_add_one {y : ℝ} (hy : 0 < y) :
    ((⌈y⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈y⌉₊ : ℝ) := by
  have h1 : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.mpr hy
  rw [Nat.cast_sub h1, Nat.cast_one]
  ring

lemma pan_L_add_one_eq_ceil {N : ℕ} {ε τ : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ pan_delta N) (j : ℕ) :
    pan_L N ε τ j + 1 = ⌈pan_Rlo N τ * (1 + pan_delta N) ^ j⌉₊ := by
  unfold pan_L pan_Rlo
  have hpos : 0 < (N : ℝ) ^ τ * (1 + pan_delta N) ^ j := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact mul_pos (Real.rpow_pos_of_pos hNpos _) (pow_pos (by linarith) _)
  have h1 : 1 ≤ ⌈(N : ℝ) ^ τ * (1 + pan_delta N) ^ j⌉₊ := Nat.one_le_ceil_iff.mpr hpos
  omega

lemma pan_U_le_L_mul {N : ℕ} {ε τ : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ pan_delta N) (j : ℕ) :
    (pan_U N ε τ j : ℝ) ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + pan_delta N) := by
  unfold pan_U pan_L
  have hpos : 0 ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) := by
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact mul_nonneg (Real.rpow_nonneg hNpos _) (pow_nonneg (by linarith) _)
  have h1 : ((⌈pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1)⌉₊ - 1 : ℕ) : ℝ) ≤
      pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) := pan_ceil_sub_one_le hpos
  have h2 : pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) =
      (pan_Rlo N τ * (1 + pan_delta N) ^ j) * (1 + pan_delta N) := by
    rw [pow_succ]; ring
  have h3 : pan_Rlo N τ * (1 + pan_delta N) ^ j ≤
      ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
    rw [pan_L_add_one_eq_ceil hN hδ j]
    exact Nat.le_ceil _
  calc ((⌈pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1)⌉₊ - 1 : ℕ) : ℝ)
      ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) := h1
    _ = (pan_Rlo N τ * (1 + pan_delta N) ^ j) * (1 + pan_delta N) := h2
    _ ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + pan_delta N) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)

lemma pan_M_mul_U_le {N : ℕ} {ε τ : ℝ} (hN : 3 ≤ N) (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (j : ℕ) :
    pan_M N ε τ j * pan_U N ε τ j ≤ N := by
  have hN1 : 1 ≤ N := by omega
  have hℓ : 1 < Real.log (N : ℝ) := by
    have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hδ0 : 0 ≤ pan_delta N := by
    unfold pan_delta
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hδ1 : pan_delta N ≤ 1 := by
    unfold pan_delta
    have hpow : (Real.log (N : ℝ)) ^ (-(20 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hℓ.le (by norm_num)
    linarith
  have hLpos : (0 : ℝ) < (pan_L N ε τ j : ℝ) + 1 := by positivity
  have hMle : (pan_M N ε τ j : ℝ) ≤ ε * (N : ℝ) / ((pan_L N ε τ j : ℝ) + 1) := by
    unfold pan_M
    exact Nat.floor_le (div_nonneg (mul_nonneg hε0.le (Nat.cast_nonneg N)) hLpos.le)
  have hUle : (pan_U N ε τ j : ℝ) ≤ ((pan_L N ε τ j : ℝ) + 1) * (1 + pan_delta N) := by
    have h := pan_U_le_L_mul (ε := ε) (τ := τ) hN1 hδ0 j
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hprod : ((pan_M N ε τ j * pan_U N ε τ j : ℕ) : ℝ) ≤ (N : ℝ) := by
    rw [Nat.cast_mul]
    calc (pan_M N ε τ j : ℝ) * (pan_U N ε τ j : ℝ)
        ≤ (ε * (N : ℝ) / ((pan_L N ε τ j : ℝ) + 1)) *
            (((pan_L N ε τ j : ℝ) + 1) * (1 + pan_delta N)) :=
          mul_le_mul hMle hUle (Nat.cast_nonneg _) (div_nonneg (by positivity) hLpos.le)
      _ = ε * (1 + pan_delta N) * (N : ℝ) := by field_simp [hLpos.ne']
      _ ≤ (1 / 10 : ℝ) * 2 * (N : ℝ) := by
          have h1 : ε * (1 + pan_delta N) ≤ (1 / 10 : ℝ) * 2 :=
            mul_le_mul hε1.le (by linarith) (by linarith) (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) := by linarith
  exact_mod_cast hprod

lemma pan_sieve_multSum (N : ℕ) (hN : 3 ≤ N) {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (j d : ℕ) :
    (pan_sieve N ε τ j).multSum d =
      ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
        if d ∣ N - n then pan_seq N ε τ j n else 0 := by
  have hMU : pan_M N ε τ j * pan_U N ε τ j ≤ N := pan_M_mul_U_le hN hε0 hε1 j
  unfold BoundingSieve.multSum
  simp only [pan_sieve]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn2 : n ≤ pan_M N ε τ j * pan_U N ε τ j := (Finset.mem_Icc.mp hn).2
    have hnN : n ≤ N := le_trans hn2 hMU
    have hlt : N - n < N := by omega
    have hsub : N - (N - n) = n := by omega
    simp [hlt, hsub]
  · intro a ha b hb hab
    have ha2 : a ≤ N := le_trans (Finset.mem_Icc.mp ha).2 hMU
    have hb2 : b ≤ N := le_trans (Finset.mem_Icc.mp hb).2 hMU
    dsimp only at hab
    omega

lemma pan_box_geometry {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hτ0 : 2 / 9 < τ) (hτ1 : τ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      (pan_z N : ℝ) < (1 - ε) * (N : ℝ) ∧
      pan_Rlo N τ ≤ pan_Rhi N ε ∧
      0 < pan_delta N ∧
      pan_delta N ≤ 1 ∧
      ∀ j < pan_J N ε τ,
        (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_M N ε τ j : ℝ) ∧
        (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_U N ε τ j : ℝ) ∧
        (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) ∧
        (pan_U N ε τ j : ℝ) ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) ∧
        (pan_U N ε τ j : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := by
  have hlogt : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE1 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) :=
    hlogt.eventually (eventually_ge_atTop 2)
  have hE2 : ∀ᶠ N : ℕ in atTop, 4 ≤ N := eventually_ge_atTop 4
  have hE3 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 4 : ℝ) + 2 < (1 - ε) * (N : ℝ) := by
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) ^ (1 / 4 : ℝ) + 2) / (N : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine (by simpa using h1.add h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 / 4 : ℝ)) + 2 / (N : ℝ))
          atTop (nhds 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      rw [add_div, add_left_inj]
      have hsub : (1 / 4 : ℝ) - 1 = -(3 / 4) := by norm_num
      rw [← hsub, Real.rpow_sub hNp, Real.rpow_one]
    filter_upwards [hr.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1 - ε)),
      eventually_ge_atTop 1] with N hlt hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    exact (div_lt_iff₀ hNp).mp hlt
  have hE4 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ τ ≤ Real.sqrt (ε * (N : ℝ)) := by
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 - τ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 / 2 - τ)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hpow.eventually (eventually_ge_atTop (1 / Real.sqrt ε)),
      eventually_ge_atTop 1] with N hN hN1
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsq : Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (ε * (N : ℝ)) := by
      rw [Real.sqrt_mul hε0.le, ← Real.sqrt_eq_rpow]
    rw [← hsq, ← div_le_iff₀' (Real.sqrt_pos.mpr hε0)]
    have hsub : (N : ℝ) ^ τ / Real.sqrt ε ≤ (N : ℝ) ^ τ * (N : ℝ) ^ (1 / 2 - τ) := by
      rw [div_eq_mul_inv, mul_comm _ (Real.sqrt ε)⁻¹]
      rw [mul_comm ((N : ℝ) ^ τ)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNp.le _)
      simpa [one_div] using hN
    have hadd : (N : ℝ) ^ τ * (N : ℝ) ^ (1 / 2 - τ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNp]; congr 1; ring
    linarith
  have hE5 : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ τ - 1 ∧
      (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ Real.sqrt (ε * (N : ℝ)) / 2 ∧
      (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (N : ℝ) ^ τ := by
    have hlogtau := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 5 : ℝ) 40 (by norm_num)
    have h1 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 5 : ℝ) + 2 ≤ (N : ℝ) ^ τ - 1 := by
      have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (τ - 1 / 5)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < τ - 1 / 5)).comp tendsto_natCast_atTop_atTop
      have hpow1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hpow.eventually (eventually_ge_atTop 2),
        hpow1.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1] with N hN hN1 hNpos
      have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hmul : 2 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ τ := by
        calc 2 * (N : ℝ) ^ (1 / 5 : ℝ)
            ≤ (N : ℝ) ^ (τ - 1 / 5) * (N : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNp.le _)
          _ = (N : ℝ) ^ τ := by rw [← Real.rpow_add hNp]; congr 1; ring
      linarith
    have h2 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ Real.sqrt (ε * (N : ℝ)) / 2 := by
      have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 1 / 5 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 5)).comp tendsto_natCast_atTop_atTop
      have hpow1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hpow.eventually (eventually_ge_atTop (4 / Real.sqrt ε)),
        hpow1.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with N hN hN1 hNpos
      have hNp : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hsq : Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (ε * (N : ℝ)) := by
        rw [Real.sqrt_mul hε0.le, ← Real.sqrt_eq_rpow]
      have hmul : 4 / Real.sqrt ε * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc 4 / Real.sqrt ε * (N : ℝ) ^ (1 / 5 : ℝ)
            ≤ (N : ℝ) ^ (1 / 2 - 1 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNp.le _)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNp]; congr 1; ring
      have hmul2 : 4 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ Real.sqrt (ε * (N : ℝ)) := by
        rw [← hsq]
        have := mul_le_mul_of_nonneg_left hmul (Real.sqrt_pos.mpr hε0).le
        have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
        calc 4 * (N : ℝ) ^ (1 / 5 : ℝ)
            = Real.sqrt ε * (4 / Real.sqrt ε * (N : ℝ) ^ (1 / 5 : ℝ)) := by field_simp [hne]
          _ ≤ Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) := this
      linarith
    have h3 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (N : ℝ) ^ τ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hrp := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 / 8 : ℝ) ≤ τ)
      have hnn : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
      linarith
    filter_upwards [hlogtau, h1, h2, h3] with N hlt h1' h2' h3'
    have hlt' : (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
      simpa [Real.rpow_natCast] using hlt
    have ha : (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ τ - 1 := by
      calc (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ (1 / 5 : ℝ) + 1 := add_le_add hlt' le_rfl
        _ ≤ (N : ℝ) ^ τ - 1 := by linarith [h1']
    have hb : (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ Real.sqrt (ε * (N : ℝ)) / 2 := by
      calc (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ (N : ℝ) ^ (1 / 5 : ℝ) + 1 := add_le_add hlt' le_rfl
        _ ≤ Real.sqrt (ε * (N : ℝ)) / 2 := h2'
    exact ⟨ha, hb, h3'⟩
  filter_upwards [hE1, hE2, hE3, hE4, hE5] with N hℓ hN4 hN14 hRlh hbounds
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hℓ1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hℓpos : 0 < Real.log (N : ℝ) := by linarith
  have hδpos : 0 < pan_delta N := by
    unfold pan_delta
    have : 0 < (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := Real.rpow_pos_of_pos hℓpos _
    linarith
  have hδ1 : pan_delta N ≤ 1 := by
    unfold pan_delta
    have hpow : (Real.log (N : ℝ)) ^ (-(20 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hℓ1 (by norm_num)
    linarith
  have hzlt : (pan_z N : ℝ) < (1 - ε) * (N : ℝ) := by
    have hDle : (pan_D N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      unfold pan_D Taske724d7d203de1af512de02c5_level
      have hfl : ((⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ)⌋₊ : ℕ) : ℝ) ≤
          (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) :=
        Nat.floor_le (by positivity)
      have hpow1 : 1 ≤ (Real.log (N : ℝ)) ^ (100 : ℕ) := one_le_pow₀ hℓ1
      exact le_trans hfl (div_le_self (Real.rpow_nonneg hNpos.le _) hpow1)
    have hDr : (pan_D N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (pan_D N : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hDle (by norm_num)
      have h2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hNpos.le]; norm_num
      linarith
    have hzc : (pan_z N : ℝ) < (pan_D N : ℝ) ^ (1 / 2 : ℝ) + 1 := by
      unfold pan_z
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  refine ⟨hzlt, hRlh, hδpos, hδ1, ?_⟩
  intro j hj
  have hlog1δ : 0 < Real.log (1 + pan_delta N) := Real.log_pos (by linarith)
  have hjle : (j : ℝ) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) := by
    have hjlt : j < ⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ + 1 := hj
    have hjle' : j ≤ ⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ := by omega
    have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
    have hrat : 1 ≤ pan_Rhi N ε / pan_Rlo N τ := (one_le_div hRlo_pos).mpr hRlh
    have hnum : 0 ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) := Real.log_nonneg hrat
    exact le_trans (by exact_mod_cast hjle') (Nat.floor_le (div_nonneg hnum hlog1δ.le))
  have hpow_le : pan_Rlo N τ * (1 + pan_delta N) ^ j ≤ pan_Rhi N ε := by
    have hjmul : (j : ℝ) * Real.log (1 + pan_delta N) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) :=
      (le_div_iff₀ hlog1δ).mp hjle
    have hexp : (1 + pan_delta N) ^ j ≤ pan_Rhi N ε / pan_Rlo N τ := by
      have h1 : Real.log ((1 + pan_delta N) ^ j) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) := by
        rw [Real.log_pow]; exact hjmul
      have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
      have hRhi_pos : 0 < pan_Rhi N ε := lt_of_lt_of_le hRlo_pos hRlh
      exact (Real.log_le_log_iff (pow_pos (by linarith) _) (div_pos hRhi_pos hRlo_pos)).mp h1
    have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
    exact (le_div_iff₀' hRlo_pos).mp hexp
  have hL1_ge : pan_Rlo N τ ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
    rw [pan_L_add_one_eq_ceil hN1 hδpos.le j]
    have h1 : (1 : ℝ) ≤ (1 + pan_delta N) ^ j := one_le_pow₀ (by linarith)
    have h2 : pan_Rlo N τ ≤ pan_Rlo N τ * (1 + pan_delta N) ^ j :=
      le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) h1
    exact le_trans h2 (Nat.le_ceil _)
  have hL1_le : ((pan_L N ε τ j + 1 : ℕ) : ℝ) ≤ pan_Rhi N ε + 1 := by
    rw [pan_L_add_one_eq_ceil hN1 hδpos.le j]
    have hlt := Nat.ceil_lt_add_one
      (mul_nonneg (Real.rpow_nonneg hNpos.le τ) (pow_nonneg (by linarith : 0 ≤ 1 + pan_delta N) j))
    unfold pan_Rlo at hpow_le ⊢
    linarith
  have hRhi_ge1 : 1 ≤ pan_Rhi N ε := by
    have h40 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (40 : ℕ) := one_le_pow₀ hℓ1
    have h2 : (Real.log (N : ℝ)) ^ (40 : ℕ) + 1 ≤ pan_Rhi N ε / 2 := hbounds.2.1
    linarith
  have hL1_le2 : ((pan_L N ε τ j + 1 : ℕ) : ℝ) ≤ 2 * pan_Rhi N ε := by linarith
  have hM_ge : (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_M N ε τ j : ℝ) := by
    have hL1_pos : (0 : ℝ) < ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
      linarith
    have hdiv : pan_Rhi N ε / 2 ≤ ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
      have hsq : pan_Rhi N ε * pan_Rhi N ε = ε * (N : ℝ) := by
        unfold pan_Rhi
        exact Real.mul_self_sqrt (by positivity)
      rw [div_le_div_iff₀ (by norm_num) hL1_pos]
      calc pan_Rhi N ε * ((pan_L N ε τ j + 1 : ℕ) : ℝ)
          ≤ pan_Rhi N ε * (2 * pan_Rhi N ε) :=
            mul_le_mul_of_nonneg_left hL1_le2 (by positivity)
        _ = (ε * (N : ℝ)) * 2 := by rw [← hsq]; ring
    have hfl : ε * (N : ℝ) / ((pan_L N ε τ j : ℝ) + 1) - 1 < (pan_M N ε τ j : ℝ) := by
      unfold pan_M
      exact Nat.sub_one_lt_floor _
    have hcast : ((pan_L N ε τ j + 1 : ℕ) : ℝ) = (pan_L N ε τ j : ℝ) + 1 := by push_cast; ring
    rw [← hcast] at hfl
    change Real.sqrt (ε * (N : ℝ)) / 2 ≤ _ at hdiv
    linarith [hbounds.2.1]
  have hU_ge : (Real.log (N : ℝ)) ^ (40 : ℕ) ≤ (pan_U N ε τ j : ℝ) := by
    have hL1_ge' : (N : ℝ) ^ τ ≤ ((pan_L N ε τ (j + 1) + 1 : ℕ) : ℝ) := by
      rw [pan_L_add_one_eq_ceil hN1 hδpos.le (j + 1)]
      have h1 : (1 : ℝ) ≤ (1 + pan_delta N) ^ (j + 1) := one_le_pow₀ (by linarith)
      have h2 : pan_Rlo N τ ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) h1
      exact le_trans h2 (Nat.le_ceil _)
    have hUcast : (pan_U N ε τ j : ℝ) + 1 = ((pan_L N ε τ (j + 1) + 1 : ℕ) : ℝ) := by
      unfold pan_U; push_cast; ring
    linarith [hbounds.1]
  have hU_leL : (pan_U N ε τ j : ℝ) ≤
      ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := by
    have hU1 := pan_U_le_L_mul (ε := ε) (τ := τ) hN1 hδpos.le j
    have hδle : pan_delta N ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := by
      unfold pan_delta
      have hpos : 0 ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := Real.rpow_nonneg hℓpos.le _
      linarith
    have h1 : 1 + pan_delta N ≤ 1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := by linarith
    exact le_trans hU1 (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
  have hU_leN : (pan_U N ε τ j : ℝ) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := by
    unfold pan_U pan_L
    have hnn : 0 ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) :=
      mul_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg (by linarith) _)
    have h1 := pan_ceil_sub_one_le hnn
    have h2 : pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) =
        (pan_Rlo N τ * (1 + pan_delta N) ^ j) * (1 + pan_delta N) := by
      rw [pow_succ]; ring
    have hRhiN : pan_Rhi N ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      unfold pan_Rhi
      rw [Real.sqrt_mul hε0.le, ← Real.sqrt_eq_rpow]
      have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      exact mul_le_of_le_one_left (Real.sqrt_nonneg (N : ℝ)) hs1
    have hδle : pan_delta N ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := by
      unfold pan_delta
      have hpos : 0 ≤ (Real.log (N : ℝ)) ^ (-(20 : ℝ)) := Real.rpow_nonneg hℓpos.le _
      linarith
    calc ((⌈pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1)⌉₊ - 1 : ℕ) : ℝ)
        ≤ pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) := h1
      _ = (pan_Rlo N τ * (1 + pan_delta N) ^ j) * (1 + pan_delta N) := h2
      _ ≤ pan_Rhi N ε * (1 + pan_delta N) :=
          mul_le_mul_of_nonneg_right hpow_le (by linarith)
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (1 + (Real.log (N : ℝ)) ^ (-(20 : ℝ))) :=
          mul_le_mul hRhiN (by linarith) (by linarith) (Real.rpow_nonneg hNpos.le _)
  exact ⟨hM_ge, hU_ge, le_trans hbounds.2.2 hL1_ge, hU_leL, hU_leN⟩

lemma pan_target_le_sum_siftedSum {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hτ0 : 2 / 9 < τ) (hτ1 : τ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.Ico (2 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (1 - ε) * (N : ℝ) ≤ (p : ℝ) ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧
          Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤
        ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).siftedSum := by
  filter_upwards [pan_box_geometry hε0 hε1 hτ0 hτ1, eventually_ge_atTop 4] with N hgeom hN4
  rcases hgeom with ⟨hzlt, _, hδpos, _, _⟩
  have hN1 : 1 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hMU_le : ∀ j, pan_M N ε τ j * pan_U N ε τ j ≤ N :=
    fun j => pan_M_mul_U_le hN3 hε0 hε1 j
  let T := (Finset.Ico (2 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (1 - ε) * (N : ℝ) ≤ (p : ℝ) ∧
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧
      Nat.Coprime (r * q) N ∧ N - p = r * q)
  have hpoint : ∀ p ∈ T,
      (1 : ℝ) ≤ ∑ j ∈ Finset.range (pan_J N ε τ),
        if p ∈ (pan_sieve N ε τ j).support ∧ Nat.Coprime (pan_sieve N ε τ j).prodPrimes p
        then (pan_sieve N ε τ j).weights p else 0 := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hpIco := Finset.mem_Ico.mp hp_mem.1
    rcases hp_mem.2 with ⟨hpPrime, hpLo, r, q, hrP, hqP, hrq, hrτ, _, hsub⟩
    have hpN : p < N := hpIco.2
    have hrq_le : (r : ℝ) * (q : ℝ) ≤ ε * (N : ℝ) := by
      have hcast : ((N - p : ℕ) : ℝ) = (N : ℝ) - (p : ℝ) := by
        rw [Nat.cast_sub hpN.le]
      have hcast2 : ((r * q : ℕ) : ℝ) = (r : ℝ) * (q : ℝ) := by push_cast; ring
      rw [← hcast2, ← hsub, hcast]
      linarith
    have hr_lt_Rhi : (r : ℝ) < pan_Rhi N ε := by
      unfold pan_Rhi
      have hr_lt_q : (r : ℝ) < (q : ℝ) := by exact_mod_cast hrq
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrP.pos
      have hsq : (r : ℝ) ^ 2 < ε * (N : ℝ) := by
        calc (r : ℝ) ^ 2 = (r : ℝ) * (r : ℝ) := by ring
          _ < (r : ℝ) * (q : ℝ) := mul_lt_mul_of_pos_left hr_lt_q hr0
          _ ≤ ε * (N : ℝ) := hrq_le
      exact Real.lt_sqrt_of_sq_lt hsq
    have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
    have hr_ge_Rlo : pan_Rlo N τ ≤ (r : ℝ) := hrτ
    have hlog1δ : 0 < Real.log (1 + pan_delta N) := Real.log_pos (by linarith)
    let j := ⌊Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊
    have hj_mem : j ∈ Finset.range (pan_J N ε τ) := by
      rw [Finset.mem_range]
      unfold pan_J
      have hdiv_lt : Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) <
          Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) := by
        refine div_lt_div_of_pos_right ?_ hlog1δ
        refine Real.log_lt_log (div_pos (by exact_mod_cast hrP.pos) hRlo_pos) ?_
        exact div_lt_div_of_pos_right hr_lt_Rhi hRlo_pos
      have hj_le : (j : ℝ) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) :=
        Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hRlo_pos).mpr hr_ge_Rlo)) hlog1δ.le)
      have hlt_floor : (j : ℝ) < (⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) /
          Real.log (1 + pan_delta N)⌋₊ + 1 : ℕ) := by
        have := Nat.lt_floor_add_one (Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N))
        push_cast at this ⊢
        linarith
      exact_mod_cast hlt_floor
    have hr_ge_L1 : pan_L N ε τ j + 1 ≤ r := by
      rw [pan_L_add_one_eq_ceil hN1 hδpos.le j, Nat.ceil_le]
      have hjle : (j : ℝ) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) :=
        Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hRlo_pos).mpr hr_ge_Rlo)) hlog1δ.le)
      have hjmul : (j : ℝ) * Real.log (1 + pan_delta N) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) :=
        (le_div_iff₀ hlog1δ).mp hjle
      have hexp : (1 + pan_delta N) ^ j ≤ (r : ℝ) / pan_Rlo N τ := by
        have h1 : Real.log ((1 + pan_delta N) ^ j) ≤ Real.log ((r : ℝ) / pan_Rlo N τ) := by
          rw [Real.log_pow]; exact hjmul
        exact (Real.log_le_log_iff (pow_pos (by linarith) _)
          (div_pos (by exact_mod_cast hrP.pos) hRlo_pos)).mp h1
      exact (le_div_iff₀' hRlo_pos).mp hexp
    have hr_le_U : r ≤ pan_U N ε τ j := by
      unfold pan_U pan_L
      have hlt : Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N) < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one (Real.log ((r : ℝ) / pan_Rlo N τ) / Real.log (1 + pan_delta N))
      have hmul : Real.log ((r : ℝ) / pan_Rlo N τ) < ((j + 1 : ℕ) : ℝ) * Real.log (1 + pan_delta N) :=
        (div_lt_iff₀ hlog1δ).mp hlt
      have hexp : (r : ℝ) / pan_Rlo N τ < (1 + pan_delta N) ^ (j + 1) := by
        have h1 : Real.log ((r : ℝ) / pan_Rlo N τ) < Real.log ((1 + pan_delta N) ^ (j + 1)) := by
          rw [Real.log_pow]; exact hmul
        exact (Real.log_lt_log_iff (div_pos (by exact_mod_cast hrP.pos) hRlo_pos)
          (pow_pos (by linarith) _)).mp h1
      have hr_lt : (r : ℝ) < pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1) :=
        (div_lt_iff₀' hRlo_pos).mp hexp
      have hceil : r < ⌈pan_Rlo N τ * (1 + pan_delta N) ^ (j + 1)⌉₊ := Nat.lt_ceil.mpr hr_lt
      omega
    have hq_le_M : q ≤ pan_M N ε τ j := by
      unfold pan_M
      apply Nat.le_floor
      have hL1pos : (0 : ℝ) < (pan_L N ε τ j : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hL1pos]
      have h1 : (pan_L N ε τ j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr_ge_L1
      calc (q : ℝ) * ((pan_L N ε τ j : ℝ) + 1)
          ≤ (q : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
        _ = (r : ℝ) * (q : ℝ) := by ring
        _ ≤ ε * (N : ℝ) := hrq_le
    have hq_gt_L : pan_L N ε τ j < q := by omega
    have hqr_mem : q * r ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j) := by
      rw [Finset.mem_Icc]
      exact ⟨by nlinarith [hqP.pos, hrP.pos], Nat.mul_le_mul hq_le_M hr_le_U⟩
    have hqrN : q * r ≤ N := le_trans (Nat.mul_le_mul hq_le_M hr_le_U) (hMU_le j)
    have hsupp : p ∈ (pan_sieve N ε τ j).support := by
      simp only [pan_sieve, Finset.mem_image]
      refine ⟨q * r, hqr_mem, ?_⟩
      have : q * r = r * q := Nat.mul_comm q r
      omega
    have hcop : Nat.Coprime (pan_sieve N ε τ j).prodPrimes p := by
      change Nat.Coprime (pan_oddProd N (pan_z N)) p
      unfold pan_oddProd
      rw [Nat.coprime_prod_left_iff]
      intro t ht
      have ht_mem := pan_mem_oddPrimes ht
      have htz : (t : ℝ) < (pan_z N : ℝ) := by exact_mod_cast ht_mem.2.2.1
      have htp : t < p := by
        have : (t : ℝ) < (p : ℝ) := lt_of_lt_of_le (lt_trans htz hzlt) hpLo
        exact_mod_cast this
      exact (Nat.coprime_primes ht_mem.1 hpPrime).mpr htp.ne
    have hwt : (1 : ℝ) ≤ (pan_sieve N ε τ j).weights p := by
      change (1 : ℝ) ≤ if p < N then pan_seq N ε τ j (N - p) else 0
      rw [if_pos hpN]
      unfold pan_seq Taske724d7d203de1af512de02c5_convSeq
      have hterm : (1 : ℝ) ≤ ∑ b ∈ Finset.Icc 1 (pan_U N ε τ j),
          if q * b = N - p then pan_alpha N ε τ j q * pan_beta N ε τ j b else 0 := by
        have hrb : r ∈ Finset.Icc 1 (pan_U N ε τ j) := Finset.mem_Icc.mpr ⟨hrP.pos, hr_le_U⟩
        have hsingle : (if q * r = N - p then pan_alpha N ε τ j q * pan_beta N ε τ j r else 0) = 1 := by
          have heq : q * r = N - p := by rw [hsub, Nat.mul_comm]
          have hα : pan_alpha N ε τ j q = 1 := by
            unfold pan_alpha; simp [hq_le_M, hqP, hq_gt_L]
          have hβ : pan_beta N ε τ j r = 1 := by
            unfold pan_beta Taske724d7d203de1af512de02c5_primeInd
            simp [hr_ge_L1, hr_le_U, hrP]
          simp [heq, hα, hβ]
        calc (1 : ℝ)
            = if q * r = N - p then pan_alpha N ε τ j q * pan_beta N ε τ j r else 0 := hsingle.symm
          _ ≤ ∑ b ∈ Finset.Icc 1 (pan_U N ε τ j),
                if q * b = N - p then pan_alpha N ε τ j q * pan_beta N ε τ j b else 0 :=
              Finset.single_le_sum (f := fun b =>
                if q * b = N - p then pan_alpha N ε τ j q * pan_beta N ε τ j b else 0)
                (fun b _ => by
                  split_ifs
                  · exact mul_nonneg (pan_alpha_nonneg _ _ _ _ _) (pan_beta_nonneg _ _ _ _ _)
                  · norm_num) hrb
      have hqm : q ∈ Finset.Icc 1 (pan_M N ε τ j) := Finset.mem_Icc.mpr ⟨hqP.pos, hq_le_M⟩
      exact le_trans hterm (Finset.single_le_sum (f := fun a =>
        ∑ b ∈ Finset.Icc 1 (pan_U N ε τ j),
          if a * b = N - p then pan_alpha N ε τ j a * pan_beta N ε τ j b else 0)
        (fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact mul_nonneg (pan_alpha_nonneg _ _ _ _ _) (pan_beta_nonneg _ _ _ _ _)
          · norm_num) hqm)
    have hterm_j : (1 : ℝ) ≤
        (if p ∈ (pan_sieve N ε τ j).support ∧ Nat.Coprime (pan_sieve N ε τ j).prodPrimes p
          then (pan_sieve N ε τ j).weights p else 0) := by
      rw [if_pos ⟨hsupp, hcop⟩]
      exact hwt
    exact le_trans hterm_j (Finset.single_le_sum (f := fun j' =>
      if p ∈ (pan_sieve N ε τ j').support ∧ Nat.Coprime (pan_sieve N ε τ j').prodPrimes p
      then (pan_sieve N ε τ j').weights p else 0)
      (fun j' _ => by
        split_ifs
        · exact (pan_sieve N ε τ j').weights_nonneg p
        · norm_num) hj_mem)
  calc (T.card : ℝ)
      = ∑ _p ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ p ∈ T, ∑ j ∈ Finset.range (pan_J N ε τ),
          if p ∈ (pan_sieve N ε τ j).support ∧ Nat.Coprime (pan_sieve N ε τ j).prodPrimes p
          then (pan_sieve N ε τ j).weights p else 0 :=
        Finset.sum_le_sum hpoint
    _ = ∑ j ∈ Finset.range (pan_J N ε τ),
          ∑ p ∈ T,
            if p ∈ (pan_sieve N ε τ j).support ∧ Nat.Coprime (pan_sieve N ε τ j).prodPrimes p
            then (pan_sieve N ε τ j).weights p else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).siftedSum := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold BoundingSieve.siftedSum
        have hsub : T.filter (fun p => p ∈ (pan_sieve N ε τ j).support ∧
            Nat.Coprime (pan_sieve N ε τ j).prodPrimes p) ⊆
            (pan_sieve N ε τ j).support.filter (fun p =>
              Nat.Coprime (pan_sieve N ε τ j).prodPrimes p) := by
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨hp.2.1, hp.2.2⟩
        have h1 : (∑ p ∈ T,
              if p ∈ (pan_sieve N ε τ j).support ∧ Nat.Coprime (pan_sieve N ε τ j).prodPrimes p
              then (pan_sieve N ε τ j).weights p else 0) =
            ∑ p ∈ T.filter (fun p => p ∈ (pan_sieve N ε τ j).support ∧
              Nat.Coprime (pan_sieve N ε τ j).prodPrimes p),
              (pan_sieve N ε τ j).weights p := by
          rw [← Finset.sum_filter]
        rw [h1, ← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
          (pan_sieve N ε τ j).weights_nonneg p

/-! ### Section 3: Total Box Mass Upper Bound -/

lemma pan_pnt_pi_upper (c : ℝ) (hc : 0 < c) :
    ∃ Y : ℝ, 4 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
      (((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + c) * y / Real.log y := by
  obtain ⟨M, Y0, hM, hY0, hP⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_pnt
  let η : ℝ := min (1 / 2) (c / (4 + 2 * c))
  have hηpos : 0 < η := by
    apply lt_min (by norm_num)
    exact div_pos hc (by linarith)
  have hηle : η ≤ 1 / 2 := min_le_left _ _
  have hηc : η ≤ c / (4 + 2 * c) := min_le_right _ _
  have hlog_big : ∀ᶠ y : ℝ in atTop,
      Real.log y ≥ max 4 (max (16 / η ^ 2) (max (2 / η) (M / η))) :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hY_big : ∀ᶠ y : ℝ in atTop, Y0 ≤ y := eventually_ge_atTop Y0
  rcases Filter.eventually_atTop.mp (hlog_big.and hY_big) with ⟨Y1, hY1⟩
  refine ⟨max Y1 16, le_trans (by norm_num) (le_max_right Y1 16), ?_⟩
  intro y hy
  have hy1 : Y1 ≤ y := le_trans (le_max_left _ _) hy
  have hy16 : 16 ≤ y := le_trans (le_max_right _ _) hy
  rcases hY1 y hy1 with ⟨hlog_all, hyY0⟩
  have hlog4 : 4 ≤ Real.log y := le_trans (le_max_left _ _) hlog_all
  have hlogη2 : 16 / η ^ 2 ≤ Real.log y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlog_all)
  have hlogη : 2 / η ≤ Real.log y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_all))
  have hlogM : M / η ≤ Real.log y :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlog_all))
  have hypos : 0 < y := by linarith
  have hlogpos : 0 < Real.log y := by linarith
  set z : ℕ := ⌊y / (Real.log y) ^ 2⌋₊
  have hz_le : (z : ℝ) ≤ y / (Real.log y) ^ 2 := Nat.floor_le (by positivity)
  have hz_le_y : z ≤ ⌊y⌋₊ :=
    Nat.floor_mono (div_le_self hypos.le (one_le_pow₀ (by linarith)))
  have hsplit : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime =
      (Finset.Icc 1 z).filter Nat.Prime ∪ (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hp : p.Prime
    · have hp1 : 1 ≤ p := hp.pos
      simp only [hp, and_true]; omega
    · simp [hp]
  have hcard1 : (((Finset.Icc 1 z).filter Nat.Prime).card : ℝ) ≤ y / (Real.log y) ^ 2 := by
    have h1 : ((Finset.Icc 1 z).filter Nat.Prime).card ≤ (Finset.Icc 1 z).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Icc 1 z).card = z := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast (h1.trans_eq h2)) hz_le
  have hsqrt_le : 4 * Real.sqrt (Real.log y) ≤ η * Real.log y := by
    have h1 : 16 ≤ η ^ 2 * Real.log y := by
      rw [div_le_iff₀ (sq_pos_of_pos hηpos)] at hlogη2
      linarith
    have h2 : 16 * Real.log y ≤ η ^ 2 * (Real.log y) ^ 2 := by
      calc 16 * Real.log y ≤ (η ^ 2 * Real.log y) * Real.log y :=
            mul_le_mul_of_nonneg_right h1 hlogpos.le
        _ = η ^ 2 * (Real.log y) ^ 2 := by ring
    have h3 : Real.sqrt (16 * Real.log y) ≤ Real.sqrt ((η * Real.log y) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      linarith [show (η * Real.log y) ^ 2 = η ^ 2 * (Real.log y) ^ 2 by ring]
    have h4 : Real.sqrt (16 * Real.log y) = 4 * Real.sqrt (Real.log y) := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h5 : Real.sqrt ((η * Real.log y) ^ 2) = η * Real.log y :=
      Real.sqrt_sq (mul_nonneg hηpos.le hlogpos.le)
    linarith
  have hlog_p_lb : ∀ p ∈ (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime,
      (1 - η) * Real.log y ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_gt : z < p := (Finset.mem_Ioc.mp hp_mem.1).1
    have hp_real : y / (Real.log y) ^ 2 < (p : ℝ) := by
      have h1 : (z : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
      have h2 := Nat.lt_floor_add_one (y / (Real.log y) ^ 2)
      linarith
    have hlog_div : Real.log (y / (Real.log y) ^ 2) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hp_real.le
    have hlog_eq : Real.log (y / (Real.log y) ^ 2) = Real.log y - 2 * Real.log (Real.log y) := by
      rw [Real.log_div hypos.ne' (pow_ne_zero 2 hlogpos.ne'), Real.log_pow]
      push_cast; ring
    have hlog_log : Real.log (Real.log y) ≤ 2 * Real.sqrt (Real.log y) := by
      have hsq : Real.log (Real.log y) = 2 * Real.log (Real.sqrt (Real.log y)) := by
        calc Real.log (Real.log y)
            = Real.log ((Real.sqrt (Real.log y)) ^ 2) := by rw [Real.sq_sqrt hlogpos.le]
          _ = 2 * Real.log (Real.sqrt (Real.log y)) := by rw [Real.log_pow]; norm_num
      have hle := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogpos)
      linarith
    linarith
  have htheta_ub : ∑ p ∈ (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) ≤
      y + M * y * (Real.log y) ^ (-(2 : ℝ)) := by
    have hsub : (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime ⊆ Finset.Ioc 0 ⌊y⌋₊ := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨hp_mem.2.pos, (Finset.mem_Ioc.mp hp_mem.1).2⟩
    calc ∑ p ∈ (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)
        = ∑ p ∈ (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime, (ArithmeticFunction.vonMangoldt p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ y + M * y * (Real.log y) ^ (-(2 : ℝ)) := by
          have := (abs_le.mp (hP y hyY0)).2
          linarith
  have hcard2 : (((Finset.Ioc z ⌊y⌋₊).filter Nat.Prime).card : ℝ) ≤
      (y + M * y * (Real.log y) ^ (-(2 : ℝ))) / ((1 - η) * Real.log y) := by
    have hden_pos : 0 < (1 - η) * Real.log y := mul_pos (by linarith) hlogpos
    rw [le_div_iff₀ hden_pos]
    calc (((Finset.Ioc z ⌊y⌋₊).filter Nat.Prime).card : ℝ) * ((1 - η) * Real.log y)
        = ∑ _p ∈ (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime, ((1 - η) * Real.log y) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_le_sum hlog_p_lb
      _ ≤ y + M * y * (Real.log y) ^ (-(2 : ℝ)) := htheta_ub
  have hcard_tot : (((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card : ℝ) ≤
      y / (Real.log y) ^ 2 +
        (y + M * y * (Real.log y) ^ (-(2 : ℝ))) / ((1 - η) * Real.log y) := by
    have hcu : ((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card ≤
        ((Finset.Icc 1 z).filter Nat.Prime).card + ((Finset.Ioc z ⌊y⌋₊).filter Nat.Prime).card := by
      rw [hsplit]; exact Finset.card_union_le _ _
    have hcu' : (((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).card : ℝ) ≤
        (((Finset.Icc 1 z).filter Nat.Prime).card : ℝ) +
          (((Finset.Ioc z ⌊y⌋₊).filter Nat.Prime).card : ℝ) := by exact_mod_cast hcu
    linarith
  have hM_bound : M / Real.log y ≤ η := (div_le_iff₀ hlogpos).mpr (by
    calc M = (M / η) * η := by field_simp [hηpos.ne']
      _ ≤ Real.log y * η := mul_le_mul_of_nonneg_right hlogM hηpos.le
      _ = η * Real.log y := by ring)
  have h1_bound : 1 / Real.log y ≤ η / 2 := by
    rw [div_le_div_iff₀ hlogpos (by norm_num)]
    have h1 := (div_le_iff₀ hηpos).mp hlogη
    linarith
  have hcomb : y / (Real.log y) ^ 2 +
      (y + M * y * (Real.log y) ^ (-(2 : ℝ))) / ((1 - η) * Real.log y) ≤
      (1 + c) * y / Real.log y := by
    have hpow2 : (Real.log y) ^ (-(2 : ℝ)) = 1 / (Real.log y) ^ 2 := by
      rw [Real.rpow_neg hlogpos.le, Real.rpow_two, one_div]
    rw [hpow2]
    have h1 : (y + M * y * (1 / (Real.log y) ^ 2)) / ((1 - η) * Real.log y) =
        (y / Real.log y) * ((1 + (M / Real.log y) * (1 / Real.log y)) / (1 - η)) := by
      field_simp [hlogpos.ne', (show 1 - η ≠ 0 by linarith)]
    have h2 : y / (Real.log y) ^ 2 = (y / Real.log y) * (1 / Real.log y) := by
      field_simp [hlogpos.ne']
    rw [h1, h2, ← mul_add]
    have hfac : 1 / Real.log y + (1 + (M / Real.log y) * (1 / Real.log y)) / (1 - η) ≤ 1 + c := by
      have hm : (M / Real.log y) * (1 / Real.log y) ≤ η := by
        calc (M / Real.log y) * (1 / Real.log y) ≤ η * 1 :=
              mul_le_mul hM_bound (div_le_one_of_le₀ (by linarith) hlogpos.le) (by positivity) hηpos.le
          _ = η := mul_one η
      have hdiv : (1 + (M / Real.log y) * (1 / Real.log y)) / (1 - η) ≤ (1 + η) / (1 - η) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hfin : η / 2 + (1 + η) / (1 - η) ≤ 1 + c := by
        have h1η : 0 < 1 - η := by linarith
        rw [div_add_div _ _ (by norm_num) h1η.ne', div_le_iff₀ (mul_pos (by norm_num) h1η)]
        have hsq : 0 ≤ η * (1 - η) := mul_nonneg hηpos.le h1η.le
        have hc_eq : η * (4 + 2 * c) ≤ c := (le_div_iff₀ (by linarith : 0 < 4 + 2 * c)).mp hηc
        nlinarith
      linarith
    calc (y / Real.log y) * (1 / Real.log y + (1 + (M / Real.log y) * (1 / Real.log y)) / (1 - η))
        ≤ (y / Real.log y) * (1 + c) := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (1 + c) * y / Real.log y := by ring
  exact le_trans hcard_tot hcomb

lemma pan_partition_exists (f : ℕ → ℝ) :
    ∀ K : ℕ, 0 < K → Monotone f → ∀ {y : ℝ}, f 0 ≤ y → y ≤ f K →
      ∃ k < K, f k ≤ y ∧ y ≤ f (k + 1)
  | 0, hK, _, _, _, _ => by omega
  | 1, _, _, y, hlo, hhi => ⟨0, by omega, hlo, hhi⟩
  | K + 2, _, hmono, y, hlo, hhi => by
      by_cases hy : y ≤ f (K + 1)
      · obtain ⟨k, hk, h1, h2⟩ := pan_partition_exists f (K + 1) (by omega) hmono hlo hy
        exact ⟨k, by omega, h1, h2⟩
      · exact ⟨K + 1, by omega, le_of_not_ge hy, hhi⟩

lemma pan_telescope_step {τ t0 t1 h : ℝ} (hτ : 0 < τ) (ht0 : τ ≤ t0)
    (ht1 : t1 = t0 + h) (ht1_half : t1 ≤ 1 / 2) (hh : 0 ≤ h) :
    h / (t0 * (1 - t1)) ≤
      (1 + h / τ) * (1 + 2 * h) * (Real.log (t1 / (1 - t1)) - Real.log (t0 / (1 - t0))) := by
  have ht0pos : 0 < t0 := lt_of_lt_of_le hτ ht0
  have h1t1 : 1 / 2 ≤ 1 - t1 := by linarith
  have h1t1pos : 0 < 1 - t1 := by linarith
  have h1t0pos : 0 < 1 - t0 := by linarith
  have ht1pos : 0 < t1 := by linarith
  set x : ℝ := h / (t0 * (1 - t1))
  have hx0 : 0 ≤ x := div_nonneg hh (mul_pos ht0pos h1t1pos).le
  have h1x : 1 + x = (t1 * (1 - t0)) / (t0 * (1 - t1)) := by
    change 1 + h / (t0 * (1 - t1)) = _
    have h1t0h : 1 - (t0 + h) ≠ 0 := by linarith
    rw [ht1]; field_simp [ht0pos.ne', h1t0h]; ring
  have h1x_pos : 0 < 1 + x := by linarith
  have hlog_eq : Real.log (t1 / (1 - t1)) - Real.log (t0 / (1 - t0)) = Real.log (1 + x) := by
    rw [← Real.log_div (div_pos ht1pos h1t1pos).ne' (div_pos ht0pos h1t0pos).ne', h1x]
    congr 1; field_simp [ht0pos.ne', h1t1pos.ne', h1t0pos.ne']
  have hlog_lb : x / (1 + x) ≤ Real.log (1 + x) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x_pos.ne']; ring
    linarith
  have h1x_ub : 1 + x ≤ (1 + h / τ) * (1 + 2 * h) := by
    rw [h1x]
    have ha : t1 / t0 ≤ 1 + h / τ := by
      rw [ht1, div_le_iff₀ ht0pos, add_mul, one_mul]
      have hdiv : h / t0 ≤ h / τ := div_le_div_of_nonneg_left hh hτ ht0
      have hmul := mul_le_mul_of_nonneg_right hdiv ht0pos.le
      rw [div_mul_cancel₀ _ ht0pos.ne'] at hmul
      linarith
    have hb : (1 - t0) / (1 - t1) ≤ 1 + 2 * h := by
      rw [div_le_iff₀ h1t1pos, ht1]
      have h1 : h ≤ 2 * h * (1 - (t0 + h)) := by
        calc h = 2 * h * (1 / 2) := by ring
          _ ≤ 2 * h * (1 - (t0 + h)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    calc (t1 * (1 - t0)) / (t0 * (1 - t1))
        = (t1 / t0) * ((1 - t0) / (1 - t1)) := (div_mul_div_comm t1 t0 (1 - t0) (1 - t1)).symm
      _ ≤ (1 + h / τ) * (1 + 2 * h) :=
          mul_le_mul ha hb (div_nonneg h1t0pos.le h1t1pos.le) (by positivity)
  rw [hlog_eq]
  calc x = (1 + x) * (x / (1 + x)) := by field_simp [h1x_pos.ne']
    _ ≤ (1 + h / τ) * (1 + 2 * h) * Real.log (1 + x) :=
        mul_le_mul h1x_ub hlog_lb (div_nonneg hx0 h1x_pos.le) (by positivity)

set_option maxHeartbeats 800000 in
lemma pan_totalMass_sum_le {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hτ0 : 2 / 9 < τ) (hτ1 : τ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass ≤
        (1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 5000 := ⟨5000, rfl⟩
  let h : ℝ := (1 / 2 - τ) / (K₀ : ℝ)
  let t : ℕ → ℝ := fun k => τ + (k : ℝ) * h
  have hh_pos : 0 < h := div_pos (by linarith) (by rw [hK₀]; norm_num)
  have hh_ub : h < 1 / 18000 := by
    dsimp [h]
    rw [hK₀]
    linarith
  have hfac_ub : (1 + h / τ) * (1 + 2 * h) ≤ 1 + 1 / 2000 := by
    have h1 : h / τ ≤ 1 / 4000 := by
      rw [div_le_iff₀ (by linarith : 0 < τ)]
      linarith
    have h2 : 2 * h ≤ 1 / 9000 := by linarith
    nlinarith
  have hI_pos : 0 < Real.log ((1 - τ) / τ) := Real.log_pos (by
    rw [lt_div_iff₀ (by linarith)]
    linarith)
  obtain ⟨Y_pnt, hYpnt4, hPNT⟩ := pan_pnt_pi_upper (1 / 2000 : ℝ) (by norm_num)
  obtain ⟨c_M, hc_M, hMert⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  let err_M : ℝ := 1 / 2000 * Real.log ((1 - τ) / τ) / (K₀ : ℝ)
  have herr_M_pos : 0 < err_M := by positivity
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE1 : ∀ᶠ N : ℕ in atTop,
      max (4 * Real.log 2 / (τ * err_M) + 2)
        (max (16 * c_M / (τ * err_M) + 2)
          (max (32 / (τ * err_M))
            (max (-4000 * Real.log (ε / 2)) 100))) ≤ Real.log (N : ℝ) :=
    hlogt.eventually (eventually_ge_atTop _)
  have hE2 : ∀ᶠ N : ℕ in atTop,
      Real.sqrt (ε * (N : ℝ)) + 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hcoeff : 0 < 1 - Real.sqrt ε := by
      have : Real.sqrt ε < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      linarith
    filter_upwards [hpow.eventually (eventually_ge_atTop (1 / (1 - Real.sqrt ε))),
      eventually_ge_atTop 1] with N hN hN1
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsq : Real.sqrt (ε * (N : ℝ)) = Real.sqrt ε * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hε0.le, ← Real.sqrt_eq_rpow]
    have h1 : 1 ≤ (1 - Real.sqrt ε) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc 1 = (1 - Real.sqrt ε) * (1 / (1 - Real.sqrt ε)) := by field_simp [hcoeff.ne']
        _ ≤ (1 - Real.sqrt ε) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hN hcoeff.le
    linarith
  have hE3 : ∀ᶠ N : ℕ in atTop,
      max (2 * Y_pnt / ε) (4 / ε) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      10 ≤ (N : ℝ) ^ τ := by
    have ha : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun N : ℕ => (N : ℝ) ^ τ) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < τ)).comp tendsto_natCast_atTop_atTop
    exact (ha.eventually (eventually_ge_atTop _)).and (hb.eventually (eventually_ge_atTop 10))
  filter_upwards [pan_box_geometry hε0 hε1 hτ0 hτ1, hE1, hE2, hE3, eventually_ge_atTop 4]
    with N hgeom hlog_big hsqrtN hpow_big hN4
  rcases hgeom with ⟨_, hRlh, hδpos, hδ1, hjbounds⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog_split : 4 * Real.log 2 / (τ * err_M) + 2 ≤ Real.log (N : ℝ) ∧
      16 * c_M / (τ * err_M) + 2 ≤ Real.log (N : ℝ) ∧
      32 / (τ * err_M) ≤ Real.log (N : ℝ) ∧
      -4000 * Real.log (ε / 2) ≤ Real.log (N : ℝ) ∧
      100 ≤ Real.log (N : ℝ) := by
    simpa only [max_le_iff] using hlog_big
  have hℓpos : 0 < Real.log (N : ℝ) := by linarith [hlog_split.2.2.2.2]
  have hℓ100 : 100 ≤ Real.log (N : ℝ) := hlog_split.2.2.2.2
  have hlogε : -Real.log (ε / 2) ≤ Real.log (N : ℝ) / 4000 := by
    linarith [hlog_split.2.2.2.1]
  have hδ2000 : pan_delta N ≤ 1 / 2000 := by
    unfold pan_delta
    have h1 : (Real.log (N : ℝ)) ^ (-(20 : ℝ)) ≤ (100 : ℝ) ^ (-(20 : ℝ)) := by
      rw [Real.rpow_neg hℓpos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hℓ100 (by norm_num))
    have h2 : (100 : ℝ) ^ (-(20 : ℝ)) ≤ 1 / 1000 := by
      rw [Real.rpow_neg (by norm_num), show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    calc (Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 2
        ≤ (100 : ℝ) ^ (-(20 : ℝ)) / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ (1 / 1000 : ℝ) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = 1 / 2000 := by norm_num
  have ht_mono : Monotone (fun k => (N : ℝ) ^ (t k)) := by
    intro a b hab
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_
    dsimp [t]
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact add_le_add (le_refl τ) (mul_le_mul_of_nonneg_right habR hh_pos.le)
  have ht0_eq : t 0 = τ := by simp [t]
  have htK_eq : t K₀ = 1 / 2 := by
    dsimp [t, h]
    have hK0_ne : (K₀ : ℝ) ≠ 0 := by rw [hK₀]; norm_num
    field_simp [hK0_ne]; ring
  let B : ℕ → Finset ℕ := fun k =>
    (Finset.range (pan_J N ε τ)).filter (fun j =>
      (N : ℝ) ^ (t k) ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) ∧
      ((pan_L N ε τ j + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (t (k + 1)))
  have hcover : Finset.range (pan_J N ε τ) ⊆ (Finset.range K₀).biUnion B := by
    intro j hj
    have hjlt : j < pan_J N ε τ := Finset.mem_range.mp hj
    have hlo : (N : ℝ) ^ (t 0) ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
      rw [ht0_eq, pan_L_add_one_eq_ceil hN1 hδpos.le j]
      have h1 : (1 : ℝ) ≤ (1 + pan_delta N) ^ j := one_le_pow₀ (by linarith)
      have h2 : (N : ℝ) ^ τ ≤ (N : ℝ) ^ τ * (1 + pan_delta N) ^ j :=
        le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) h1
      exact le_trans h2 (Nat.le_ceil _)
    have hhi : ((pan_L N ε τ j + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (t K₀) := by
      rw [htK_eq, pan_L_add_one_eq_ceil hN1 hδpos.le j]
      have hlog1δ : 0 < Real.log (1 + pan_delta N) := Real.log_pos (by linarith)
      have hjle : (j : ℝ) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) := by
        have hjle' : j ≤ ⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ := by
          unfold pan_J at hjlt; omega
        have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
        exact le_trans (by exact_mod_cast hjle')
          (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hRlo_pos).mpr hRlh)) hlog1δ.le))
      have hpow_le : pan_Rlo N τ * (1 + pan_delta N) ^ j ≤ pan_Rhi N ε := by
        have hjmul : (j : ℝ) * Real.log (1 + pan_delta N) ≤ Real.log (pan_Rhi N ε / pan_Rlo N τ) :=
          (le_div_iff₀ hlog1δ).mp hjle
        have hRlo_pos : 0 < pan_Rlo N τ := Real.rpow_pos_of_pos hNpos _
        have hRhi_pos : 0 < pan_Rhi N ε := lt_of_lt_of_le hRlo_pos hRlh
        have hexp : (1 + pan_delta N) ^ j ≤ pan_Rhi N ε / pan_Rlo N τ := by
          rw [← Real.log_le_log_iff (pow_pos (by linarith) _) (div_pos hRhi_pos hRlo_pos),
            Real.log_pow]
          exact hjmul
        exact (le_div_iff₀' hRlo_pos).mp hexp
      have hceil_lt := Nat.ceil_lt_add_one
        (mul_nonneg (Real.rpow_nonneg hNpos.le τ) (pow_nonneg (by linarith : 0 ≤ 1 + pan_delta N) j))
      have h1 : (⌈pan_Rlo N τ * (1 + pan_delta N) ^ j⌉₊ : ℝ) ≤ pan_Rhi N ε + 1 := by
        unfold pan_Rlo at hpow_le ⊢
        linarith
      exact le_trans h1 hsqrtN
    obtain ⟨k, hkK, hk1, hk2⟩ := pan_partition_exists (fun m => (N : ℝ) ^ (t m)) K₀
      (by rw [hK₀]; norm_num) ht_mono hlo hhi
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkK,
      Finset.mem_filter.mpr ⟨hj, hk1, hk2⟩⟩
  have hsum_biUnion : ∀ (s : Finset ℕ) (g : ℕ → Finset ℕ) (f : ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion g, f x ≤ ∑ k ∈ s, ∑ x ∈ g k, f x := by
    intro s g f hf
    induction s using Finset.induction with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hks]
      calc ∑ x ∈ g k ∪ s.biUnion g, f x
          ≤ ∑ x ∈ g k, f x + ∑ x ∈ s.biUnion g, f x := by
            have hsub : g k ∪ s.biUnion g = g k ∪ (s.biUnion g \ g k) := by
              ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
            have hdisj_sd : Disjoint (g k) (s.biUnion g \ g k) :=
              Finset.disjoint_left.mpr fun _ hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 hx1
            rw [hsub, Finset.sum_union hdisj_sd]
            exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => hf _))
        _ ≤ ∑ x ∈ g k, f x + ∑ m ∈ s, ∑ x ∈ g m, f x := add_le_add le_rfl ih
  have hsum_split : ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass ≤
      ∑ k ∈ Finset.range K₀, ∑ j ∈ B k, (pan_sieve N ε τ j).totalMass := by
    calc ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass
        ≤ ∑ j ∈ (Finset.range K₀).biUnion B, (pan_sieve N ε τ j).totalMass :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun j _ _ => by
            change 0 ≤ ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n
            exact Finset.sum_nonneg fun n _ => pan_seq_nonneg _ _ _ _ _)
      _ ≤ ∑ k ∈ Finset.range K₀, ∑ j ∈ B k, (pan_sieve N ε τ j).totalMass :=
          hsum_biUnion (Finset.range K₀) B (fun j => (pan_sieve N ε τ j).totalMass) (fun j => by
            change 0 ≤ ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n
            exact Finset.sum_nonneg fun n _ => pan_seq_nonneg _ _ _ _ _)
  have hblock : ∀ k ∈ Finset.range K₀,
      ∑ j ∈ B k, (pan_sieve N ε τ j).totalMass ≤
        ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
          (N : ℝ) / Real.log (N : ℝ)) *
          ((h / (t k * (1 - t (k + 1)))) + err_M) := by
    intro k hk
    have hk_lt : k < K₀ := Finset.mem_range.mp hk
    have htk1_le : t (k + 1) ≤ 1 / 2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hk_lt
      dsimp [t]
      calc τ + ((k + 1 : ℕ) : ℝ) * h ≤ τ + (K₀ : ℝ) * h :=
            by exact add_le_add (le_refl τ) (mul_le_mul_of_nonneg_right this hh_pos.le)
        _ = 1 / 2 := htK_eq
    have htk_ge : τ ≤ t k := by
      dsimp [t]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
    have h1tk1_ge : 1 / 2 ≤ 1 - t (k + 1) := by linarith
    have hj_term : ∀ j ∈ B k, (pan_sieve N ε τ j).totalMass ≤
        ((1 + 1 / 2000) / (1 - 1 / 2000) * ε * (N : ℝ) / ((1 - t (k + 1)) * Real.log (N : ℝ))) *
          ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
            (1 + pan_delta N) / (r : ℝ) := by
      intro j hj
      have hjB := Finset.mem_filter.mp hj
      have hj_range := hjB.1
      have hL1_ub : ((pan_L N ε τ j + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (t (k + 1)) := hjB.2.2
      have hL1_pos : (0 : ℝ) < ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
        have : 0 < (N : ℝ) ^ (t k) := Real.rpow_pos_of_pos hNpos _
        linarith [hjB.2.1]
      have hM_lb : (ε / 2) * (N : ℝ) ^ (1 - t (k + 1)) ≤ (pan_M N ε τ j : ℝ) := by
        have h1 : ε * (N : ℝ) / (N : ℝ) ^ (t (k + 1)) ≤
            ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hL1_pos hL1_ub
        have h2 : ε * (N : ℝ) / (N : ℝ) ^ (t (k + 1)) = ε * (N : ℝ) ^ (1 - t (k + 1)) := by
          rw [mul_div_assoc]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_sub hNpos]
        have h3 : (2 : ℝ) ≤ ε * (N : ℝ) ^ (1 - t (k + 1)) := by
          have hpow1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - t (k + 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
          have h4 : 4 / ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := le_trans (le_max_right _ _) hpow_big.1
          calc (2 : ℝ) ≤ 4 := by norm_num
            _ = ε * (4 / ε) := by field_simp [hε0.ne']
            _ ≤ ε * (N : ℝ) ^ (1 - t (k + 1)) := mul_le_mul_of_nonneg_left (h4.trans hpow1) hε0.le
        have hfl := Nat.sub_one_lt_floor (ε * (N : ℝ) / ((pan_L N ε τ j : ℝ) + 1))
        have hcast : ((pan_L N ε τ j + 1 : ℕ) : ℝ) = (pan_L N ε τ j : ℝ) + 1 := by push_cast; ring
        rw [← hcast] at hfl
        change (pan_M N ε τ j : ℝ) ≥ _
        unfold pan_M
        rw [← hcast]
        linarith
      have hM_Ypnt : Y_pnt ≤ (pan_M N ε τ j : ℝ) := by
        have hpow1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - t (k + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
        have h4 : 2 * Y_pnt / ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := le_trans (le_max_left _ _) hpow_big.1
        calc Y_pnt = (ε / 2) * (2 * Y_pnt / ε) := by field_simp [hε0.ne']
          _ ≤ (ε / 2) * (N : ℝ) ^ (1 - t (k + 1)) :=
              mul_le_mul_of_nonneg_left (h4.trans hpow1) (by positivity)
          _ ≤ (pan_M N ε τ j : ℝ) := hM_lb
      have hlogM_lb : (1 - 1 / 2000) * ((1 - t (k + 1)) * Real.log (N : ℝ)) ≤
          Real.log (pan_M N ε τ j : ℝ) := by
        have h1 : Real.log ((ε / 2) * (N : ℝ) ^ (1 - t (k + 1))) ≤ Real.log (pan_M N ε τ j : ℝ) :=
          Real.log_le_log (by positivity) hM_lb
        have h2 : Real.log ((ε / 2) * (N : ℝ) ^ (1 - t (k + 1))) =
            Real.log (ε / 2) + (1 - t (k + 1)) * Real.log (N : ℝ) := by
          rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hNpos _).ne', Real.log_rpow hNpos]
        have h3 : -Real.log (ε / 2) ≤ (1 / 2000) * ((1 - t (k + 1)) * Real.log (N : ℝ)) := by
          calc -Real.log (ε / 2) ≤ Real.log (N : ℝ) / 4000 := hlogε
            _ = (1 / 2000) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) := by ring
            _ ≤ (1 / 2000) * ((1 - t (k + 1)) * Real.log (N : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1tk1_ge hℓpos.le) (by norm_num)
        linarith
      have hlogM_pos : 0 < Real.log (pan_M N ε τ j : ℝ) :=
        Real.log_pos (by linarith [hM_Ypnt, hYpnt4])
      have hpiM : (((Finset.Icc 1 (pan_M N ε τ j)).filter Nat.Prime).card : ℝ) ≤
          (1 + 1 / 2000) / (1 - 1 / 2000) *
            (ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ)) /
              ((1 - t (k + 1)) * Real.log (N : ℝ)) := by
        have hpn := hPNT (pan_M N ε τ j : ℝ) hM_Ypnt
        rw [Nat.floor_natCast] at hpn
        have hMle : (pan_M N ε τ j : ℝ) ≤ ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
          unfold pan_M
          have h := Nat.floor_le (div_nonneg (mul_nonneg hε0.le hNpos.le) hL1_pos.le)
          simpa [Nat.cast_add, Nat.cast_one] using h
        have hden : 0 < (1 - 1 / 2000 : ℝ) * ((1 - t (k + 1)) * Real.log (N : ℝ)) :=
          mul_pos (by norm_num) (mul_pos (by linarith) hℓpos)
        calc (((Finset.Icc 1 (pan_M N ε τ j)).filter Nat.Prime).card : ℝ)
            ≤ (1 + 1 / 2000) * (pan_M N ε τ j : ℝ) / Real.log (pan_M N ε τ j : ℝ) := hpn
          _ ≤ (1 + 1 / 2000) * (ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ)) /
                ((1 - 1 / 2000) * ((1 - t (k + 1)) * Real.log (N : ℝ))) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hMle (by norm_num))
                hden hlogM_lb
          _ = (1 + 1 / 2000) / (1 - 1 / 2000) *
                (ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ)) /
                  ((1 - t (k + 1)) * Real.log (N : ℝ)) := by
              have h1tk1_ne : 1 - t (k + 1) ≠ 0 := by linarith
              field_simp [hL1_pos.ne', h1tk1_ne, hℓpos.ne']
      have hα_sum : ∑ m ∈ Finset.Icc 1 (pan_M N ε τ j), pan_alpha N ε τ j m ≤
          (((Finset.Icc 1 (pan_M N ε τ j)).filter Nat.Prime).card : ℝ) := by
        calc ∑ m ∈ Finset.Icc 1 (pan_M N ε τ j), pan_alpha N ε τ j m
            ≤ ∑ m ∈ Finset.Icc 1 (pan_M N ε τ j), (if m.Prime then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun m _ => ?_
              by_cases hm : m.Prime
              · simp [pan_alpha, hm]; split_ifs <;> norm_num
              · simp [pan_alpha, hm]
          _ = (((Finset.Icc 1 (pan_M N ε τ j)).filter Nat.Prime).card : ℝ) := by
              rw [Finset.sum_boole, Finset.card_filter]
      have hβ_sum : ∑ r ∈ Finset.Icc 1 (pan_U N ε τ j), pan_beta N ε τ j r ≤
          ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
            ((pan_L N ε τ j + 1 : ℕ) : ℝ) * ((1 + pan_delta N) / (r : ℝ)) := by
        have h1 : ∑ r ∈ Finset.Icc 1 (pan_U N ε τ j), pan_beta N ε τ j r =
            (((Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime).card : ℝ) := by
          have hfilt : (Finset.Icc 1 (pan_U N ε τ j)).filter
              (fun r => r.Prime ∧ pan_L N ε τ j + 1 ≤ r) =
              (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime := by
            ext r; simp only [Finset.mem_filter, Finset.mem_Icc]
            by_cases hrp : r.Prime <;> simp [hrp] <;> omega
          have hsum_eq : ∑ r ∈ Finset.Icc 1 (pan_U N ε τ j), pan_beta N ε τ j r =
              ∑ r ∈ (Finset.Icc 1 (pan_U N ε τ j)).filter
                (fun r => r.Prime ∧ pan_L N ε τ j + 1 ≤ r), (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrU := (Finset.mem_Icc.mp hr).2
            unfold pan_beta Taske724d7d203de1af512de02c5_primeInd
            by_cases hrp : r.Prime <;> by_cases hL : pan_L N ε τ j + 1 ≤ r <;>
              simp [hrp, hL, hrU]
          rw [hsum_eq, hfilt]
          simp
        rw [h1]
        conv_lhs => rw [← mul_one (((Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime).card : ℝ),
          ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_mem := Finset.mem_filter.mp hr
        have hrU : (r : ℝ) ≤ (pan_U N ε τ j : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hr_mem.1).2
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_mem.2.pos
        have hUle := pan_U_le_L_mul (ε := ε) (τ := τ) hN1 hδpos.le j
        rw [show ((pan_L N ε τ j + 1 : ℕ) : ℝ) * ((1 + pan_delta N) / (r : ℝ)) =
            ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + pan_delta N) / (r : ℝ) by ring]
        exact (le_div_iff₀ hrpos).mpr (by linarith [hrU, hUle])
      have htot_eq : (pan_sieve N ε τ j).totalMass =
          (∑ m ∈ Finset.Icc 1 (pan_M N ε τ j), pan_alpha N ε τ j m) *
            (∑ r ∈ Finset.Icc 1 (pan_U N ε τ j), pan_beta N ε τ j r) := by
        change ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n = _
        rw [pan_sum_seq_eq, Finset.sum_product, ← Finset.sum_mul_sum]
      rw [htot_eq]
      have hα_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (pan_M N ε τ j), pan_alpha N ε τ j m :=
        Finset.sum_nonneg fun m _ => pan_alpha_nonneg _ _ _ _ _
      have hβ_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (pan_U N ε τ j), pan_beta N ε τ j r :=
        Finset.sum_nonneg fun r _ => pan_beta_nonneg _ _ _ _ _
      calc (∑ m ∈ Finset.Icc 1 (pan_M N ε τ j), pan_alpha N ε τ j m) *
            (∑ r ∈ Finset.Icc 1 (pan_U N ε τ j), pan_beta N ε τ j r)
          ≤ ((1 + 1 / 2000) / (1 - 1 / 2000) * (ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ)) /
                ((1 - t (k + 1)) * Real.log (N : ℝ))) *
              ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
                ((pan_L N ε τ j + 1 : ℕ) : ℝ) * ((1 + pan_delta N) / (r : ℝ)) :=
            mul_le_mul (hα_sum.trans hpiM) hβ_sum hβ_nn (by positivity)
        _ = ((1 + 1 / 2000) / (1 - 1 / 2000) * (ε * (N : ℝ) / ((pan_L N ε τ j + 1 : ℕ) : ℝ)) /
                ((1 - t (k + 1)) * Real.log (N : ℝ))) *
              (((pan_L N ε τ j + 1 : ℕ) : ℝ) *
                ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
                  (1 + pan_delta N) / (r : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = ((1 + 1 / 2000) / (1 - 1 / 2000) * ε * (N : ℝ) / ((1 - t (k + 1)) * Real.log (N : ℝ))) *
              ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
                (1 + pan_delta N) / (r : ℝ) := by
            rw [← mul_assoc]
            congr 1
            field_simp [hL1_pos.ne']
    have hdisj : Set.PairwiseDisjoint (B k : Set ℕ)
        (fun j => (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime) := by
      intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      have hr₁' := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
      have hr₂' := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
      have hL_mono : Monotone (pan_L N ε τ) := by
        intro a b hab
        unfold pan_L
        have h1 : pan_Rlo N τ * (1 + pan_delta N) ^ a ≤ pan_Rlo N τ * (1 + pan_delta N) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hab)
            (Real.rpow_nonneg hNpos.le _)
        exact Nat.sub_le_sub_right (Nat.ceil_mono h1) 1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hU_lt : pan_U N ε τ j₁ < pan_L N ε τ j₂ + 1 := by
          unfold pan_U
          have := hL_mono (by omega : j₁ + 1 ≤ j₂)
          omega
        omega
      · have hU_lt : pan_U N ε τ j₂ < pan_L N ε τ j₁ + 1 := by
          unfold pan_U
          have := hL_mono (by omega : j₂ + 1 ≤ j₁)
          omega
        omega
    let lo_k : ℕ := ⌈(N : ℝ) ^ (t k)⌉₊ - 1
    let hi_k : ℕ := ⌊(N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N)⌋₊
    have hlo_k_ge2 : 2 ≤ lo_k := by
      have h1 : (10 : ℝ) ≤ (N : ℝ) ^ (t k) := by
        have hpow : (N : ℝ) ^ τ ≤ (N : ℝ) ^ (t k) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) htk_ge
        linarith [hpow_big.2]
      have h2 : 10 ≤ ⌈(N : ℝ) ^ (t k)⌉₊ := by
        calc 10 = ⌈((10 : ℕ) : ℝ)⌉₊ := (Nat.ceil_natCast 10).symm
          _ ≤ ⌈(N : ℝ) ^ (t k)⌉₊ := Nat.ceil_mono (by simpa using h1)
      change 2 ≤ ⌈(N : ℝ) ^ (t k)⌉₊ - 1
      omega
    have hhi_k_ge : lo_k ≤ hi_k := by
      have h1 : (N : ℝ) ^ (t k) ≤ (N : ℝ) ^ (t (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by dsimp [t]; push_cast; linarith)
      have h2 : (N : ℝ) ^ (t k) ≤ (N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N) := by
        calc (N : ℝ) ^ (t k) ≤ (N : ℝ) ^ (t (k + 1)) := h1
          _ = (N : ℝ) ^ (t (k + 1)) * 1 := (mul_one _).symm
          _ ≤ (N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hNpos.le _)
      have h3 : ⌈(N : ℝ) ^ (t k)⌉₊ - 1 ≤ ⌊(N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N)⌋₊ := by
        have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hNpos.le (t k))
        have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N))
        have hlt : ((⌈(N : ℝ) ^ (t k)⌉₊ - 1 : ℕ) : ℝ) <
            ((⌊(N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N)⌋₊ + 1 : ℕ) : ℝ) := by
          have := pan_ceil_sub_one_le (Real.rpow_nonneg hNpos.le (t k))
          push_cast; linarith
        have : ⌈(N : ℝ) ^ (t k)⌉₊ - 1 < ⌊(N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N)⌋₊ + 1 := by
          exact_mod_cast hlt
        omega
      exact h3
    have hsub_union : (B k).biUnion
        (fun j => (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime) ⊆
        (Finset.Ioc lo_k hi_k).filter Nat.Prime := by
      intro r hr
      rw [Finset.mem_biUnion] at hr
      rcases hr with ⟨j, hjB, hrj⟩
      have hrj_mem := Finset.mem_filter.mp hrj
      have hrIcc := Finset.mem_Icc.mp hrj_mem.1
      have hj_bounds := (Finset.mem_filter.mp hjB).2
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, hrj_mem.2⟩
      · have h1 : ⌈(N : ℝ) ^ (t k)⌉₊ ≤ pan_L N ε τ j + 1 := Nat.ceil_le.mpr hj_bounds.1
        have h2 : 1 ≤ ⌈(N : ℝ) ^ (t k)⌉₊ := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hNpos _)
        omega
      · apply Nat.le_floor
        have h1 : (r : ℝ) ≤ (pan_U N ε τ j : ℝ) := by exact_mod_cast hrIcc.2
        have h2 : (pan_U N ε τ j : ℝ) ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + pan_delta N) :=
          pan_U_le_L_mul hN1 hδpos.le j
        have h3 : ((pan_L N ε τ j + 1 : ℕ) : ℝ) * (1 + pan_delta N) ≤
            (N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N) :=
          mul_le_mul_of_nonneg_right hj_bounds.2 (by linarith)
        linarith
    have hrecip_sum : ∑ j ∈ B k,
          ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
            (1 + pan_delta N) / (r : ℝ) ≤
        (1 + 1 / 2000) * (h / t k + err_M * (1 - t (k + 1))) := by
      have hsum1 : (∑ j ∈ B k,
            ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
              (1 : ℝ) / (r : ℝ)) ≤
          ∑ r ∈ (Finset.Ioc lo_k hi_k).filter Nat.Prime, (1 : ℝ) / (r : ℝ) := by
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun r _ _ => by positivity)
      have hmert : ∑ r ∈ (Finset.Ioc lo_k hi_k).filter Nat.Prime, (1 : ℝ) / (r : ℝ) ≤
          h / t k + err_M * (1 - t (k + 1)) := by
        have hsplit_m : GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo hi_k =
            GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo lo_k ∪
              (Finset.Ioc lo_k hi_k).filter Nat.Prime := by
          ext p
          simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
            Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
          by_cases hp : p.Prime
          · simp only [hp, true_and, and_true, iff_true]; omega
          · simp [hp]
        have hdisj_m : Disjoint
            (GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo lo_k)
            ((Finset.Ioc lo_k hi_k).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo] at hp1
          rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
          omega
        have hsub_eq : ∑ r ∈ (Finset.Ioc lo_k hi_k).filter Nat.Prime, (1 : ℝ) / (r : ℝ) =
            GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum hi_k -
              GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum lo_k := by
          unfold GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
          rw [hsplit_m, Finset.sum_union hdisj_m]
          ring
        rw [hsub_eq]
        have hM1 := hMert hi_k (le_trans hlo_k_ge2 hhi_k_ge)
        have hM2 := hMert lo_k hlo_k_ge2
        have hdiff : GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum hi_k -
              GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum lo_k ≤
            Real.log (Real.log (hi_k : ℝ)) - Real.log (Real.log (lo_k : ℝ)) +
              2 * c_M / Real.log (lo_k : ℝ) := by
          have ha := (abs_le.mp hM1).2
          have hb := (abs_le.mp hM2).1
          have hlog_lo_pos : 0 < Real.log (lo_k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < lo_k))
          have hlog_mono : Real.log (lo_k : ℝ) ≤ Real.log (hi_k : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hhi_k_ge)
          have hinv : c_M / Real.log (hi_k : ℝ) ≤ c_M / Real.log (lo_k : ℝ) :=
            div_le_div_of_nonneg_left hc_M.le hlog_lo_pos hlog_mono
          have hinv2 : c_M / Real.log (hi_k : ℝ) + c_M / Real.log (lo_k : ℝ) ≤
              2 * c_M / Real.log (lo_k : ℝ) := by
            rw [mul_div_assoc, two_mul]; linarith [hinv]
          linarith
        have hlo_real : (N : ℝ) ^ (t k) / 2 ≤ (lo_k : ℝ) := by
          have h1 : (10 : ℝ) ≤ (N : ℝ) ^ (t k) := by
            have hpow : (N : ℝ) ^ τ ≤ (N : ℝ) ^ (t k) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) htk_ge
            linarith [hpow_big.2]
          have h2 : (N : ℝ) ^ (t k) - 1 ≤ (lo_k : ℝ) := by
            change (N : ℝ) ^ (t k) - 1 ≤ ((⌈(N : ℝ) ^ (t k)⌉₊ - 1 : ℕ) : ℝ)
            have hceil1 : 1 ≤ ⌈(N : ℝ) ^ (t k)⌉₊ := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hNpos _)
            rw [Nat.cast_sub hceil1, Nat.cast_one]
            linarith [Nat.le_ceil ((N : ℝ) ^ (t k))]
          linarith
        have hlog_lo_lb : t k * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (lo_k : ℝ) := by
          have h1 : Real.log ((N : ℝ) ^ (t k) / 2) ≤ Real.log (lo_k : ℝ) :=
            Real.log_le_log (div_pos (Real.rpow_pos_of_pos hNpos _) (by norm_num)) hlo_real
          rw [Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (by norm_num), Real.log_rpow hNpos] at h1
          exact h1
        have hlog_lo_half : (τ / 2) * Real.log (N : ℝ) ≤ Real.log (lo_k : ℝ) := by
          have hbig : 4 * Real.log 2 / (τ * err_M) + 2 ≤ Real.log (N : ℝ) := hlog_split.1
          have hlog2 : Real.log 2 ≤ (τ / 2) * Real.log (N : ℝ) := by
            have hlt : Real.log 2 ≤ Real.log (N : ℝ) * τ / 4 := by
              have hbig0 : 4 * Real.log 2 / (τ * err_M) ≤ Real.log (N : ℝ) := by linarith [hbig]
              have hmul : 4 * Real.log 2 ≤ Real.log (N : ℝ) * (τ * err_M) :=
                (div_le_iff₀ (by positivity : 0 < τ * err_M)).mp hbig0
              have herr1 : err_M ≤ 1 := by
                dsimp [err_M]
                rw [hK₀]
                have hlg := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < (1 - τ) / τ)
                have hrat : (1 - τ) / τ ≤ 7 / 2 := by
                  rw [div_le_iff₀ (by linarith)]; linarith
                linarith
              have hmul2 : Real.log (N : ℝ) * (τ * err_M) ≤ Real.log (N : ℝ) * (τ * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr1 (by linarith)) hℓpos.le
              linarith
            have hlt2 : Real.log 2 ≤ (τ / 4) * Real.log (N : ℝ) := by
              linarith [hlt, show Real.log (N : ℝ) * τ / 4 = (τ / 4) * Real.log (N : ℝ) by ring]
            have h0 : (0 : ℝ) ≤ (τ / 4) * Real.log (N : ℝ) := by positivity
            linarith
          have htk_mul : τ * Real.log (N : ℝ) ≤ t k * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right htk_ge hℓpos.le
          linarith
        have hhi_real : (hi_k : ℝ) ≤ (N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N) :=
          Nat.floor_le (by positivity)
        have hlog_hi_ub : Real.log (hi_k : ℝ) ≤ t (k + 1) * Real.log (N : ℝ) + pan_delta N := by
          have hhipos : (0 : ℝ) < (hi_k : ℝ) := by exact_mod_cast (by omega : 0 < hi_k)
          have h1 : Real.log (hi_k : ℝ) ≤ Real.log ((N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N)) :=
            Real.log_le_log hhipos hhi_real
          have h2 : Real.log ((N : ℝ) ^ (t (k + 1)) * (1 + pan_delta N)) =
              t (k + 1) * Real.log (N : ℝ) + Real.log (1 + pan_delta N) := by
            rw [Real.log_mul (Real.rpow_pos_of_pos hNpos _).ne' (by linarith), Real.log_rpow hNpos]
          have h3 : Real.log (1 + pan_delta N) ≤ pan_delta N := by
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + pan_delta N)]
          linarith
        have hlog_lo_pos : 0 < Real.log (lo_k : ℝ) := by
          have : 0 < (τ / 2) * Real.log (N : ℝ) := by positivity
          linarith
        have hlog_hi_pos : 0 < Real.log (hi_k : ℝ) :=
          lt_of_lt_of_le hlog_lo_pos (Real.log_le_log (by positivity) (by exact_mod_cast hhi_k_ge))
        have hlog_ratio : Real.log (Real.log (hi_k : ℝ)) - Real.log (Real.log (lo_k : ℝ)) ≤
            h / t k + (2 * Real.log 2 + 1) / (τ / 2 * Real.log (N : ℝ)) := by
          rw [← Real.log_div hlog_hi_pos.ne' hlog_lo_pos.ne']
          have hdiv_ub : Real.log (hi_k : ℝ) / Real.log (lo_k : ℝ) ≤
              t (k + 1) / t k + (2 * Real.log 2 + 1) / ((τ / 2) * Real.log (N : ℝ)) := by
            have htk_pos : 0 < t k := by linarith
            have htk1_nn : 0 ≤ t (k + 1) := by dsimp [t]; positivity
            have hnum : Real.log (hi_k : ℝ) ≤ t (k + 1) * Real.log (N : ℝ) + 1 := by linarith
            calc Real.log (hi_k : ℝ) / Real.log (lo_k : ℝ)
                ≤ (t (k + 1) * Real.log (N : ℝ) + 1) / Real.log (lo_k : ℝ) :=
                  div_le_div_of_nonneg_right hnum hlog_lo_pos.le
              _ = t (k + 1) / t k + (t k * Real.log (hi_k : ℝ) * 0 + (t k * 1 + t (k + 1) * (t k * Real.log (N : ℝ) - Real.log (lo_k : ℝ)))) / (t k * Real.log (lo_k : ℝ)) := by
                  field_simp [htk_pos.ne', hlog_lo_pos.ne']; ring
              _ ≤ t (k + 1) / t k + (t k * 1 + t (k + 1) * Real.log 2) / (t k * Real.log (lo_k : ℝ)) := by
                  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
                  have h1 : t k * Real.log (N : ℝ) - Real.log (lo_k : ℝ) ≤ Real.log 2 := by linarith [hlog_lo_lb]
                  have h2 : t (k + 1) * (t k * Real.log (N : ℝ) - Real.log (lo_k : ℝ)) ≤ t (k + 1) * Real.log 2 :=
                    mul_le_mul_of_nonneg_left h1 htk1_nn
                  linarith
              _ ≤ t (k + 1) / t k + (2 * Real.log 2 + 1) / ((τ / 2) * Real.log (N : ℝ)) := by
                  refine add_le_add le_rfl ?_
                  have hnum2 : t k * 1 + t (k + 1) * Real.log 2 ≤ t k * (2 * Real.log 2 + 1) := by
                    have htk1_le_2tk : t (k + 1) ≤ 2 * t k := by
                      have : h ≤ τ := by linarith
                      dsimp [t]; push_cast; linarith
                    have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
                    have hmul2 : t (k + 1) * Real.log 2 ≤ (2 * t k) * Real.log 2 :=
                      mul_le_mul_of_nonneg_right htk1_le_2tk hlog2pos
                    linarith
                  calc (t k * 1 + t (k + 1) * Real.log 2) / (t k * Real.log (lo_k : ℝ))
                      ≤ (t k * (2 * Real.log 2 + 1)) / (t k * Real.log (lo_k : ℝ)) :=
                        div_le_div_of_nonneg_right hnum2 (by positivity)
                    _ = (2 * Real.log 2 + 1) / Real.log (lo_k : ℝ) := by field_simp [htk_pos.ne']
                    _ ≤ (2 * Real.log 2 + 1) / ((τ / 2) * Real.log (N : ℝ)) :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_lo_half
          have hlog_add : Real.log (Real.log (hi_k : ℝ) / Real.log (lo_k : ℝ)) ≤
              Real.log (t (k + 1) / t k + (2 * Real.log 2 + 1) / ((τ / 2) * Real.log (N : ℝ))) :=
            Real.log_le_log (div_pos hlog_hi_pos hlog_lo_pos) hdiv_ub
          have hlog_lin : Real.log (t (k + 1) / t k + (2 * Real.log 2 + 1) / ((τ / 2) * Real.log (N : ℝ))) ≤
              t (k + 1) / t k + (2 * Real.log 2 + 1) / ((τ / 2) * Real.log (N : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have htk_eq : t (k + 1) / t k - 1 = h / t k := by
            have htk_pos : 0 < t k := by linarith
            dsimp [t]; push_cast; field_simp [htk_pos.ne']; ring
          linarith
        have herr_sum : (2 * Real.log 2 + 1) / (τ / 2 * Real.log (N : ℝ)) + 2 * c_M / Real.log (lo_k : ℝ) ≤
            err_M * (1 - t (k + 1)) := by
          have h1 : (2 * Real.log 2 + 1) / (τ / 2 * Real.log (N : ℝ)) ≤ err_M / 4 := by
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hbig : 32 / (τ * err_M) ≤ Real.log (N : ℝ) := hlog_split.2.2.1
            have hmul := (div_le_iff₀ (by positivity : 0 < τ * err_M)).mp hbig
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (2 * Real.log 2 + 1) * 4 ≤ 12 := by linarith
            have hmul' : 32 ≤ 2 * (err_M * (τ / 2 * Real.log (N : ℝ))) := by
              linarith [hmul, show Real.log (N : ℝ) * (τ * err_M) =
                2 * (err_M * (τ / 2 * Real.log (N : ℝ))) by ring]
            linarith
          have h2 : 2 * c_M / Real.log (lo_k : ℝ) ≤ err_M / 4 := by
            have hbig : 16 * c_M / (τ * err_M) + 2 ≤ Real.log (N : ℝ) := hlog_split.2.1
            have hbig' : 16 * c_M / err_M ≤ τ * Real.log (N : ℝ) := by
              have h0 : 16 * c_M / (τ * err_M) ≤ Real.log (N : ℝ) := by linarith [hbig]
              have h1 := (div_le_iff₀ (by positivity : 0 < τ * err_M)).mp h0
              rw [div_le_iff₀ herr_M_pos]
              linarith
            calc 2 * c_M / Real.log (lo_k : ℝ)
                ≤ 2 * c_M / ((τ / 2) * Real.log (N : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_lo_half
              _ = 4 * c_M / (τ * Real.log (N : ℝ)) := by ring
              _ ≤ err_M / 4 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                  have h1 := (div_le_iff₀ herr_M_pos).mp hbig'
                  linarith
          calc (2 * Real.log 2 + 1) / (τ / 2 * Real.log (N : ℝ)) + 2 * c_M / Real.log (lo_k : ℝ)
              ≤ err_M / 4 + err_M / 4 := add_le_add h1 h2
            _ = err_M * (1 / 2) := by ring
            _ ≤ err_M * (1 - t (k + 1)) := mul_le_mul_of_nonneg_left h1tk1_ge herr_M_pos.le
        linarith
      calc ∑ j ∈ B k,
            ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
              (1 + pan_delta N) / (r : ℝ)
          = (1 + pan_delta N) * ∑ j ∈ B k,
              ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
                (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ (1 + 1 / 2000) * (h / t k + err_M * (1 - t (k + 1))) :=
            mul_le_mul (by linarith) (hsum1.trans hmert) (Finset.sum_nonneg fun j _ =>
              Finset.sum_nonneg fun r _ => by positivity) (by norm_num)
    have hsum_step : ∑ j ∈ B k, (pan_sieve N ε τ j).totalMass ≤
        ((1 + 1 / 2000) / (1 - 1 / 2000) * ε * (N : ℝ) / ((1 - t (k + 1)) * Real.log (N : ℝ))) *
          ((1 + 1 / 2000) * (h / t k + err_M * (1 - t (k + 1)))) := by
      calc ∑ j ∈ B k, (pan_sieve N ε τ j).totalMass
          ≤ ∑ j ∈ B k,
              ((1 + 1 / 2000) / (1 - 1 / 2000) * ε * (N : ℝ) / ((1 - t (k + 1)) * Real.log (N : ℝ))) *
                ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
                  (1 + pan_delta N) / (r : ℝ) := Finset.sum_le_sum hj_term
        _ = ((1 + 1 / 2000) / (1 - 1 / 2000) * ε * (N : ℝ) / ((1 - t (k + 1)) * Real.log (N : ℝ))) *
              ∑ j ∈ B k,
                ∑ r ∈ (Finset.Icc (pan_L N ε τ j + 1) (pan_U N ε τ j)).filter Nat.Prime,
                  (1 + pan_delta N) / (r : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hrecip_sum (by positivity)
    have hrew : ((1 + 1 / 2000) / (1 - 1 / 2000) * ε * (N : ℝ) / ((1 - t (k + 1)) * Real.log (N : ℝ))) *
          ((1 + 1 / 2000) * (h / t k + err_M * (1 - t (k + 1)))) ≤
        ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
          (N : ℝ) / Real.log (N : ℝ)) *
          ((h / (t k * (1 - t (k + 1)))) + err_M) := by
      have h1tk1_ne : 1 - t (k + 1) ≠ 0 := by linarith
      have hle1 : (1 : ℝ) ≤ 1 + 1 / 2000 := by norm_num
      calc ((1 + 1 / 2000) / (1 - 1 / 2000) * ε * (N : ℝ) / ((1 - t (k + 1)) * Real.log (N : ℝ))) *
            ((1 + 1 / 2000) * (h / t k + err_M * (1 - t (k + 1))))
          = ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * ε * (N : ℝ) / Real.log (N : ℝ)) *
              ((h / (t k * (1 - t (k + 1)))) + err_M) := by
            field_simp [h1tk1_ne, hℓpos.ne']
        _ ≤ ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
              (N : ℝ) / Real.log (N : ℝ)) *
              ((h / (t k * (1 - t (k + 1)))) + err_M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by
              have : 0 < t k := by linarith
              positivity)
            have hbase : 0 ≤ (1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * ε * (N : ℝ) / Real.log (N : ℝ) := by
              positivity
            calc (1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * ε * (N : ℝ) / Real.log (N : ℝ)
                = ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * ε * (N : ℝ) / Real.log (N : ℝ)) * 1 :=
                  (mul_one _).symm
              _ ≤ ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * ε * (N : ℝ) / Real.log (N : ℝ)) *
                    (1 + 1 / 2000) := mul_le_mul_of_nonneg_left hle1 hbase
              _ = (1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
                    (N : ℝ) / Real.log (N : ℝ) := by ring
    exact hsum_step.trans hrew
  have htel : ∑ k ∈ Finset.range K₀, (h / (t k * (1 - t (k + 1))) + err_M) ≤
      (1 + 1 / 2000 + 1 / 2000) * Real.log ((1 - τ) / τ) := by
    have hstep : ∀ k ∈ Finset.range K₀, h / (t k * (1 - t (k + 1))) ≤
        (1 + 1 / 2000) * (Real.log (t (k + 1) / (1 - t (k + 1))) - Real.log (t k / (1 - t k))) := by
      intro k hk
      have hk_lt : k < K₀ := Finset.mem_range.mp hk
      have htk_ge : τ ≤ t k := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
      have htk1_eq : t (k + 1) = t k + h := by dsimp [t]; push_cast; ring
      have htk1_le : t (k + 1) ≤ 1 / 2 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hk_lt
        dsimp [t]
        calc τ + ((k + 1 : ℕ) : ℝ) * h ≤ τ + (K₀ : ℝ) * h :=
              by exact add_le_add (le_refl τ) (mul_le_mul_of_nonneg_right this hh_pos.le)
          _ = 1 / 2 := htK_eq
      have hts := pan_telescope_step (by linarith : 0 < τ) htk_ge htk1_eq htk1_le hh_pos.le
      have hlog_nn : 0 ≤ Real.log (t (k + 1) / (1 - t (k + 1))) - Real.log (t k / (1 - t k)) := by
        have htk_pos : 0 < t k := by linarith
        have htk1_pos : 0 < t (k + 1) := by linarith
        have h1tk_pos : 0 < 1 - t k := by linarith
        have h1tk1_pos : 0 < 1 - t (k + 1) := by linarith
        have hlt : t k / (1 - t k) ≤ t (k + 1) / (1 - t (k + 1)) := by
          rw [div_le_div_iff₀ h1tk_pos h1tk1_pos, htk1_eq]
          have hid : t k * (1 - (t k + h)) + h = (t k + h) * (1 - t k) := by ring
          linarith [hh_pos]
        linarith [Real.log_le_log (div_pos htk_pos h1tk_pos) hlt]
      exact hts.trans (mul_le_mul_of_nonneg_right hfac_ub hlog_nn)
    calc ∑ k ∈ Finset.range K₀, (h / (t k * (1 - t (k + 1))) + err_M)
        = (∑ k ∈ Finset.range K₀, h / (t k * (1 - t (k + 1)))) + (K₀ : ℝ) * err_M := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (∑ k ∈ Finset.range K₀, (1 + 1 / 2000) *
            (Real.log (t (k + 1) / (1 - t (k + 1))) - Real.log (t k / (1 - t k)))) +
            (K₀ : ℝ) * err_M := add_le_add (Finset.sum_le_sum fun k hk => hstep k hk) le_rfl
      _ = (1 + 1 / 2000) * (Real.log (t K₀ / (1 - t K₀)) - Real.log (t 0 / (1 - t 0))) +
            (K₀ : ℝ) * err_M := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => Real.log (t k / (1 - t k)))]
      _ = (1 + 1 / 2000) * Real.log ((1 - τ) / τ) + 1 / 2000 * Real.log ((1 - τ) / τ) := by
          rw [ht0_eq, htK_eq]
          have h0 : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by
            have : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
            rw [this, Real.log_one]
          have h1 : -Real.log (τ / (1 - τ)) = Real.log ((1 - τ) / τ) := by
            rw [← Real.log_inv, inv_div]
          have h2 : (K₀ : ℝ) * err_M = 1 / 2000 * Real.log ((1 - τ) / τ) := by
            dsimp [err_M]
            have hK0_ne : (K₀ : ℝ) ≠ 0 := by rw [hK₀]; norm_num
            field_simp [hK0_ne]
          rw [h0, zero_sub, h1, h2]
      _ = (1 + 1 / 2000 + 1 / 2000) * Real.log ((1 - τ) / τ) := by ring
  calc ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass
      ≤ ∑ k ∈ Finset.range K₀, ∑ j ∈ B k, (pan_sieve N ε τ j).totalMass := hsum_split
    _ ≤ ∑ k ∈ Finset.range K₀,
          ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
            (N : ℝ) / Real.log (N : ℝ)) *
            ((h / (t k * (1 - t (k + 1)))) + err_M) := Finset.sum_le_sum hblock
    _ = ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
          (N : ℝ) / Real.log (N : ℝ)) *
          ∑ k ∈ Finset.range K₀, (h / (t k * (1 - t (k + 1))) + err_M) := by rw [← Finset.mul_sum]
    _ ≤ ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
          (N : ℝ) / Real.log (N : ℝ)) *
          ((1 + 1 / 2000 + 1 / 2000) * Real.log ((1 - τ) / τ)) :=
        mul_le_mul_of_nonneg_left htel (by positivity)
    _ ≤ (1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ) := by
        have hconst : ((1 + 1 / 2000 : ℝ) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) *
            (1 + 1 / 2000 + 1 / 2000)) ≤ 1 + 1 / 50 := by norm_num
        have hbase : 0 ≤ ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ) := by positivity
        calc ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) * ε *
              (N : ℝ) / Real.log (N : ℝ)) *
              ((1 + 1 / 2000 + 1 / 2000) * Real.log ((1 - τ) / τ))
            = ((1 + 1 / 2000) / (1 - 1 / 2000) * (1 + 1 / 2000) * (1 + 1 / 2000) *
                (1 + 1 / 2000 + 1 / 2000)) *
                (ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ)) := by ring
          _ ≤ (1 + 1 / 50 : ℝ) * (ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hconst hbase
          _ = (1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ) := by ring

/-! ### Section 4: Twin-Prime Constant, Mertens Third and Main Term -/

noncomputable def pan_C2 : ℝ :=
  ∏' p : Nat.Primes, if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1

noncomputable def pan_C2_factor (p : Nat.Primes) : ℝ :=
  if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1

lemma pan_C2_factor_pos (p : Nat.Primes) : 0 < pan_C2_factor p := by
  unfold pan_C2_factor
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h
    have hsq : (4 : ℝ) ≤ ((p.1 : ℝ) - 1) ^ 2 := by nlinarith
    have hinv : 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma pan_C2_factor_le_one (p : Nat.Primes) : pan_C2_factor p ≤ 1 := by
  unfold pan_C2_factor
  split_ifs with h
  · have : 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 := by positivity
    linarith
  · norm_num

lemma pan_C2_log_summable : Summable (fun p : Nat.Primes => Real.log (pan_C2_factor p)) := by
  have hbound : ∀ p : Nat.Primes, |Real.log (pan_C2_factor p)| ≤ 8 / (p.1 : ℝ) ^ 2 := by
    intro p
    unfold pan_C2_factor
    split_ifs with h
    · have hp : (3 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h
      have hp1 : (2 : ℝ) ≤ (p.1 : ℝ) - 1 := by linarith
      have hpos : 0 < 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 := by
        have hsq : (4 : ℝ) ≤ ((p.1 : ℝ) - 1) ^ 2 := by nlinarith
        have : 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        linarith
      have hle1 : 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 := by
        have : 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 := by positivity
        linarith
      have hlog_neg : Real.log (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) ≤ 0 := Real.log_nonpos hpos.le hle1
      rw [abs_of_nonpos hlog_neg]
      have h1 : -Real.log (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) =
          Real.log ((1 - 1 / ((p.1 : ℝ) - 1) ^ 2)⁻¹) := by rw [Real.log_inv]
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      have h3 : (1 - 1 / ((p.1 : ℝ) - 1) ^ 2)⁻¹ - 1 ≤ 2 / ((p.1 : ℝ) - 1) ^ 2 := by
        have hsq : (4 : ℝ) ≤ ((p.1 : ℝ) - 1) ^ 2 := by nlinarith
        have h34 : (3 / 4 : ℝ) ≤ 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 := by
          have : 1 / ((p.1 : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
          linarith
        rw [inv_eq_one_div, div_sub_one hpos.ne']
        calc (1 - (1 - 1 / ((p.1 : ℝ) - 1) ^ 2)) / (1 - 1 / ((p.1 : ℝ) - 1) ^ 2)
            = (1 / ((p.1 : ℝ) - 1) ^ 2) / (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) := by ring
          _ ≤ (1 / ((p.1 : ℝ) - 1) ^ 2) / (3 / 4 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h34
          _ ≤ 2 / ((p.1 : ℝ) - 1) ^ 2 := by
              have : 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 := by positivity
              linarith [show (1 / ((p.1 : ℝ) - 1) ^ 2) / (3 / 4 : ℝ) = (4 / 3) * (1 / ((p.1 : ℝ) - 1) ^ 2) by ring,
                show 2 / ((p.1 : ℝ) - 1) ^ 2 = 2 * (1 / ((p.1 : ℝ) - 1) ^ 2) by ring]
      have h4 : 2 / ((p.1 : ℝ) - 1) ^ 2 ≤ 8 / (p.1 : ℝ) ^ 2 := by
        have hsq : (p.1 : ℝ) ^ 2 ≤ 4 * ((p.1 : ℝ) - 1) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    · simp; positivity
  have hsum_nat : Summable (fun n : ℕ => 8 / (n : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
    simpa [div_eq_mul_inv, mul_comm] using h
  have hsum_pr : Summable (fun p : Nat.Primes => 8 / (p.1 : ℝ) ^ 2) :=
    hsum_nat.comp_injective Subtype.val_injective
  exact Summable.of_norm_bounded hsum_pr (fun p => by simpa [Real.norm_eq_abs] using hbound p)

lemma pan_C2_hasProd : HasProd pan_C2_factor pan_C2 := by
  have hsum := pan_C2_log_summable.hasSum
  have htend : Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, pan_C2_factor p) atTop
      (nhds (Real.exp (∑' p : Nat.Primes, Real.log (pan_C2_factor p)))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hsum
    refine hexp.congr fun s => ?_
    dsimp only [Function.comp_apply]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact Real.exp_log (pan_C2_factor_pos p)
  have hp : HasProd pan_C2_factor (Real.exp (∑' p : Nat.Primes, Real.log (pan_C2_factor p))) := htend
  have hC2 : pan_C2 = Real.exp (∑' p : Nat.Primes, Real.log (pan_C2_factor p)) := by
    change ∏' p : Nat.Primes, pan_C2_factor p = _
    exact hp.tprod_eq
  simpa [← hC2] using hp

lemma pan_C2_pos : 0 < pan_C2 := by
  have hsum := pan_C2_log_summable.hasSum
  have hp : HasProd pan_C2_factor (Real.exp (∑' p : Nat.Primes, Real.log (pan_C2_factor p))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hsum
    refine hexp.congr fun s => ?_
    dsimp only [Function.comp_apply]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => Real.exp_log (pan_C2_factor_pos p)
  have hC2 : pan_C2 = Real.exp (∑' p : Nat.Primes, Real.log (pan_C2_factor p)) := hp.tprod_eq
  rw [hC2]
  exact Real.exp_pos _

lemma pan_C2_tendsto :
    Tendsto (fun y : ℕ => ∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (nhds pan_C2) := by
  let emb : ∀ y : ℕ, { p : ℕ // p ∈ (Finset.Ico 3 y).filter Nat.Prime } ↪ Nat.Primes := fun y =>
    { toFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
      inj' := fun a b hab => Subtype.ext (congrArg (fun q : Nat.Primes => (q : ℕ)) hab) }
  let S : ℕ → Finset Nat.Primes := fun y =>
    ((Finset.Ico 3 y).filter Nat.Prime).attach.map (emb y)
  let twoP : Nat.Primes := ⟨2, Nat.prime_two⟩
  let S2 : ℕ → Finset Nat.Primes := fun y => insert twoP (S y)
  have hnot2 : ∀ y : ℕ, twoP ∉ S y := by
    intro y hmem
    dsimp [S] at hmem
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨a, _, ha⟩
    have h2 : a.1 = 2 := congrArg (fun q : Nat.Primes => (q : ℕ)) ha
    have ha3 : 3 ≤ a.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp a.2).1).1
    omega
  have hprod_eq : ∀ y : ℕ,
      ∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        ∏ p ∈ S2 y, pan_C2_factor p := by
    intro y
    rw [Finset.prod_insert (hnot2 y)]
    have h2 : pan_C2_factor twoP = 1 := by
      unfold pan_C2_factor; simp [twoP]
    rw [h2, one_mul, Finset.prod_map]
    have hrew : (∏ x ∈ ((Finset.Ico 3 y).filter Nat.Prime).attach, pan_C2_factor (emb y x)) =
        ∏ x ∈ ((Finset.Ico 3 y).filter Nat.Prime).attach,
          (if 2 < x.1 then 1 - 1 / ((x.1 : ℝ) - 1) ^ 2 else 1) := by
      refine Finset.prod_congr rfl fun x _ => rfl
    rw [hrew, Finset.prod_attach ((Finset.Ico 3 y).filter Nat.Prime)
      (fun p => if 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : 3 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hp_gt2 : 2 < p := by omega
    simp [hp_gt2]
  have htend_S2 : Tendsto S2 atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Subtype.val + 1, fun y hy p hp => ?_⟩
    by_cases hp2 : p.1 = 2
    · have : p = twoP := Subtype.ext hp2
      rw [this]
      exact Finset.mem_insert_self _ _
    · have hp3 : 3 ≤ p.1 := by have := p.2.two_le; omega
      have hpy : p.1 < y := by
        have hle : p.1 ≤ s.sup Subtype.val := Finset.le_sup (f := Subtype.val) hp
        omega
      have hmem : p.1 ∈ (Finset.Ico 3 y).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3, hpy⟩, p.2⟩
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, rfl⟩)
  have hcomp := pan_C2_hasProd.comp htend_S2
  exact hcomp.congr fun y => (hprod_eq y).symm

noncomputable def pan_V (N y : ℕ) : ℝ :=
  ∏ p ∈ pan_oddPrimes N y, (1 - 1 / ((p : ℝ) - 1))

noncomputable def pan_V_full (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))

lemma pan_V_pos (N y : ℕ) : 0 < pan_V N y := by
  unfold pan_V
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (pan_mem_oddPrimes hp).2.1
  have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma pan_V_full_pos (y : ℕ) : 0 < pan_V_full y := by
  unfold pan_V_full
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma pan_V_le_V_full_mul_N {N : ℕ} (hN : N ≠ 0) (y : ℕ) :
    pan_V_full y ≤ pan_V N y ∧
    pan_V N y ≤ pan_V_full y * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  let S := (Finset.Ico 3 y).filter Nat.Prime
  let SN := S.filter (fun p => p ∣ N)
  have hpart : S = pan_oddPrimes N y ∪ SN := by
    ext p
    simp only [S, pan_oddPrimes, SN, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    by_cases hp : p.Prime <;> by_cases hI : 3 ≤ p ∧ p < y <;> by_cases hdiv : p ∣ N
    all_goals simp [hp, hI, hdiv] <;> omega
  have hdisj : Disjoint (pan_oddPrimes N y) SN := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (pan_mem_oddPrimes hp1).2.2.2 (Finset.mem_filter.mp hp2).2
  have hprod_split : pan_V_full y =
      pan_V N y * ∏ p ∈ SN, (1 - 1 / ((p : ℝ) - 1)) := by
    change ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) = _
    rw [hpart, Finset.prod_union hdisj]
    rfl
  have hSN_le1 : ∏ p ∈ SN, (1 - 1 / ((p : ℝ) - 1)) ≤ 1 := by
    calc ∏ p ∈ SN, (1 - 1 / ((p : ℝ) - 1))
        ≤ ∏ _p ∈ SN, (1 : ℝ) := by
          refine Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_prod_le_prod
            (fun p hp => ?_) (fun p hp => ?_) (fun _ _ => zero_le_one)
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
      _ = 1 := Finset.prod_const_one
  have h1 : pan_V_full y ≤ pan_V N y := by
    rw [hprod_split]
    exact mul_le_of_le_one_right (pan_V_pos N y).le hSN_le1
  refine ⟨h1, ?_⟩
  have hSN_pos : 0 < ∏ p ∈ SN, (1 - 1 / ((p : ℝ) - 1)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hinv_eq : (∏ p ∈ SN, (1 - 1 / ((p : ℝ) - 1)))⁻¹ =
      ∏ p ∈ SN, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    calc (1 - 1 / ((p : ℝ) - 1))⁻¹
        = (((p : ℝ) - 2) / ((p : ℝ) - 1))⁻¹ := by congr 1; field_simp [hp1]; ring
      _ = ((p : ℝ) - 1) / ((p : ℝ) - 2) := inv_div _ _
  have hSN_sub : SN ⊆ N.primeFactors.filter (2 < ·) := by
    intro p hp
    have h1' := Finset.mem_filter.mp hp
    have h2' := Finset.mem_filter.mp h1'.1
    have hI := Finset.mem_Ico.mp h2'.1
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨h2'.2, h1'.2, hN⟩, by omega⟩
  have hprod_ge1 : ∀ p ∈ N.primeFactors.filter (2 < ·),
      1 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rw [one_le_div (by linarith)]
    linarith
  have hmono : ∏ p ∈ SN, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_prod_mono_subset hSN_sub hprod_ge1
  have heq : pan_V N y = pan_V_full y * (∏ p ∈ SN, (1 - 1 / ((p : ℝ) - 1)))⁻¹ := by
    rw [hprod_split, mul_assoc, mul_inv_cancel₀ hSN_pos.ne', mul_one]
  rw [heq, hinv_eq]
  exact mul_le_mul_of_nonneg_left hmono (pan_V_full_pos y).le

lemma pan_V_full_mul_log_tendsto :
    Tendsto (fun y : ℕ => pan_V_full y * Real.log (y : ℝ)) atTop
      (nhds (2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant))) := by
  have hmert_eq : (fun x : ℝ => ∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) ~[atTop]
      (fun x : ℝ => Real.exp (-Real.eulerMascheroniConstant) / Real.log x) :=
    Mertens.E₃.bound''
  have hmert_lim : Tendsto (fun x : ℝ =>
      (∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) * Real.log x) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hnon : ∀ᶠ x : ℝ in atTop, Real.exp (-Real.eulerMascheroniConstant) / Real.log x ≠ 0 := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      exact div_ne_zero (Real.exp_ne_zero _) hlog
    have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one hnon).mp hmert_eq
    have ht2 : Tendsto (fun x : ℝ =>
        ((∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) /
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log x)) *
          Real.exp (-Real.eulerMascheroniConstant)) atTop
        (nhds (1 * Real.exp (-Real.eulerMascheroniConstant))) :=
      ht1.mul_const _
    rw [one_mul] at ht2
    refine ht2.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hexp : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := Real.exp_ne_zero _
    field_simp [hlog, hexp]
  have hy_sub_atTop : Tendsto (fun y : ℕ => ((y - 1 : ℕ) : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨⌈b⌉₊ + 1, fun y hy => ?_⟩
    have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    have h1 : ⌈b⌉₊ ≤ y - 1 := by omega
    exact le_trans hb (by exact_mod_cast h1)
  have hmert_nat : Tendsto (fun y : ℕ =>
      (∏ p ∈ (Finset.Ioc 0 (y - 1)).filter Nat.Prime, (1 - (1 : ℝ) / p)) *
        Real.log ((y - 1 : ℕ) : ℝ)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    refine (hmert_lim.comp hy_sub_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with y _
    simp [Nat.floor_natCast]
  have hlog_ratio : Tendsto (fun y : ℕ => Real.log (y : ℝ) / Real.log ((y - 1 : ℕ) : ℝ))
      atTop (nhds 1) := by
    have hsub : Tendsto (fun y : ℕ => Real.log (y : ℝ) - Real.log ((y - 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hdiv : Tendsto (fun y : ℕ => (y : ℝ) / ((y - 1 : ℕ) : ℝ)) atTop (nhds 1) := by
        have h1 : Tendsto (fun y : ℕ => 1 + 1 / ((y - 1 : ℕ) : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hy_sub_atTop)
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with y hy
        have hy1 : ((y - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : y - 1 ≠ 0)
        have hcast : (y : ℝ) = ((y - 1 : ℕ) : ℝ) + 1 := by
          have : y = (y - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; ring
        rw [hcast]
        field_simp [hy1]
      have hlog := (Real.continuousAt_log (by norm_num)).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      refine hlog.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with y hy
      have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hy1pos : (0 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y - 1)
      dsimp only [Function.comp_apply]
      exact Real.log_div hypos.ne' hy1pos.ne'
    have hinv_log : Tendsto (fun y : ℕ => (Real.log ((y - 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
      (Real.tendsto_log_atTop.comp hy_sub_atTop).inv_tendsto_atTop
    have hprod := hsub.mul hinv_log
    rw [mul_zero] at hprod
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hprod
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with y hy
    have hlog1 : Real.log ((y - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (1 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < y - 1)
      exact (Real.log_pos this).ne'
    field_simp [hlog1]
    ring
  have hprod_p : Tendsto (fun y : ℕ =>
      (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log (y : ℝ)) atTop
      (nhds (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
    have hcomb := ((tendsto_const_nhds (x := (2 : ℝ))).mul hmert_nat).mul hlog_ratio
    rw [mul_one] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with y hy
    have hlog1 : Real.log ((y - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (1 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < y - 1)
      exact (Real.log_pos this).ne'
    have hpart : (Finset.Ioc 0 (y - 1)).filter Nat.Prime =
        insert 2 ((Finset.Ico 3 y).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      by_cases hp : p.Prime
      · have hp2 := hp.two_le
        by_cases hp_eq : p = 2
        · subst hp_eq; simp [Nat.prime_two]; omega
        · simp [hp, hp_eq]; omega
      · simp [hp]; rintro rfl; exact absurd Nat.prime_two hp
    have hnot2 : 2 ∉ (Finset.Ico 3 y).filter Nat.Prime := by
      intro hmem
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
      omega
    rw [hpart, Finset.prod_insert hnot2]
    have hhalf : (1 - (1 : ℝ) / (2 : ℕ)) = 1 / 2 := by norm_num
    rw [hhalf]
    field_simp [hlog1]
  have hfinal := hprod_p.mul pan_C2_tendsto
  have heq_lim : 2 * Real.exp (-Real.eulerMascheroniConstant) * pan_C2 =
      2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) := by ring
  rw [heq_lim] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with y _
  have hsplit : pan_V_full y =
      (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    unfold pan_V_full
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
    ring
  rw [hsplit]
  ring

set_option maxRecDepth 800000 in
lemma pan_log_z_div_log_N_tendsto :
    Tendsto (fun N : ℕ => Real.log (pan_z N : ℝ) / Real.log (N : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_D : Tendsto (fun N : ℕ => Real.log (pan_D N : ℝ) / Real.log (N : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
    have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
        atTop (nhds 0) := by
      have hsq : Tendsto (fun N : ℕ => 2 / Real.sqrt (Real.log (N : ℝ))) atTop (nhds 0) := by
        have hsqrt_atTop : Tendsto Real.sqrt atTop atTop := by
          have h12 := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
          refine h12.congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
          exact (Real.sqrt_eq_rpow x).symm
        exact tendsto_const_nhds.div_atTop (hsqrt_atTop.comp hlogt)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
      · filter_upwards [hlogt.eventually (eventually_ge_atTop 1)] with N hN
        exact div_nonneg (Real.log_nonneg hN) (by linarith)
      · filter_upwards [hlogt.eventually (eventually_ge_atTop 1)] with N hN
        have hpos : 0 < Real.log (N : ℝ) := by linarith
        have h1 : Real.log (Real.log (N : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (N : ℝ))) := by
          calc Real.log (Real.log (N : ℝ))
              = Real.log ((Real.sqrt (Real.log (N : ℝ))) ^ 2) := by rw [Real.sq_sqrt hpos.le]
            _ = 2 * Real.log (Real.sqrt (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
        have h3 : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by linarith
        rw [div_le_div_iff₀ hpos (Real.sqrt_pos.mpr hpos)]
        calc Real.log (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))
            ≤ (2 * Real.sqrt (Real.log (N : ℝ))) * Real.sqrt (Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
          _ = 2 * (Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) := by ring
          _ = 2 * Real.log (N : ℝ) := by rw [Real.mul_self_sqrt hpos.le]
    have hlo : Tendsto (fun N : ℕ =>
        (1 / 2 : ℝ) - 100 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) -
          Real.log 2 / Real.log (N : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
      have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (100 : ℝ))).mul hloglog)).sub
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlogt)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · have hev := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 4 : ℝ) 100 (by norm_num)
      filter_upwards [hev, hlogt.eventually (eventually_ge_atTop 2), eventually_ge_atTop 4]
        with N hpow hℓ hN4
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hℓpos : 0 < Real.log (N : ℝ) := by linarith
      have hpow' : (Real.log (N : ℝ)) ^ (100 : ℕ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        rwa [← Real.rpow_natCast]
      have hN14_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h2100 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (100 : ℕ) := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
          exact le_trans this (pow_le_pow_left₀ (by norm_num) hℓ 100)
        exact le_trans h2100 hpow'
      have hratio_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        calc 2 * (Real.log (N : ℝ)) ^ (100 : ℕ)
            ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul hN14_ge2 hpow' (by positivity) (by positivity)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := hsq
      have hD_ge : (N : ℝ) ^ (1 / 2 : ℝ) / (2 * (Real.log (N : ℝ)) ^ (100 : ℕ)) ≤
          (pan_D N : ℝ) := by
        unfold pan_D Taske724d7d203de1af512de02c5_level
        have hfl := Nat.sub_one_lt_floor ((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ))
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) / 2 ≤
            (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) - 1 := by linarith
        calc (N : ℝ) ^ (1 / 2 : ℝ) / (2 * (Real.log (N : ℝ)) ^ (100 : ℕ))
            = (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) / 2 := by ring
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) - 1 := h1
          _ ≤ (⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ)⌋₊ : ℝ) := hfl.le
      have hlogD : (1 / 2 : ℝ) * Real.log (N : ℝ) - 100 * Real.log (Real.log (N : ℝ)) - Real.log 2 ≤
          Real.log (pan_D N : ℝ) := by
        have h1 : Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (2 * (Real.log (N : ℝ)) ^ (100 : ℕ))) ≤
            Real.log (pan_D N : ℝ) := Real.log_le_log (by positivity) hD_ge
        have h2 : Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (2 * (Real.log (N : ℝ)) ^ (100 : ℕ))) =
            (1 / 2 : ℝ) * Real.log (N : ℝ) - 100 * Real.log (Real.log (N : ℝ)) - Real.log 2 := by
          rw [Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (by positivity),
            Real.log_mul (by norm_num) (pow_ne_zero 100 hℓpos.ne'),
            Real.log_rpow hNpos, Real.log_pow]
          push_cast; ring
        linarith
      rw [le_div_iff₀ hℓpos]
      have hmul : ((1 / 2 : ℝ) - 100 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) -
          Real.log 2 / Real.log (N : ℝ)) * Real.log (N : ℝ) =
          (1 / 2 : ℝ) * Real.log (N : ℝ) - 100 * Real.log (Real.log (N : ℝ)) - Real.log 2 := by
        field_simp [hℓpos.ne']
      linarith
    · filter_upwards [hlogt.eventually (eventually_ge_atTop 2), eventually_ge_atTop 4,
        Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 2 : ℝ) 100 (by norm_num)]
        with N hℓ hN4 hpow
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hℓpos : 0 < Real.log (N : ℝ) := by linarith
      have hpow' : (Real.log (N : ℝ)) ^ (100 : ℕ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rwa [← Real.rpow_natCast]
      have hD_ge1 : 1 ≤ pan_D N := by
        unfold pan_D Taske724d7d203de1af512de02c5_level
        exact Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hpow')
      have hD_le : (pan_D N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        unfold pan_D Taske724d7d203de1af512de02c5_level
        have h1 : ((⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ)⌋₊ : ℕ) : ℝ) ≤
            (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) := Nat.floor_le (by positivity)
        have h2 : 1 ≤ (Real.log (N : ℝ)) ^ (100 : ℕ) := one_le_pow₀ (by linarith)
        exact le_trans h1 (div_le_self (Real.rpow_nonneg hNpos.le _) h2)
      have hlogD : Real.log (pan_D N : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast hD_ge1) hD_le
        rwa [Real.log_rpow hNpos] at h1
      exact (div_le_iff₀ hℓpos).mpr (by linarith)
  have hlo : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (Real.log (pan_D N : ℝ) / Real.log (N : ℝ)))
      atTop (nhds (1 / 4 : ℝ)) := by
    convert (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog_D using 2
    norm_num
  have hhi : Tendsto (fun N : ℕ =>
      (1 / 2 : ℝ) * (Real.log (pan_D N : ℝ) / Real.log (N : ℝ)) + Real.log 2 / Real.log (N : ℝ))
      atTop (nhds (1 / 4 : ℝ)) := by
    have h := hlo.add ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlogt)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hlogt.eventually (eventually_ge_atTop 2), eventually_ge_atTop 4,
      Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 2 : ℝ) 100 (by norm_num)]
      with N hℓ hN4 hpow
    have hℓpos : 0 < Real.log (N : ℝ) := by linarith
    have hpow' : (Real.log (N : ℝ)) ^ (100 : ℕ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rwa [← Real.rpow_natCast]
    have hD_ge1 : 1 ≤ pan_D N := by
      unfold pan_D Taske724d7d203de1af512de02c5_level
      exact Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hpow')
    have hDpos : (0 : ℝ) < pan_D N := by exact_mod_cast hD_ge1
    have h1 : (pan_D N : ℝ) ^ (1 / 2 : ℝ) ≤ (pan_z N : ℝ) := by
      unfold pan_z; exact Nat.le_ceil _
    have hlog1 : Real.log ((pan_D N : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.log (pan_z N : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hDpos _) h1
    rw [Real.log_rpow hDpos] at hlog1
    have hdiv : (1 / 2 : ℝ) * Real.log (pan_D N : ℝ) / Real.log (N : ℝ) ≤
        Real.log (pan_z N : ℝ) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right hlog1 hℓpos.le
    linarith [show (1 / 2 : ℝ) * (Real.log (pan_D N : ℝ) / Real.log (N : ℝ)) =
      (1 / 2 : ℝ) * Real.log (pan_D N : ℝ) / Real.log (N : ℝ) by ring]
  · filter_upwards [hlogt.eventually (eventually_ge_atTop 2), eventually_ge_atTop 4,
      Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 2 : ℝ) 100 (by norm_num)]
      with N hℓ hN4 hpow
    have hℓpos : 0 < Real.log (N : ℝ) := by linarith
    have hpow' : (Real.log (N : ℝ)) ^ (100 : ℕ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rwa [← Real.rpow_natCast]
    have hD_ge1 : 1 ≤ pan_D N := by
      unfold pan_D Taske724d7d203de1af512de02c5_level
      exact Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hpow')
    have hDpos : (0 : ℝ) < pan_D N := by exact_mod_cast hD_ge1
    have h1 : (pan_z N : ℝ) ≤ 2 * (pan_D N : ℝ) ^ (1 / 2 : ℝ) := by
      unfold pan_z
      have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hDpos.le (1 / 2 : ℝ))
      have hge1 : (1 : ℝ) ≤ (pan_D N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hD_ge1) (by norm_num)
      linarith
    have hz1 : (1 : ℝ) ≤ (pan_z N : ℝ) := by
      unfold pan_z
      have : (1 : ℝ) ≤ (pan_D N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hD_ge1) (by norm_num)
      exact le_trans this (Nat.le_ceil _)
    have hlog1 : Real.log (pan_z N : ℝ) ≤ Real.log (2 * (pan_D N : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hDpos _).ne', Real.log_rpow hDpos] at hlog1
    have hdiv : Real.log (pan_z N : ℝ) / Real.log (N : ℝ) ≤
        ((1 / 2 : ℝ) * Real.log (pan_D N : ℝ) + Real.log 2) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hℓpos.le
    linarith [show ((1 / 2 : ℝ) * Real.log (pan_D N : ℝ) + Real.log 2) / Real.log (N : ℝ) =
      (1 / 2 : ℝ) * (Real.log (pan_D N : ℝ) / Real.log (N : ℝ)) + Real.log 2 / Real.log (N : ℝ) by ring]

set_option maxRecDepth 800000 in
lemma pan_D_tendsto : Tendsto pan_D atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hpow := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 4 : ℝ) 100 (by norm_num)
  have h14 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hev := (hpow.and (h14.eventually (eventually_ge_atTop ((b : ℝ) + 1)))).and
    (eventually_ge_atTop 2)
  rcases Filter.eventually_atTop.mp hev with ⟨N0, hN0⟩
  refine Filter.eventually_atTop.mpr ⟨N0, fun N hN => ?_⟩
  rcases hN0 N hN with ⟨⟨hlogp, h14b⟩, hN2⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogp' : (Real.log (N : ℝ)) ^ (100 : ℕ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rwa [← Real.rpow_natCast]
  have hdiv : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (100 : ℕ)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogp' (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := hsq
  have hfl := Nat.sub_one_lt_floor ((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ))
  have hlt : (b : ℝ) < (pan_D N : ℝ) := by
    change (b : ℝ) < (⌊(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (100 : ℕ)⌋₊ : ℝ)
    linarith
  have hlt' : b < pan_D N := by exact_mod_cast hlt
  omega

lemma pan_z_tendsto : Tendsto pan_z atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp pan_D_tendsto))

lemma pan_V_full_z_mul_logN_tendsto :
    Tendsto (fun N : ℕ => pan_V_full (pan_z N) * Real.log (N : ℝ)) atTop
      (nhds (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant))) := by
  have hnum := pan_V_full_mul_log_tendsto.comp pan_z_tendsto
  have hdiv := hnum.div pan_log_z_div_log_N_tendsto (by norm_num)
  have hlim : 2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) / (1 / 4 : ℝ) =
      8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) := by ring
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [pan_z_tendsto.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2]
    with N hz2 hN2
  have hlogz : Real.log (pan_z N : ℝ) ≠ 0 := by
    have : (1 : ℝ) < (pan_z N : ℝ) := by exact_mod_cast (by omega : 1 < pan_z N)
    exact (Real.log_pos this).ne'
  have hlogN : Real.log (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact (Real.log_pos this).ne'
  change (pan_V_full (pan_z N) * Real.log (pan_z N : ℝ)) /
      (Real.log (pan_z N : ℝ) / Real.log (N : ℝ)) = _
  field_simp [hlogz, hlogN]

lemma pan_sieve_local :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N : ℕ, ∀ ε τ : ℝ, ∀ j : ℕ,
      HasDimensionOneLocalProductBound (pan_sieve N ε τ j) K := by
  obtain ⟨J, _, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left _ _, ?_⟩
  intro N ε τ j z₁ z₂ hz₁ hz₁₂
  let B := (pan_oddProd N (pan_z N)).primeFactors.filter
    (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)
  have hprime : ∀ q ∈ B, q.Prime ∧ 2 < q := by
    intro q hq
    have hm := (Finset.mem_filter.mp hq).1
    rw [pan_oddProd_factors] at hm
    have hmem := pan_mem_oddPrimes hm
    exact ⟨hmem.1, by omega⟩
  change (∏ p ∈ B, (1 - progressionDensity p)⁻¹) ≤ _
  calc (∏ p ∈ B, (1 - progressionDensity p)⁻¹)
      = ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log z₂ / Real.log z₁ * (1 + J / Real.log z₁) :=
        hbound B hprime z₁ z₂ hz₁ hz₁₂ (fun _ hq => (Finset.mem_filter.mp hq).2)
    _ ≤ Real.log z₂ / Real.log z₁ * (1 + max 2 J / Real.log z₁) := by
        have hla : 0 < Real.log z₁ := Real.log_pos (by linarith)
        have hlb : 0 ≤ Real.log z₂ := Real.log_nonneg (by linarith)
        gcongr
        exact le_max_right _ _

lemma pan_V_sieve_eq (N : ℕ) (ε τ : ℝ) (j : ℕ) :
    suzukiVProduct (pan_sieve N ε τ j) ((pan_z N : ℕ) : ℝ) = pan_V N (pan_z N) := by
  unfold suzukiVProduct
  change (∏ p ∈ (pan_oddProd N (pan_z N)).primeFactors.filter
      (fun p : ℕ => (p : ℝ) < ((pan_z N : ℕ) : ℝ)), (1 - progressionDensity p)) = _
  rw [pan_oddProd_factors]
  have hfilter : (pan_oddPrimes N (pan_z N)).filter
      (fun p : ℕ => (p : ℝ) < ((pan_z N : ℕ) : ℝ)) = pan_oddPrimes N (pan_z N) := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact_mod_cast (pan_mem_oddPrimes hp).2.2.1
  rw [hfilter]
  unfold pan_V
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [progressionDensity_prime (pan_mem_oddPrimes hp).1]

lemma pan_main_term_le {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hτ0 : 2 / 9 < τ) (hτ1 : τ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass *
        (pan_sieve N ε τ j).mainSum (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N)) ≤
        (9 : ℝ) * ε * Real.log ((1 - τ) / τ) *
          ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
  obtain ⟨K, hK, hloc⟩ := pan_sieve_local
  let εs : ℝ := (1 / 50 : ℝ) * Real.exp Real.eulerMascheroniConstant
  have hεs : 0 < εs := by positivity
  obtain ⟨D₀, hD₀⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.CentralUpperSieve.upper_at_two hK hεs
  have hV_lim : ∀ᶠ N : ℕ in atTop,
      pan_V_full (pan_z N) * Real.log (N : ℝ) ≤
        (1 + 1 / 50 : ℝ) * (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) := by
    filter_upwards [pan_V_full_z_mul_logN_tendsto.eventually
      (gt_mem_nhds (show 8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) <
          (1 + 1 / 50 : ℝ) * (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) by
        have hpos : 0 < (1 / 50 : ℝ) * (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) :=
          mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _))
        linarith))] with N hN
    exact hN.le
  filter_upwards [pan_totalMass_sum_le hε0 hε1 hτ0 hτ1,
    pan_D_tendsto.eventually (eventually_ge_atTop (max D₀ 4)),
    pan_z_tendsto.eventually (eventually_ge_atTop 2),
    hV_lim, eventually_ge_atTop 2]
    with N hmass hD_big hz2 hV_ub hN2
  have hN0 : N ≠ 0 := by omega
  have hℓpos : 0 < Real.log (N : ℝ) := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_pos this
  have hD_D0 : D₀ ≤ pan_D N := le_trans (le_max_left _ _) hD_big
  have hmain_j : ∀ j : ℕ,
      (pan_sieve N ε τ j).mainSum (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N)) ≤
        ((1 + 1 / 50 : ℝ) ^ 2 * 8 *
          (pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)))) /
            Real.log (N : ℝ) := by
    intro j
    have hcut : ∀ p ∈ (pan_sieve N ε τ j).prodPrimes.primeFactors, p < pan_z N := by
      intro p hp
      change p ∈ (pan_oddProd N (pan_z N)).primeFactors at hp
      rw [pan_oddProd_factors] at hp
      exact (pan_mem_oddPrimes hp).2.2.1
    have hz_eq : pan_z N = ⌈(pan_D N : ℝ) ^ (1 / 2 : ℝ)⌉₊ := rfl
    have hz2' : 2 ≤ ⌈(pan_D N : ℝ) ^ (1 / 2 : ℝ)⌉₊ := hz2
    have hcut' : ∀ p ∈ (pan_sieve N ε τ j).prodPrimes.primeFactors,
        p < ⌈(pan_D N : ℝ) ^ (1 / 2 : ℝ)⌉₊ := hcut
    have hup := hD₀ (pan_D N) hD_D0 (pan_sieve N ε τ j) (hloc N ε τ j) (by simpa using hz2')
      (by simpa using hcut')
    rw [← hz_eq, pan_V_sieve_eq] at hup
    have hV_split := (pan_V_le_V_full_mul_N hN0 (pan_z N)).2
    have hprod_nn : 0 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    have hV_N_ub : pan_V N (pan_z N) ≤
        ((1 + 1 / 50 : ℝ) * (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) /
          Real.log (N : ℝ)) *
          ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      have h1 : pan_V_full (pan_z N) ≤
          (1 + 1 / 50 : ℝ) * (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) /
            Real.log (N : ℝ) := (le_div_iff₀ hℓpos).mpr hV_ub
      exact hV_split.trans (mul_le_mul_of_nonneg_right h1 hprod_nn)
    have hexp_eq : Real.exp Real.eulerMascheroniConstant + εs =
        (1 + 1 / 50 : ℝ) * Real.exp Real.eulerMascheroniConstant := by
      dsimp [εs]; ring
    have hexp_cancel : Real.exp Real.eulerMascheroniConstant *
        Real.exp (-Real.eulerMascheroniConstant) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (pan_sieve N ε τ j).mainSum (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N))
        ≤ (Real.exp Real.eulerMascheroniConstant + εs) * pan_V N (pan_z N) := hup
      _ ≤ ((1 + 1 / 50 : ℝ) * Real.exp Real.eulerMascheroniConstant) *
            (((1 + 1 / 50 : ℝ) * (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) /
              Real.log (N : ℝ)) *
              ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_left hV_N_ub (by positivity)
      _ = ((1 + 1 / 50 : ℝ) ^ 2 * 8 *
            (pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)))) /
              Real.log (N : ℝ) := by
          calc ((1 + 1 / 50 : ℝ) * Real.exp Real.eulerMascheroniConstant) *
                (((1 + 1 / 50 : ℝ) * (8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) /
                  Real.log (N : ℝ)) *
                  ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)))
              = ((1 + 1 / 50 : ℝ) ^ 2 * 8 *
                  (Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant)) *
                  (pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)))) /
                    Real.log (N : ℝ) := by ring
            _ = _ := by rw [hexp_cancel, mul_one]
  have htot_nn : ∀ j : ℕ, 0 ≤ (pan_sieve N ε τ j).totalMass := fun j => by
    change 0 ≤ ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n
    exact Finset.sum_nonneg fun n _ => pan_seq_nonneg _ _ _ _ _
  let Mbound : ℝ :=
    ((1 + 1 / 50 : ℝ) ^ 2 * 8 *
      (pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)))) /
        Real.log (N : ℝ)
  have hMbound_nn : 0 ≤ Mbound := by
    dsimp [Mbound]
    have hprod_nn : 0 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg pan_C2_pos.le hprod_nn)) hℓpos.le
  have hlog_rat_nn : 0 ≤ Real.log ((1 - τ) / τ) := Real.log_nonneg (by
    rw [one_le_div (by linarith)]; linarith)
  calc ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass *
        (pan_sieve N ε τ j).mainSum (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N))
      ≤ ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass * Mbound :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmain_j j) (htot_nn j)
    _ = (∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass) * Mbound := by
        rw [← Finset.sum_mul]
    _ ≤ ((1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ)) * Mbound :=
        mul_le_mul_of_nonneg_right hmass hMbound_nn
    _ = ((1 + 1 / 50 : ℝ) ^ 3 * 8) * ε * Real.log ((1 - τ) / τ) *
          ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
        dsimp [Mbound]; ring
    _ ≤ (9 : ℝ) * ε * Real.log ((1 - τ) / τ) *
          ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
        have hc : (1 + 1 / 50 : ℝ) ^ 3 * 8 ≤ 9 := by norm_num
        have hbase : 0 ≤ ε * Real.log ((1 - τ) / τ) *
            ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
              (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
          have hprod_nn : 0 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
            refine Finset.prod_nonneg fun p hp => ?_
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            exact div_nonneg (by linarith) (by linarith)
          exact mul_nonneg (mul_nonneg hε0.le hlog_rat_nn)
            (div_nonneg (mul_nonneg (mul_nonneg pan_C2_pos.le hprod_nn) (Nat.cast_nonneg N))
              (sq_nonneg _))
        calc ((1 + 1 / 50 : ℝ) ^ 3 * 8) * ε * Real.log ((1 - τ) / τ) *
              ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
                (N : ℝ) / (Real.log (N : ℝ)) ^ 2)
            = ((1 + 1 / 50 : ℝ) ^ 3 * 8) * (ε * Real.log ((1 - τ) / τ) *
                ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
                  (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) := by ring
          _ ≤ 9 * (ε * Real.log ((1 - τ) / τ) *
                ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
                  (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) := mul_le_mul_of_nonneg_right hc hbase
          _ = (9 : ℝ) * ε * Real.log ((1 - τ) / τ) *
                ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
                  (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring

/-! ### Section 5: Remainder + Defect Bounds and Assembly -/

noncomputable def pan_convD (N : ℕ) (ε τ : ℝ) (j d : ℕ) : ℝ :=
  Taske724d7d203de1af512de02c5_convDelta (pan_alpha N ε τ j) (pan_beta N ε τ j)
    (pan_M N ε τ j) (pan_U N ε τ j) d (Nat.mod N d)

noncomputable def pan_defectSum (N : ℕ) (ε τ : ℝ) (j d : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
    if ¬ Nat.Coprime n d then pan_seq N ε τ j n else 0

lemma pan_defect_nonneg (N : ℕ) (ε τ : ℝ) (j d : ℕ) :
    0 ≤ pan_defectSum N ε τ j d := by
  unfold pan_defectSum
  refine Finset.sum_nonneg fun n _ => ?_
  by_cases h : Nat.Coprime n d
  · simp [h]
  · simp [h, pan_seq_nonneg]


lemma pan_sum_split_coprime (N : ℕ) (ε τ : ℝ) (j d : ℕ) :
    ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n =
      (∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
        if Nat.Coprime n d then pan_seq N ε τ j n else 0) +
      pan_defectSum N ε τ j d := by
  unfold pan_defectSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : Nat.Coprime n d <;> simp [h]

lemma pan_rem_eq (N : ℕ) (hN : 3 ≤ N) {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (j d : ℕ) (hd : 1 ≤ d) :
    (pan_sieve N ε τ j).rem d =
      pan_convD N ε τ j d - (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d := by
  have hMU : pan_M N ε τ j * pan_U N ε τ j ≤ N := pan_M_mul_U_le hN hε0 hε1 j
  have hnu : (pan_sieve N ε τ j).nu d = 1 / (d.totient : ℝ) := by
    change progressionDensity d = 1 / (d.totient : ℝ)
    unfold progressionDensity
    simp [one_div]
  have htot : (pan_sieve N ε τ j).totalMass =
      ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n := rfl
  have hmult : (pan_sieve N ε τ j).multSum d =
      ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
        if d ∣ N - n then pan_seq N ε τ j n else 0 := pan_sieve_multSum N hN hε0 hε1 j d
  have hshift : (∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
        if d ∣ N - n then pan_seq N ε τ j n else 0) =
      pan_convD N ε τ j d + (1 / (d.totient : ℝ)) *
        ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
          if Nat.Coprime n d then pan_seq N ε τ j n else 0 := by
    unfold pan_convD Taske724d7d203de1af512de02c5_convDelta
    rw [← Finset.sum_filter (p := fun n => Nat.Coprime n d)]
    have hfilt : (Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j)).filter (fun n => d ∣ N - n) =
        (Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j)).filter
          (fun n => Nat.mod n d = Nat.mod (Nat.mod N d) d) := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun hn => ?_
      have hnN : n ≤ N := le_trans (Finset.mem_Icc.mp hn).2 hMU
      rw [← Nat.modEq_iff_dvd' hnN]
      unfold Nat.ModEq
      exact iff_of_eq (congrArg (Nat.mod n d = ·) (Nat.mod_mod N d).symm)
    have hsum_eq : (∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
          if d ∣ N - n then pan_seq N ε τ j n else 0) =
        ∑ n ∈ (Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j)).filter
          (fun n => Nat.mod n d = Nat.mod (Nat.mod N d) d), pan_seq N ε τ j n := by
      rw [← Finset.sum_filter, hfilt]
    rw [hsum_eq]
    unfold pan_seq
    rw [sub_add_cancel]
    rfl
  unfold BoundingSieve.rem
  rw [hmult, hnu, htot, hshift, pan_sum_split_coprime]
  ring

set_option maxHeartbeats 800000 in
lemma pan_rem_bound (N : ℕ) (hN : 3 ≤ N) {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (j d : ℕ) (hdP : d ∣ pan_oddProd N (pan_z N)) (hd1 : 1 < d) :
    |(pan_sieve N ε τ j).rem d| ≤
      (1 / (d.totient : ℝ)) *
        (∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
          ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
            (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖) +
        (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d := by
  rw [pan_rem_eq N hN hε0 hε1 j d (by omega)]
  have hφ : (0 : ℝ) ≤ 1 / (d.totient : ℝ) := by positivity
  have hdef : 0 ≤ pan_defectSum N ε τ j d := pan_defect_nonneg N ε τ j d
  have hcop : Nat.Coprime (Nat.mod N d) d := by
    have hNcop : Nat.Coprime N d := (pan_oddProd_coprime_N N (pan_z N)).coprime_dvd_right hdP
    have heq : d.gcd N = (Nat.mod N d).gcd d := Nat.gcd_rec d N
    rw [Nat.Coprime, ← heq]
    exact hNcop.symm
  have hcl := Taske724d7d203de1af512de02c5_conv_class_le (pan_alpha N ε τ j) (pan_beta N ε τ j)
    (pan_M N ε τ j) (pan_U N ε τ j) d (Nat.mod N d) (by omega) (Nat.mod_lt N (by omega)) hcop
  change |pan_convD N ε τ j d| ≤ (1 / (d.totient : ℝ)) *
    ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
      ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
        (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖ at hcl
  have habs : |pan_convD N ε τ j d - (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d| ≤
      |pan_convD N ε τ j d| + (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d := by
    calc |pan_convD N ε τ j d - (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d|
        ≤ |pan_convD N ε τ j d| + |(1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d| :=
          abs_sub _ _
      _ = |pan_convD N ε τ j d| + (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d := by
          rw [abs_of_nonneg (mul_nonneg hφ hdef)]
  exact habs.trans (add_le_add hcl le_rfl)

lemma pan_defectSum_eq (N : ℕ) (ε τ : ℝ) (j : ℕ) :
    ∑ d ∈ (pan_oddProd N (pan_z N)).divisors,
        (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d =
      ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
        pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
          (∑ d ∈ (pan_oddProd N (pan_z N)).divisors,
            (1 / (d.totient : ℝ)) * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0)) := by
  let P := pan_oddProd N (pan_z N)
  have hinner : ∀ d : ℕ, pan_defectSum N ε τ j d =
      ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
        pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
          (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0) := by
    intro d
    calc pan_defectSum N ε τ j d
        = ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
            ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
              if ¬ Nat.Coprime n d ∧ p.1 * p.2 = n
              then pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 else 0 := by
          unfold pan_defectSum
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases h : ¬ Nat.Coprime n d
          · rw [if_pos h]
            unfold pan_seq Taske724d7d203de1af512de02c5_convSeq
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [h]
          · rw [if_neg h]
            symm
            refine Finset.sum_eq_zero fun p _ => ?_
            simp [h]
      _ = ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
            ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
              if ¬ Nat.Coprime n d ∧ p.1 * p.2 = n
              then pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 else 0 := Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
            pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
              (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hm := (Finset.mem_product.mp hp).1
          have hk := (Finset.mem_product.mp hp).2
          have hmem : p.1 * p.2 ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j) :=
            Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
              Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
          rw [Finset.sum_eq_single (p.1 * p.2)]
          · by_cases hc : ¬ Nat.Coprime (p.1 * p.2) d <;> simp [hc]
          · intro n _ hn
            rw [if_neg (fun ⟨_, h⟩ => hn h.symm)]
          · intro h; exact absurd hmem h
  calc ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d
      = ∑ d ∈ P.divisors,
          ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
            (1 / (d.totient : ℝ)) * (pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
              (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hinner d, Finset.mul_sum]
    _ = ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
          ∑ d ∈ P.divisors,
            (1 / (d.totient : ℝ)) * (pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
              (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring

lemma pan_prod_one_add_le_inv_V (N : ℕ) :
    ∏ p ∈ (pan_oddProd N (pan_z N)).primeFactors, (1 + 1 / ((p : ℝ) - 1)) ≤
      (pan_V N (pan_z N))⁻¹ := by
  rw [pan_oddProd_factors]
  have hstep : ∀ p ∈ pan_oddPrimes N (pan_z N),
      1 + 1 / ((p : ℝ) - 1) ≤ (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (pan_mem_oddPrimes hp).2.1
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    have h2 : 0 < (p : ℝ) - 2 := by linarith
    have h3 : (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp [h1.ne']; ring
    have h4 : (1 + 1 / ((p : ℝ) - 1)) = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp [h1.ne']; ring
    rw [h3, inv_div, h4, div_le_div_iff₀ h1 h2]
    nlinarith
  calc ∏ p ∈ pan_oddPrimes N (pan_z N), (1 + 1 / ((p : ℝ) - 1))
      ≤ ∏ p ∈ pan_oddPrimes N (pan_z N), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
        refine Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_prod_le_prod hstep ?_ ?_
        · intro p hp
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (pan_mem_oddPrimes hp).2.1
          have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
          linarith
        · intro p hp
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (pan_mem_oddPrimes hp).2.1
          have h1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
          have h2 : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
          exact inv_nonneg.mpr (by linarith)
    _ = (pan_V N (pan_z N))⁻¹ := by
        unfold pan_V
        rw [Finset.prod_inv_distrib]

lemma pan_defect_sum_le (N : ℕ) {ε τ : ℝ} (j D : ℕ) (hL1 : 1 ≤ pan_L N ε τ j) :
    ∑ d ∈ (pan_oddProd N (pan_z N)).divisors,
      (if d < D then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0) ≤
      ((pan_pairs N ε τ j).card : ℝ) *
        (2 * ((pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹)) := by
  let P := pan_oddProd N (pan_z N)
  have hPsq : Squarefree P := pan_oddProd_squarefree N (pan_z N)
  have hP0 : P ≠ 0 := hPsq.ne_zero
  have hL_pos : (0 : ℝ) < (pan_L N ε τ j : ℝ) := by exact_mod_cast hL1
  have hV_inv_nn : 0 ≤ (pan_V N (pan_z N))⁻¹ := inv_nonneg.mpr (pan_V_pos N (pan_z N)).le
  have hprime_dvd_sum : ∀ t : ℕ, t.Prime → pan_L N ε τ j + 1 ≤ t →
      ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * (if t ∣ d then 1 else 0) ≤
        (pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹ := by
    intro t ht htL
    have heq_ite : ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * (if t ∣ d then 1 else 0) =
        ∑ d ∈ P.divisors, (if t ∣ d then (1 / (d.totient : ℝ)) else 0) := by
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [heq_ite]
    by_cases htP : t ∈ P.primeFactors
    · rw [Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_sum_inv_totient_dvd hPsq ht htP]
      have h1 : 1 / ((t : ℝ) - 1) ≤ (pan_L N ε τ j : ℝ)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hL_pos (by
          have : (pan_L N ε τ j : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast htL
          linarith)
      have h2 : ∏ p ∈ P.primeFactors.erase t, (1 + 1 / ((p : ℝ) - 1)) ≤
          ∏ p ∈ P.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
        refine Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_prod_mono_subset
          (Finset.erase_subset t P.primeFactors) fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
        have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        linarith
      have h3 : ∏ p ∈ P.primeFactors.erase t, (1 + 1 / ((p : ℝ) - 1)) ≤ (pan_V N (pan_z N))⁻¹ := by
        have hVeq : ∏ p ∈ P.primeFactors, (1 + 1 / ((p : ℝ) - 1)) ≤ (pan_V N (pan_z N))⁻¹ :=
          pan_prod_one_add_le_inv_V N
        exact h2.trans hVeq
      have h2_nn : 0 ≤ ∏ p ∈ P.primeFactors.erase t, (1 + 1 / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
          have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
          positivity
      exact mul_le_mul h1 h3 h2_nn (inv_nonneg.mpr hL_pos.le)
    · have h0 : ∑ d ∈ P.divisors, (if t ∣ d then (1 / (d.totient : ℝ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [if_neg]
        intro htd
        have hdP : d ∣ P := (Nat.mem_divisors.mp hd).1
        exact htP (Nat.mem_primeFactors.mpr ⟨ht, dvd_trans htd hdP, hP0⟩)
      rw [h0]
      exact mul_nonneg (inv_nonneg.mpr hL_pos.le) hV_inv_nn
  have h1 : ∑ d ∈ P.divisors,
        (if d < D then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0) ≤
      ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d := by
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases hD : d < D
    · rw [if_pos hD]
    · rw [if_neg hD]
      exact mul_nonneg (div_nonneg zero_le_one (by positivity)) (pan_defect_nonneg N ε τ j d)
  have hterm : ∀ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
      pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
        (∑ d ∈ P.divisors,
          (1 / (d.totient : ℝ)) * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0)) ≤
      pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
        (2 * ((pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹)) := by
    intro p _
    by_cases hpos : pan_alpha N ε τ j p.1 = 1 ∧ pan_beta N ε τ j p.2 = 1
    · have hα_spec : p.1.Prime ∧ pan_L N ε τ j < p.1 := by
        unfold pan_alpha at hpos
        by_cases hc : p.1 ≤ pan_M N ε τ j ∧ p.1.Prime ∧ pan_L N ε τ j < p.1
        · exact ⟨hc.2.1, hc.2.2⟩
        · exfalso; simp [hc] at hpos
      have hβ_spec : pan_L N ε τ j + 1 ≤ p.2 ∧ p.2.Prime := by
        unfold pan_beta Taske724d7d203de1af512de02c5_primeInd at hpos
        by_cases hc : pan_L N ε τ j + 1 ≤ p.2 ∧ p.2 ≤ pan_U N ε τ j ∧ p.2.Prime
        · exact ⟨hc.1, hc.2.2⟩
        · exfalso
          by_cases hlt : pan_L N ε τ j < p.2 ∧ p.2 ≤ pan_U N ε τ j ∧ p.2.Prime
          · exact hc ⟨by omega, hlt.2.1, hlt.2.2⟩
          · simp [hlt] at hpos
      have hineq : ∑ d ∈ P.divisors,
            (1 / (d.totient : ℝ)) * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0) ≤
          (∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * (if p.1 ∣ d then 1 else 0)) +
          (∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * (if p.2 ∣ d then 1 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun d _ => ?_
        have hφ : (0 : ℝ) ≤ 1 / (d.totient : ℝ) := by positivity
        by_cases hcop : Nat.Coprime (p.1 * p.2) d
        · rw [if_neg (not_not.mpr hcop), mul_zero]
          have : 0 ≤ (1 / (d.totient : ℝ)) * (if p.1 ∣ d then (1 : ℝ) else 0) +
              (1 / (d.totient : ℝ)) * (if p.2 ∣ d then (1 : ℝ) else 0) := by
            refine add_nonneg (mul_nonneg hφ (by split_ifs <;> norm_num))
              (mul_nonneg hφ (by split_ifs <;> norm_num))
          exact this
        · have hdvd : p.1 ∣ d ∨ p.2 ∣ d := by
            by_contra hnone
            push_neg at hnone
            have hc1 : Nat.Coprime p.1 d := (hα_spec.1.coprime_iff_not_dvd).mpr hnone.1
            have hc2 : Nat.Coprime p.2 d := (hβ_spec.2.coprime_iff_not_dvd).mpr hnone.2
            exact hcop (hc1.mul_left hc2)
          rw [if_pos hcop, mul_one]
          rcases hdvd with h1d | h2d
          · rw [if_pos h1d, mul_one]
            have : 0 ≤ (1 / (d.totient : ℝ)) * (if p.2 ∣ d then (1 : ℝ) else 0) :=
              mul_nonneg hφ (by split_ifs <;> norm_num)
            linarith
          · rw [if_pos h2d, mul_one]
            have : 0 ≤ (1 / (d.totient : ℝ)) * (if p.1 ∣ d then (1 : ℝ) else 0) :=
              mul_nonneg hφ (by split_ifs <;> norm_num)
            linarith
      have hb1 := hprime_dvd_sum p.1 hα_spec.1 (by omega)
      have hb2 := hprime_dvd_sum p.2 hβ_spec.2 hβ_spec.1
      have htot_le : ∑ d ∈ P.divisors,
            (1 / (d.totient : ℝ)) * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0) ≤
          2 * ((pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹) := by linarith
      simp only [hpos.1, hpos.2, one_mul]
      exact htot_le
    · have hzero : pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 = 0 := by
        unfold pan_alpha pan_beta Taske724d7d203de1af512de02c5_primeInd at hpos ⊢
        by_cases ha : p.1 ≤ pan_M N ε τ j ∧ p.1.Prime ∧ pan_L N ε τ j < p.1 <;>
        by_cases hb : pan_L N ε τ j + 1 ≤ p.2 ∧ p.2 ≤ pan_U N ε τ j ∧ p.2.Prime <;>
        simp_all
      rw [hzero, zero_mul, zero_mul]
  calc ∑ d ∈ P.divisors,
        (if d < D then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0)
      ≤ ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d := h1
    _ = ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
          pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
            (∑ d ∈ P.divisors,
              (1 / (d.totient : ℝ)) * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0)) :=
        pan_defectSum_eq N ε τ j
    _ ≤ ∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
          pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2 *
            (2 * ((pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹)) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ (Finset.Icc 1 (pan_M N ε τ j) ×ˢ Finset.Icc 1 (pan_U N ε τ j)),
          pan_alpha N ε τ j p.1 * pan_beta N ε τ j p.2) *
          (2 * ((pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹)) := by rw [← Finset.sum_mul]
    _ = ((pan_pairs N ε τ j).card : ℝ) *
          (2 * ((pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹)) := by rw [pan_pairs_eq_sum]

set_option maxHeartbeats 800000 in
lemma pan_errSum_total_le {ε τ η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hτ0 : 2 / 9 < τ) (hτ1 : τ < 1 / 2) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.range (pan_J N ε τ),
        upperErrSum (pan_sieve N ε τ j) (pan_D N)
          (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N)) ≤
        η * ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
  obtain ⟨C', hC', hbv⟩ := pan_conv_bv 50 (by norm_num) (by norm_num)
  have hlogt : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ_ub : ∀ᶠ N : ℕ in atTop, (pan_J N ε τ : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ (21 : ℕ) + 2 := by
    filter_upwards [pan_box_geometry hε0 hε1 hτ0 hτ1, hlogt.eventually (eventually_ge_atTop 2),
      eventually_ge_atTop 4] with N hgeom hℓ hN4
    rcases hgeom with ⟨_, hRlh, hδpos, hδ1, _⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hℓpos : 0 < Real.log (N : ℝ) := by linarith
    have hlog_num : Real.log (pan_Rhi N ε / pan_Rlo N τ) ≤ Real.log (N : ℝ) := by
      have hRlo_ge1 : (1 : ℝ) ≤ pan_Rlo N τ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
      have hRhi_leN : pan_Rhi N ε ≤ (N : ℝ) := by
        unfold pan_Rhi
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
      exact Real.log_le_log (div_pos (Real.sqrt_pos.mpr (mul_pos hε0 hNpos))
        (Real.rpow_pos_of_pos hNpos τ))
        (le_trans (div_le_self (by unfold pan_Rhi; positivity) hRlo_ge1) hRhi_leN)
    have hlog_den : pan_delta N / 2 ≤ Real.log (1 + pan_delta N) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + pan_delta N))
      rw [Real.log_inv] at h1
      have h2 : pan_delta N / (1 + pan_delta N) ≤ Real.log (1 + pan_delta N) := by
        have heq : 1 - (1 + pan_delta N)⁻¹ = pan_delta N / (1 + pan_delta N) := by
          field_simp [(by linarith : 1 + pan_delta N ≠ 0)]; ring
        linarith
      have h3 : pan_delta N / 2 ≤ pan_delta N / (1 + pan_delta N) :=
        div_le_div_of_nonneg_left hδpos.le (by linarith) (by linarith)
      linarith
    have hden_eq : pan_delta N / 2 = (Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 4 := by
      unfold pan_delta; ring
    have hdiv : Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) ≤
        4 * (Real.log (N : ℝ)) ^ (21 : ℕ) := by
      have hpos_den : 0 < (Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 4 := by positivity
      calc Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)
          ≤ Real.log (N : ℝ) / ((Real.log (N : ℝ)) ^ (-(20 : ℝ)) / 4) :=
            div_le_div₀ hℓpos.le hlog_num hpos_den (by linarith [hlog_den, hden_eq])
        _ = 4 * ((Real.log (N : ℝ)) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (20 : ℝ)) := by
            rw [Real.rpow_one, Real.rpow_neg hℓpos.le]; field_simp
        _ = 4 * (Real.log (N : ℝ)) ^ (21 : ℕ) := by
            rw [← Real.rpow_add hℓpos, show (1 : ℝ) + 20 = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold pan_J
    have hfl : ((⌊Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N)⌋₊ : ℕ) : ℝ) ≤
        Real.log (pan_Rhi N ε / pan_Rlo N τ) / Real.log (1 + pan_delta N) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div (Real.rpow_pos_of_pos hNpos _)).mpr hRlh))
        (Real.log_pos (by linarith)).le)
    push_cast
    linarith
  have hV_lb : ∀ᶠ N : ℕ in atTop,
      (4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ) ≤
        pan_V_full (pan_z N) := by
    have hpos : 0 < 4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) :=
      mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _)
    filter_upwards [pan_V_full_z_mul_logN_tendsto.eventually
      (lt_mem_nhds (by linarith :
        4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) <
          8 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant))),
      hlogt.eventually (eventually_ge_atTop 2)] with N hN hℓ
    exact (div_le_iff₀ (by linarith)).mpr hN.le
  have hbv_small : ∀ᶠ N : ℕ in atTop,
      (4 * (Real.log (N : ℝ)) ^ (21 : ℕ) + 2) * C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ)) ≤
        (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-(27 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 27)).comp hlogt
    have hthr : 0 < (η / 2) * pan_C2 / (6 * C') :=
      div_pos (mul_pos (half_pos hη) pan_C2_pos) (by linarith)
    filter_upwards [hpow.eventually (gt_mem_nhds hthr), hlogt.eventually (eventually_ge_atTop 2),
      eventually_ge_atTop 1] with N hN hℓ hN1
    have hℓpos : 0 < Real.log (N : ℝ) := by linarith
    have hJle : 4 * (Real.log (N : ℝ)) ^ (21 : ℕ) + 2 ≤ 6 * (Real.log (N : ℝ)) ^ (21 : ℕ) := by
      have : 1 ≤ (Real.log (N : ℝ)) ^ (21 : ℕ) := one_le_pow₀ (by linarith)
      linarith
    have hmul : 6 * C' * (Real.log (N : ℝ)) ^ (-(27 : ℝ)) ≤ (η / 2) * pan_C2 := by
      have h1 := (lt_div_iff₀' (by positivity : 0 < 6 * C')).mp hN
      linarith
    calc (4 * (Real.log (N : ℝ)) ^ (21 : ℕ) + 2) * C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ))
        ≤ (6 * (Real.log (N : ℝ)) ^ (21 : ℕ)) * C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ)) := by
          gcongr
      _ = (6 * C' * (Real.log (N : ℝ)) ^ (-(27 : ℝ))) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          have hpow1 : (Real.log (N : ℝ)) ^ (21 : ℕ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ)) =
              (Real.log (N : ℝ)) ^ (-(27 : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by
            have h2pos : 0 < (Real.log (N : ℝ)) ^ ((2 : ℕ) : ℝ) := Real.rpow_pos_of_pos hℓpos _
            rw [← Real.rpow_natCast (Real.log (N : ℝ)) 21,
              ← Real.rpow_natCast (Real.log (N : ℝ)) 2,
              eq_div_iff h2pos.ne',
              ← Real.rpow_add hℓpos, ← Real.rpow_add hℓpos]
            congr 1; push_cast; ring
          calc (6 * (Real.log (N : ℝ)) ^ (21 : ℕ)) * C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ))
              = (6 * C') * (N : ℝ) * ((Real.log (N : ℝ)) ^ (21 : ℕ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ))) := by ring
            _ = (6 * C') * (N : ℝ) * ((Real.log (N : ℝ)) ^ (-(27 : ℝ)) / (Real.log (N : ℝ)) ^ 2) := by
                rw [hpow1]
            _ = (6 * C' * (Real.log (N : ℝ)) ^ (-(27 : ℝ))) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ ((η / 2) * pan_C2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          gcongr
      _ = (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  have hdef_small : ∀ᶠ N : ℕ in atTop,
      ((1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ)) *
        (2 * (((N : ℝ) ^ τ / 2)⁻¹ *
          ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹)) ≤
        (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    let Cdef : ℝ := (1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * 4 /
      (4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant))
    have hCdef_pos : 0 < Cdef := by
      have hlog_rat : 0 < Real.log ((1 - τ) / τ) := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
      have hc0 : 0 < 4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) :=
        mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _)
      dsimp [Cdef]
      positivity
    have hlog2_le : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) := by
      have h := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 9 : ℝ) 2 (by norm_num)
      filter_upwards [h] with N hN
      rwa [← Real.rpow_natCast]
    have hpow_tau : Tendsto (fun N : ℕ => (N : ℝ) ^ (τ - 1 / 9)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < τ - 1 / 9)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog2_le, hpow_tau.eventually (eventually_ge_atTop (Cdef / ((η / 2) * pan_C2))),
      hlogt.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1]
      with N hlog2 hNtau hℓ hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hℓpos : 0 < Real.log (N : ℝ) := by linarith
    have hNτ_pos : 0 < (N : ℝ) ^ τ := Real.rpow_pos_of_pos hNpos _
    have hc0 : 0 < 4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) :=
      mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _)
    have heq : ((1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ)) *
          (2 * (((N : ℝ) ^ τ / 2)⁻¹ *
            ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹)) =
        Cdef * (N : ℝ) / (N : ℝ) ^ τ := by
      dsimp [Cdef]
      field_simp [hℓpos.ne', hNτ_pos.ne', hc0.ne']
      ring
    rw [heq]
    have hprod_le : Cdef * (Real.log (N : ℝ)) ^ 2 ≤ ((η / 2) * pan_C2) * (N : ℝ) ^ τ := by
      have hpos_ηC2 : 0 < (η / 2) * pan_C2 := mul_pos (half_pos hη) pan_C2_pos
      have h1 : Cdef ≤ ((η / 2) * pan_C2) * (N : ℝ) ^ (τ - 1 / 9) := by
        have := (div_le_iff₀' hpos_ηC2).mp hNtau
        linarith
      have h2 : (N : ℝ) ^ (τ - 1 / 9) * (N : ℝ) ^ (1 / 9 : ℝ) = (N : ℝ) ^ τ := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc Cdef * (Real.log (N : ℝ)) ^ 2
          ≤ (((η / 2) * pan_C2) * (N : ℝ) ^ (τ - 1 / 9)) * (N : ℝ) ^ (1 / 9 : ℝ) :=
            mul_le_mul h1 hlog2 (sq_nonneg _) (mul_nonneg hpos_ηC2.le (Real.rpow_nonneg hNpos.le _))
        _ = ((η / 2) * pan_C2) * (N : ℝ) ^ τ := by rw [mul_assoc, h2]
    rw [div_le_div_iff₀ hNτ_pos (sq_pos_of_pos hℓpos)]
    calc Cdef * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        = (Cdef * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) := by ring
      _ ≤ ((η / 2) * pan_C2 * (N : ℝ) ^ τ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_le hNpos.le
      _ = (η / 2) * pan_C2 * (N : ℝ) * (N : ℝ) ^ τ := by ring
  have hNτ_ge4 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ τ :=
    ((tendsto_rpow_atTop (by linarith : 0 < τ)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4)
  filter_upwards [hbv, pan_box_geometry hε0 hε1 hτ0 hτ1, pan_totalMass_sum_le hε0 hε1 hτ0 hτ1,
    hJ_ub, hV_lb, hbv_small, hdef_small, hNτ_ge4, eventually_ge_atTop 4]
    with N hbvN hgeom hmass hJle hVlb hbv_sm hdef_sm hτ4 hN4
  rcases hgeom with ⟨_, _, hδpos, _, hjbounds⟩
  have hN1 : 1 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hℓpos : 0 < Real.log (N : ℝ) := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_pos this
  let P := pan_oddProd N (pan_z N)
  have herr_split : ∀ j ∈ Finset.range (pan_J N ε τ),
      upperErrSum (pan_sieve N ε τ j) (pan_D N) (upperRosserWeight P (pan_D N)) ≤
        (∑ d ∈ Finset.Icc 1 (pan_D N), (1 / (d.totient : ℝ)) *
          ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
            ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
              (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖) +
        (∑ d ∈ P.divisors,
          if d < pan_D N then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0) := by
    intro j hj
    have h1 : upperErrSum (pan_sieve N ε τ j) (pan_D N) (upperRosserWeight P (pan_D N)) ≤
        ∑ d ∈ P.divisors, if d < pan_D N then |(pan_sieve N ε τ j).rem d| else 0 := by
      unfold upperErrSum
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases hD : d < pan_D N
      · rw [if_pos hD, if_pos hD]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one _ _ _)
      · rw [if_neg hD, if_neg hD]
    have h2 : (∑ d ∈ P.divisors, if d < pan_D N then |(pan_sieve N ε τ j).rem d| else 0) ≤
        (∑ d ∈ P.divisors, if d < pan_D N then
          (1 / (d.totient : ℝ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
            ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
              (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖ else 0) +
        (∑ d ∈ P.divisors,
          if d < pan_D N then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdP : d ∣ P := (Nat.mem_divisors.mp hd).1
      by_cases hD : d < pan_D N
      · rw [if_pos hD, if_pos hD, if_pos hD]
        by_cases hd1 : d = 1
        · subst hd1
          have hrem1 : (pan_sieve N ε τ j).rem 1 = 0 := by
            have heq := pan_rem_eq N (τ := τ) hN3 hε0 hε1 j 1 le_rfl
            have hconv0 : pan_convD N ε τ j 1 = 0 := by
              unfold pan_convD Taske724d7d203de1af512de02c5_convDelta
              simp [Nat.mod_one]
            have hdef0 : pan_defectSum N ε τ j 1 = 0 := by
              unfold pan_defectSum
              simp
            rw [heq, hconv0, hdef0]
            ring
          rw [hrem1, abs_zero]
          exact add_nonneg (by positivity) (mul_nonneg (by positivity) (pan_defect_nonneg N ε τ j 1))
        · have hdpos : 0 < d :=
            Nat.pos_of_dvd_of_pos hdP (Nat.pos_of_ne_zero (pan_oddProd_squarefree N (pan_z N)).ne_zero)
          exact pan_rem_bound N hN3 hε0 hε1 j d hdP (by omega)
      · rw [if_neg hD, if_neg hD, if_neg hD, add_zero]
    have hsub : P.divisors.filter (· < pan_D N) ⊆ Finset.Icc 1 (pan_D N) := by
      intro d hd
      have hd1 := Finset.mem_filter.mp hd
      have hdP : d ∣ P := (Nat.mem_divisors.mp hd1.1).1
      have hdpos : 0 < d :=
        Nat.pos_of_dvd_of_pos hdP (Nat.pos_of_ne_zero (pan_oddProd_squarefree N (pan_z N)).ne_zero)
      exact Finset.mem_Icc.mpr ⟨hdpos, hd1.2.le⟩
    have h3 : (∑ d ∈ P.divisors, if d < pan_D N then
          (1 / (d.totient : ℝ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
            ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
              (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖ else 0) ≤
        ∑ d ∈ Finset.Icc 1 (pan_D N), (1 / (d.totient : ℝ)) *
          ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
            ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
              (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
    linarith
  have hbv_j : ∀ j ∈ Finset.range (pan_J N ε τ),
      (∑ d ∈ Finset.Icc 1 (pan_D N), (1 / (d.totient : ℝ)) *
        ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
          ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
            (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖) ≤
      C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ)) := by
    intro j hj
    have hj_lt : j < pan_J N ε τ := Finset.mem_range.mp hj
    rcases hjbounds j hj_lt with ⟨hM40, hU40, hL8, hUL, hUN⟩
    have hMU : (pan_M N ε τ j : ℝ) * (pan_U N ε τ j : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast pan_M_mul_U_le hN3 hε0 hε1 j
    have hα0 : ∀ m, pan_M N ε τ j < m → pan_alpha N ε τ j m = 0 := by
      intro m hm
      unfold pan_alpha
      rw [if_neg]
      rintro ⟨h1, -, -⟩; omega
    have hα1 : ∀ m, |pan_alpha N ε τ j m| ≤ 1 := by
      intro m
      exact abs_le.mpr ⟨by linarith [pan_alpha_nonneg N ε τ j m], pan_alpha_le_one N ε τ j m⟩
    exact hbvN (pan_M N ε τ j) (pan_L N ε τ j + 1) (pan_U N ε τ j) (pan_alpha N ε τ j)
      hα0 hα1 hMU hM40 hU40 hL8 hUL hUN
  have hL_ge : ∀ j : ℕ, (N : ℝ) ^ τ / 2 ≤ (pan_L N ε τ j : ℝ) ∧ 1 ≤ pan_L N ε τ j := by
    intro j
    have h1 : (N : ℝ) ^ τ ≤ ((pan_L N ε τ j + 1 : ℕ) : ℝ) := by
      rw [pan_L_add_one_eq_ceil hN1 hδpos.le j]
      have hpow1 : (1 : ℝ) ≤ (1 + pan_delta N) ^ j := one_le_pow₀ (by linarith)
      have hmul : pan_Rlo N τ ≤ pan_Rlo N τ * (1 + pan_delta N) ^ j :=
        le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) hpow1
      exact le_trans hmul (Nat.le_ceil _)
    have h2 : (N : ℝ) ^ τ / 2 ≤ (pan_L N ε τ j : ℝ) := by
      push_cast at h1; linarith
    have h3 : (2 : ℝ) ≤ (pan_L N ε τ j : ℝ) := by linarith
    exact ⟨h2, by exact_mod_cast (by linarith : (1 : ℝ) ≤ (pan_L N ε τ j : ℝ))⟩
  have hdef_j : ∀ j : ℕ,
      (∑ d ∈ P.divisors,
          if d < pan_D N then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0) ≤
        (pan_sieve N ε τ j).totalMass *
          (2 * (((N : ℝ) ^ τ / 2)⁻¹ *
            ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹)) := by
    intro j
    have h1 := pan_defect_sum_le N j (pan_D N) (hL_ge j).2
    have hcard_eq : ((pan_pairs N ε τ j).card : ℝ) = (pan_sieve N ε τ j).totalMass := by
      change ((pan_pairs N ε τ j).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n
      rw [pan_pairs_eq_sum, pan_sum_seq_eq]
    rw [hcard_eq] at h1
    have hL_inv : (pan_L N ε τ j : ℝ)⁻¹ ≤ ((N : ℝ) ^ τ / 2)⁻¹ :=
      inv_anti₀ (by positivity) (hL_ge j).1
    have hV_inv : (pan_V N (pan_z N))⁻¹ ≤
        ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹ := by
      have hpos4 : 0 < (4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ) :=
        div_pos (mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _)) hℓpos
      have hVle := (pan_V_le_V_full_mul_N (by omega : N ≠ 0) (pan_z N)).1
      exact inv_anti₀ hpos4 (le_trans hVlb hVle)
    have htot_nn : 0 ≤ (pan_sieve N ε τ j).totalMass := by
      change 0 ≤ ∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j), pan_seq N ε τ j n
      exact Finset.sum_nonneg fun n _ => pan_seq_nonneg _ _ _ _ _
    have hmul_inv : 2 * ((pan_L N ε τ j : ℝ)⁻¹ * (pan_V N (pan_z N))⁻¹) ≤
        2 * (((N : ℝ) ^ τ / 2)⁻¹ *
          ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹) := by
      have hpos4 : 0 < (4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ) :=
        div_pos (mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _)) hℓpos
      refine mul_le_mul_of_nonneg_left (mul_le_mul hL_inv hV_inv
        (inv_nonneg.mpr (pan_V_pos N (pan_z N)).le) (inv_nonneg.mpr (by positivity))) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left hmul_inv htot_nn)
  have hsum_bv : (∑ j ∈ Finset.range (pan_J N ε τ),
        ∑ d ∈ Finset.Icc 1 (pan_D N), (1 / (d.totient : ℝ)) *
          ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
            ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
              (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖) ≤
      (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc (∑ j ∈ Finset.range (pan_J N ε τ),
          ∑ d ∈ Finset.Icc 1 (pan_D N), (1 / (d.totient : ℝ)) *
            ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
              ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
                (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖)
        ≤ ∑ _j ∈ Finset.range (pan_J N ε τ),
            C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ)) :=
          Finset.sum_le_sum hbv_j
      _ = (pan_J N ε τ : ℝ) * C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (4 * (Real.log (N : ℝ)) ^ (21 : ℕ) + 2) * C' * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(50 : ℝ)) := by
          gcongr
      _ ≤ (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hbv_sm
  have hsum_def : (∑ j ∈ Finset.range (pan_J N ε τ),
        ∑ d ∈ P.divisors,
          if d < pan_D N then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0) ≤
      (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc (∑ j ∈ Finset.range (pan_J N ε τ),
          ∑ d ∈ P.divisors,
            if d < pan_D N then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0)
        ≤ ∑ j ∈ Finset.range (pan_J N ε τ),
            (pan_sieve N ε τ j).totalMass *
              (2 * (((N : ℝ) ^ τ / 2)⁻¹ *
                ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun j _ => hdef_j j
      _ = (∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass) *
            (2 * (((N : ℝ) ^ τ / 2)⁻¹ *
              ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹)) := by
          rw [← Finset.sum_mul]
      _ ≤ ((1 + 1 / 50 : ℝ) * ε * Real.log ((1 - τ) / τ) * (N : ℝ) / Real.log (N : ℝ)) *
            (2 * (((N : ℝ) ^ τ / 2)⁻¹ *
              ((4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ))⁻¹)) := by
          have hpos4 : 0 < (4 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant)) / Real.log (N : ℝ) :=
            div_pos (mul_pos (mul_pos (by norm_num) pan_C2_pos) (Real.exp_pos _)) hℓpos
          exact mul_le_mul_of_nonneg_right hmass (by positivity)
      _ ≤ (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hdef_sm
  have hprod_ge1 : 1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_one_le_prod fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [one_le_div (by linarith)]
    linarith
  have htot_sum : ∑ j ∈ Finset.range (pan_J N ε τ),
        upperErrSum (pan_sieve N ε τ j) (pan_D N)
          (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N)) ≤
      η * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc ∑ j ∈ Finset.range (pan_J N ε τ),
          upperErrSum (pan_sieve N ε τ j) (pan_D N)
            (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N))
        ≤ ∑ j ∈ Finset.range (pan_J N ε τ),
            ((∑ d ∈ Finset.Icc 1 (pan_D N), (1 / (d.totient : ℝ)) *
              ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
                ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
                  (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖) +
             (∑ d ∈ P.divisors,
              if d < pan_D N then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0)) :=
          Finset.sum_le_sum herr_split
      _ = (∑ j ∈ Finset.range (pan_J N ε τ),
            ∑ d ∈ Finset.Icc 1 (pan_D N), (1 / (d.totient : ℝ)) *
              ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
                ‖∑ n ∈ Finset.Icc 1 (pan_M N ε τ j * pan_U N ε τ j),
                  (pan_seq N ε τ j n : ℂ) * χ (n : ZMod d)‖) +
          (∑ j ∈ Finset.range (pan_J N ε τ),
            ∑ d ∈ P.divisors,
              if d < pan_D N then (1 / (d.totient : ℝ)) * pan_defectSum N ε τ j d else 0) :=
          Finset.sum_add_distrib
      _ ≤ (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
          (η / 2) * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := add_le_add hsum_bv hsum_def
      _ = η * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  calc ∑ j ∈ Finset.range (pan_J N ε τ),
        upperErrSum (pan_sieve N ε τ j) (pan_D N)
          (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N))
      ≤ η * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := htot_sum
    _ = (η * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * 1 := (mul_one _).symm
    _ ≤ (η * pan_C2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hprod_ge1 (div_nonneg (mul_nonneg (mul_nonneg hη.le pan_C2_pos.le)
          (Nat.cast_nonneg N)) (sq_nonneg _))
    _ = η * ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring

theorem Conjectures.Goldbach.PandingEndpointBound :
    letI := Classical.propDecidable; let C2 : ℝ := ∏' p : Nat.Primes, if 2 < p.1 then (1 - 1 / ((p.1 : ℝ) - 1) ^ 2) else 1; let Θ : ℕ → ℝ := fun N => (C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2; ∀ a ε η : ℝ, 3 / 2 < a → a < 2 → 0 < ε → ε < min (1 / 10) ((a - 1) / (3 * a)) → 0 < η → let τ := (a - 1) / a - ε; ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (((Finset.Ico (2 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (1 - ε) * (N : ℝ) ≤ (p : ℝ) ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧ Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤ ((9 : ℝ) * ε * Real.log ((1 - τ) / τ) + η) * Θ N := by
  intro C2 Θ a ε η ha1 ha2 hε0 hε_min hη τ
  have hε1 : ε < 1 / 10 := lt_of_lt_of_le hε_min (min_le_left _ _)
  obtain ⟨hτ0, hτ1⟩ := pan_tau_bounds ha1 ha2 hε0 hε_min
  have hev : ∀ᶠ N : ℕ in atTop,
      (((Finset.Ico (2 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (1 - ε) * (N : ℝ) ≤ (p : ℝ) ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (N : ℝ) ^ τ ≤ (r : ℝ) ∧
          Nat.Coprime (r * q) N ∧ N - p = r * q)).card : ℝ) ≤
        ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).siftedSum ∧
      ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass *
        (pan_sieve N ε τ j).mainSum (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N)) ≤
        (9 : ℝ) * ε * Real.log ((1 - τ) / τ) *
          ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ∧
      ∑ j ∈ Finset.range (pan_J N ε τ),
        upperErrSum (pan_sieve N ε τ j) (pan_D N)
          (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N)) ≤
        η * ((pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ∧
      4 ≤ pan_D N :=
    (pan_target_le_sum_siftedSum hε0 hε1 hτ0 hτ1).and
      ((pan_main_term_le hε0 hε1 hτ0 hτ1).and
        ((pan_errSum_total_le hε0 hε1 hτ0 hτ1 hη).and
          (pan_D_tendsto.eventually (eventually_ge_atTop 4))))
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN _ => ?_⟩
  rcases hN₀ N hN with ⟨htarg, hmain, herr, hD4⟩
  have hcert : ∀ j : ℕ,
      IsUpperRosserCertificate (pan_sieve N ε τ j).prodPrimes (pan_D N) := by
    intro j
    refine upperRosserWeight_certificate (pan_sieve N ε τ j).prodPrimes_squarefree
      (pan_sieve N ε τ j).prodPrimes_ne_zero (by omega) ?_
    intro p hp
    change p ∈ (pan_oddProd N (pan_z N)).primeFactors at hp
    rw [pan_oddProd_factors] at hp
    have hpz : p < pan_z N := (pan_mem_oddPrimes hp).2.2.1
    have hzD : pan_z N ≤ pan_D N := by
      unfold pan_z
      have hD_real : (4 : ℝ) ≤ (pan_D N : ℝ) := by exact_mod_cast hD4
      have hsq : ((pan_D N : ℝ) ^ (1 / 2 : ℝ)) ≤ (pan_D N : ℝ) - 1 := by
        have h1 : (pan_D N : ℝ) ≤ ((pan_D N : ℝ) - 1) ^ 2 := by nlinarith
        have h2 : (pan_D N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (pan_D N : ℝ) :=
          (Real.sqrt_eq_rpow (pan_D N : ℝ)).symm
        rw [h2]
        exact Real.sqrt_le_iff.mpr ⟨by linarith, h1⟩
      have hceil_lt := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (pan_D N)) (1 / 2 : ℝ))
      have hlt : (⌈(pan_D N : ℝ) ^ (1 / 2 : ℝ)⌉₊ : ℝ) < (pan_D N : ℝ) + 1 := by linarith
      have hlt' : ⌈(pan_D N : ℝ) ^ (1 / 2 : ℝ)⌉₊ < pan_D N + 1 := by exact_mod_cast hlt
      omega
    omega
  have hsieve : ∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).siftedSum ≤
      (∑ j ∈ Finset.range (pan_J N ε τ), (pan_sieve N ε τ j).totalMass *
        (pan_sieve N ε τ j).mainSum (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N))) +
      (∑ j ∈ Finset.range (pan_J N ε τ),
        upperErrSum (pan_sieve N ε τ j) (pan_D N)
          (upperRosserWeight (pan_sieve N ε τ j).prodPrimes (pan_D N))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    exact siftedSum_le_mainSum_add_upperErrSum_upperRosser (pan_D N) (hcert j)
  have hC2_eq : C2 = pan_C2 := by
    dsimp [C2]
    unfold pan_C2
    congr 1
    ext p
    split_ifs <;> rfl
  have hΘ_eq : Θ N = (pan_C2 * ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    dsimp [Θ]; rw [hC2_eq]
    congr 1; congr 1; congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp
  rw [hΘ_eq, add_mul]
  have hcomb := htarg.trans (hsieve.trans (add_le_add hmain herr))
  convert hcomb

end



