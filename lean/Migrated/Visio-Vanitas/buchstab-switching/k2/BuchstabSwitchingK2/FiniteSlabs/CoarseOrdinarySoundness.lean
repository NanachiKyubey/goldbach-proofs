import BuchstabSwitchingK2.FiniteSlabs.CoarseHeadSoundness
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Coarse-Step Plain-Linear Ordinary Budget Soundness (`CoarseOrdinarySoundness.lean`)

Connects `CoarseHeadSoundness` (`coarse_sieve_lower_of_snap`, `coarse_sieve_upper_of_snap`) and
`OrdinaryProgressionBounds.linear_progression_error_bound_plain` to `OrdinaryBudget.ordinaryScore .linear`,
proving that whenever `checkCoarseCellDP gs trajs envTab c = true` (on verified `gs` and `trajs`)
and `Even N` satisfies `c.a ≤ Real.log N ≤ c.b`, the integer-scaled ordinary clearance
`(ordLo : ℝ) / SCALE * (modeVolumeX .linear N * sieveVolume N Z)` lower-bounds
`ordinaryScore .linear N Z Y` (with strict `N - 1` margin included via `endpoint_discrepancy_le`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

/-! ## 1. Exact `FinDivSieve` → `progressionSum .linear` & `linearCoarseCoeffHi` Soundness -/

theorem linearCoarseCoeff_le_hi' {b mTot : ℕ} {logD logN : ℝ}
    (hD : logD ≤ (mTot : ℝ)) (hN : logN ≤ (b : ℝ)) :
    max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * logD) + logN / 800 ≤
      (linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ) := by
  unfold linearCoarseCoeffHi
  dsimp only
  have hmax_le : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * logD) ≤
      max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (mTot : ℝ)) :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hD (by norm_num))
  by_cases hcmp : Nat.ble (43 * mTot * 500) (3127 * 80) = true
  · simp only [hcmp, ↓reduceIte]
    have hnat : 43 * mTot * 500 ≤ 3127 * 80 := Nat.ble_eq.mp hcmp
    have hnatR : (43 : ℝ) * (mTot : ℝ) * 500 ≤ 3127 * 80 := by exact_mod_cast hnat
    have hm : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (mTot : ℝ)) = 3127 / 500 :=
      max_eq_left (by linarith)
    have hmem := (GridI.ofRatParts_mem ((3127 * 800 + b * 500 : ℕ) : ℤ) (den := 500 * 800) (by decide)).2
    have hrat : (((3127 * 800 + b * 500 : ℕ) : ℤ) : ℝ) / ((500 * 800 : ℕ) : ℝ) =
        (3127 / 500 : ℝ) + (b : ℝ) / 800 := by push_cast; ring
    rw [hrat] at hmem
    linarith
  · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    have hnat : ¬ (43 * mTot * 500 ≤ 3127 * 80) := fun h => hcmp (Nat.ble_eq.mpr h)
    have hnatR : (3127 : ℝ) * 80 < 43 * (mTot : ℝ) * 500 := by
      exact_mod_cast (Nat.lt_of_not_le hnat)
    have hm : max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * (mTot : ℝ)) = (43 / 80 : ℝ) * (mTot : ℝ) :=
      max_eq_right (by linarith)
    have hmem := (GridI.ofRatParts_mem ((43 * mTot * 800 + b * 80 : ℕ) : ℤ) (den := 80 * 800) (by decide)).2
    have hrat : (((43 * mTot * 800 + b * 80 : ℕ) : ℤ) : ℝ) / ((80 * 800 : ℕ) : ℝ) =
        (43 / 80 : ℝ) * (mTot : ℝ) + (b : ℝ) / 800 := by push_cast; ring
    rw [hrat] at hmem
    linarith

theorem progressionSum_linear_eq_cesaro (N d : ℕ) :
    progressionSum .linear N d =
      smoothedPsiAPCoprime
        BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel (N : ℝ) 1 d N := by
  have hPhi1 : BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel 1 = 0 := by
    simp [BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel]
  rw [smoothedPsiAPCoprime_one_eq_range_dvd _ hPhi1 N d]
  unfold progressionSum vonMangoldtWeight modeWeight
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnN : n < N := (Finset.mem_filter.mp hn).1 |> Finset.mem_range.mp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hnN)
  have hdiv : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hnN.le)
  have hdiv_nn : 0 ≤ (n : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg n) hNpos.le
  simp [BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel, hdiv, hdiv_nn]

theorem abs_progressionRem_linear_le_coarse
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N d b mTot : ℕ} (hd_pos : 0 < d) (hd_odd : Odd d) (hcop : Nat.Coprime N d)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (b : ℝ))
    (hdM : Real.log (d : ℝ) ≤ (mTot : ℝ))
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |progressionRem .linear N d| ≤
      Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ)) := by
  have : NeZero d := ⟨hd_pos.ne'⟩
  have h1 := linear_progression_error_bound_plain hGRH hd_odd hcop hLN42 hdN
  have h2 := linearCoarseCoeff_le_hi' hdM hNb
  have hrem_eq : progressionRem .linear N d =
      smoothedPsiAPCoprime
        BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel (N : ℝ) 1 d N -
      ((N : ℝ) / 2) / (Nat.totient d : ℝ) := by
    unfold progressionRem modeVolumeX modeNormConst
    rw [progressionSum_linear_eq_cesaro]
  rw [hrem_eq]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- Exact expansion of a `FinDivSieve N` applied to `vonMangoldtWeight .linear N` in a progression `q ∣ N - n`. -/
theorem sum_finDivSieve_mul_vonMangoldt_eq {N q : ℕ} (S : FinDivSieve N)
    (hq_cop : ∀ d ∈ S.supp, Nat.Coprime q d) :
    (∑ n ∈ (Finset.range N).filter (fun n => q ∣ N - n),
        S.eval (N - n) * vonMangoldtWeight .linear N n) =
      modeVolumeX .linear (N : ℝ) * totientInv q * S.main +
      ∑ d ∈ S.supp, S.wt d * progressionRem .linear N (q * d) := by
  have hswap :
      (∑ n ∈ (Finset.range N).filter (fun n => q ∣ N - n),
          S.eval (N - n) * vonMangoldtWeight .linear N n) =
        ∑ d ∈ S.supp, S.wt d * progressionSum .linear N (q * d) := by
    unfold FinDivSieve.eval
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    unfold progressionSum
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    have hcop := hq_cop d hd
    refine Finset.sum_congr rfl fun n _ => ?_
    have hiff : q * d ∣ N - n ↔ q ∣ N - n ∧ d ∣ N - n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    simp only [hiff]
    by_cases h1 : q ∣ N - n <;> by_cases h2 : d ∣ N - n <;> simp [h1, h2]
  rw [hswap]
  have hsplit : ∀ d ∈ S.supp,
      S.wt d * progressionSum .linear N (q * d) =
        modeVolumeX .linear (N : ℝ) * totientInv q * (S.wt d * totientInv d) +
        S.wt d * progressionRem .linear N (q * d) := fun d hd => by
    unfold progressionRem
    have htot : (Nat.totient (q * d) : ℝ)⁻¹ = totientInv q * totientInv d := by
      have h1 := totientInv_mul (hq_cop d hd)
      unfold totientInv at h1 ⊢
      simpa [one_div] using h1
    rw [div_eq_mul_inv, htot]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- Lower sieve bound on `sievedVonMangoldt .linear N Z` from an explicit lower `FinDivSieve N`. -/
theorem finDivSieve_lower_sievedVonMangoldt
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N b mTot : ℕ} (heven : Even N) {Z : ℝ}
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (b : ℝ))
    (hmTotN : (mTot : ℝ) ≤ Real.log (N : ℝ))
    (S_lo : FinDivSieve N)
    (hev : ∀ m, S_lo.eval m ≤ (if ∀ p ∈ allOddSievePrimes N Z, ¬ p ∣ m then (1 : ℝ) else 0))
    (hml : S_lo.maxLog (mTot : ℝ)) :
    modeVolumeX .linear (N : ℝ) * S_lo.main -
      S_lo.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ))) ≤
      sievedVonMangoldt .linear N Z := by
  have h1 :
      (∑ n ∈ (Finset.range N).filter (fun n => 1 ∣ N - n),
          S_lo.eval (N - n) * vonMangoldtWeight .linear N n) ≤
        sievedVonMangoldt .linear N Z := by
    have hfilt1 : (Finset.range N).filter (fun n => 1 ∣ N - n) = Finset.range N := by
      ext n; simp
    rw [hfilt1]
    unfold sievedVonMangoldt
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp hn).le
    have hvw_nn : 0 ≤ vonMangoldtWeight .linear N n := vonMangoldtWeight_nonneg .linear hnN
    have hiff : (∀ p ∈ allOddSievePrimes N Z, ¬ p ∣ N - n) ↔
        (∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      constructor
      · intro h r hr hrN hrZ
        have hr_ne2 : r ≠ 2 := fun h2 => hrN (h2 ▸ even_iff_two_dvd.mp heven)
        have hr3 : 2 < r := by have := hr.two_le; omega
        have hr_fl : r ≤ Nat.floor Z := Nat.le_floor hrZ
        exact h r (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr3, hr_fl⟩, hr, hrN⟩)
      · intro h r hr
        simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hr
        have hZ0 : 0 ≤ Z := by
          by_contra hlt
          have hfl0 : Nat.floor Z = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        exact h r hr.2.1 hr.2.2 ((Nat.cast_le.mpr hr.1.2).trans (Nat.floor_le hZ0))
    have hstep := mul_le_mul_of_nonneg_right (hev (N - n)) hvw_nn
    simp only [hiff] at hstep
    by_cases hc : ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n
    · simpa [hc] using hstep
    · simpa [hc] using hstep
  have hexp := sum_finDivSieve_mul_vonMangoldt_eq (q := 1) S_lo (fun _ _ => Nat.coprime_one_left _)
  rw [totientInv_one, mul_one] at hexp
  have hrem_bd :
      |∑ d ∈ S_lo.supp, S_lo.wt d * progressionRem .linear N (1 * d)| ≤
        S_lo.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold FinDivSieve.l1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_progressionRem_linear_le_coarse hGRH (S_lo.hpos d hd) (S_lo.hodd d hd) (S_lo.hcop d hd)
        hLN42 hNb (hml d hd) ((hml d hd).trans hmTotN)) (abs_nonneg _)
  have hneg := neg_le_of_abs_le hrem_bd
  linarith

/-- Upper sieve bound on `∑ p ∈ (sievedPrimesReal N Z).filter (q^pPower ∣ N - p), primeShiftWeight .linear N p`
    for any odd prime `q > Z` coprime to `N` and `pPower ∈ {1, 2}`! -/
theorem finDivSieve_upper_sievedPrimes_pow
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N b mTot q pPower : ℕ} (heven : Even N) {Z : ℝ}
    (hq_prime : q.Prime) (hq_ndvd : ¬ q ∣ N) (hq_gtZ : Z < (q : ℝ))
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hNb : Real.log (N : ℝ) ≤ (b : ℝ))
    (hmTotN : (mTot : ℝ) ≤ Real.log (N : ℝ))
    (S_up : FinDivSieve N)
    (hpr : S_up.primesIn (allOddSievePrimes N Z))
    (hev : ∀ m, (if ∀ p ∈ allOddSievePrimes N Z, ¬ p ∣ m then (1 : ℝ) else 0) ≤ S_up.eval m)
    {L_sieve : ℝ} (hml : S_up.maxLog L_sieve)
    (hlog_tot : (pPower : ℝ) * Real.log (q : ℝ) + L_sieve ≤ (mTot : ℝ)) :
    (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p), primeShiftWeight .linear N p) ≤
      modeVolumeX .linear (N : ℝ) * totientInv (q ^ pPower) * S_up.main +
      S_up.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ))) := by
  have hq_odd : Odd q := hq_prime.odd_of_ne_two fun h2 => hq_ndvd (h2 ▸ even_iff_two_dvd.mp heven)
  have hqpow_odd : Odd (q ^ pPower) := hq_odd.pow
  have hqpow_pos : 0 < q ^ pPower := pow_pos hq_prime.pos pPower
  have hqpow_copN : Nat.Coprime N (q ^ pPower) :=
    ((hq_prime.coprime_iff_not_dvd.mpr hq_ndvd).symm).pow_right pPower
  have hqpow_copS : ∀ d ∈ S_up.supp, Nat.Coprime (q ^ pPower) d := fun d hd => by
    refine Nat.Coprime.pow_left pPower ?_
    refine hq_prime.coprime_iff_not_dvd.mpr fun hqd => ?_
    have hmem := hpr d hd q hq_prime hqd
    simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hmem
    have hZ0 : 0 ≤ Z := by
      by_contra hlt
      have hfl0 : Nat.floor Z = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have hle : (q : ℝ) ≤ Z := (Nat.cast_le.mpr hmem.1.2).trans (Nat.floor_le hZ0)
    linarith
  have h1 :
      (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p), primeShiftWeight .linear N p) ≤
        ∑ n ∈ (Finset.range N).filter (fun n => q ^ pPower ∣ N - n),
          S_up.eval (N - n) * vonMangoldtWeight .linear N n := by
    have hsub : (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p) ⊆
        (Finset.range N).filter (fun n => q ^ pPower ∣ N - n) := fun p hp => by
      simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
    have hpt : ∀ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p),
        primeShiftWeight .linear N p ≤ S_up.eval (N - p) * vonMangoldtWeight .linear N p := fun p hp => by
      simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
      rw [← vonMangoldtWeight_eq_primeShiftWeight .linear hp.1.2.1]
      have hvw_nn : 0 ≤ vonMangoldtWeight .linear N p := vonMangoldtWeight_nonneg .linear hp.1.1.le
      have hno : ∀ r ∈ allOddSievePrimes N Z, ¬ r ∣ N - p := fun r hr => by
        simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hr
        have hZ0 : 0 ≤ Z := by
          by_contra hlt
          have hfl0 : Nat.floor Z = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        exact hp.1.2.2.2 r hr.2.1 ((Nat.cast_le.mpr hr.1.2).trans (Nat.floor_le hZ0))
      have hge1 : (1 : ℝ) ≤ S_up.eval (N - p) := by
        have h := hev (N - p)
        have hite : (if ∀ r ∈ allOddSievePrimes N Z, ¬ r ∣ N - p then (1 : ℝ) else 0) = 1 := by
          split_ifs; rfl
        rwa [hite] at h
      calc vonMangoldtWeight .linear N p = 1 * vonMangoldtWeight .linear N p := (one_mul _).symm
        _ ≤ S_up.eval (N - p) * vonMangoldtWeight .linear N p := mul_le_mul_of_nonneg_right hge1 hvw_nn
    have hnn : ∀ n ∈ (Finset.range N).filter (fun n => q ^ pPower ∣ N - n),
        0 ≤ S_up.eval (N - n) * vonMangoldtWeight .linear N n := fun n hn => by
      have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
      have hI_nn : 0 ≤ (if ∀ p ∈ allOddSievePrimes N Z, ¬ p ∣ N - n then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      exact mul_nonneg (hI_nn.trans (hev (N - n))) (vonMangoldtWeight_nonneg .linear hnN)
    exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hnn n hn)
  have hexp := sum_finDivSieve_mul_vonMangoldt_eq (q := q ^ pPower) S_up hqpow_copS
  have hrem_bd :
      |∑ d ∈ S_up.supp, S_up.wt d * progressionRem .linear N (q ^ pPower * d)| ≤
        S_up.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi b mTot : ℝ) / (SCALE : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold FinDivSieve.l1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [abs_mul]
    have hlog_qd : Real.log ((q ^ pPower * d : ℕ) : ℝ) ≤ (mTot : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hqpow_pos.ne') (Nat.cast_ne_zero.mpr (S_up.hpos d hd).ne'),
        Nat.cast_pow, Real.log_pow]
      linarith [hml d hd]
    exact mul_le_mul_of_nonneg_left
      (abs_progressionRem_linear_le_coarse hGRH (Nat.mul_pos hqpow_pos (S_up.hpos d hd))
        (hqpow_odd.mul (S_up.hodd d hd)) (hqpow_copN.mul_right (S_up.hcop d hd))
        hLN42 hNb hlog_qd (hlog_qd.trans hmTotN)) (abs_nonneg _)
  have hle_abs := le_of_abs_le hrem_bd
  linarith

/-! ## 2. Exact Bin Partition, `evalCoarseBinDP_sound` & `checkCoarseWitTreeDP_sound` -/

private lemma totientInv_prime_pow_two {q : ℕ} (hq : q.Prime) :
    totientInv (q ^ 2) = (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
  unfold totientInv
  rw [Nat.totient_prime_pow hq (by decide : 0 < 2)]
  have hq1 : 1 ≤ q := hq.one_le
  simp only [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
  ring

private lemma ite_false_eq_true {c b : Bool} (h : (if c then false else b) = true) :
    c = false ∧ b = true := by cases c <;> simp_all

private lemma ite_none_eq_some {α : Type*} {c : Bool} {o : Option α} {x : α}
    (h : (if c then none else o) = some x) : c = false ∧ o = some x := by cases c <;> simp_all

private lemma ite_none_eq_some_prop {α : Type*} {P : Prop} [Decidable P] {o : Option α} {x : α}
    (h : (if P then none else o) = some x) : ¬ P ∧ o = some x := by by_cases hp : P <;> simp_all

private lemma coarse_bin_sum_le_evalCoarseBinDP
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g gDp : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    (hgDp : checkSingleCoarseGrid primes gDp = true)
    {c : CoarseCellCertDP} {dpRatio sz zDp : ℕ} {volZ : ℤ}
    {gz0 gz1 : List ℤ} {cz0 cz1 : List SciHi} {box : CoarsePrimeBin} {j pPower kDp : ℕ} {bHi : ℤ} {N : ℕ}
    (heven : Even N)
    (hpPow : pPower = 1 ∨ pPower = 2)
    (hdpEq : c.dpStep = dpRatio * c.step) (hg_step : g.step = c.step) (hgDp_step : gDp.step = c.dpStep)
    (hz_eq : zDp * c.dpStep = c.zBin * c.step)
    (hz1 : 1 ≤ zDp) (hz_le : zDp ≤ gDp.maxBin) (hz60 : zDp * c.dpStep ≤ 60000)
    (hgapZ : runGapBins primes gDp sz zDp 1 (initGapState gDp sz) = some (volZ, gz0, gz1))
    (hcntZ : runCntBins gDp sz zDp 1 (initCntState sz) = some (cz0, cz1))
    (_hvol_eq : c.volumeLo = volZ) (hvol_pos : 0 < volZ)
    (hunit_mem : SciHi.MemUpper (Real.sqrt (N : ℝ) / (modeVolumeX .linear (N : ℝ) * sieveVolume N (Real.exp ((c.zBin * c.step : ℕ) : ℝ)))) c.unitSci)
    (ha3684 : 3684 ≤ c.a) (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ))
    (hcap_bound : 5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a)
    (hz8 : 8 ≤ c.zBin * c.step) (hj_gtz : c.zBin < j) (hj_le : j ≤ g.maxBin) (hj60 : j * g.step ≤ 60000)
    (hget_box : g.bins.get j = some box)
    (hsz_pos : 0 < sz)
    (heval : evalCoarseBinDP gDp c dpRatio (sz - 1) gz0 cz0 box j pPower kDp = some bHi) :
    let Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
    let P_j := (binPrimes ((j - 1) * c.step) (j * c.step)).filter (fun q => ¬ q ∣ N)
    (∑ q ∈ P_j, ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p), primeShiftWeight .linear N p) ≤
      ((bHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
  intro Z P_j
  have hS := SCALE_real_pos
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp at hlo; have : (0 : ℝ) < (c.a : ℝ) := by exact_mod_cast (by omega : 0 < c.a)
    linarith
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hXV_pos : 0 < modeVolumeX .linear (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos .linear hNR) (sieveVolume_pos_of_even heven Z)
  have hLN42 : 4283 / 100 ≤ Real.log (N : ℝ) := by
    have : (4283 / 100 : ℝ) ≤ (c.a : ℝ) := by
      have : (3684 : ℝ) ≤ (c.a : ℝ) := by exact_mod_cast ha3684
      linarith
    linarith
  -- Unpack `evalCoarseBinDP` cleanly with zero `split_ifs` explosion!
  unfold evalCoarseBinDP at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  set massHi := if pPower == 1 then box.massHi else box.squareMassHi
  obtain ⟨hmass_neg, heval⟩ := ite_none_eq_some heval
  obtain ⟨hocc, heval⟩ := ite_none_eq_some_prop heval
  obtain ⟨hk_bad, heval⟩ := ite_none_eq_some heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  set mTot := kDp * c.dpStep + pPower * j * c.step + gDp.head.thetaCap
  cases hfee : (c.unitSci.mul ((SciHi.ofScaled12 (linearCoarseCoeffHi c.b mTot)).mul box.countSci |>.mul (headCombineUpCnt gDp.head (getListSciD cz0 kDp)))).toScaleHi with
  | none => simp [hfee] at heval
  | some fee =>
    simp only [hfee, Option.some.injEq] at heval
    have hk_lt_sz : kDp < sz := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hk_bad
      omega
    have hk_le_rem : kDp ≤ (c.ordCap - pPower * j) / dpRatio := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hk_bad
      omega
    have hocc_le : pPower * j ≤ c.ordCap := not_lt.mp hocc
    have hmTot_le_ord : mTot ≤ c.ordCap * c.step + gDp.head.thetaCap := by
      have h1 : kDp * dpRatio ≤ c.ordCap - pPower * j :=
        (Nat.le_div_iff_mul_le (by
          by_contra h0; have : dpRatio = 0 := by omega
          rw [this, zero_mul] at hdpEq
          have hgDp_s : 2 ≤ gDp.step := by
            unfold checkSingleCoarseGrid at hgDp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hgDp; omega
          omega)).mp hk_le_rem
      have h2 : kDp * c.dpStep = (kDp * dpRatio) * c.step := by rw [hdpEq]; ring
      have h3 : kDp * c.dpStep + pPower * j * c.step = (kDp * dpRatio + pPower * j) * c.step := by
        rw [h2, ← Nat.add_mul]
      have h4 : kDp * dpRatio + pPower * j ≤ c.ordCap := by omega
      have h5 := Nat.mul_le_mul_right c.step h4
      dsimp [mTot]; omega
    have hmTot_lt_N : (mTot : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : (5 : ℝ) * (mTot : ℝ) ≤ 3 * (c.a : ℝ) := by
        have h1n : 5 * mTot ≤ 3 * c.a := by
          have : 5 * mTot ≤ 5 * (c.ordCap * c.step + gDp.head.thetaCap) := by omega
          linarith
        exact_mod_cast h1n
      have ha0 : (0 : ℝ) ≤ (c.a : ℝ) := Nat.cast_nonneg _
      linarith
    -- Build upper sieve `S_up` at `(zDp, kDp)` via `coarse_sieve_upper_of_snap`!
    obtain ⟨_, hgap_nn, S_up, hS_pr, _, _, hS_ml, hS_ev, hS_main, hS_cnt⟩ :=
      coarse_sieve_upper_of_snap hGRH hprimes hgDp heven hz1 hz_le (hgDp_step ▸ hz60) hk_lt_sz hgapZ hvol_pos hcntZ
    have hZ_eq : Real.exp ((zDp * gDp.step : ℕ) : ℝ) = Z := by
      rw [hgDp_step, hz_eq]
    rw [hZ_eq] at hS_pr hS_ev hS_main
    -- Extract bin properties of `box` at `j`!
    have hj_ne1 : j ≠ 1 := by
      have hz_ge1 : 1 ≤ c.zBin := by
        by_contra h0; have : c.zBin = 0 := by omega
        rw [this, zero_mul] at hz8; omega
      omega
    have hbin := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega : 1 ≤ j) hj_le hj60 hget_box
    have hlo_eq : (if j == 1 then gridHeadCutoff g.step else (j - 1) * g.step) = (j - 1) * c.step := by
      simp [beq_false_of_ne hj_ne1, hg_step]
    have hhi_eq : j * g.step = j * c.step := by rw [hg_step]
    rw [hlo_eq, hhi_eq] at hbin
    have h8_lt_hi : 8 < j * c.step := by
      have hle : c.zBin * c.step < j * c.step := Nat.mul_lt_mul_of_pos_right hj_gtz (by
        have : 2 ≤ g.step := by
          unfold checkSingleCoarseGrid at hg; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg; omega
        omega)
      omega
    -- Apply `finDivSieve_upper_sievedPrimes_pow` to each `q ∈ P_j`!
    have hper_q : ∀ q ∈ P_j,
        (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p), primeShiftWeight .linear N p) ≤
          modeVolumeX .linear (N : ℝ) * totientInv (q ^ pPower) * S_up.main +
          S_up.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi c.b mTot : ℝ) / (SCALE : ℝ))) := by
      intro q hq
      simp only [P_j, binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hq
      have hq_gtZ : Z < (q : ℝ) := by
        have hfl_le : Nat.floor Z ≤ Nat.floor (Real.exp (((j - 1) * c.step : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right c.step (by omega : c.zBin ≤ j - 1)))
        have hlt_fl : Nat.floor Z < q := lt_of_le_of_lt hfl_le hq.1.1.1
        exact (Nat.lt_floor_add_one Z).trans_le (by exact_mod_cast hlt_fl)
      have hq_log : Real.log (q : ℝ) ≤ ((j * c.step : ℕ) : ℝ) := by
        rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hq.1.2.1.pos)]
        exact (Nat.cast_le.mpr hq.1.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
      have hlog_tot : (pPower : ℝ) * Real.log (q : ℝ) + ((kDp * gDp.step + gDp.head.thetaCap : ℕ) : ℝ) ≤ (mTot : ℝ) := by
        have h1 : (pPower : ℝ) * Real.log (q : ℝ) ≤ (pPower : ℝ) * ((j * c.step : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hq_log (Nat.cast_nonneg _)
        have h2 : (pPower : ℝ) * ((j * c.step : ℕ) : ℝ) + ((kDp * gDp.step + gDp.head.thetaCap : ℕ) : ℝ) = (mTot : ℝ) := by
          dsimp [mTot]; rw [hgDp_step]; push_cast; ring
        linarith
      exact finDivSieve_upper_sievedPrimes_pow hGRH heven hq.1.2.1 hq.2 hq_gtZ
        hLN42 hhi hmTot_lt_N S_up hS_pr hS_ev hS_ml hlog_tot
    -- Sum over `q ∈ P_j`!
    have hsum_le :
        (∑ q ∈ P_j, ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p), primeShiftWeight .linear N p) ≤
          (∑ q ∈ P_j, totientInv (q ^ pPower)) * (modeVolumeX .linear (N : ℝ) * S_up.main) +
          (P_j.card : ℝ) * (S_up.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi c.b mTot : ℝ) / (SCALE : ℝ)))) := by
      refine (Finset.sum_le_sum hper_q).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by ring
    -- Bound the main term by `(ceilDiv (massHi * (SCALE + gapHi)) SCALE / SCALE) * (X * V)`!
    set gapHi := headCombineUpGap gDp.head (getListIntD gz0 kDp)
    have hmass_ge0 : 0 ≤ massHi := by
      simp only [bltInt_eq, decide_eq_false_iff_not, not_lt] at hmass_neg; exact hmass_neg
    have htot_sum_le : ∑ q ∈ P_j, totientInv (q ^ pPower) ≤ (massHi : ℝ) / (SCALE : ℝ) := by
      rcases hpPow with rfl | rfl
      · simp only [massHi, beq_self_eq_true, ↓reduceIte, pow_one]
        have heq : ∑ q ∈ P_j, totientInv q = ∑ q ∈ P_j, (1 : ℝ) / ((q : ℝ) - 1) :=
          Finset.sum_congr rfl fun q hq => totientInv_prime (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
        rw [heq]
        have hsub_le : ∑ q ∈ P_j, (1 : ℝ) / ((q : ℝ) - 1) ≤
            ∑ q ∈ binPrimes ((j - 1) * c.step) (j * c.step), (1 : ℝ) / ((q : ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun q => ¬ q ∣ N) (binPrimes ((j - 1) * c.step) (j * c.step))) fun q hq _ => by
            simp only [binPrimes, Finset.mem_filter] at hq
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.2.2
            exact div_nonneg zero_le_one (by linarith)
        exact hsub_le.trans (hbin.2.2.2.2.2.2.1.1 h8_lt_hi)
      · simp only [massHi, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        have heq : ∑ q ∈ P_j, totientInv (q ^ 2) = ∑ q ∈ P_j, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
          Finset.sum_congr rfl fun q hq => totientInv_prime_pow_two (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
        rw [heq]
        have hsub_le : ∑ q ∈ P_j, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
            ∑ q ∈ binPrimes ((j - 1) * c.step) (j * c.step), (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun q => ¬ q ∣ N) (binPrimes ((j - 1) * c.step) (j * c.step))) fun q hq _ => by
            simp only [binPrimes, Finset.mem_filter] at hq
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.2.2
            exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
        exact hsub_le.trans hbin.2.2.2.2.2.2.2.1
    have hmain_bd :
        (∑ q ∈ P_j, totientInv (q ^ pPower)) * (modeVolumeX .linear (N : ℝ) * S_up.main) ≤
          ((ceilDiv (massHi * (SCALE + gapHi)) SCALE : ℝ) / (SCALE : ℝ)) *
            (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
      have htot_nn : 0 ≤ ∑ q ∈ P_j, totientInv (q ^ pPower) := Finset.sum_nonneg fun _ _ => totientInv_nonneg _
      have hX_pos : 0 < modeVolumeX .linear (N : ℝ) := modeVolumeX_pos .linear hNR
      have hS_main_le : modeVolumeX .linear (N : ℝ) * S_up.main ≤
          ((SCALE + gapHi : ℤ) : ℝ) / (SCALE : ℝ) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
        have h1 := mul_le_mul_of_nonneg_left hS_main hX_pos.le
        have hrew : ((SCALE + gapHi : ℤ) : ℝ) / (SCALE : ℝ) = 1 + (gapHi : ℝ) / (SCALE : ℝ) := by
          push_cast; rw [add_div, div_self hS.ne']
        rw [hrew]; linarith
      have h1 : (∑ q ∈ P_j, totientInv (q ^ pPower)) * (modeVolumeX .linear (N : ℝ) * S_up.main) ≤
          ((massHi : ℝ) / (SCALE : ℝ)) * (((SCALE + gapHi : ℤ) : ℝ) / (SCALE : ℝ) *
            (modeVolumeX .linear (N : ℝ) * sieveVolume N Z)) := by
        have hSG_nn : 0 ≤ ((SCALE + gapHi : ℤ) : ℝ) / (SCALE : ℝ) :=
          div_nonneg (by exact_mod_cast (by have := SCALE_nonneg; omega : (0 : ℤ) ≤ SCALE + gapHi)) hS.le
        exact (mul_le_mul_of_nonneg_left hS_main_le htot_nn).trans
          (mul_le_mul_of_nonneg_right htot_sum_le (mul_nonneg hSG_nn hXV_pos.le))
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (massHi * (SCALE + gapHi)) SCALE_pos) hS.le
      have hrew : ((massHi : ℝ) / (SCALE : ℝ)) * (((SCALE + gapHi : ℤ) : ℝ) / (SCALE : ℝ)) =
          ((massHi * (SCALE + gapHi) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      calc (∑ q ∈ P_j, totientInv (q ^ pPower)) * (modeVolumeX .linear (N : ℝ) * S_up.main)
          ≤ (((massHi : ℝ) / (SCALE : ℝ)) * (((SCALE + gapHi : ℤ) : ℝ) / (SCALE : ℝ))) *
              (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by linarith
        _ ≤ ((ceilDiv (massHi * (SCALE + gapHi)) SCALE : ℝ) / (SCALE : ℝ)) *
              (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) :=
            mul_le_mul_of_nonneg_right (hrew.le.trans hcd) hXV_pos.le
    -- Bound the remainder term by `(fee / SCALE) * (X * V)`!
    have hrem_bd :
        (P_j.card : ℝ) * (S_up.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi c.b mTot : ℝ) / (SCALE : ℝ)))) ≤
          ((fee : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
      have hcoeff_nn : (0 : ℝ) ≤ (linearCoarseCoeffHi c.b mTot : ℝ) / (SCALE : ℝ) := by
        have h0 := linearCoarseCoeff_le_hi' (b := c.b) (mTot := mTot) (logD := 0) (logN := 0)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hpos : (0 : ℝ) ≤ max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * 0) + 0 / 800 := by
          have : (0 : ℝ) ≤ 3127 / 500 := by norm_num
          linarith [le_max_left (3127 / 500 : ℝ) ((43 / 80 : ℝ) * 0)]
        linarith
      have hcoeff_mem : SciHi.MemUpper ((linearCoarseCoeffHi c.b mTot : ℝ) / (SCALE : ℝ))
          (SciHi.ofScaled12 (linearCoarseCoeffHi c.b mTot)) :=
        SciHi.ofScaled12_mem hcoeff_nn le_rfl
      have hcard_le : (P_j.card : ℝ) ≤ ((binPrimes ((j - 1) * c.step) (j * c.step)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hcard_mem : SciHi.MemUpper (P_j.card : ℝ) box.countSci :=
        ⟨hbin.2.2.2.2.1.1, hcard_le.trans hbin.2.2.2.2.1.2⟩
      have hm1 := SciHi.mul_mem hcoeff_nn (Nat.cast_nonneg _) hcoeff_mem hcard_mem
      have hm2 := SciHi.mul_mem (mul_nonneg hcoeff_nn (Nat.cast_nonneg _)) (FinDivSieve.l1_nonneg S_up) hm1 hS_cnt
      have hm3 := SciHi.mul_mem (by positivity) (mul_nonneg (mul_nonneg hcoeff_nn (Nat.cast_nonneg _)) (FinDivSieve.l1_nonneg S_up))
        hunit_mem hm2
      have hto := SciHi.toScaleHi_mem hm3 hfee
      have hrew : (P_j.card : ℝ) * (S_up.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi c.b mTot : ℝ) / (SCALE : ℝ)))) =
          (Real.sqrt (N : ℝ) / (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) *
            (((linearCoarseCoeffHi c.b mTot : ℝ) / (SCALE : ℝ)) * (P_j.card : ℝ) * S_up.l1)) *
            (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hXV_pos.ne']; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hto hXV_pos.le
    rw [← heval]
    have hcast : ((ceilDiv (massHi * (SCALE + gapHi)) SCALE + fee : ℤ) : ℝ) / (SCALE : ℝ) =
        (ceilDiv (massHi * (SCALE + gapHi)) SCALE : ℝ) / (SCALE : ℝ) + (fee : ℝ) / (SCALE : ℝ) := by
      push_cast; ring
    rw [hcast, add_mul]
    linarith

private lemma checkCoarseWitTreeDP_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g gDp : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    (hgDp : checkSingleCoarseGrid primes gDp = true)
    {c : CoarseCellCertDP} {dpRatio sz zDp : ℕ} {volZ : ℤ}
    {gz0 gz1 : List ℤ} {cz0 cz1 : List SciHi} {pPower : ℕ} {N : ℕ}
    (heven : Even N) (hpPow : pPower = 1 ∨ pPower = 2)
    (hdpEq : c.dpStep = dpRatio * c.step) (hg_step : g.step = c.step) (hgDp_step : gDp.step = c.dpStep)
    (hz_eq : zDp * c.dpStep = c.zBin * c.step)
    (hz1 : 1 ≤ zDp) (hz_le : zDp ≤ gDp.maxBin) (hz60 : zDp * c.dpStep ≤ 60000)
    (hgapZ : runGapBins primes gDp sz zDp 1 (initGapState gDp sz) = some (volZ, gz0, gz1))
    (hcntZ : runCntBins gDp sz zDp 1 (initCntState sz) = some (cz0, cz1))
    (hvol_eq : c.volumeLo = volZ) (hvol_pos : 0 < volZ)
    (hunit_mem : SciHi.MemUpper (Real.sqrt (N : ℝ) / (modeVolumeX .linear (N : ℝ) * sieveVolume N (Real.exp ((c.zBin * c.step : ℕ) : ℝ)))) c.unitSci)
    (ha3684 : 3684 ≤ c.a) (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ))
    (hcap_bound : 5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a)
    (hz8 : 8 ≤ c.zBin * c.step) (hsz_pos : 0 < sz)
    (hmax_ok : ∀ j, c.zBin < j → j ≤ c.ordCap → j ≤ g.maxBin ∧ j * g.step ≤ 60000) :
    ∀ (t : WitRunTree) (j0 jEnd : ℕ) (tot : ℤ),
      c.zBin < j0 → jEnd ≤ c.ordCap + 1 →
      checkCoarseWitTreeDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower j0 t = some (jEnd, tot) →
      j0 ≤ jEnd ∧
      let Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
      (∑ j ∈ Finset.Ico j0 jEnd,
        ∑ q ∈ (binPrimes ((j - 1) * c.step) (j * c.step)).filter (fun q => ¬ q ∣ N),
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p), primeShiftWeight .linear N p) ≤
        ((tot : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
  set Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
  set XV := modeVolumeX .linear (N : ℝ) * sieveVolume N Z
  let fBin : ℕ → ℝ := fun j =>
    ∑ q ∈ (binPrimes ((j - 1) * c.step) (j * c.step)).filter (fun q => ¬ q ∣ N),
      ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ pPower ∣ N - p), primeShiftWeight .linear N p
  have hrun_ok : ∀ (remLen j kDp delta : ℕ) (acc : ℤ) (jEnd : ℕ) (tot : ℤ),
      c.zBin < j → jEnd ≤ c.ordCap + 1 →
      evalCoarseRunLoopDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower remLen j kDp delta acc = some (jEnd, tot) →
      jEnd = j + remLen ∧
      (∑ i ∈ Finset.Ico j jEnd, fBin i) + ((acc : ℝ) / (SCALE : ℝ)) * XV ≤ ((tot : ℝ) / (SCALE : ℝ)) * XV := by
    intro remLen
    induction remLen with
    | zero =>
      intro j _ _ acc jEnd tot _ _ hrun
      simp only [evalCoarseRunLoopDP, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp
    | succ r' ihr =>
      intro j kDp delta acc jEnd tot hj_gt hjEnd hrun
      simp only [evalCoarseRunLoopDP] at hrun
      cases hgb : g.bins.get j with
      | none => simp [hgb] at hrun
      | some box =>
        simp only [hgb] at hrun
        cases hev : evalCoarseBinDP gDp c dpRatio (sz - 1) gz0 cz0 box j pPower kDp with
        | none => simp [hev] at hrun
        | some bHi =>
          simp only [hev] at hrun
          rcases ihr (j + 1) _ delta (acc + bHi) jEnd tot (by omega) hjEnd hrun with ⟨hj_eq, hsum_r⟩
          have hj_le_ord : j ≤ c.ordCap := by omega
          obtain ⟨hj_max, hj_60⟩ := hmax_ok j hj_gt hj_le_ord
          have hbin_le := coarse_bin_sum_le_evalCoarseBinDP hGRH hprimes hg hgDp heven hpPow
            hdpEq hg_step hgDp_step hz_eq hz1 hz_le hz60 hgapZ hcntZ hvol_eq hvol_pos hunit_mem
            ha3684 hlo hhi hcap_bound hz8 hj_gt hj_max hj_60 hgb hsz_pos hev
          have hico : Finset.Ico j jEnd = insert j (Finset.Ico (j + 1) jEnd) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem : j ∉ Finset.Ico (j + 1) jEnd := by simp
          rw [hico, Finset.sum_insert hnotmem]
          have hcast : ((acc + bHi : ℤ) : ℝ) / (SCALE : ℝ) =
              (acc : ℝ) / (SCALE : ℝ) + (bHi : ℝ) / (SCALE : ℝ) := by push_cast; ring
          rw [hcast, add_mul] at hsum_r
          exact ⟨by omega, by linarith⟩
  have htok_ok : ∀ (toks : List ℕ) (j : ℕ) (acc : ℤ) (jEnd : ℕ) (tot : ℤ),
      c.zBin < j → jEnd ≤ c.ordCap + 1 →
      evalCoarseTokenListDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower j acc toks = some (jEnd, tot) →
      j ≤ jEnd ∧
      (∑ i ∈ Finset.Ico j jEnd, fBin i) + ((acc : ℝ) / (SCALE : ℝ)) * XV ≤ ((tot : ℝ) / (SCALE : ℝ)) * XV := by
    intro toks
    induction toks with
    | nil =>
      intro j acc jEnd tot _ _ htok
      simp only [evalCoarseTokenListDP, Option.some.injEq, Prod.mk.injEq] at htok
      rcases htok with ⟨rfl, rfl⟩
      simp
    | cons tok rest iht =>
      intro j acc jEnd tot hj_gt hjEnd htok
      simp only [evalCoarseTokenListDP] at htok
      split_ifs at htok with hbad
      cases hrl : evalCoarseRunLoopDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower (tok % 512) j (tok / 512 / 4) (tok / 512 % 4) acc with
      | none => simp [hrl] at htok
      | some pMid =>
        rcases pMid with ⟨jMid, accMid⟩
        simp only [hrl] at htok
        rcases iht jMid accMid jEnd tot (by
          have hlen_gt0 : 0 < tok % 512 := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad; omega
          -- Actually we get `jMid = j + tok % 512` directly from `evalCoarseRunLoopDP`!
          have hjeq : ∀ n a b d x y z,
              evalCoarseRunLoopDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower n a b d x = some (y, z) → y = a + n := by
            intro n; induction n with
            | zero => intro a _ _ _ y _ h; simp only [evalCoarseRunLoopDP, Option.some.injEq, Prod.mk.injEq] at h; omega
            | succ n' ihn =>
              intro a b d x y z h; simp only [evalCoarseRunLoopDP] at h
              cases hgb : g.bins.get a with
              | none => simp [hgb] at h
              | some bx =>
                simp only [hgb] at h
                cases he : evalCoarseBinDP gDp c dpRatio (sz - 1) gz0 cz0 bx a pPower b with
                | none => simp [he] at h
                | some bh => simp only [he] at h; have := ihn _ _ _ _ _ _ h; omega
          have := hjeq _ _ _ _ _ _ _ hrl; omega) hjEnd htok with ⟨hmid_le, hsum_tail⟩
        rcases hrun_ok (tok % 512) j _ _ acc jMid accMid hj_gt (by omega) hrl with ⟨hjMid_eq, hsum_head⟩
        have hsplit := (Finset.sum_Ico_consecutive fBin (show j ≤ jMid by omega) hmid_le).symm
        rw [hsplit]
        exact ⟨by omega, by linarith⟩
  intro t
  induction t with
  | empty =>
    intro j0 jEnd tot _ _ hchk
    simp only [checkCoarseWitTreeDP, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    simp
  | leaf toks =>
    intro j0 jEnd tot hj0 hjEnd hchk
    have := htok_ok toks j0 0 jEnd tot hj0 hjEnd hchk
    simpa [fBin, Z, XV] using this
  | branch l r ihl ihr =>
    intro j0 jEnd tot hj0 hjEnd hchk
    simp only [checkCoarseWitTreeDP] at hchk
    cases hl : checkCoarseWitTreeDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower j0 l with
    | none => simp [hl] at hchk
    | some pL =>
      rcases pL with ⟨jMid, sumL⟩
      simp only [hl] at hchk
      cases hr : checkCoarseWitTreeDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower jMid r with
      | none => simp [hr] at hchk
      | some pR =>
        rcases pR with ⟨jEnd', sumR⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hchk
        rcases hchk with ⟨hje, rfl⟩
        subst jEnd'
        have hj0_le_mid : j0 ≤ jMid := by
          -- Tree monotonically advances `j`
          have hmono : ∀ (tr : WitRunTree) (a b : ℕ) (s : ℤ),
              checkCoarseWitTreeDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower a tr = some (b, s) → a ≤ b := by
            intro tr; induction tr with
            | empty => intro a b _ h; simp only [checkCoarseWitTreeDP, Option.some.injEq, Prod.mk.injEq] at h; omega
            | leaf ts =>
              intro a b s h
              have hmonoL : ∀ (ls : List ℕ) (x : ℕ) (ac : ℤ) (y : ℕ) (u : ℤ),
                  evalCoarseTokenListDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower x ac ls = some (y, u) → x ≤ y := by
                intro ls; induction ls with
                | nil => intro x _ y _ h'; simp only [evalCoarseTokenListDP, Option.some.injEq, Prod.mk.injEq] at h'; omega
                | cons tk tl ihtl =>
                  intro x ac y u h'; simp only [evalCoarseTokenListDP] at h'; split_ifs at h'
                  cases hrl : evalCoarseRunLoopDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower (tk % 512) x (tk / 512 / 4) (tk / 512 % 4) ac with
                  | none => simp [hrl] at h'
                  | some pm =>
                    rcases pm with ⟨xm, am⟩; simp only [hrl] at h'
                    have hjeq : ∀ n a1 b1 d1 x1 y1 z1,
                        evalCoarseRunLoopDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower n a1 b1 d1 x1 = some (y1, z1) → y1 = a1 + n := by
                      intro n; induction n with
                      | zero => intro a1 _ _ _ y1 _ h0; simp only [evalCoarseRunLoopDP, Option.some.injEq, Prod.mk.injEq] at h0; omega
                      | succ n' ihn =>
                        intro a1 b1 d1 x1 y1 z1 h0; simp only [evalCoarseRunLoopDP] at h0
                        cases hgb : g.bins.get a1 with
                        | none => simp [hgb] at h0
                        | some bx =>
                          simp only [hgb] at h0
                          cases he : evalCoarseBinDP gDp c dpRatio (sz - 1) gz0 cz0 bx a1 pPower b1 with
                          | none => simp [he] at h0
                          | some bh => simp only [he] at h0; have := ihn _ _ _ _ _ _ h0; omega
                    have := hjeq _ _ _ _ _ _ _ hrl
                    have := ihtl _ _ _ _ h'; omega
              exact hmonoL ts a 0 b s h
            | branch l1 r1 ihl1 ihr1 =>
              intro a b s h; simp only [checkCoarseWitTreeDP] at h
              cases h1 : checkCoarseWitTreeDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower a l1 with
              | none => simp [h1] at h
              | some p1 =>
                rcases p1 with ⟨m1, s1⟩; simp only [h1] at h
                cases h2 : checkCoarseWitTreeDP g gDp c dpRatio (sz - 1) gz0 cz0 pPower m1 r1 with
                | none => simp [h2] at h
                | some p2 =>
                  rcases p2 with ⟨e2, s2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  exact (ihl1 _ _ _ h1).trans (ihr1 _ _ _ h2)
          exact hmono l j0 jMid sumL hl
        rcases ihr jMid jEnd sumR (by omega) hjEnd hr with ⟨hmid_le_end, hsumR⟩
        rcases ihl j0 jMid sumL hj0 (by omega) hl with ⟨_, hsumL⟩
        have hsplit := (Finset.sum_Ico_consecutive fBin hj0_le_mid hmid_le_end).symm
        have hcast : ((sumL + sumR : ℤ) : ℝ) / (SCALE : ℝ) =
            (sumL : ℝ) / (SCALE : ℝ) + (sumR : ℝ) / (SCALE : ℝ) := by push_cast; ring
        refine ⟨hj0_le_mid.trans hmid_le_end, ?_⟩
        change ∑ j ∈ Finset.Ico j0 jEnd, fBin j ≤ _
        rw [hsplit, hcast, add_mul]
        linarith

/-! ## 3. Exact Prime Partition & Unsieved Square Tail (`tailHi`) -/

private lemma sum_mediumPrimes_eq_coarseBins {N step zBin yBin : ℕ}
    (hz1 : 1 ≤ zBin * step) (hzy : zBin ≤ yBin) (f : ℕ → ℝ) :
    (∑ q ∈ mediumPrimesReal N (Real.exp ((zBin * step : ℕ) : ℝ)) (Real.exp ((yBin * step : ℕ) : ℝ)), f q) =
      ∑ j ∈ Finset.Ico (zBin + 1) (yBin + 1),
        ∑ q ∈ (binPrimes ((j - 1) * step) (j * step)).filter (fun q => ¬ q ∣ N ∧ q < N), f q := by
  have hdisj : Set.PairwiseDisjoint (Finset.Ico (zBin + 1) (yBin + 1) : Set ℕ)
      (fun j => (binPrimes ((j - 1) * step) (j * step)).filter (fun q => ¬ q ∣ N ∧ q < N)) := by
    intro i hi j hj hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hqi hqj
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : Nat.floor (Real.exp ((i * step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j - 1) * step : ℕ) : ℝ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right step (by omega : i ≤ j - 1)))
      omega
    · have hle : Nat.floor (Real.exp ((j * step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((i - 1) * step : ℕ) : ℝ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right step (by omega : j ≤ i - 1)))
      omega
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [mediumPrimesReal, Finset.mem_biUnion, Finset.mem_Ico, binPrimes, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hqN, hqP, hq_nd, hgtZ, hleY⟩
    have hflZ : Nat.floor (Real.exp ((zBin * step : ℕ) : ℝ)) < q :=
      (Nat.floor_le (Real.exp_pos _).le).trans_lt hgtZ |> Nat.cast_lt.mp
    have hflY : q ≤ Nat.floor (Real.exp ((yBin * step : ℕ) : ℝ)) := Nat.le_floor hleY
    -- Find the least `j ∈ [zBin + 1, yBin]` such that `q ≤ ⌊exp(j * step)⌋`
    have hex : ∃ j, zBin + 1 ≤ j ∧ j ≤ yBin ∧ q ≤ Nat.floor (Real.exp ((j * step : ℕ) : ℝ)) := by
      have hz_lt_y : zBin < yBin := by
        by_contra hle; have heq : zBin = yBin := by omega
        subst heq; omega
      exact ⟨yBin, by omega, le_rfl, hflY⟩
    classical
    let j := Nat.find hex
    have hj := Nat.find_spec hex
    have hprev : Nat.floor (Real.exp (((j - 1) * step : ℕ) : ℝ)) < q := by
      by_cases hj1 : j = zBin + 1
      · rw [hj1, Nat.add_sub_cancel]; exact hflZ
      · by_contra hle; push Not at hle
        exact Nat.find_min hex (by omega : j - 1 < j) ⟨by omega, by omega, hle⟩
    have hq3 : 3 ≤ q := by
      have hfl2 : 2 ≤ Nat.floor (Real.exp ((zBin * step : ℕ) : ℝ)) := by
        have h2 : Nat.floor (Real.exp (1 : ℝ)) = 2 := by
          have := floorExpLe8_eq 1 (by decide); simpa [floorExpLe8] using this
        have h3 := Nat.floor_mono (Real.exp_le_exp.mpr
          (show (1 : ℝ) ≤ ((zBin * step : ℕ) : ℝ) by exact_mod_cast hz1))
        omega
      omega
    exact ⟨j, ⟨hj.1, by omega⟩, ⟨⟨hprev, hj.2.2⟩, hqP, hq3⟩, hq_nd, hqN⟩
  · rintro ⟨j, ⟨hj1, hj2⟩, ⟨⟨hlo_q, hhi_q⟩, hqP, _⟩, hq_nd, hqN⟩
    have hflZ : Nat.floor (Real.exp ((zBin * step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j - 1) * step : ℕ) : ℝ)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right step (by omega : zBin ≤ j - 1)))
    have hflY : Nat.floor (Real.exp ((j * step : ℕ) : ℝ)) ≤ Nat.floor (Real.exp ((yBin * step : ℕ) : ℝ)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right step (by omega : j ≤ yBin)))
    have hgtZ : Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (by omega : Nat.floor (Real.exp ((zBin * step : ℕ) : ℝ)) + 1 ≤ q))
    have hleY : (q : ℝ) ≤ Real.exp ((yBin * step : ℕ) : ℝ) :=
      (Nat.cast_le.mpr (hhi_q.trans hflY)).trans (Nat.floor_le (Real.exp_pos _).le)
    exact ⟨hqN, hqP, hq_nd, hgtZ, hleY⟩

private lemma sum_inv_sq_gt_le {T : ℝ} (hT2 : 2 ≤ T) (S : Finset ℕ)
    (hS : ∀ q ∈ S, T < (q : ℝ)) :
    (∑ q ∈ S, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ 1 / (T - 1) := by
  classical
  have hT_pos : 0 < T := by linarith
  have hfl_ge2 : 2 ≤ Nat.floor T := Nat.le_floor hT2
  set M := (S.sup id) + 1
  have hsub : S ⊆ Finset.Ico (Nat.floor T + 1) M := fun q hq => by
    rw [Finset.mem_Ico]
    have hq_gt : Nat.floor T < q := Nat.cast_lt.mp ((Nat.floor_le hT_pos.le).trans_lt (hS q hq))
    have hq_le : q ≤ S.sup id := Finset.le_sup (f := id) hq
    exact ⟨by omega, by omega⟩
  have hstep1 : ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Ico (Nat.floor T + 1) M, (1 : ℝ) / ((k : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have htele : ∀ a b : ℕ, 2 ≤ a →
      ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
    intro a b ha2
    by_cases hab : b ≤ a
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      have : (0 : ℝ) < (a : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        linarith
      positivity
    · have hpt : ∀ k ∈ Finset.Ico a b,
          (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := fun k hk => by
        have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
        have hkm : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hkm.ne' hk0.ne', one_mul, mul_one, sub_sub_cancel]
        exact one_div_le_one_div_of_le (mul_pos hkm hk0) (by nlinarith)
      have htel : ∑ k ∈ Finset.Ico a b, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
        have hba : a ≤ b := by omega
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hba
        clear hab hpt hba
        induction n with
        | zero => simp
        | succ n' ihn =>
          rw [show a + (n' + 1) = (a + n') + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihn]
          push_cast; ring
      have h2 := (Finset.sum_le_sum hpt).trans htel.le
      have hb_pos : (0 : ℝ) < (b : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
        linarith
      have : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) := by positivity
      linarith
  have h2 := hstep1.trans (htele (Nat.floor T + 1) M (by omega))
  have hfl_gt : T - 1 ≤ ((Nat.floor T + 1 : ℕ) : ℝ) - 1 := by
    push_cast; linarith [Nat.lt_floor_add_one T]
  exact h2.trans (one_div_le_one_div_of_le (by linarith) hfl_gt)

/-! ## 4. Master Ordinary Clearance Theorem (`coarseOrdinaryLoDP_sound`) -/

/-- Exact integer-scaled ordinary clearance computed by `checkCoarseCellDP`. -/
def coarseOrdLoDP (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (c : CoarseCellCertDP) : Option Int := do
  let dpRatio := if c.dpStep == c.step then 1 else if c.dpStep == 2 * c.step then 2 else 0
  if dpRatio == 0 then none else
  let g ← findCoarseGrid gs c.step
  let gDp ← findCoarseGrid gs c.dpStep
  let traj ← findDpTraj trajs c.dpStep
  let zDp := c.zBin / dpRatio
  let (_, gz0, _) ← traj.gapSnaps.get (zDp / 2)
  let (cz0, _) ← traj.cntSnaps.get (zDp / 2)
  let maxKDp := traj.sz - 1
  let lCoeff := SciHi.ofScaled12 (linearCoarseCoeffHi c.b (c.lowerCapDp * c.dpStep + gDp.head.thetaCap))
  let lowerCharge ← (c.unitSci.mul (lCoeff.mul c.lowerCountSci)).toScaleHi
  let lowerLo := SCALE - c.lowerGapHi - lowerCharge
  let (jEnd1, firstSum) ← checkCoarseWitTreeDP g gDp c dpRatio maxKDp gz0 cz0 1 (c.zBin + 1) c.firstWits
  if jEnd1 != c.yBin + 1 then none else
  let subtractionHi := ceilDiv firstSum 2
  let sqCutoff := c.ordCap / 2
  let (jEnd2, sqSum) ← checkCoarseWitTreeDP g gDp c dpRatio maxKDp gz0 cz0 2 (c.zBin + 1) c.squareWits
  if jEnd2 != sqCutoff + 1 then none else
  some (lowerLo - subtractionHi - sqSum - (c.tailHi + c.endpointOrdHi))

/-- Clean unpacked certificate fields from `checkCoarseCellDP gs trajs envTab c = true`,
    shared across `CoarseOrdinarySoundness`, `CoarseSwitchedSoundness`, and `CoarseLinearBridge`. -/
structure UnpackedCoarseCellDP (gs : CoarseSharedGrids) (trajs : List CoarseDpGridTraj)
    (envTab : CoarseEnvTab) (c : CoarseCellCertDP) where
  dpRatio : ℕ
  hdpRatio_def : dpRatio = if c.dpStep == c.step then 1 else if c.dpStep == 2 * c.step then 2 else 0
  hdpRatio_cases : (dpRatio = 1 ∧ c.dpStep = c.step) ∨ (dpRatio = 2 ∧ c.dpStep = 2 * c.step)
  hstep_valid : c.step = 2 ∨ c.step = 4 ∨ c.step = 8 ∨ c.step = 16 ∨ c.step = 32
  ha3684 : 3684 ≤ c.a
  hab : c.a + 1 ≤ c.b
  hz4 : 4 ≤ c.zBin
  hz_mod4 : c.zBin % 4 = 0
  hy_mod4 : c.yBin % 4 = 0
  hcut_mod4 : c.cutoff % 4 = 0
  hzy4 : c.zBin + 4 ≤ c.yBin
  hy_ord : c.yBin ≤ c.ordCap
  hz_cut : c.zBin ≤ c.cutoff
  hcut_lt_y : c.cutoff * c.step + 1 ≤ c.yBin * c.step
  hb_lt_zy : c.b + 1 ≤ (c.zBin + 3 * c.yBin) * c.step
  hz8 : 8 ≤ c.zBin * c.step
  hy8 : 8 ≤ c.yBin * c.step
  hzDp_even : (c.zBin / dpRatio) % 2 = 0
  hcutDp_even : (c.cutoff / dpRatio) % 2 = 0
  hlow_ge_z : c.zBin / dpRatio ≤ c.lowerCapDp
  hlow_le_ord : c.lowerCapDp ≤ c.ordCap / dpRatio
  hsw_le_ord : c.swCap ≤ c.ordCap
  g : CoarsePrimeGrid
  gDp : CoarsePrimeGrid
  traj : CoarseDpGridTraj
  hfg : findCoarseGrid gs c.step = some g
  hfgDp : findCoarseGrid gs c.dpStep = some gDp
  hftr : findDpTraj trajs c.dpStep = some traj
  hcap_bound : 5 * c.ordCap * c.step + 5 * gDp.head.thetaCap ≤ 3 * c.a
  hzIdx_le : (c.zBin / dpRatio) / 2 ≤ traj.zMaxIdx
  hcutIdx_le : (c.cutoff / dpRatio) / 2 ≤ traj.cMaxIdx
  hlow_lt_sz : c.lowerCapDp + 1 ≤ traj.sz
  hsw_lt_sz : c.swCap / dpRatio + 1 ≤ traj.sz
  volZ : ℤ
  gz0 : List ℤ
  gz1 : List ℤ
  cz0 : List SciHi
  cz1 : List SciHi
  volCut : ℤ
  gCut0 : List ℤ
  gCut1 : List ℤ
  hgz : traj.gapSnaps.get ((c.zBin / dpRatio) / 2) = some (volZ, gz0, gz1)
  hcz : traj.cntSnaps.get ((c.zBin / dpRatio) / 2) = some (cz0, cz1)
  hgc : traj.gapSnaps.get ((c.cutoff / dpRatio) / 2) = some (volCut, gCut0, gCut1)
  hvolZ_pos : 0 < volZ
  hvolCut_pos : 0 < volCut
  hvol_eq : c.volumeLo = volZ
  hlowGap_eq : c.lowerGapHi = headCombineLoGap gDp.head (getListIntD gz0 c.lowerCapDp) (getListIntD gz1 c.lowerCapDp)
  hlowCnt_eq : c.lowerCountSci = headCombineLoCnt gDp.head (getListSciD cz0 c.lowerCapDp) (getListSciD cz1 c.lowerCapDp)
  hsg_eq : c.sieveGapHi = headCombineUpGap gDp.head (getListIntD gCut0 (c.swCap / dpRatio))
  hm0_eq : c.m0 = (expSciHiRat (((c.swCap / dpRatio) * c.dpStep + gDp.head.thetaCap : ℕ) : ℤ) 1,
      (expSciHiRat (((c.swCap / dpRatio) * c.dpStep + gDp.head.thetaCap : ℕ) : ℤ) 1).mul
        (SciHi.ofNat ((c.swCap / dpRatio) * c.dpStep + gDp.head.thetaCap)))
  hmHalf_eq : c.mHalf = ((((⟨SCALE, -10⟩ : SciHi).divPosLo volCut).mul
        (expSciHiRat (((c.swCap / dpRatio) * c.dpStep + gDp.head.thetaCap : ℕ) : ℤ) 2)),
      ((((⟨SCALE, -10⟩ : SciHi).divPosLo volCut).mul
        (expSciHiRat (((c.swCap / dpRatio) * c.dpStep + gDp.head.thetaCap : ℕ) : ℤ) 2)).mul
        (SciHi.ofNat ((c.swCap / dpRatio) * c.dpStep + gDp.head.thetaCap))))
  hm1_eq : c.m1 = ((⟨SCALE, -10⟩ : SciHi).divPosLo volCut,
      ((⟨SCALE, -10⟩ : SciHi).divPosLo volCut).mul
        (SciHi.ofNat ((c.swCap / dpRatio) * c.dpStep + gDp.head.thetaCap)))
  hunit_eq : c.unitSci = ((SciHi.ofNat 2).mul (expSciHiRat (-(c.a : ℤ)) 2)).divPosLo c.volumeLo
  hswNorm_eq : c.swNormSci = ((SciHi.ofNat (2 * c.a)).mul (expSciHiRat (-(c.a : ℤ)) 2)).divPosLo c.volumeLo
  htail_eq : c.tailHi = ceilDiv ((c.b : ℤ) * SCALE) (2 * c.volumeLo * (SCALE - 1)) + 1
  hendOrd_to : (((SciHi.ofNat (6 * c.a)).mul (expSciHiRat (-(c.a : ℤ)) 2)).divPosLo c.volumeLo).toScaleHi = some c.endpointOrdHi
  hswEnd_to : (((SciHi.ofNat (2 * c.b)).mul (expSciHiRat (((c.cutoff * c.step : ℕ) : ℤ) - (c.a : ℤ)) 1)).divPosLo c.volumeLo).toScaleHi = some c.swEndHi
  hvr_eq : computeVolumeRatioHi gDp c.b c.dpStep (c.zBin / dpRatio) (c.cutoff / dpRatio) = some c.volumeRatioHi
  hsm_eq : c.smoothedMassHi = computeCoarseSmoothedMass gs g c.a c.b c.step c.zBin c.yBin c.cutoff (buildCoarseFamilyWindows c.b c.step c.zBin c.yBin)
  lowerCharge : ℤ
  hlchg : (c.unitSci.mul ((SciHi.ofScaled12 (linearCoarseCoeffHi c.b (c.lowerCapDp * c.dpStep + gDp.head.thetaCap))).mul c.lowerCountSci)).toScaleHi = some lowerCharge
  firstSum : ℤ
  hfw : checkCoarseWitTreeDP g gDp c dpRatio (traj.sz - 1) gz0 cz0 1 (c.zBin + 1) c.firstWits = some (c.yBin + 1, firstSum)
  hz_le_sq : c.zBin ≤ c.ordCap / 2
  sqSum : ℤ
  hsw : checkCoarseWitTreeDP g gDp c dpRatio (traj.sz - 1) gz0 cz0 2 (c.zBin + 1) c.squareWits = some (c.ordCap / 2 + 1, sqSum)
  hpm_nn : 0 ≤ ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE
  combSci : SciHi
  hfold : foldCoarseFamiliesCheckedDP gs envTab c c.families (buildCoarseFamilyWindows c.b c.step c.zBin c.yBin) SciHi.zero = some combSci
  remHi : ℤ
  hrem_to : (c.swNormSci.mul combSci).toScaleHi = some remHi
  hrem_nn : 0 ≤ remHi
  hnet_eq : c.netMarginLo = ((SCALE - c.lowerGapHi - lowerCharge) - ceilDiv firstSum 2 - sqSum - (c.tailHi + c.endpointOrdHi)) -
      ceilDiv (c.smoothedMassHi * ceilDiv (c.volumeRatioHi * (SCALE + c.sieveGapHi)) SCALE) SCALE - remHi - c.swEndHi
  hnet_pos : 0 < c.netMarginLo

theorem unpack_checkCoarseCellDP {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {c : CoarseCellCertDP}
    (hok : checkCoarseCellDP gs trajs envTab c = true) :
    Nonempty (UnpackedCoarseCellDP gs trajs envTab c) := by
  unfold checkCoarseCellDP at hok
  dsimp only at hok
  obtain ⟨hst, hok⟩ := ite_false_eq_true hok
  set dpRatio := if c.dpStep == c.step then 1 else if c.dpStep == 2 * c.step then 2 else 0
  obtain ⟨hrat, hok⟩ := ite_false_eq_true hok
  obtain ⟨h1, hok⟩ := ite_false_eq_true hok
  obtain ⟨h2, hok⟩ := ite_false_eq_true hok
  obtain ⟨h3, hok⟩ := ite_false_eq_true hok
  obtain ⟨h4, hok⟩ := ite_false_eq_true hok
  obtain ⟨h5, hok⟩ := ite_false_eq_true hok
  obtain ⟨h6, hok⟩ := ite_false_eq_true hok
  obtain ⟨h7, hok⟩ := ite_false_eq_true hok
  obtain ⟨h8, hok⟩ := ite_false_eq_true hok
  obtain ⟨_, hok⟩ := ite_false_eq_true hok
  simp only [Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at hst h1 h2 h3 h4 h5 h6 h7 h8
  cases hfg : findCoarseGrid gs c.step with
  | none => simp [hfg] at hok
  | some g =>
    cases hfgDp : findCoarseGrid gs c.dpStep with
    | none => simp [hfg, hfgDp] at hok
    | some gDp =>
      cases hftr : findDpTraj trajs c.dpStep with
      | none => simp [hfg, hfgDp, hftr] at hok
      | some traj =>
        simp only [hfg, hfgDp, hftr] at hok
        obtain ⟨hcap, hok⟩ := ite_false_eq_true hok
        obtain ⟨hidx, hok⟩ := ite_false_eq_true hok
        obtain ⟨hsz, hok⟩ := ite_false_eq_true hok
        simp only [Bool.not_eq_false', Bool.and_eq_true, Nat.ble_eq] at hcap hidx hsz
        cases hgz : traj.gapSnaps.get ((c.zBin / dpRatio) / 2) with
        | none => simp [hgz] at hok
        | some pz =>
          obtain ⟨volZ, gz0, gz1⟩ := pz
          cases hcz : traj.cntSnaps.get ((c.zBin / dpRatio) / 2) with
          | none => simp [hgz, hcz] at hok
          | some pcz =>
            obtain ⟨cz0, cz1⟩ := pcz
            cases hgc : traj.gapSnaps.get ((c.cutoff / dpRatio) / 2) with
            | none => simp [hgz, hcz, hgc] at hok
            | some pgc =>
              obtain ⟨volCut, gCut0, gCut1⟩ := pgc
              simp only [hgz, hcz, hgc] at hok
              obtain ⟨hvol_ok, hok⟩ := ite_false_eq_true hok
              obtain ⟨hlow_eq, hok⟩ := ite_false_eq_true hok
              obtain ⟨hm_eq, hok⟩ := ite_false_eq_true hok
              obtain ⟨hsc_eq, hok⟩ := ite_false_eq_true hok
              split at hok
              · rename_i expEndOrd expSwEnd expVr he1 he2 he3
                obtain ⟨hend_eq, hok⟩ := ite_false_eq_true hok
                obtain ⟨hsm_eq, hok⟩ := ite_false_eq_true hok
                cases hlchg : (c.unitSci.mul ((SciHi.ofScaled12 (linearCoarseCoeffHi c.b (c.lowerCapDp * c.dpStep + gDp.head.thetaCap))).mul c.lowerCountSci)).toScaleHi with
                | none => simp [hlchg] at hok
                | some lowerCharge =>
                  simp only [hlchg] at hok
                  cases hfw : checkCoarseWitTreeDP g gDp c dpRatio (traj.sz - 1) gz0 cz0 1 (c.zBin + 1) c.firstWits with
                  | none => simp [hfw] at hok
                  | some p1 =>
                    obtain ⟨jEnd1, firstSum⟩ := p1
                    simp only [hfw] at hok
                    obtain ⟨hj1, hok⟩ := ite_false_eq_true hok
                    obtain ⟨hsqc, hok⟩ := ite_false_eq_true hok
                    cases hsw : checkCoarseWitTreeDP g gDp c dpRatio (traj.sz - 1) gz0 cz0 2 (c.zBin + 1) c.squareWits with
                    | none => simp [hsw] at hok
                    | some p2 =>
                      obtain ⟨jEnd2, sqSum⟩ := p2
                      simp only [hsw] at hok
                      obtain ⟨hj2, hok⟩ := ite_false_eq_true hok
                      obtain ⟨hpm, hok⟩ := ite_false_eq_true hok
                      cases hfold : foldCoarseFamiliesCheckedDP gs envTab c c.families (buildCoarseFamilyWindows c.b c.step c.zBin c.yBin) SciHi.zero with
                      | none => simp [hfold] at hok
                      | some combSci =>
                        simp only [hfold] at hok
                        cases hrem : (c.swNormSci.mul combSci).toScaleHi with
                        | none => simp [hrem] at hok
                        | some remHi =>
                          simp only [hrem] at hok
                          obtain ⟨hrem_neg, hok⟩ := ite_false_eq_true hok
                          simp only [Bool.and_eq_true, beq_iff_eq, bltInt_eq, decide_eq_true_eq] at hok
                          simp only [Bool.or_eq_false_iff, bleInt_eq, bltInt_eq, bne_eq_false_iff_eq,
                            decide_eq_false_iff_not, not_le, not_lt] at hvol_ok hlow_eq hm_eq hsc_eq hend_eq hsm_eq hj1 hj2 hpm hrem_neg
                          simp only [Bool.not_eq_false', Nat.ble_eq] at hsqc
                          have hstep_pos : 0 < c.step := by rcases hst with (((h|h)|h)|h)|h <;> omega
                          have hdpRatio_cases : (dpRatio = 1 ∧ c.dpStep = c.step) ∨ (dpRatio = 2 ∧ c.dpStep = 2 * c.step) := by
                            dsimp [dpRatio] at hrat ⊢
                            by_cases hc1 : c.dpStep = c.step
                            · left; simp [hc1]
                            · right
                              have hc2 : c.dpStep = 2 * c.step := by
                                by_contra hne
                                simp [beq_false_of_ne hc1, beq_false_of_ne hne] at hrat
                              have hne21 : ¬ (2 * c.step = c.step) := by omega
                              simp [hc2, hne21]
                          refine ⟨{
                            dpRatio := dpRatio
                            hdpRatio_def := rfl
                            hdpRatio_cases := hdpRatio_cases
                            hstep_valid := by rcases hst with (((h|h)|h)|h)|h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))]
                            ha3684 := h1.1
                            hab := h1.2
                            hz4 := h2.1.1.1
                            hz_mod4 := h2.1.1.2
                            hy_mod4 := h2.1.2
                            hcut_mod4 := h2.2
                            hzy4 := h3.1
                            hy_ord := h3.2
                            hz_cut := h4.1
                            hcut_lt_y := h4.2
                            hb_lt_zy := h5
                            hz8 := h6.1
                            hy8 := h6.2
                            hzDp_even := h7.1
                            hcutDp_even := h7.2
                            hlow_ge_z := h8.1.1
                            hlow_le_ord := h8.1.2
                            hsw_le_ord := h8.2
                            g := g, gDp := gDp, traj := traj
                            hfg := hfg, hfgDp := hfgDp, hftr := hftr
                            hcap_bound := hcap
                            hzIdx_le := hidx.1, hcutIdx_le := hidx.2
                            hlow_lt_sz := hsz.1, hsw_lt_sz := hsz.2
                            volZ := volZ, gz0 := gz0, gz1 := gz1
                            cz0 := cz0, cz1 := cz1
                            volCut := volCut, gCut0 := gCut0, gCut1 := gCut1
                            hgz := hgz, hcz := hcz, hgc := hgc
                            hvolZ_pos := hvol_ok.1, hvolCut_pos := hvol_ok.2
                            hvol_eq := hlow_eq.1.1.1
                            hlowGap_eq := hlow_eq.1.1.2
                            hlowCnt_eq := hlow_eq.1.2
                            hsg_eq := hlow_eq.2
                            hm0_eq := hm_eq.1.1
                            hmHalf_eq := hm_eq.1.2
                            hm1_eq := hm_eq.2
                            hunit_eq := hsc_eq.1.1
                            hswNorm_eq := hsc_eq.1.2
                            htail_eq := hsc_eq.2
                            hendOrd_to := hend_eq.1.1 ▸ he1
                            hswEnd_to := hend_eq.1.2 ▸ he2
                            hvr_eq := hend_eq.2 ▸ he3
                            hsm_eq := hsm_eq
                            lowerCharge := lowerCharge, hlchg := hlchg
                            firstSum := firstSum, hfw := hj1 ▸ hfw
                            hz_le_sq := hsqc
                            sqSum := sqSum, hsw := hj2 ▸ hsw
                            hpm_nn := hpm
                            combSci := combSci, hfold := hfold
                            remHi := remHi, hrem_to := hrem, hrem_nn := hrem_neg
                            hnet_eq := hok.1, hnet_pos := hok.1 ▸ hok.2
                          }⟩
              · simp at hok

/-- **Master Coarse Plain-Linear Ordinary Soundness Theorem**:
    For every self-verified `CoarseCellCertDP` cell `c` and every even `N` with `c.a ≤ log N ≤ c.b`,
    `((ordLo : ℝ) / SCALE) * (modeVolumeX .linear N * sieveVolume N Z) ≤ ordinaryScore .linear N Z Y - strictShift`. -/
theorem coarseOrdLoDP_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj} {envTab : CoarseEnvTab}
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    {c : CoarseCellCertDP}
    (hGridMax : ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hok : checkCoarseCellDP gs trajs envTab c = true)
    (hRight : c.b ≤ 57600)
    {ordLo : ℤ} (hord : coarseOrdLoDP gs trajs c = some ordLo)
    {N : ℕ} (heven : Even N)
    (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ)) :
    let Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
    let Y := Real.exp ((c.yBin * c.step : ℕ) : ℝ)
    ((ordLo : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
      ordinaryScore .linear N Z Y -
        (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight .linear N (N - 1) else 0) := by
  intro Z Y
  have hS := SCALE_real_pos
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true] at hGrids'
  have hprimes : checkOddPrimes2980 gs.primes2980 = true := hGrids'.1.1.1.1.1.1.1.1
  have hall_grids : ∀ gr ∈ gs.grids, checkSingleCoarseGrid gs.primes2980 gr = true :=
    List.all_eq_true.mp hGrids'.2
  obtain ⟨u⟩ := unpack_checkCoarseCellDP hok
  have hord_eq : ordLo =
      (SCALE - c.lowerGapHi - u.lowerCharge) - ceilDiv u.firstSum 2 - u.sqSum -
        (c.tailHi + c.endpointOrdHi) := by
    unfold coarseOrdLoDP at hord
    have hrat0 : (u.dpRatio == 0) = false := by
      rcases u.hdpRatio_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
    simp only [← u.hdpRatio_def, hrat0, Bool.false_eq_true, ↓reduceIte,
      u.hfg, u.hfgDp, u.hftr, u.hgz, u.hcz, u.hlchg, u.hfw, u.hsw,
      bne_self_eq_false, Bind.bind, Option.bind, Option.some.injEq] at hord
    exact hord.symm
  have hfg_find : gs.grids.find? (fun g => g.step == c.step) = some u.g := u.hfg
  have hfgDp_find : gs.grids.find? (fun g => g.step == c.dpStep) = some u.gDp := u.hfgDp
  have hftr_find : trajs.find? (fun t => t.dpStep == c.dpStep) = some u.traj := u.hftr
  have hg_valid : checkSingleCoarseGrid gs.primes2980 u.g = true :=
    hall_grids u.g (List.mem_of_find?_eq_some hfg_find)
  have hgDp_valid : checkSingleCoarseGrid gs.primes2980 u.gDp = true :=
    hall_grids u.gDp (List.mem_of_find?_eq_some hfgDp_find)
  have hg_step : u.g.step = c.step := by simpa using List.find?_some hfg_find
  have hgDp_step : u.gDp.step = c.dpStep := by simpa using List.find?_some hfgDp_find
  have htr_step : u.traj.dpStep = c.dpStep := by simpa using List.find?_some hftr_find
  have htr_valid := hTrajs u.traj (List.mem_of_find?_eq_some hftr_find)
  rcases htr_valid with ⟨gDp', hfgDp', htr_gap, htr_cnt⟩
  rw [htr_step, u.hfgDp, Option.some.injEq] at hfgDp'
  subst hfgDp'
  have hdpEq : c.dpStep = u.dpRatio * c.step := by
    rcases u.hdpRatio_cases with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> simp [h1', h2']
  set zDp := c.zBin / u.dpRatio
  have hzDp_mul : zDp * u.dpRatio = c.zBin := by
    rcases u.hdpRatio_cases with ⟨h1', _⟩ | ⟨h1', _⟩
    · dsimp [zDp]; rw [h1']; omega
    · dsimp [zDp]; rw [h1']; have := u.hz_mod4; omega
  have hz_eq : zDp * c.dpStep = c.zBin * c.step := by
    rw [hdpEq, ← Nat.mul_assoc, hzDp_mul]
  have h2_zDp : 2 * (zDp / 2) = zDp := by have := u.hzDp_even; omega
  have hzIdx_le_c : zDp / 2 ≤ u.traj.cMaxIdx :=
    (Nat.div_le_div_right (Nat.div_le_div_right u.hz_cut)).trans u.hcutIdx_le
  obtain ⟨stG, hstG_get, hstG_run⟩ := htr_gap (zDp / 2) hzIdx_le_c
  rw [u.hgz, Option.some.injEq] at hstG_get; subst hstG_get
  rw [h2_zDp] at hstG_run
  obtain ⟨stC, hstC_get, hstC_run⟩ := htr_cnt (zDp / 2) u.hzIdx_le
  rw [u.hcz, Option.some.injEq] at hstC_get; subst hstC_get
  rw [h2_zDp] at hstC_run
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; rw [Nat.cast_zero, Real.log_zero] at hlo
    have ha_pos : (0 : ℝ) < (c.a : ℝ) := by exact_mod_cast (by have := u.ha3684; omega : 0 < c.a)
    linarith only [hlo, ha_pos]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN4 : 4 ≤ N := by
    have h1' : Real.exp 4 ≤ (N : ℝ) := (Real.le_log_iff_exp_le hNR).mp (by
      have : (3684 : ℝ) ≤ (c.a : ℝ) := by exact_mod_cast u.ha3684
      linarith)
    have h2' : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact_mod_cast (h2'.trans h1')
  have hLN42 : 4283 / 100 ≤ Real.log (N : ℝ) := by
    have : (3684 : ℝ) ≤ (c.a : ℝ) := by exact_mod_cast u.ha3684
    linarith
  have hzDp_ge1 : 1 ≤ zDp := by
    have := u.hz4
    rcases u.hdpRatio_cases with ⟨hr1, _⟩ | ⟨hr2, _⟩
    · dsimp [zDp]; rw [hr1]; omega
    · dsimp [zDp]; rw [hr2]; omega
  have hstep_ge2 : 2 ≤ c.step := by rcases u.hstep_valid with h | h | h | h | h <;> omega
  have hstep_le32 : c.step ≤ 32 := by rcases u.hstep_valid with h | h | h | h | h <;> omega
  have hdpStep_ge2 : 2 ≤ c.dpStep := by rcases u.hdpRatio_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h5_ord_b : 5 * (c.ordCap * c.step) ≤ 3 * c.b := by
    have hc := u.hcap_bound; have hb := u.hab; rw [Nat.mul_assoc] at hc; omega
  have h5_ord : 5 * (c.ordCap * c.step) ≤ 3 * 57600 := by omega
  have hord_le60 : c.ordCap * c.step ≤ 60000 := by omega
  have hord_le_g : c.ordCap ≤ u.g.maxBin := by
    have hm := hGridMax u.g (List.mem_of_find?_eq_some hfg_find) (Or.inl hg_step)
    rw [hg_step, Nat.mul_assoc] at hm
    have hmul : c.ordCap * c.step ≤ u.g.maxBin * c.step := by omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hz_le_gDp : zDp ≤ u.gDp.maxBin := by
    have hm := hGridMax u.gDp (List.mem_of_find?_eq_some hfgDp_find) (Or.inr hgDp_step)
    rw [hgDp_step, Nat.mul_assoc] at hm
    have h1' : zDp * c.dpStep ≤ c.ordCap * c.step := by
      rw [hz_eq]; exact Nat.mul_le_mul_right c.step (by have := u.hzy4; have := u.hy_ord; omega)
    have hmul : zDp * c.dpStep ≤ u.gDp.maxBin * c.dpStep := by omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hz60 : zDp * c.dpStep ≤ 60000 := by
    rw [hz_eq]
    have : c.zBin * c.step ≤ c.ordCap * c.step := Nat.mul_le_mul_right c.step (by have := u.hzy4; have := u.hy_ord; omega)
    omega
  have hmax_ok : ∀ j, c.zBin < j → j ≤ c.ordCap → j ≤ u.g.maxBin ∧ j * u.g.step ≤ 60000 := by
    intro j _ hj_le
    refine ⟨hj_le.trans hord_le_g, ?_⟩
    rw [hg_step]
    have : j * c.step ≤ c.ordCap * c.step := Nat.mul_le_mul_right c.step hj_le
    omega
  have hsz_pos : 0 < u.traj.sz := by have := u.hlow_lt_sz; omega
  -- 1. Lower sieve on `sievedVonMangoldt .linear N Z`
  have hlow_snap := coarse_sieve_lower_of_snap hGRH hprimes hgDp_valid heven
    hzDp_ge1 hz_le_gDp (hgDp_step ▸ hz60) u.hlow_ge_z (by have := u.hlow_lt_sz; omega : c.lowerCapDp < u.traj.sz)
    hstG_run u.hvolZ_pos hstC_run
  have hZ_eq : Real.exp ((zDp * u.gDp.step : ℕ) : ℝ) = Z := by
    rw [hgDp_step, hz_eq]
  rw [hZ_eq] at hlow_snap
  obtain ⟨hvolZ_le, S_lo, _, hSlo_ml, hSlo_ev, hSlo_main, hSlo_cnt⟩ := hlow_snap
  have hvol_le : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z := u.hvol_eq ▸ hvolZ_le
  have hV_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hX_pos : 0 < modeVolumeX .linear (N : ℝ) := modeVolumeX_pos .linear hNR
  have hXV_pos : 0 < modeVolumeX .linear (N : ℝ) * sieveVolume N Z := mul_pos hX_pos hV_pos
  have hunit_mem : SciHi.MemUpper
      (Real.sqrt (N : ℝ) / (modeVolumeX .linear (N : ℝ) * sieveVolume N Z)) c.unitSci := by
    rw [u.hunit_eq]
    have h2_mem : SciHi.MemUpper (2 : ℝ) (SciHi.ofNat 2) := SciHi.ofNat_mem 2
    have hexp_mem : SciHi.MemUpper (Real.exp (-(c.a : ℝ) / 2)) (expSciHiRat (-(c.a : ℤ)) 2) := by
      have h := expSciHiRat_mem (num := -(c.a : ℤ)) (den := 2) (by decide)
        (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; have := u.hab; omega)
      simpa [neg_div] using h
    have hnum_mem := SciHi.mul_mem (by norm_num) (Real.exp_pos _).le h2_mem hexp_mem
    have hdiv_mem := SciHi.divPosLo_mem (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (u.hvol_eq ▸ u.hvolZ_pos) hvol_le hnum_mem
    have hle : Real.sqrt (N : ℝ) / (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
        (2 * Real.exp (-(c.a : ℝ) / 2)) / sieveVolume N Z := by
      have hmode : modeVolumeX .linear (N : ℝ) = (N : ℝ) / 2 := by
        unfold modeVolumeX modeNormConst; rfl
      rw [hmode]
      have hsqrt_le : Real.sqrt (N : ℝ) / ((N : ℝ) / 2) ≤ 2 * Real.exp (-(c.a : ℝ) / 2) := by
        have hN_ge : Real.exp (c.a : ℝ) ≤ (N : ℝ) := (Real.le_log_iff_exp_le hNR).mp hlo
        have hsq_ge : Real.exp ((c.a : ℝ) / 2) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.exp_half]; exact Real.sqrt_le_sqrt hN_ge
        have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
        have hrew : Real.sqrt (N : ℝ) / ((N : ℝ) / 2) = 2 / Real.sqrt (N : ℝ) := by
          field_simp [hNR.ne', hsq_pos.ne']; rw [Real.sq_sqrt hNR.le]
        rw [hrew, neg_div, Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hsq_ge
      have hrew2 : Real.sqrt (N : ℝ) / ((N : ℝ) / 2 * sieveVolume N Z) =
          (Real.sqrt (N : ℝ) / ((N : ℝ) / 2)) / sieveVolume N Z := by ring
      rw [hrew2]
      exact div_le_div_of_nonneg_right hsqrt_le hV_pos.le
    exact ⟨hdiv_mem.1, hle.trans hdiv_mem.2⟩
  set mLo := c.lowerCapDp * c.dpStep + u.gDp.head.thetaCap
  have hmLo_le_N : (mLo : ℝ) ≤ Real.log (N : ℝ) := by
    have h1' : 5 * mLo ≤ 3 * c.a := by
      have hle : c.lowerCapDp * c.dpStep ≤ c.ordCap * c.step := by
        have h1'' : c.lowerCapDp * u.dpRatio ≤ c.ordCap := by
          have hlow := u.hlow_le_ord
          rcases u.hdpRatio_cases with ⟨hr1, _⟩ | ⟨hr2, _⟩
          · rw [hr1] at hlow ⊢; omega
          · rw [hr2] at hlow ⊢; omega
        rw [hdpEq, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right c.step h1''
      have hc := u.hcap_bound
      rw [Nat.mul_assoc] at hc
      dsimp [mLo]; omega
    have h2' : (5 : ℝ) * (mLo : ℝ) ≤ 3 * (c.a : ℝ) := by exact_mod_cast h1'
    have ha0 : (0 : ℝ) ≤ (c.a : ℝ) := Nat.cast_nonneg _
    linarith
  have hSlo_ml' : S_lo.maxLog (mLo : ℝ) := by
    simpa [mLo, hgDp_step] using hSlo_ml
  have hsvm_ge := finDivSieve_lower_sievedVonMangoldt hGRH heven hLN42 hhi hmLo_le_N S_lo hSlo_ev hSlo_ml'
  have hlchg_bd :
      S_lo.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi c.b mLo : ℝ) / (SCALE : ℝ))) ≤
        ((u.lowerCharge : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hcoeff_nn : (0 : ℝ) ≤ (linearCoarseCoeffHi c.b mLo : ℝ) / (SCALE : ℝ) := by
      have h0 := linearCoarseCoeff_le_hi' (b := c.b) (mTot := mLo) (logD := 0) (logN := 0)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have : (0 : ℝ) ≤ 3127 / 500 := by norm_num
      linarith [le_max_left (3127 / 500 : ℝ) ((43 / 80 : ℝ) * 0)]
    have hcoeff_mem := SciHi.ofScaled12_mem hcoeff_nn le_rfl
    have hm1 := SciHi.mul_mem hcoeff_nn (FinDivSieve.l1_nonneg S_lo) hcoeff_mem (u.hlowCnt_eq ▸ hSlo_cnt)
    have hm2 := SciHi.mul_mem (by positivity)
      (mul_nonneg hcoeff_nn (FinDivSieve.l1_nonneg S_lo)) hunit_mem hm1
    have hto := SciHi.toScaleHi_mem hm2 u.hlchg
    have hrew : S_lo.l1 * (Real.sqrt (N : ℝ) * ((linearCoarseCoeffHi c.b mLo : ℝ) / (SCALE : ℝ))) =
        (Real.sqrt (N : ℝ) / (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) *
          (((linearCoarseCoeffHi c.b mLo : ℝ) / (SCALE : ℝ)) * S_lo.l1)) *
          (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hXV_pos.ne']; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hto hXV_pos.le
  have hlow_bound :
      (((SCALE - c.lowerGapHi - u.lowerCharge : ℤ) : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
        sievedVonMangoldt .linear N Z := by
    have hmain_ge : (1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
        modeVolumeX .linear (N : ℝ) * S_lo.main := by
      have := mul_le_mul_of_nonneg_left (u.hlowGap_eq ▸ hSlo_main) hX_pos.le
      linarith
    have hcast : ((SCALE - c.lowerGapHi - u.lowerCharge : ℤ) : ℝ) / (SCALE : ℝ) =
        (1 - (c.lowerGapHi : ℝ) / (SCALE : ℝ)) - (u.lowerCharge : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [sub_div, sub_div, div_self hS.ne']
    rw [hcast, sub_mul]
    linarith
  -- 2. First-order medium-prime subtraction bound (`firstSum` → `ceilDiv firstSum 2`)
  have hfw_ok := checkCoarseWitTreeDP_sound hGRH hprimes hg_valid hgDp_valid heven
    (Or.inl rfl) hdpEq hg_step hgDp_step hz_eq hzDp_ge1 hz_le_gDp hz60 hstG_run hstC_run
    u.hvol_eq u.hvolZ_pos hunit_mem u.ha3684 hlo hhi u.hcap_bound u.hz8 hsz_pos hmax_ok
    c.firstWits (c.zBin + 1) (c.yBin + 1) u.firstSum (by omega) (by have := u.hy_ord; omega) u.hfw
  have hmed_le :
      (1 / 2 : ℝ) * (∑ q ∈ mediumPrimesReal N Z Y,
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight .linear N p) ≤
        ((ceilDiv u.firstSum 2 : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hpart := sum_mediumPrimes_eq_coarseBins (N := N) (step := c.step) (zBin := c.zBin) (yBin := c.yBin)
      (by have := u.hz8; omega) (by have := u.hzy4; omega)
      (fun q => ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight .linear N p)
    have hsub_sum :
        (∑ q ∈ mediumPrimesReal N Z Y,
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight .linear N p) ≤
          ∑ j ∈ Finset.Ico (c.zBin + 1) (c.yBin + 1),
            ∑ q ∈ (binPrimes ((j - 1) * c.step) (j * c.step)).filter (fun q => ¬ q ∣ N),
              ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 1 ∣ N - p), primeShiftWeight .linear N p := by
      rw [hpart]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle :
          ∑ q ∈ (binPrimes ((j - 1) * c.step) (j * c.step)).filter (fun q => ¬ q ∣ N ∧ q < N),
            ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight .linear N p ≤
          ∑ q ∈ (binPrimes ((j - 1) * c.step) (j * c.step)).filter (fun q => ¬ q ∣ N),
            ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ∣ N - p), primeShiftWeight .linear N p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
          simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩) fun q _ _ =>
          Finset.sum_nonneg fun p hp => by
            simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
            exact primeShiftWeight_nonneg .linear hp.1.2.1.one_le hp.1.1.le
      exact hle.trans (le_of_eq (Finset.sum_congr rfl fun q _ => by simp only [pow_one]))
    have hfirst := hsub_sum.trans hfw_ok.2
    have hhalf : (1 / 2 : ℝ) * ((u.firstSum : ℝ) / (SCALE : ℝ)) ≤
        (ceilDiv u.firstSum 2 : ℝ) / (SCALE : ℝ) := by
      have hcd := le_ceilDiv_real u.firstSum (by decide : (0 : ℤ) < 2)
      have hdiv := div_le_div_of_nonneg_right hcd hS.le
      push_cast at hdiv
      have hrew : (1 / 2 : ℝ) * ((u.firstSum : ℝ) / (SCALE : ℝ)) = (u.firstSum : ℝ) / 2 / (SCALE : ℝ) := by ring
      rw [hrew]; exact hdiv
    calc (1 / 2 : ℝ) * (∑ q ∈ mediumPrimesReal N Z Y, _)
        ≤ (1 / 2 : ℝ) * (((u.firstSum : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z)) :=
            mul_le_mul_of_nonneg_left hfirst (by norm_num)
      _ = ((1 / 2 : ℝ) * ((u.firstSum : ℝ) / (SCALE : ℝ))) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by ring
      _ ≤ ((ceilDiv u.firstSum 2 : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) :=
            mul_le_mul_of_nonneg_right hhalf hXV_pos.le
  -- 3. Square-divisor subtraction: split `largePrimesReal N Z` at `T = exp(sqCutoff * c.step)`!
  set sqCutoff := c.ordCap / 2
  set T := Real.exp ((sqCutoff * c.step : ℕ) : ℝ)
  have hsq_ok := checkCoarseWitTreeDP_sound hGRH hprimes hg_valid hgDp_valid heven
    (Or.inr rfl) hdpEq hg_step hgDp_step hz_eq hzDp_ge1 hz_le_gDp hz60 hstG_run hstC_run
    u.hvol_eq u.hvolZ_pos hunit_mem u.ha3684 hlo hhi u.hcap_bound u.hz8 hsz_pos hmax_ok
    c.squareWits (c.zBin + 1) (sqCutoff + 1) u.sqSum (by omega) (by dsimp [sqCutoff]; omega) u.hsw
  have hsplit_L :
      (∑ q ∈ largePrimesReal N Z,
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight .linear N p) =
        (∑ q ∈ mediumPrimesReal N Z T,
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight .linear N p) +
        (∑ q ∈ largePrimesReal N T,
          ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight .linear N p) := by
    have hZ_le_T : Z ≤ T := Real.exp_le_exp.mpr (by
      exact_mod_cast Nat.mul_le_mul_right c.step u.hz_le_sq)
    have hdisj : Disjoint (mediumPrimesReal N Z T) (largePrimesReal N T) := by
      rw [Finset.disjoint_left]; intro q h1' h2'
      simp only [mediumPrimesReal, largePrimesReal, Finset.mem_filter] at h1' h2'
      linarith
    have hunion : largePrimesReal N Z = mediumPrimesReal N Z T ∪ largePrimesReal N T := by
      ext q
      simp only [largePrimesReal, mediumPrimesReal, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hqN, hqP, hqnd, hgtZ⟩
        by_cases hleT : (q : ℝ) ≤ T
        · exact Or.inl ⟨hqN, hqP, hqnd, hgtZ, hleT⟩
        · exact Or.inr ⟨hqN, hqP, hqnd, by linarith⟩
      · rintro (⟨hqN, hqP, hqnd, hgtZ, _⟩ | ⟨hqN, hqP, hqnd, hgtT⟩)
        · exact ⟨hqN, hqP, hqnd, hgtZ⟩
        · exact ⟨hqN, hqP, hqnd, hZ_le_T.trans_lt hgtT⟩
    rw [hunion, Finset.sum_union hdisj]
  have hsq_head_le :
      (∑ q ∈ mediumPrimesReal N Z T,
        ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight .linear N p) ≤
        ((u.sqSum : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hpart := sum_mediumPrimes_eq_coarseBins (N := N) (step := c.step) (zBin := c.zBin) (yBin := sqCutoff)
      (by have := u.hz8; omega) u.hz_le_sq
      (fun q => ∑ p ∈ (sievedPrimesReal N Z).filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight .linear N p)
    rw [hpart]
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
      simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩) fun q _ _ =>
      Finset.sum_nonneg fun p hp => by
        simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
        exact primeShiftWeight_nonneg .linear hp.1.2.1.one_le hp.1.1.le).trans hsq_ok.2
  -- 4. Unsieved square tail (`tailHi`) + endpoint discrepancy (`endpointOrdHi`)
  have hsq_tail := unsieved_square_tail_bound .linear heven hN4 (Z := Z) (T := T)
  have hT_big : (SCALE : ℝ) * ((SCALE : ℝ) - 1) + 1 ≤ T := by
    have h60 : 60 ≤ sqCutoff * c.step := by
      have h4 : c.b < 4 * c.ordCap * c.step := by
        have hzy : c.zBin + 3 * c.yBin ≤ 4 * c.ordCap := by have := u.hzy4; have := u.hy_ord; omega
        have hmul : (c.zBin + 3 * c.yBin) * c.step ≤ 4 * c.ordCap * c.step :=
          Nat.mul_le_mul_right c.step hzy
        have := u.hb_lt_zy; omega
      have hsq_ge : c.ordCap * c.step ≤ 2 * (sqCutoff * c.step) + c.step := by
        have hle : c.ordCap ≤ 2 * sqCutoff + 1 := by dsimp [sqCutoff]; omega
        calc c.ordCap * c.step ≤ (2 * sqCutoff + 1) * c.step := Nat.mul_le_mul_right c.step hle
          _ = 2 * (sqCutoff * c.step) + c.step := by ring
      have ha_lt : 3684 < 4 * (c.ordCap * c.step) := by
        have := u.ha3684; have := u.hab; rw [← Nat.mul_assoc]; omega
      omega
    have h20 : (20 : ℝ) ≤ Real.exp 3 := by
      have hfl := Nat.floor_le (Real.exp_pos (3 : ℝ)).le
      have hfe := floorExpLe8_eq 3 (by decide)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] at hfl ⊢
      rw [hfe] at hfl; simpa [floorExpLe8] using hfl
    have hexp60 : (20 : ℝ) ^ 20 ≤ T := by
      calc (20 : ℝ) ^ 20 ≤ (Real.exp 3) ^ 20 := pow_le_pow_left₀ (by norm_num) h20 20
        _ = Real.exp ((60 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ T := Real.exp_le_exp.mpr (by exact_mod_cast h60)
    have hnum : (SCALE : ℝ) * ((SCALE : ℝ) - 1) + 1 ≤ (20 : ℝ) ^ 20 := by
      unfold SCALE; norm_num
    exact hnum.trans hexp60
  have hT2 : (2 : ℝ) ≤ T := by
    have : (2 : ℝ) ≤ (SCALE : ℝ) * ((SCALE : ℝ) - 1) + 1 := by unfold SCALE; norm_num
    linarith
  have hsum_inv_sq :
      (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
        1 / ((SCALE : ℝ) * ((SCALE : ℝ) - 1)) := by
    have h1' := sum_inv_sq_gt_le hT2 (largePrimesReal N T) fun q hq =>
      (Finset.mem_filter.mp hq).2.2.2
    have hpos_den : (0 : ℝ) < (SCALE : ℝ) * ((SCALE : ℝ) - 1) := by unfold SCALE; norm_num
    exact h1'.trans (one_div_le_one_div_of_le hpos_den (by linarith))
  have htail_main_bd :
      (Real.log (N : ℝ) / 2) * (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) *
        modeVolumeX .linear (N : ℝ) ≤
        ((c.tailHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := by linarith
    have hstep1 : (Real.log (N : ℝ) / 2) * (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤
        ((c.b : ℝ) / 2) * (1 / ((SCALE : ℝ) * ((SCALE : ℝ) - 1))) :=
      mul_le_mul (by linarith) hsum_inv_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hvol_posR : (0 : ℝ) < (c.volumeLo : ℝ) := by exact_mod_cast (u.hvol_eq ▸ u.hvolZ_pos)
    have hSm1_pos : (0 : ℝ) < (SCALE : ℝ) - 1 := by unfold SCALE; norm_num
    have hden_pos : (0 : ℤ) < 2 * c.volumeLo * (SCALE - 1) := by
      have h1' : (0 : ℤ) < c.volumeLo := u.hvol_eq ▸ u.hvolZ_pos
      have h2' : (0 : ℤ) < SCALE - 1 := by unfold SCALE; norm_num
      exact mul_pos (mul_pos (by decide) h1') h2'
    have hcd := le_ceilDiv_real ((c.b : ℤ) * SCALE) hden_pos
    have hdiv_vol : ((c.b : ℝ) / 2) * (1 / ((SCALE : ℝ) * ((SCALE : ℝ) - 1))) / sieveVolume N Z ≤
        (c.tailHi : ℝ) / (SCALE : ℝ) := by
      have hnum_nn : 0 ≤ ((c.b : ℝ) / 2) * (1 / ((SCALE : ℝ) * ((SCALE : ℝ) - 1))) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num))
          (div_nonneg zero_le_one (mul_nonneg hS.le hSm1_pos.le))
      have hv1 : ((c.b : ℝ) / 2) * (1 / ((SCALE : ℝ) * ((SCALE : ℝ) - 1))) / sieveVolume N Z ≤
          ((c.b : ℝ) / 2) * (1 / ((SCALE : ℝ) * ((SCALE : ℝ) - 1))) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nn (div_pos hvol_posR hS) hvol_le
      have hrew : ((c.b : ℝ) / 2) * (1 / ((SCALE : ℝ) * ((SCALE : ℝ) - 1))) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) =
          (((c.b : ℤ) * SCALE : ℤ) : ℝ) / ((2 * c.volumeLo * (SCALE - 1) : ℤ) : ℝ) / (SCALE : ℝ) := by
        push_cast; field_simp [hS.ne', hSm1_pos.ne', hvol_posR.ne']
      have htail_ge : (ceilDiv ((c.b : ℤ) * SCALE) (2 * c.volumeLo * (SCALE - 1)) : ℝ) / (SCALE : ℝ) ≤
          (c.tailHi : ℝ) / (SCALE : ℝ) := by
        rw [u.htail_eq]; push_cast
        exact div_le_div_of_nonneg_right (by linarith only []) hS.le
      exact hv1.trans (hrew.le.trans ((div_le_div_of_nonneg_right hcd hS.le).trans htail_ge))
    have hstep2 : ((Real.log (N : ℝ) / 2) * (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2))) ≤
        ((c.tailHi : ℝ) / (SCALE : ℝ)) * sieveVolume N Z :=
      hstep1.trans ((div_le_iff₀ hV_pos).mp hdiv_vol)
    calc (Real.log (N : ℝ) / 2) * (∑ q ∈ largePrimesReal N T, (1 : ℝ) / ((q : ℝ) ^ 2)) *
          modeVolumeX .linear (N : ℝ)
        ≤ ((c.tailHi : ℝ) / (SCALE : ℝ)) * sieveVolume N Z * modeVolumeX .linear (N : ℝ) :=
            mul_le_mul_of_nonneg_right hstep2 hX_pos.le
      _ = ((c.tailHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by ring
  -- 5. Endpoint discrepancy (`endpointOrdHi`)
  have hvm_sub := vonMangoldt_sub_sievedPrimes_le .linear (by omega : 2 ≤ N) (Z := Z)
  have hstrict_le : (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight .linear N (N - 1) else 0) ≤
      Real.log (N : ℝ) := by
    split_ifs with hs
    · unfold primeShiftWeight modeWeight
      have hle1 : (1 : ℝ) - ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
        linarith
      have hlog_le : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1)) (by exact_mod_cast (Nat.sub_le N 1))
      have hlog_nn : 0 ≤ Real.log ((N - 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - 1))
      calc Real.log ((N - 1 : ℕ) : ℝ) * (1 - ((N - 1 : ℕ) : ℝ) / (N : ℝ))
          ≤ Real.log ((N - 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 hlog_nn
        _ = Real.log ((N - 1 : ℕ) : ℝ) := mul_one _
        _ ≤ Real.log (N : ℝ) := hlog_le
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hend_cert :
      modeWeightMax .linear * (2 * Real.sqrt (N : ℝ) + 2) * Real.log (N : ℝ) ≤
        ((c.endpointOrdHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by
    have hvol_posR : (0 : ℝ) < (c.volumeLo : ℝ) / (SCALE : ℝ) :=
      div_pos (by exact_mod_cast (u.hvol_eq ▸ u.hvolZ_pos)) hS
    have ha42 : (4283 / 100 : ℝ) ≤ (c.a : ℝ) := by
      have ha3684R : (3684 : ℝ) ≤ (c.a : ℝ) := by exact_mod_cast u.ha3684
      linarith only [ha3684R]
    have h1' := endpoint_discrepancy_le .linear (N := N) (a := (c.a : ℝ))
      (v := (c.volumeLo : ℝ) / (SCALE : ℝ)) (VNz := sieveVolume N Z) ha42
      hlo hvol_posR hvol_le
    have hcoeff_le :
        (3 * modeWeightMax .linear * modeNormConst .linear * (c.a : ℝ) /
            ((c.volumeLo : ℝ) / (SCALE : ℝ))) * Real.exp (-(c.a : ℝ) / 2) ≤
          (c.endpointOrdHi : ℝ) / (SCALE : ℝ) := by
      have h6_mem := SciHi.ofNat_mem (6 * c.a)
      have hexp_mem : SciHi.MemUpper (Real.exp (-(c.a : ℝ) / 2)) (expSciHiRat (-(c.a : ℤ)) 2) := by
        have h := expSciHiRat_mem (num := -(c.a : ℤ)) (den := 2) (by decide)
          (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; have := u.hab; omega)
        simpa [neg_div] using h
      have hmul_mem := SciHi.mul_mem (Nat.cast_nonneg _) (Real.exp_pos _).le h6_mem hexp_mem
      have hdiv_mem := SciHi.divPosLo_mem (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (u.hvol_eq ▸ u.hvolZ_pos) le_rfl hmul_mem
      have hto := SciHi.toScaleHi_mem hdiv_mem u.hendOrd_to
      have hrew : (3 * modeWeightMax .linear * modeNormConst .linear * (c.a : ℝ) /
            ((c.volumeLo : ℝ) / (SCALE : ℝ))) * Real.exp (-(c.a : ℝ) / 2) =
          (((6 * c.a : ℕ) : ℝ) * Real.exp (-(c.a : ℝ) / 2)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) := by
        unfold modeWeightMax modeNormConst; push_cast; ring
      rw [hrew]
      exact hto
    exact h1'.trans (mul_le_mul_of_nonneg_right hcoeff_le hXV_pos.le)
  have hmodeMax1 : modeWeightMax .linear = 1 := rfl
  rw [hmodeMax1] at hsq_tail hvm_sub hend_cert
  unfold ordinaryScore
  rw [hsplit_L, hord_eq]
  have hord_cast :
      (((SCALE - c.lowerGapHi - u.lowerCharge) - ceilDiv u.firstSum 2 - u.sqSum -
          (c.tailHi + c.endpointOrdHi) : ℤ) : ℝ) / (SCALE : ℝ) =
        ((SCALE - c.lowerGapHi - u.lowerCharge : ℤ) : ℝ) / (SCALE : ℝ) -
        (ceilDiv u.firstSum 2 : ℝ) / (SCALE : ℝ) -
        (u.sqSum : ℝ) / (SCALE : ℝ) -
        (c.tailHi : ℝ) / (SCALE : ℝ) -
        (c.endpointOrdHi : ℝ) / (SCALE : ℝ) := by
    push_cast; ring
  rw [hord_cast]
  have hcomb_rhs :
      (((SCALE - c.lowerGapHi - u.lowerCharge : ℤ) : ℝ) / (SCALE : ℝ) -
        (ceilDiv u.firstSum 2 : ℝ) / (SCALE : ℝ) -
        (u.sqSum : ℝ) / (SCALE : ℝ) -
        (c.tailHi : ℝ) / (SCALE : ℝ) -
        (c.endpointOrdHi : ℝ) / (SCALE : ℝ)) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) =
      ((SCALE - c.lowerGapHi - u.lowerCharge : ℤ) : ℝ) / (SCALE : ℝ) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) -
      (ceilDiv u.firstSum 2 : ℝ) / (SCALE : ℝ) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) -
      (u.sqSum : ℝ) / (SCALE : ℝ) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) -
      (c.tailHi : ℝ) / (SCALE : ℝ) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) -
      (c.endpointOrdHi : ℝ) / (SCALE : ℝ) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) := by ring
  rw [hcomb_rhs]
  linarith only [hlow_bound, hmed_le, hsq_head_le, hsq_tail, htail_main_bd, hvm_sub, hstrict_le, hend_cert]

end BuchstabSwitchingK2.FiniteSlabs
